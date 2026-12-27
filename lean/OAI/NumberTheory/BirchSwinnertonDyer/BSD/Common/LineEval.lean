module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineLoc

/-!
# Homogeneous line bundle sections via evaluation

Sections of `L^n` can be evaluated at a frame of `L` (functorially in the test
ring). This is semilinear, multiplicative and jointly faithful, so that
coherence calculations reduce to scalar manipulations. Operations are defined
fiberwise to commute strictly with pullback and base change.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
namespace BSD.Common

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

namespace LineMod

variable {M : LineMod S} {N : LineMod T} {i : S →+* T}

def unit : (1 : LineMod S) := (1:S)

def tpow (x : M) (n : ℕ) : (M ^ n).carrier :=
  Nat.rec (motive := fun n => (M ^ n).carrier) unit (fun _ y => tmul y x) n

theorem tpow_zero (x : M) : tpow x 0 = unit := rfl
theorem tpow_succ (x : M) (n : ℕ) : tpow x (n+1) = tmul (tpow x n) x := rfl

@[simp] theorem Frame.val_pow (e : M.Frame) (n : ℕ) : (e.pow n).val = tpow e.val n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (tmul · e.val) ih

@[simp] theorem Frame.coord_pow (e : M.Frame) (x : M) (n : ℕ) :
    (e.pow n).coord (tpow x n) = (e.coord x)^n := by
  induction n with
  | zero => rw [_root_.pow_zero]; exact coord_o (1 : S)
  | succ n ih =>
    rw [_root_.pow_succ, ← ih]
    exact (e.pow n).coord_mul e (tpow x n) x

@[simp] theorem Trans.pow_tpow (f : Trans i M N) (x : M) (n : ℕ) :
    f.pow n (tpow x n) = tpow (f x) n := by
  induction n with
  | zero => exact map_one i
  | succ n ih =>
    exact ((f.pow n).tensor_tmul f _ _).trans (congrArg (tmul · _) ih)

def regrade (M : LineMod S) {m n : ℕ} (h : m = n) : (M ^ m).LEq (M ^ n) :=
  h ▸ LinearEquiv.refl _ _

def powMul (M : LineMod S) (m n : ℕ) : ((M^m)^n).LEq (M^(m*n)) :=
  Nat.rec (motive := fun n => ((M^m)^n).LEq (M^(m*n))) (.refl _ _)
    (fun n f => (tcongr f (.refl _ _)).trans (powAdd M (m*n) m)) n

@[simp] theorem Frame.map_powMul (e : M.Frame) (m n : ℕ) :
    ((e.pow m).pow n).map (powMul M m n) = e.pow (m*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((((e.pow m).pow n).mul (e.pow m)).map
      (tcongr (powMul ..) (.refl _ _))).map (powAdd ..) = _
    rw [map_tcongr, ih, map_refl, map_powAdd]
    rfl

theorem Sq.powMul (f : Trans i M N) (m n : ℕ) :
    Sq ((f.pow m).pow n) (f.pow (m*n)) (powMul ..) (powMul ..) := by
  induction n with
  | zero => intro; rfl
  | succ n ih => exact (ih.tensor refl).trans (powAdd (m*n) m)

end LineMod

namespace LineBundle
variable {X Y : Sch R} {L M : LineBundle X} {f : R →+* S} {g : R →+* T} {m n : ℕ}

namespace Iso

def regrade (L : LineBundle X) (h : m = n) : Iso (L^m) (L^n) where
  app x := LineMod.regrade (L.fiber x) h
  naturality := by subst n; intros; rfl

@[simp] theorem regrade_refl : regrade L (rfl : m=m) = refl _ := rfl

def powMul (L : LineBundle X) (m n : ℕ) : Iso ((L^m)^n) (L^(m*n)) where
  app x := LineMod.powMul (L.fiber x) m n
  naturality i h e a := LineMod.Sq.powMul (L.map i h e) m n a

end Iso

namespace Section

def const (a : R) : (1 : LineBundle X).Section where
  app {_} _ {f} _ := f a
  naturality _ h _ := DFunLike.congr_fun h a

/-- The canonical section of the trivial bundle. Defined fiberwise, so pullback
or base change of one is definitionally one. -/
def one : (1 : LineBundle X).Section where
  app _ := LineMod.unit
  naturality i _ _ := map_one i

def pow (s : L.Section) (n : ℕ) : (L^n).Section where
  app x := LineMod.tpow (s.app x) n
  naturality i h e := (LineMod.Trans.pow_tpow (L.map i h e) ..).trans (by rw [naturality])

theorem pow_zero (s : L.Section) : s.pow 0 = one := rfl
theorem pow_succ (s : L.Section) (n : ℕ) : s.pow (n+1) = (s.pow n).mul s := rfl

/-- Change the exponent definitionally on the fibers. -/
def regrade (s : (L^m).Section) (h : m = n) : (L^n).Section :=
  (Iso.regrade L h).sections s

/-- Product of homogeneous sections. -/
def gmul (s : (L^m).Section) (t : (L^n).Section) : (L^(m+n)).Section :=
  (Iso.powAdd L m n).sections (s.mul t)

def gpow (s : (L^m).Section) (n : ℕ) : (L^(m*n)).Section :=
  (Iso.powMul L m n).sections (s.pow n)

end Section

namespace Total

def pow (u : L.Total f) (n : ℕ) : (L^n).Total f :=
  ⟨u.point, u.frame.pow n⟩

@[simp] theorem point_pow (u : L.Total f) (n : ℕ) : (u.pow n).point = u.point := rfl

@[simp] theorem smul_pow (u : L.Total f) (a : Sˣ) (n : ℕ) :
    (a • u).pow n = a^n • u.pow n :=
  congrArg (TotalRaw.mk _) (u.frame.smul_pow ..)

theorem map_pow (u : L.Total f) (i : S →+* T) (h : i.comp f = g) (n : ℕ) :
    (L^n).mapTotal i h (u.pow n) = (L.mapTotal i h u).pow n :=
  congrArg (TotalRaw.mk _) ((L.map i h rfl).frame_pow ..)

/-- Evaluation of a homogeneous section. -/
def read (u : L.Total f) : (L^n).Section →ₛₗ[f] S where
  toFun := (u.pow n).coord
  map_add' _ _ := map_add (u.pow n).frame.coord _ _
  map_smul' _ _ := map_smul (u.pow n).frame.coord _ _

theorem read_eq (u : L.Total f) (s : (L^n).Section) :
    u.read s = (u.pow n).coord s := rfl

@[simp] theorem map_read (u : L.Total f) (i : S →+* T) (h : i.comp f = g) (s : (L^n).Section) :
    (L.mapTotal i h u).read s = i (u.read s) := by
  rw [read_eq, ← map_pow, mapTotal_coord]
  rfl

@[simp] theorem smul_read (u : L.Total f) (a : Sˣ) (s : (L^n).Section) :
    (a • u).read s = (↑(a⁻¹) : S)^n * u.read s := by
  rw [read_eq, smul_pow, smul_coord, ← inv_pow, Units.val_pow_eq_pow_val]
  rfl

@[simp] theorem read_smul (u : L.Total f) (a : R) (s : (L^n).Section) :
    u.read (a • s) = f a * u.read s := u.read.map_smul' ..

@[simp] theorem read_one (u : L.Total f) : u.read (n := 0) .one = 1 :=
  LineMod.Frame.coord_o _

@[simp] theorem read_const (u : L.Total f) (a : R) : u.read (n := 0) (.const a) = f a :=
  LineMod.Frame.coord_o _

@[simp] theorem read_regrade (u : L.Total f) (s : (L^m).Section) (h : m = n) :
    u.read (s.regrade h) = u.read s := by subst n; rfl

@[simp] theorem read_pow (u : L.Total f) (s : L.Section) (n : ℕ) :
    u.read (s.pow n) = u.coord s ^ n :=
  u.frame.coord_pow _ _

@[simp] theorem read_mul (u : L.Total f) (s : (L^m).Section) (t : L.Section) :
    u.read (n := m+1) (s.mul t) = u.read s * u.coord t :=
  (u.pow m).frame.coord_mul u.frame _ _

@[simp] theorem read_gmul (u : L.Total f) (s : (L^m).Section) (t : (L^n).Section) :
    u.read (s.gmul t) = u.read s * u.read t := by
  change (u.frame.pow (m+n)).coord
    (LineMod.powAdd _ m n (LineMod.tmul (s.app u.point) (t.app u.point))) = _
  rw [← LineMod.Frame.map_powAdd, LineMod.Frame.coord_map, LineMod.Frame.coord_mul]
  rfl

theorem powMul_total (u : L.Total f) (m n : ℕ) :
    (Iso.powMul L m n).total ((u.pow m).pow n) = u.pow (m*n) :=
  congrArg (TotalRaw.mk _) (u.frame.map_powMul m n)

theorem read_powMul (u : L.Total f) (s : ((L^m)^n).Section) :
    u.read ((Iso.powMul L m n).sections s) = (u.pow m).read s := by
  rw [read_eq, ← powMul_total, Iso.total_coord]
  rfl

@[simp] theorem read_gpow (u : L.Total f) (s : (L^m).Section) (n : ℕ) :
    u.read (s.gpow n) = u.read s ^ n :=
  (u.read_powMul (s.pow n)).trans ((u.pow m).read_pow ..)

theorem iso_pow (e : Iso L M) (u : L.Total f) (n : ℕ) :
    (e.pow n).total (u.pow n) = (e.total u).pow n :=
  congrArg (TotalRaw.mk _) (u.frame.map_powCongr ..)

@[simp] theorem iso_read (e : Iso L M) (u : L.Total f) (s : (L^n).Section) :
    (e.total u).read ((e.pow n).sections s) = u.read s := by
  rw [read_eq, ← iso_pow, Iso.total_coord]
  rfl

end Total

namespace Section

theorem ext_read {s t : (L^n).Section}
    (h : ∀ {S : Type} [CommRing S] [IsLocalRing S] {f : R →+* S}
      (u : L.Total f), u.read s = u.read t) :
    s = t :=
  ext_local fun x =>
    let e : (L.fiber x).Frame := Classical.ofNonempty
    (e.pow n).coord.injective (h ⟨x,e⟩)

@[simp] theorem regrade_rfl (s : (L^n).Section) : s.regrade rfl = s := rfl

@[simp] theorem gmul_zero (s : (L^m).Section) :
    s.gmul (0 : (L^n).Section) = 0 := ext_read fun _ => by simp

@[simp] theorem zero_gmul (t : (L^n).Section) :
    (0 : (L^m).Section).gmul t = 0 := ext_read fun _ => by simp

@[simp] theorem gmul_one (s : (L^m).Section) :
    s.gmul (n := 0) .one = s :=
  ext_read fun _ => by
    rw [Total.read_gmul, Total.read_one, mul_one]
    rfl

theorem gmul_comm (s : (L^m).Section) (t : (L^n).Section) :
    s.gmul t = (t.gmul s).regrade (add_comm n m) :=
  ext_read fun _ => by simp [mul_comm]

def gmulLinear :
    (L^m).Section →ₗ[R] (L^n).Section →ₗ[R] (L^(m+n)).Section :=
  LinearMap.mk₂ R gmul
    (fun _ _ _ => ext_read fun _ => by simp [add_mul])
    (fun _ _ _ => ext_read fun _ => by simp [mul_assoc])
    (fun _ _ _ => ext_read fun _ => by simp [mul_add])
    (fun _ _ _ => ext_read fun _ => by simp [mul_left_comm])

/-- Variant with an explicitly aligned target degree. Convenient with `simp`, since
it avoids failure of the discrimination-tree index when e.g. `m+n` simplifies to
a numeral in the implicit argument of `read`. For unaligned products, sometimes
`simp only [Total.read_gmul]` or providing `m`, `n` explicitly is necessary. -/
def gmul' {d : ℕ} (s : (L^m).Section) (t : (L^n).Section) (h : m+n = d) : (L^d).Section :=
  (s.gmul t).regrade h

end Section

@[simp] theorem Total.read_gmul' {d : ℕ} (u : L.Total f)
    (s : (L^m).Section) (t : (L^n).Section) (h : m+n = d) :
    u.read (s.gmul' t h) = u.read s * u.read t :=
  (u.read_regrade _ _).trans (u.read_gmul _ _)

namespace Total

def coordLinear (u : L.Total f) : L.Section →ₛₗ[f] S where
  toFun := u.coord
  map_add' _ _ := map_add u.frame.coord _ _
  map_smul' _ _ := map_smul u.frame.coord _ _

@[simp] theorem coord_zero (u : L.Total f) : u.coord 0 = 0 := map_zero u.coordLinear

@[simp] theorem coord_add (u : L.Total f) (s t : L.Section) :
    u.coord (s+t) = u.coord s + u.coord t := map_add u.coordLinear ..

@[simp] theorem coord_neg (u : L.Total f) (s : L.Section) :
    u.coord (-s) = -u.coord s := map_neg u.coordLinear ..

@[simp] theorem coord_sub (u : L.Total f) (s t : L.Section) :
    u.coord (s-t) = u.coord s - u.coord t := map_sub u.coordLinear ..

@[simp] theorem coord_smul (u : L.Total f) (a : R) (s : L.Section) :
    u.coord (a • s) = f a * u.coord s := u.coordLinear.map_smul' ..

@[simp] theorem coord_sum (u : L.Total f) {ι : Type*} (s : Finset ι) (v : ι → L.Section) :
    u.coord (∑ i ∈ s, v i) = ∑ i ∈ s, u.coord (v i) :=
  map_sum u.coordLinear v s

/-- Map a frame upstairs to one downstairs, over the image point. -/
def ofPull (a : Y ⟶ X) (u : (L.pull a).Total f) : L.Total f :=
  ⟨a.app _ u.point,u.frame⟩

theorem coord_pull (a : Y ⟶ X) (u : (L.pull a).Total f) (s : L.Section) :
    u.coord (s.pull a) = (u.ofPull a).coord s := rfl

theorem read_pull (a : Y ⟶ X) (u : (L.pull a).Total f) (s : (L^n).Section) :
    u.read (n := n) (s.pull a) = (u.ofPull a).read s := rfl

theorem read_bc (i : S →+* T) (u : (L.bc f).Total i) (s : (L^n).Section) :
    u.read (n := n) (s.bc f) = (show L.Total (i.comp f) from u).read s := rfl

end Total

/-- Section multiplication as a bilinear map. -/
def Section.mulLinear : L.Section →ₗ[R] M.Section →ₗ[R] (L*M).Section :=
  LinearMap.mk₂ R mul
    (fun _ _ _ => ext fun _ => TensorProduct.add_tmul ..)
    (fun _ _ _ => ext fun _ => (TensorProduct.smul_tmul' ..).symm)
    (fun _ _ _ => ext fun _ => TensorProduct.tmul_add ..)
    (fun _ _ _ => ext fun _ => TensorProduct.tmul_smul ..)

end LineBundle
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
