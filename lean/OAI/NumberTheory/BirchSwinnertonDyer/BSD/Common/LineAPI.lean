module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle.LineSection

/-!
# Isomorphisms and tensor products of line bundles

Basic operations on isomorphisms (`trans`, `symm`, transport of frames and sections).
Tensor products of frames; coordinates; naturality.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory TensorProduct

namespace BSD.Common

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

namespace LineMod

variable {M M' M'' : LineMod S} {N N' : LineMod T} {i : S →+* T}

namespace Frame

/-- Push a frame along an equivalence. -/
def map (e : M.Frame) (f : M ≃ₗ[S] M') : M'.Frame :=
  (Trans.ofEquiv f).frame e

@[simp] theorem val_map (e : M.Frame) (f : M ≃ₗ[S] M') :
    (e.map f).val = f e.val := rfl

@[simp] theorem map_refl (e : M.Frame) : e.map (.refl S M) = e := rfl

@[simp] theorem map_trans (e : M.Frame) (f : M ≃ₗ[S] M') (g : M' ≃ₗ[S] M'') :
    e.map (f.trans g) = (e.map f).map g := rfl

@[simp] theorem map_symm_map (e : M.Frame) (f : M ≃ₗ[S] M') :
    (e.map f).map f.symm = e := Frame.ext (f.symm_apply_apply _)

@[simp] theorem map_map_symm (e : M'.Frame) (f : M ≃ₗ[S] M') :
    (e.map f.symm).map f = e := Frame.ext (f.apply_symm_apply _)

@[simp] theorem coord_map (e : M.Frame) (f : M ≃ₗ[S] M') (x : M) :
    (e.map f).coord (f x) = e.coord x := ((Trans.ofEquiv f).coord e x).symm

@[simp] theorem smul_map (e : M.Frame) (f : M ≃ₗ[S] M') (a : Sˣ) :
    (a • e).map f = a • e.map f := Frame.ext (f.map_smul _ _)

def mul (e : M.Frame) (e' : M'.Frame) : (M * M').Frame where
  val := tmul e.val e'.val
  spans x := by
    induction x using tensor_ind with
    | zero => exact ⟨0, zero_smul _ _⟩
    | tmul x y =>
      refine ⟨e.coord x * e'.coord y, ?_⟩
      change _ • (_ ⊗ₜ[S] _) = _ ⊗ₜ[S] _
      rw [mul_smul, ← tmul_smul, smul_tmul', coord_smul_val, coord_smul_val]
    | add x y hx hy =>
      rcases hx with ⟨a,rfl⟩
      rcases hy with ⟨b,rfl⟩
      exact ⟨a+b, add_smul ..⟩

@[simp] theorem val_mul (e : M.Frame) (e' : M'.Frame) :
    (e.mul e').val = tmul e.val e'.val := rfl

@[simp] theorem coord_mul (e : M.Frame) (e' : M'.Frame) (x : M) (y : M') :
    (e.mul e').coord (tmul x y) = e.coord x * e'.coord y := by
  symm
  rw [eq_coord_iff, val_mul]
  change _ • (_ ⊗ₜ[S] _) = _ ⊗ₜ[S] _
  rw [mul_smul, ← tmul_smul, smul_tmul', coord_smul_val, coord_smul_val]

@[simp] theorem smul_mul (e : M.Frame) (e' : M'.Frame) (a : Sˣ) :
    (a • e).mul e' = a • e.mul e' :=
  Frame.ext (smul_tmul' (a : S) _ _).symm

@[simp] theorem mul_smul (e : M.Frame) (e' : M'.Frame) (a : Sˣ) :
    e.mul (a • e') = a • e.mul e' := Frame.ext (tmul_smul (a : S) _ _)

def pow (e : M.Frame) (n : ℕ) : (M ^ n).Frame :=
  Nat.rec (motive := fun n => (M ^ n).Frame) o (fun _ f => f.mul e) n

theorem pow_zero (e : M.Frame) : e.pow 0 = o := rfl
theorem pow_succ (e : M.Frame) (n : ℕ) : e.pow (n+1) = (e.pow n).mul e := rfl

@[simp] theorem smul_pow (e : M.Frame) (a : Sˣ) (n : ℕ) :
    (a • e).pow n = a ^ n • e.pow n := by
  induction n <;> simp [pow_zero, pow_succ, *, pow_succ', ← smul_assoc]

@[simp] theorem coord_o (a : S) : (o (R := S)).coord a = a := by
  symm
  rw [eq_coord_iff]
  exact mul_one _

end Frame

namespace Trans

@[simp] theorem frame_one :
    (one i).frame .o = .o := Frame.ext (map_one i)

@[simp] theorem frame_tensor (f : Trans i M N) (g : Trans i M' N')
    (e : M.Frame) (e' : M'.Frame) :
    (f.tensor g).frame (e.mul e') = (f.frame e).mul (g.frame e') :=
  Frame.ext (f.tensor_tmul g _ _)

@[simp] theorem frame_pow (f : Trans i M N) (e : M.Frame) (n : ℕ) :
    (f.pow n).frame (e.pow n) = (f.frame e).pow n := by
  induction n with
  | zero => exact frame_one
  | succ n ih =>
    exact (frame_tensor (f.pow n) f (e.pow n) e).trans (congrArg (Frame.mul · _) ih)

end Trans
end LineMod

namespace LineBundle

variable {X Y : Sch R} {L L' M M' N : LineBundle X}
variable {f : R →+* S}

namespace Iso

@[ext] theorem ext {e e' : Iso L M}
    (h : ∀ {S : Type} [CommRing S] {f : R →+* S} (x : X.pt f) a,
      e.app x a = e'.app x a) : e = e' := by
  cases e; cases e'
  congr; funext S _ f x; ext a; exact h x a

def refl (L : LineBundle X) : Iso L L where
  app _ := .refl _ _
  naturality _ _ _ _ := rfl

def trans (e : Iso L M) (g : Iso M N) : Iso L N where
  app x := (e.app x).trans (g.app x)
  naturality _ _ _ _ := by simp [naturality]

def symm (e : Iso L M) : Iso M L where
  app x := (e.app x).symm
  naturality _ _ _ _ := by
    apply (e.app _).injective
    rw [← e.naturality]
    simp

def pull (e : Iso L M) (u : Y ⟶ X) : Iso (L.pull u) (M.pull u) where
  app x := e.app (u.app _ x)
  naturality i h g _ := e.naturality i h (point_naturality u g) _

def bc (e : Iso L M) (a : R →+* S) : Iso (L.bc a) (M.bc a) where
  app := e.app
  naturality i h g _ := e.naturality i (right_whisker a h) g _

@[simp] theorem refl_app (x : X.pt f) : (refl L).app x = .refl _ _ := rfl
@[simp] theorem trans_app (e : Iso L M) (g : Iso M N) (x : X.pt f) :
    (e.trans g).app x = (e.app x).trans (g.app x) := rfl
@[simp] theorem symm_app (e : Iso L M) (x : X.pt f) :
    e.symm.app x = (e.app x).symm := rfl

@[simp] theorem refl_trans (e : Iso L M) : (refl L).trans e = e := rfl
@[simp] theorem trans_refl (e : Iso L M) : e.trans (refl M) = e := rfl
@[simp] theorem symm_symm (e : Iso L M) : e.symm.symm = e := rfl
@[simp] theorem trans_symm (e : Iso L M) : e.trans e.symm = refl L := by ext; simp
@[simp] theorem symm_trans (e : Iso L M) : e.symm.trans e = refl M := by ext; simp

def total (e : Iso L M) : L.Total f ≃ M.Total f where
  toFun u := ⟨u.point, u.frame.map (e.app u.point)⟩
  invFun u := ⟨u.point, u.frame.map (e.app u.point).symm⟩
  left_inv _ := congrArg (TotalRaw.mk _) (LineMod.Frame.map_symm_map ..)
  right_inv _ := congrArg (TotalRaw.mk _) (LineMod.Frame.map_map_symm ..)

@[simp] theorem point_total (e : Iso L M) (u : L.Total f) : (e.total u).point = u.point := rfl

@[simp] theorem total_smul (e : Iso L M) (u : L.Total f) (a : Sˣ) :
    e.total (a • u) = a • e.total u :=
  congrArg (TotalRaw.mk _) (LineMod.Frame.smul_map ..)

@[simp] theorem total_map (e : Iso L M) (u : L.Total f)
    {g : R →+* T} (i : S →+* T) (h : i.comp f = g) :
    e.total (L.mapTotal i h u) = M.mapTotal i h (e.total u) :=
  congrArg (TotalRaw.mk _) (LineMod.Frame.ext (e.naturality i h rfl _).symm)

@[simp] theorem refl_total (u : L.Total f) : (refl L).total u = u := rfl
@[simp] theorem trans_total (e : Iso L M) (g : Iso M N) (u : L.Total f) :
    (e.trans g).total u = g.total (e.total u) := rfl
@[simp] theorem symm_total (e : Iso L M) : e.symm.total (f := f) = e.total.symm := rfl

def sectionMap (e : Iso L M) (s : L.Section) : M.Section where
  app x := e.app x (s.app x)
  naturality _ _ _ := by simp [naturality]

def sections (e : Iso L M) : L.Section ≃ₗ[R] M.Section where
  toFun := e.sectionMap
  invFun := e.symm.sectionMap
  left_inv _ := Section.ext fun x => (e.app x).symm_apply_apply _
  right_inv _ := Section.ext fun x => (e.app x).apply_symm_apply _
  map_add' _ _ := Section.ext fun x => map_add (e.app x) _ _
  map_smul' _ _ := Section.ext fun x => map_smul (e.app x) _ _

@[simp] theorem sections_app (e : Iso L M) (s : L.Section) (x : X.pt f) :
    (e.sections s).app x = e.app x (s.app x) := rfl

@[simp] theorem total_coord (e : Iso L M) (u : L.Total f) (s : L.Section) :
    (e.total u).coord (e.sections s) = u.coord s :=
  u.frame.coord_map (e.app u.point) _

@[simp] theorem refl_sections : (refl L).sections = .refl .. := rfl
@[simp] theorem trans_sections (e : Iso L M) (g : Iso M N) :
    (e.trans g).sections = e.sections.trans g.sections := rfl
@[simp] theorem symm_sections (e : Iso L M) : e.symm.sections = e.sections.symm := rfl

end Iso
end LineBundle

namespace LineMod

variable {L M N P : LineMod S}

abbrev LEq (L M : LineMod S) := L ≃ₗ[S] M

def tcongr (f : L.LEq N) (g : M.LEq P) : (L*M).LEq (N*P) :=
  TensorProduct.congr f g

def assoc (L M N : LineMod S) : (L*M*N).LEq (L*(M*N)) :=
  TensorProduct.assoc ..

def comm (L M : LineMod S) : (L*M).LEq (M*L) :=
  TensorProduct.comm ..

def lid (L : LineMod S) : (1*L).LEq L := TensorProduct.lid ..
def rid (L : LineMod S) : (L*1).LEq L := TensorProduct.rid ..

@[simp] theorem tcongr_tmul (f : L.LEq N) (g : M.LEq P) (x : L) (y : M) :
    tcongr f g (tmul x y) = tmul (f x) (g y) :=
  TensorProduct.congr_tmul ..

@[simp] theorem assoc_tmul (x : L) (y : M) (z : N) :
    assoc L M N (tmul (tmul x y) z) = tmul x (tmul y z) :=
  TensorProduct.assoc_tmul ..

@[simp] theorem comm_tmul (x : L) (y : M) :
    comm L M (tmul x y) = tmul y x := TensorProduct.comm_tmul ..

@[simp] theorem lid_tmul (a : S) (x : L) :
    lid L (tmul (M := 1) a x) = a • x := TensorProduct.lid_tmul ..
@[simp] theorem rid_tmul (x : L) (a : S) :
    rid L (tmul x (M' := 1) a) = a • x := TensorProduct.rid_tmul ..

def powCongr (f : L.LEq M) (n : ℕ) : (L^n).LEq (M^n) :=
  Nat.rec (motive := fun n => (L^n).LEq (M^n)) (.refl _ _) (fun _ g => tcongr g f) n

def powAdd (L : LineMod S) (m n : ℕ) : (L^m * L^n).LEq (L^(m+n)) :=
  Nat.rec (motive := fun n => (L^m * L^n).LEq (L^(m+n))) (rid _)
    (fun n f => (assoc _ (L^n) L).symm.trans (tcongr f (.refl _ _))) n

namespace Frame

@[simp] theorem map_tcongr (f : L.LEq N) (g : M.LEq P) (e : L.Frame) (d : M.Frame) :
    (e.mul d).map (tcongr f g) = (e.map f).mul (d.map g) :=
  Frame.ext (tcongr_tmul ..)

@[simp] theorem map_assoc (e : L.Frame) (d : M.Frame) (c : N.Frame) :
    ((e.mul d).mul c).map (assoc ..) = e.mul (d.mul c) :=
  Frame.ext (assoc_tmul ..)

@[simp] theorem map_comm (e : L.Frame) (d : M.Frame) :
    (e.mul d).map (comm ..) = d.mul e := Frame.ext (comm_tmul ..)

@[simp] theorem map_lid (e : L.Frame) :
    (o.mul e).map (lid ..) = e := Frame.ext ((lid_tmul (1:S) _).trans (one_smul ..))

@[simp] theorem map_rid (e : L.Frame) :
    (e.mul o).map (rid ..) = e := Frame.ext ((rid_tmul _ (1:S)).trans (one_smul ..))

@[simp] theorem map_powCongr (f : L.LEq M) (e : L.Frame) (n : ℕ) :
    (e.pow n).map (powCongr f n) = (e.map f).pow n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (map_tcongr (powCongr f n) f (e.pow n) e).trans (congrArg (mul · _) ih)

@[simp] theorem map_powAdd (e : L.Frame) (m n : ℕ) :
    ((e.pow m).mul (e.pow n)).map (powAdd L m n) = e.pow (m+n) := by
  induction n with
  | zero => exact map_rid _
  | succ n ih =>
    change (((e.pow m).mul ((e.pow n).mul e)).map (assoc ..).symm).map
      (tcongr (powAdd ..) (.refl _ _)) = (e.pow (m+n)).mul e
    rw [← map_assoc, map_symm_map, map_tcongr, map_refl, ih]

end Frame

variable {L' M' N' P' : LineMod T} {i : S →+* T}
variable {l : Trans i L L'} {m : Trans i M M'} {n : Trans i N N'} {p : Trans i P P'}

/-- A commuting square on fibers. -/
def Sq (l : Trans i L L') (m : Trans i M M') (f : L.LEq M) (f' : L'.LEq M') : Prop :=
  ∀ x, m (f x) = f' (l x)

namespace Sq

theorem refl : Sq l l (.refl _ _) (.refl _ _) := fun _ => rfl

variable {f : L.LEq M} {f' : L'.LEq M'}

theorem trans (h : Sq l m f f') {g : M.LEq N} {g' : M'.LEq N'} (h' : Sq m n g g') :
    Sq l n (f.trans g) (f'.trans g') := by intro; simp [h' _, h _]

theorem symm (h : Sq l m f f') : Sq m l f.symm f'.symm := by
  intro
  apply f'.injective
  rw [← h _]
  simp

theorem tensor (h : Sq l m f f') {g : N.LEq P} {g' : N'.LEq P'} (h' : Sq n p g g') :
    Sq (l.tensor n) (m.tensor p) (tcongr f g) (tcongr f' g') := by
  intro x
  induction x using tensor_ind <;> simp [*, h _, h' _]

theorem comm : Sq (l.tensor m) (m.tensor l) (comm ..) (comm ..) := by
  intro x
  induction x using tensor_ind <;> simp [*]

theorem lid : Sq ((Trans.one i).tensor l) l (lid ..) (lid ..) := by
  intro x
  induction x using tensor_ind <;> simp [*]
  rfl

theorem rid : Sq (l.tensor (.one i)) l (rid ..) (rid ..) := by
  intro x
  induction x using tensor_ind <;> simp [*]
  rfl

theorem add_tmul (x y : L) (z : M) : tmul (x+y) z = tmul x z + tmul y z :=
  TensorProduct.add_tmul ..
theorem zero_tmul (z : M) : tmul (0:L) z = 0 := TensorProduct.zero_tmul ..

theorem assoc :
    Sq ((l.tensor m).tensor n) (l.tensor (m.tensor n)) (assoc ..) (assoc ..) := by
  intro x
  induction x using tensor_ind with
  | zero => simp
  | add => simp [*]
  | tmul x y => induction x using tensor_ind <;> simp [add_tmul, zero_tmul, *]

theorem pow (h : Sq l m f f') (a : ℕ) :
    Sq (l.pow a) (m.pow a) (powCongr f a) (powCongr f' a) := by
  induction a with
  | zero => intro; rfl
  | succ a ih => exact ih.tensor h

theorem powAdd (a b : ℕ) :
    Sq ((l.pow a).tensor (l.pow b)) (l.pow (a+b)) (powAdd ..) (powAdd ..) := by
  induction b with
  | zero => exact rid (l := l.pow a)
  | succ b ih => exact (assoc (n := l)).symm.trans (ih.tensor refl)

end Sq
end LineMod

namespace LineBundle.Iso

variable {X : Sch R} {L L' M M' N : LineBundle X}

def tensor (e : Iso L M) (g : Iso L' M') : Iso (L*L') (M*M') where
  app x := LineMod.tcongr (e.app x) (g.app x)
  naturality i h c a :=
    LineMod.Sq.tensor (e.naturality i h c) (g.naturality i h c) a

def assoc (L M N : LineBundle X) : Iso (L*M*N) (L*(M*N)) where
  app x := LineMod.assoc (L.fiber x) (M.fiber x) (N.fiber x)
  naturality i h c a :=
    LineMod.Sq.assoc (l := L.map i h c) (m := M.map i h c) (n := N.map i h c) a

def comm (L M : LineBundle X) : Iso (L*M) (M*L) where
  app x := LineMod.comm (L.fiber x) (M.fiber x)
  naturality i h c a :=
    LineMod.Sq.comm (l := L.map i h c) (m := M.map i h c) a

def lid (L : LineBundle X) : Iso (1 * L) L where
  app x := LineMod.lid (L.fiber x)
  naturality i h c a := LineMod.Sq.lid (l := L.map i h c) a

def rid (L : LineBundle X) : Iso (L * 1) L where
  app x := LineMod.rid (L.fiber x)
  naturality i h c a := LineMod.Sq.rid (l := L.map i h c) a

def pow (e : Iso L M) (n : ℕ) : Iso (L^n) (M^n) where
  app x := LineMod.powCongr (e.app x) n
  naturality i h c a := LineMod.Sq.pow (e.naturality i h c) n a

/-- The product isomorphism. -/
def powAdd (L : LineBundle X) (m n : ℕ) : Iso (L^m * L^n) (L^(m+n)) where
  app x := LineMod.powAdd (L.fiber x) m n
  naturality i h c a := LineMod.Sq.powAdd (l := L.map i h c) m n a

variable {f : R →+* S}
@[simp] theorem tensor_app (e : Iso L M) (g : Iso L' M') (x : X.pt f) :
    (e.tensor g).app x = LineMod.tcongr (e.app x) (g.app x) := rfl
@[simp] theorem assoc_app (x : X.pt f) :
    (assoc L M N).app x = LineMod.assoc (L.fiber x) (M.fiber x) (N.fiber x) := rfl
@[simp] theorem comm_app (x : X.pt f) :
    (comm L M).app x = LineMod.comm (L.fiber x) (M.fiber x) := rfl
@[simp] theorem lid_app (x : X.pt f) :
    (lid L).app x = LineMod.lid (L.fiber x) := rfl
@[simp] theorem rid_app (x : X.pt f) :
    (rid L).app x = LineMod.rid (L.fiber x) := rfl
@[simp] theorem pow_app (e : Iso L M) (n : ℕ) (x : X.pt f) :
    (e.pow n).app x = LineMod.powCongr (e.app x) n := rfl
@[simp] theorem powAdd_app (m n : ℕ) (x : X.pt f) :
    (powAdd L m n).app x = LineMod.powAdd (L.fiber x) m n := rfl

end LineBundle.Iso
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
