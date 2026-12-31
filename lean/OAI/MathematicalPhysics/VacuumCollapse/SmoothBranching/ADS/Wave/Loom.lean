module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Slots
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Block
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseShape

/-!
# Site and phase spaces for the station construction

Part of the reflecting proof (ADS, chapters Q–I).

* `Site`: one site of the station lattice; about d^(−Jj) of them.
* `Clr`: color index for a site. One fixed finite list (not varying
  in the ultraproduct) suffices; not every site uses them all.
* `Word`: assignments to colors at a single site.
* `Phase`: assignments at every site, subject to internal liftability.
  Phase variables describe oscillations in the different colors. A
  Fourier label, assigning an integer weight to each color at each
  site, is also a kind of Phase.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Ultra

/-! ## Helpers for discrete arguments -/

theorem round_reads [Zoom] {a : K} {x : Hy ℝ} (ha : IntK a) (hx : Reads a x) :
    Reads a (↑(round x)) := by
  obtain ⟨n, hn⟩ := ha
  have hh : Reads (1/2 : K) (1/2) := .div .one (.ofNat _) (by positivity)
  have h₁ := (hn.sub hh).ev_lt hx (sub_lt_self a (by positivity))
  have h₂ := hx.ev_lt (hn.add hh) (lt_add_of_pos_right _ (by positivity))
  exact hn.congr ((h₁.and h₂).mono fun h =>
    congrArg _ (round_eq_iff.mpr ⟨h.1.le,h.2⟩).symm)

theorem reads_ite {A R : Type} [Reps A R] {a b : A} {x y : Hy R}
    {p : Prop} [Decidable p] {r : Hy Prop} [∀ [UIdx], Decidable r]
    (hr : p ↔ Ev r) (hx : Reads a x) (hy : Reads b y) :
    Reads (if p then a else b) (if r then x else y) := by
  by_cases hp : p
  · rw [ite_eq_left hp]
    exact hx.congr ((hr.mp hp).mono fun h => (ite_eq_left h).symm)
  · rw [ite_eq_right hp]
    exact hy.congr ((ev_not.mpr (hr.not.mp hp)).mono fun h => (ite_eq_right h).symm)

/-! ## Lattice sizes -/

variable [Request] [Design] [Block]

/-- Lattice sizes for the station. -/
class Loom where
  nclr : ℕ
  nclr_ge : 8 ≤ nclr
  /-- Number of ordinary sites. -/
  N : K
  N_int : IntK N
  N_pos : 0 < N
  N_price : ExactPrice (-Jj) N
  /-- Count for motif repetition. -/
  R : K
  R_int : IntK R
  R_pos : 0 < R
  R_price : ExactPrice (-(c 65 : ℝ)) R
  N_div : IntK (N / (2 * R))
  /-- Scale for label lengths of interest. -/
  L : K
  L_large (x : ℝ) : K.real x < L
  L_price : Price 0 L

variable [Loom]

theorem Loom.L_pos : 0 < L := by simpa using L_large 0

/-! ## Words -/

/-- Colors at any one site. -/
abbrev Clr := Fin Loom.nclr

instance : NeZero Loom.nclr := ⟨((by decide : 0 < 8).trans_le Loom.nclr_ge).ne'⟩

/-- Assignment to colors at one site. -/
abbrev Word := Clr → K

/-- Can be used as a Fourier label. -/
def IntWord (w : Word) : Prop := ∀ j, IntK (w j)

@[simp] theorem IntWord.zero : IntWord 0 := fun _ => .zero

theorem IntWord.add {u v : Word} (hu : IntWord u) (hv : IntWord v) : IntWord (u + v) :=
  fun j => (hu j).add (hv j)

theorem IntWord.neg {u : Word} (hu : IntWord u) : IntWord (-u) :=
  fun j => (hu j).neg

theorem IntWord.sub {u v : Word} (hu : IntWord u) (hv : IntWord v) : IntWord (u - v) :=
  fun j => (hu j).sub (hv j)

/-- A label with entries infinitesimal relative to L. -/
structure Short (w : Word) : Prop where
  int : IntWord w
  bound (j : Clr) (n : ℕ) : (n : K) * |w j| < Loom.L

namespace Short

variable {u v : Word}

@[simp] theorem zero : Short 0 :=
  ⟨.zero, fun _ _ => by simpa using Loom.L_pos⟩

theorem add (hu : Short u) (hv : Short v) : Short (u + v) := by
  refine ⟨hu.int.add hv.int, fun j n => ?_⟩
  apply lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (abs_add_le (u j) (v j)) (Nat.cast_nonneg n))
  have h := add_lt_add (hu.bound j (2*n)) (hv.bound j (2*n))
  rw [← mul_add, Nat.cast_mul, Nat.cast_ofNat, mul_assoc, ← two_mul] at h
  exact lt_of_mul_lt_mul_left h (by positivity)

theorem neg (hu : Short u) : Short (-u) :=
  ⟨hu.int.neg, fun j n => by simpa using hu.bound j n⟩

theorem sub (hu : Short u) (hv : Short v) : Short (u - v) :=
  sub_eq_add_neg u v ▸ hu.add hv.neg

theorem lt (hu : Short u) (j : Clr) : |u j| < Loom.L := by
  simpa using hu.bound j 1

theorem price (hu : Short u) : Price 0 u := fun j =>
  Loom.L_price.of_abs_le ((hu.lt j).le.trans (le_abs_self _))

end Short

/-! ## Sites -/

/-- Lattice site. Zero is the primary; positive sites are ordinary. -/
@[ext] structure Site where
  val : K
  int : IntK val
  nonneg : 0 ≤ val
  le_N : val ≤ Loom.N

namespace Site

instance : Coe Site K := ⟨val⟩

instance : Zero Site := ⟨⟨0, .zero, le_rfl, Loom.N_pos.le⟩⟩

instance : Inhabited Site := ⟨0⟩

theorem coe_mk (x : K) (h₁ h₂ h₃) : ((Site.mk x h₁ h₂ h₃ : Site) : K) = x := rfl

@[simp] theorem coe_zero : ((0 : Site) : K) = 0 := rfl

theorem coe_injective : Function.Injective ((↑) : Site → K) := fun _ _ => Site.ext

instance : LinearOrder Site := LinearOrder.lift' val coe_injective

theorem coe_le_coe {i j : Site} : (i : K) ≤ (j : K) ↔ i ≤ j := Iff.rfl

theorem coe_lt_coe {i j : Site} : (i : K) < (j : K) ↔ i < j := Iff.rfl

instance : Reps Site ℝ where
  Reads i x := Reads (i : K) x
  exists_reads i := exists_reads (i : K)
  unique h g := coe_injective (h.uniq g)
  congr h g := h.congr g

theorem reads_iff {i : Site} {x : Hy ℝ} : Reads i x ↔ Reads (i : K) x := Iff.rfl

theorem lifts_val : Lifts (fun i : Site => (i : K)) :=
  ⟨fun x => x, fun _ _ _ h => h⟩

variable {i j : Site} {x y : Hy ℝ}

theorem eq_ev (hx : Reads i x) (hy : Reads j y) : i = j ↔ Ev (round x = round y) :=
  coe_injective.eq_iff.symm.trans ((round_reads i.int hx).eq_int_iff (round_reads j.int hy))

theorem le_ev (hx : Reads i x) (hy : Reads j y) : i ≤ j ↔ Ev (round x ≤ round y) :=
  (round_reads i.int hx).le_int_iff (round_reads j.int hy)

theorem lt_ev (hx : Reads i x) (hy : Reads j y) : i < j ↔ Ev (round x < round y) :=
  (round_reads i.int hx).lt_int_iff (round_reads j.int hy)

end Site

/-! ## Phases -/

/-- Phase vector. -/
structure Phase where
  val : Site → Word
  lifts : Lifts val

namespace Phase

instance : CoeFun Phase (fun _ => Site → Word) := ⟨val⟩

theorem val_injective : Function.Injective val := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩ (rfl : x = y)
  rfl

@[ext] theorem ext {p q : Phase} (h : ∀ i, p i = q i) : p = q :=
  val_injective (funext h)

/-- A representative is an array representative-good for every site. -/
instance : Reps Phase (ℝ → Clr → ℝ) where
  Reads p x := ∀ ⦃i : Site⦄ ⦃y : Hy ℝ⦄, Reads i y → Reads (p i) (x y)
  exists_reads p :=
    let ⟨_, h⟩ := p.lifts
    ⟨_, fun i => h (a := i) (Set.mem_univ _)⟩
  unique h g := ext fun i => (h (.rep i)).uniq (g (.rep i))
  congr h g _ y hy := (h hy).congr (g.mono fun e => congrFun e y)

theorem reads_iff {p : Phase} {x : Hy (ℝ → Clr → ℝ)} :
    Reads p x ↔ ∀ ⦃i : Site⦄ ⦃y : Hy ℝ⦄, Reads i y → Reads (p i) (x y) := Iff.rfl

theorem lifts_eval : Lifts (fun p : Phase × Site => p.1 p.2) :=
  ⟨fun x => x.1 x.2, fun _ _ _ h => h.fst h.snd⟩

/-- Jointly lifting a phase array in its parameters is equivalent
to jointly lifting in the parameters and site. -/
theorem liftsOn_iff {X R : Type} [Reps X R] (f : X → Phase) (U : Set X) :
    LiftsOn f U ↔
      LiftsOn (fun p : X × Site => f p.1 p.2) {p | p.1 ∈ U} := by
  constructor
  · rintro ⟨g, h⟩
    exact ⟨fun p => g p.1 p.2, fun _ ha _ hx => h ha hx.fst hx.snd⟩
  · rintro ⟨g, h⟩
    exact ⟨fun x i => g (x, i), fun a ha _ hx i _ hy => h (a := (a,i)) ha (.pair hx hy)⟩

instance : Zero Phase := ⟨⟨fun _ => 0, fun_zero⟩⟩ where
  fun_zero : Lifts (fun _ : Site => (0 : Word)) :=
    ⟨fun _ => 0, fun _ _ _ _ => .zero⟩

instance : Add Phase where
  add p q :=
    ⟨fun i => p i + q i,
     ⟨fun x => rep p x + rep q x,
      fun _ _ _ hi => (Reads.rep p hi).add (Reads.rep q hi)⟩⟩

instance : Neg Phase where
  neg p :=
    ⟨fun i => -p i,
     ⟨fun x => -rep p x,
      fun _ _ _ hi => (Reads.rep p hi).neg⟩⟩

instance : Sub Phase where
  sub p q :=
    ⟨fun i => p i - q i,
     ⟨fun x => rep p x - rep q x,
      fun _ _ _ hi => (Reads.rep p hi).sub (Reads.rep q hi)⟩⟩

instance : SMul K Phase where
  smul k p :=
    ⟨fun i => k • p i,
     ⟨fun x => rep k • rep p x,
      fun _ _ _ hi => (Reads.rep k).smul (Reads.rep p hi)⟩⟩

@[simp] theorem zero_apply (i) : (0 : Phase) i = 0 := rfl

@[simp] theorem add_apply (p q : Phase) (i) : (p+q) i = p i + q i := rfl

@[simp] theorem neg_apply (p : Phase) (i) : (-p) i = -p i := rfl

@[simp] theorem sub_apply (p q : Phase) (i) : (p-q) i = p i - q i := rfl

@[simp] theorem smul_apply (k : K) (p : Phase) (i) : (k • p) i = k • p i := rfl

instance : AddCommGroup Phase where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc x y z := ext fun i => add_assoc (x i) (y i) (z i)
  add_comm x y := ext fun i => add_comm (x i) (y i)
  zero_add x := ext fun i => zero_add (x i)
  add_zero x := ext fun i => add_zero (x i)
  neg_add_cancel x := ext fun i => neg_add_cancel (x i)
  sub_eq_add_neg x y := ext fun i => sub_eq_add_neg (x i) (y i)

instance : Module K Phase where
  mul_smul r s x := ext fun i => mul_smul r s (x i)
  one_smul x := ext fun i => one_smul K (x i)
  smul_zero r := ext fun _ => (smul_zero r : r • (0 : Word) = 0)
  smul_add r x y := ext fun i => smul_add r (x i) (y i)
  add_smul r s x := ext fun i => add_smul r s (x i)
  zero_smul x := ext fun i => zero_smul K (x i)

instance : Inhabited Phase := ⟨0⟩

instance : RepsGroup Phase (ℝ → Clr → ℝ) where
  zero _ _ _ := .zero
  add h g _ _ hi := (h hi).add (g hi)
  neg h _ _ hi := (h hi).neg

instance : RepsSMul K ℝ Phase (ℝ → Clr → ℝ) where
  smul h g _ _ hi := h.smul (g hi)

instance : Prices Phase where
  price r x := ∀ i, Price r (x i)
  mono h g i := (h i).mono g
  close h i := Price.close fun q hq => h q hq i

theorem price_iff {r : ℝ} {x : Phase} : Price r x ↔ ∀ i, Price r (x i) := Iff.rfl

instance : PriceGroup Phase where
  zero _ := .zero
  add h g i := (h i).add (g i)
  neg h i := (h i).neg
  sep h := ext fun i => zero_of_price fun r => h r i

instance : PriceSMul K Phase where
  smul h g i := h.smul (g i)

instance : Arcs Phase where
  arc f := ∀ i, Arc (fun t => f t i)
  congr h g i := (h i).congr fun _ ht => congrArg (· i) (g ht)
  const _ _ := .const _

theorem arc_iff {f : K → Phase} : Arc f ↔ ∀ i, Arc (fun t => f t i) := Iff.rfl

/-- Concentrate at one site. -/
def single (i : Site) (w : Word) : Phase :=
  ⟨fun j => if j = i then w else 0,
   ⟨fun y => if round y = round (rep i) then rep w else 0,
    fun _ _ _ h => reads_ite (Site.eq_ev h (.rep i)) (.rep w) .zero⟩⟩

theorem single_apply (i : Site) (w : Word) (j : Site) :
    single i w j = if j = i then w else 0 := rfl

@[simp] theorem single_same (i w) : single i w i = w := ite_eq_left rfl

theorem single_ne {i j} (h : j ≠ i) (w) : single i w j = 0 := ite_eq_right h

theorem lifts_single : Lifts (fun a : Site × Word => single a.1 a.2) :=
  ⟨fun x y => if round y = round x.1 then x.2 else 0,
   fun _ _ _ hx _ _ hy => reads_ite (Site.eq_ev hy hx.fst) hx.snd .zero⟩

@[simp] theorem single_zero (i) : single i 0 = 0 := ext fun _ => ite_self ..

theorem single_add (i) (u w : Word) :
    single i (u+w) = single i u + single i w := by
  apply ext
  intro j
  rw [add_apply, single_apply, single_apply, single_apply]
  split
  · rfl
  · exact (add_zero _).symm

theorem single_smul (i) (r : K) (w : Word) :
    single i (r • w) = r • single i w := by
  apply ext
  intro j
  rw [smul_apply, single_apply, single_apply]
  split
  · rfl
  · exact (smul_zero _).symm

def singleLinear (i : Site) : Word →ₗ[K] Phase :=
  ⟨⟨single i, single_add i⟩, single_smul i⟩

@[simp] theorem singleLinear_apply (i w) : singleLinear i w = single i w := rfl

theorem single_neg (i) (w : Word) : single i (-w) = -single i w :=
  map_neg (singleLinear i) w

theorem single_sub (i) (u w : Word) : single i (u-w) = single i u - single i w :=
  map_sub (singleLinear i) u w

def const (w : Word) : Phase :=
  ⟨fun _ => w, ⟨fun _ => rep w, fun _ _ _ _ => .rep w⟩⟩

@[simp] theorem const_apply (w : Word) (i : Site) : const w i = w := rfl

theorem lifts_const : Lifts const := ⟨fun x _ => x, fun _ _ _ hx _ _ _ => hx⟩

end Phase

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
