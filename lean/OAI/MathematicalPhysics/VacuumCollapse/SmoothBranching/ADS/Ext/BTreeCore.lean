module

public import Mathlib.Algebra.Algebra.Rat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Series.BJetUnit

/-!
# Interaction trees

F, A3, “The action coefficient and its cuts”. Here we're in a single
four-dimensional metric space; all waves are plane waves. We compute
coefficients on products of distinct waves (labels are subsets of the legs).
This file sets up the algebra.

* Use ordinary multivariate series, extracting **squarefree** coefficients.
  These are equivalently coefficients in a square-zero algebra in each
  variable since higher powers cannot contribute.
* Normalize the volume factor to have constant coefficient one.
* Do not include $i$ in the grading derivation: bring out the $i^2=-1$
  explicitly. Thus the `current` here (coefficient in the equations)
  **already includes** the plane-wave sign for the second-order symbol.
  In particular it matches the `EE.symbol` convention.

Everything is defined for *any* label in a finite set of legs. So, e.g.,
one can include a leg with a stress test or polarization and compute
both on a set $L$ not including the leg and on $L$ plus the extra leg.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false

noncomputable section

namespace MI

open scoped Classical
variable {σ : Type*}

/-- Squarefree multi-index corresponding to a subset of the variables. -/
def mark (I : Finset σ) : MI σ := fun i => if i ∈ I then 1 else 0

theorem mark_apply [DecidableEq σ] (I : Finset σ) (i : σ) :
    mark I i = if i ∈ I then 1 else 0 := by simp [mark]

@[simp] theorem mark_empty : mark (∅ : Finset σ) = 0 := by funext; simp [mark]

@[simp] theorem mark_singleton (i : σ) : mark {i} = basis i := by
  funext; simp [mark, basis]

@[simp] theorem mark_le_mark {I J : Finset σ} : mark I ≤ mark J ↔ I ⊆ J := by
  constructor
  · intro h i hi; by_contra hn; simpa [mark, hi, hn] using h i
  · intro h i
    by_cases hi : i ∈ I
    · simp [mark, hi, h hi]
    · simp [mark, hi]

@[simp] theorem mark_inj {I J : Finset σ} : mark I = mark J ↔ I = J :=
  ⟨fun e => Finset.Subset.antisymm (mark_le_mark.mp e.le) (mark_le_mark.mp e.ge),
   congrArg mark⟩

@[simp] theorem basis_le_mark {i : σ} {I : Finset σ} : basis i ≤ mark I ↔ i ∈ I := by
  rw [← mark_singleton, mark_le_mark, Finset.singleton_subset_iff]

theorem mark_sdiff [DecidableEq σ] (I J : Finset σ) :
    mark (I \ J) = mark I - mark J := by
  funext i
  simp only [Pi.sub_apply, mark_apply, Finset.mem_sdiff]
  split_ifs <;> simp_all

theorem mark_add_sdiff [DecidableEq σ] {I J : Finset σ} (h : I ⊆ J) :
    mark I + mark (J \ I) = mark J := by
  rw [mark_sdiff, add_tsub_cancel_of_le (mark_le_mark.mpr h)]

theorem exists_mark {n : MI σ} {L : Finset σ} (h : n ≤ mark L) :
    ∃ I, I ⊆ L ∧ mark I = n := by
  refine ⟨L.filter fun i => n i ≠ 0, Finset.filter_subset .., ?_⟩
  funext i
  have h' := h i
  simp only [mark_apply, Finset.mem_filter]
  rw [mark_apply] at h'
  split_ifs at * <;> grind

variable [Finite σ]

@[simp] theorem weight_mark {R : Type*} [AddCommMonoid R] (w : σ → R) (I : Finset σ) :
    weight w (mark I) = ∑ i ∈ I, w i := by
  simp [weight, mark_apply, ite_smul, letters]

@[simp] theorem size_mark (I : Finset σ) : (mark I).size = I.card := by
  simp [size, mark_apply, letters]

theorem split_mark_sum {R : Type*} [AddCommMonoid R] [DecidableEq σ]
    (L : Finset σ) (f : MI σ × MI σ → R) :
    ∑ k ∈ split (mark L), f k = ∑ I ∈ L.powerset, f (mark I, mark (L \ I)) := by
  rw [split_sum_eq]
  symm
  refine Finset.sum_bij' (fun I _ => mark I)
    (fun n hn => (exists_mark (mem_box.mp hn)).choose) ?_ ?_ ?_ ?_ ?_
  · simp
  · intro n hn; exact Finset.mem_powerset.mpr (exists_mark (mem_box.mp hn)).choose_spec.1
  · intro I hI
    exact mark_inj.mp (exists_mark (mark_le_mark.mpr (Finset.mem_powerset.mp hI))).choose_spec.2
  · intro n hn
    exact (exists_mark (mem_box.mp hn)).choose_spec.2
  · intros; rw [mark_sdiff]

end MI

namespace Series

open scoped Classical
variable {σ R : Type*}

theorem mul_mark [Finite σ] [DecidableEq σ] [Semiring R] (a b : Series σ R) (L : Finset σ) :
    (a * b) (MI.mark L) =
      ∑ I ∈ L.powerset, a (MI.mark I) * b (MI.mark (L \ I)) := by
  rw [mul_apply, MI.split_mark_sum]

/-- Series with only squarefree coefficients. -/
def squarefree [Zero R] (a : Finset σ → R) : Series σ R :=
  ⟨fun n => if h : ∃ I, MI.mark I = n then a h.choose else 0⟩

@[simp] theorem squarefree_mark [Zero R] (a : Finset σ → R) (I : Finset σ) :
    squarefree a (MI.mark I) = a I := by
  unfold squarefree
  simp

variable [Finite σ] [CommRing R] [Algebra ℚ R]

def weightD (w : σ → R) : Derivation ℚ (Series σ R) (Series σ R) :=
  Derivation.mk' {
    toFun := fun a => ⟨fun n => MI.weight w n * a n⟩
    map_add' := by intro a b; ext; exact mul_add ..
    map_smul' := by
      intro c a
      ext n
      exact mul_smul_comm ..
  } (by
    intro a b
    ext n
    dsimp
    rw [mul_apply, mul_comm b, mul_apply, mul_apply,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    dsimp
    rw [← MI.mem_split.mp hk, MI.weight_add]
    ring)

theorem weightD_apply (w : σ → R) (a : Series σ R) (n : MI σ) :
    weightD w a n = MI.weight w n * a n :=
  rfl

theorem weightD_commute (v w : σ → R) (a : Series σ R) :
    weightD v (weightD w a) = weightD w (weightD v a) := by
  ext
  exact mul_left_comm ..

end Series

namespace Tree

open scoped Matrix Classical

abbrev V (R : Type) := Fin 4 → R
abbrev M (R : Type) := Matrix (Fin 4) (Fin 4) R

variable {R σ : Type} [Field R] [CharZero R] [Finite σ]

def mom (p : σ → V R) (I : Finset σ) : V R := ∑ i ∈ I, p i

/-- Plane-wave differentiation, with factor $i$ stripped. -/
def planeD (p : σ → V R) : EE.CoordD (Fin 4) (Series σ R) where
  der a := Series.weightD fun i => p i a
  commute _ _ _ := Series.weightD_commute ..

theorem planeD_apply (p : σ → V R) (a : Fin 4) (f : Series σ R) (I : Finset σ) :
    planeD p a f (MI.mark I) = mom p I a * f (MI.mark I) := by
  change MI.weight (fun i => p i a) _ * _ = _
  simp [mom]

def series (Y : Finset σ → M R) : M (Series σ R) :=
  Series.unmat (Series.squarefree Y)

def di (Y : Finset σ → M R) : Series σ R := Series.C ((Y ∅).det)⁻¹
def inv (Y : Finset σ → M R) : M (Series σ R) :=
  Series.invM (di Y) (series Y)
def vol (Y : Finset σ → M R) : Series σ R :=
  Series.volM EE.half (di Y) 1 (series Y)

/-- Coefficient of the Einstein density on the plane-wave metric. -/
def current (p : σ → V R) (Y : Finset σ → M R) (I : Finset σ) : M R :=
  let g := series Y; let D := planeD p;
  -Series.mat (EE.density 0 (vol Y) g (inv Y) (D.dm g) (D.ddm g)) (MI.mark I)

/-- Coefficient of the Lagrangian on the plane-wave metric. -/
def action (p : σ → V R) (Y : Finset σ → M R) (I : Finset σ) : R :=
  let g := series Y; let D := planeD p;
  -EE.lagr 0 (vol Y) (inv Y) (D.dm g) (D.ddm g) (MI.mark I)

/-- The boundary density resulting from scaling just one leg,
with the sign needed to make (total momentum) dot (flux) the
divergence term in the first variation. -/
def flux (p : σ → V R) (Y : Finset σ → M R) (i : σ) (I : Finset σ) : V R :=
  let g := series Y; let D := planeD p
  let dy := g.map (Series.weightD fun j => if i = j then 1 else 0)
  fun a => -EE.boundary (vol Y) (inv Y) (D.dm g) dy (D.dm dy) a (MI.mark I)

def dot (g : M R) (k l : V R) : R := k ⬝ᵥ (g⁻¹ *ᵥ l)
def sq (g : M R) (k : V R) : R := dot g k k

/-- F A3, $\mathcal R$: one's indices lowered and trace reversed. -/
def revLower (g J : M R) : M R := g * J * g - (EE.half * EE.pair g J) • g

/-- Negative propagator on $J$, sliced in $v$-gauge if $k(v)=1$;
$v=0$ gives the de Donder solution. -/
def propagator (g : M R) (k v : V R) (J : M R) : M R :=
  let proj := 1 - Matrix.vecMulVec v k;
  -(sq g k)⁻¹ • (projᵀ * revLower g J * proj)

section

variable (g : M R) (p : σ → V R) (h : σ → M R)

/-- The perturbative metric coefficients obtained as follows:
background $g$, singleton inputs $h_i$, and for labels $I$ with
at least two elements, insert the propagator if $I \in D$ and zero
otherwise. In the propagator the current uses the coefficients already
computed for strict subsets. -/
def build (D : Set (Finset σ)) (v : Finset σ → V R) : Finset σ → M R :=
  (measure Finset.card).wf.fix fun I y =>
    if I = ∅ then g
    else if I.card = 1 then ∑ i ∈ I, h i
    else if I ∈ D then propagator g (mom p I) (v I)
      (current p (fun J => if hJ : J ⊂ I then y J (Finset.card_lt_card hJ) else 0) I)
    else 0

theorem build_eq (D : Set (Finset σ)) (v : Finset σ → V R) (I : Finset σ) :
    build g p h D v I =
      if I = ∅ then g
      else if I.card = 1 then ∑ i ∈ I, h i
      else if I ∈ D then propagator g (mom p I) (v I)
        (current p (fun J => if J ⊂ I then build g p h D v J else 0) I)
      else 0 := by
  unfold build
  rw [WellFounded.fix_eq]

  simp only [dite_eq_ite]

variable (D : Set (Finset σ)) (v : Finset σ → V R)
@[simp] theorem build_empty : build g p h D v ∅ = g := by rw [build_eq, ite_eq_left rfl]

@[simp] theorem build_singleton (i : σ) : build g p h D v {i} = h i := by
  rw [build_eq]
  simp

/-- Include virtual channels through order $|L|-2$. -/
def channel (L : Finset σ) : Set (Finset σ) :=
  {I | I ⊆ L ∧ I.card + 2 ≤ L.card}

/-- The interaction amplitude. -/
def amp (L : Finset σ) : R :=
  action p (build g p h (channel L) 0) L

/-- Current obtained after solving at strict subsets, before inserting the propagator
at $L$ itself ($|L|≥2$). -/
def tip (L : Finset σ) : M R :=
  current p (build g p h {I | I ⊂ L} v) L

end

def ray (p : σ → V R) (u : V R) (I : Finset σ) : V R :=
  (mom p I ⬝ᵥ u)⁻¹ • u

/-- The optical source of an incident open group. Uses ray gauge $u$ at
all strict subsets (singleton inputs should already be in that gauge), and
de Donder propagator at the full set. -/
def optic (g : M R) (p : σ → V R) (h : σ → M R) (u : V R) (L : Finset σ) : R :=
  -(u ⬝ᵥ (propagator g (mom p L) 0 (tip g p h (ray p u) L) *ᵥ u))

/-! ## Regular channels and on-shell data -/

/-- Metric-shaped coefficients through a label, with metric head. -/
structure FieldOK (Y : Finset σ → M R) (L : Finset σ) : Prop where
  metric : EE.IsMetric (Y ∅)
  symm : ∀ I, I ⊆ L → (Y I).IsSymm

def Solved (p : σ → V R) (Y : Finset σ → M R) (L : Finset σ) (D : Set (Finset σ)) : Prop :=
  ∀ I, I ⊆ L → I ∈ D → current p Y I = 0

def Hard (g : M R) (p : σ → V R) (L : Finset σ) (D : Set (Finset σ)) : Prop :=
  ∀ I, I ⊆ L → I ∈ D → 2 ≤ I.card → sq g (mom p I) ≠ 0

/-- Admissible linear inputs: physical waves, and allows pure gauge without
requiring nullity. -/
structure Inputs (g : M R) (p : σ → V R) (h : σ → M R) (L : Finset σ) : Prop where
  metric : EE.IsMetric g
  symm : ∀ i ∈ L, (h i).IsSymm
  symbol : ∀ i ∈ L, EE.symbol g g⁻¹ (p i) (h i) = 0

/-- Regular action data. -/
structure Shell (g : M R) (p : σ → V R) (h : σ → M R) (L : Finset σ) : Prop
    extends Inputs g p h L where
  conserve : mom p L = 0
  hard : Hard g p L (channel L)

/-- A transverse trace-free representative (no ray gauge specified). -/
structure Polar (g : M R) (k : V R) (h : M R) : Prop where
  null : sq g k = 0
  symm : h.IsSymm
  transverse : h *ᵥ (g⁻¹ *ᵥ k) = 0
  trace : EE.pair g⁻¹ h = 0

/-- Multilinearity on the legs in $L$, independent of inputs outside. -/
structure Multi (R : Type) {A B : Type} [Add A] [SMul R A] [Add B] [SMul R B]
    (L : Finset σ) (f : (σ → A) → B) : Prop where
  congr {a b} : (∀ i ∈ L, a i = b i) → f a = f b
  lin {a b c} {i : σ} (hi : i ∈ L) {s t : R} (h : c i = s • a i + t • b i)
      (hoff : ∀ j ∈ L, j ≠ i → a j = c j ∧ b j = c j) :
    f c = s • f a + t • f b

end Tree

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
