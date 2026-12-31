module

public import OAI.Analysis.AsymptoticField.Vector
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import OAI.Analysis.AsymptoticField.Point

/-!
# Space integral: definitions and bounded supports

The API (see `Basic`) is intended for functions which are nearly-internal with
bounded support, though the definition (limit over cubes) would also make sense
for other functions. Boundedness and limits here are in the ultrametric norm;
on the ordered field this gives the order topology.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section
namespace SpatialIntegral

/-- Vanishing outside some ball. -/
def BoundedSupport {X Y : Type*} [Norm X] [Zero Y] (f : X → Y) : Prop :=
  ∃ R, ∀ x, R < ‖x‖ → f x = 0

/-- Vanishing outside some ball in the second variable, uniformly over `S`. -/
def UniformSupportOn {P X Y : Type*} [Norm X] [Zero Y]
    (f : P × X → Y) (S : Set P) : Prop :=
  ∃ R, ∀ p ∈ S, ∀ x, R < ‖x‖ → f (p, x) = 0

section
variable [Scale] {d : ℕ} {Y : Type} {F : ℕ → Type} [Model Y F]

/-- Nearly-internal with bounded support (a sufficient condition for our
space integral). -/
structure Spaceable [Zero Y] (f : AsymptoticVector d → Y) : Prop where
  ni : NearlyInternal f
  supp : BoundedSupport f

end

section

variable [Scale] {Y : Type} {F : ℕ → Type} [Model Y F]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

/-- Iterated integral on `[-r,r]^d` (oriented). -/
def cubeIntegral : {d : ℕ} → 𝓡 → (AsymptoticVector d → Y) → Y
  | 0, _, f => f 0
  | _+1, r, f => intervalIntegral (-r) r fun x ↦ cubeIntegral r fun y ↦ f (Fin.cons x y)

/-- Space integral on `𝓡^d`. -/
def spaceIntegral {d : ℕ} (f : AsymptoticVector d → Y) : Y :=
  Filter.limUnder Filter.atTop fun r ↦ cubeIntegral r f

end

/-! ## Bounded support algebra -/

open Set Filter Bornology
open scoped Topology FastCol

namespace BoundedSupport

section Algebra
variable {X Y Z : Type*} [Norm X]

theorem iff_eventually [Zero Y] {f : X → Y} :
    BoundedSupport f ↔ ∀ᶠ x in comap norm atTop, f x = 0 := by
  rw [(atTop_basis_Ioi.comap norm).eventually_iff]
  simp only [true_and]
  rfl

theorem zero [Zero Y] : BoundedSupport (fun _ : X => (0 : Y)) :=
  ⟨0, fun _ _ => rfl⟩

theorem of_support [Zero Y] [Zero Z] {f : X → Y} (hf : BoundedSupport f) {g : X → Z}
    (hg : ∀ x, f x = 0 → g x = 0) : BoundedSupport g :=
  iff_eventually.mpr ((iff_eventually.mp hf).mono hg)

theorem comp [Zero Y] [Zero Z] {f : X → Y} (hf : BoundedSupport f)
    {g : Y → Z} (hg : g 0 = 0) : BoundedSupport (fun x => g (f x)) :=
  hf.of_support fun _ h => (congrArg g h).trans hg

theorem prod [Zero Y] [Zero Z] {f : X → Y} {g : X → Z}
    (hf : BoundedSupport f) (hg : BoundedSupport g) :
    BoundedSupport (fun x => (f x, g x)) := by
  apply iff_eventually.mpr
  filter_upwards [iff_eventually.mp hf, iff_eventually.mp hg] with x h h'
  exact Prod.ext h h'

theorem fst [Zero Y] [Zero Z] {f : X → Y × Z}
    (hf : BoundedSupport f) : BoundedSupport (fun x => (f x).1) :=
  hf.comp rfl

theorem snd [Zero Y] [Zero Z] {f : X → Y × Z}
    (hf : BoundedSupport f) : BoundedSupport (fun x => (f x).2) :=
  hf.comp rfl

section
variable {ι : Type*} {A : ι → Type*} [∀ i, Zero (A i)] {f : X → ∀ i, A i}

theorem apply (hf : BoundedSupport f) (i : ι) : BoundedSupport (fun x => f x i) :=
  hf.comp (g := fun g => g i) rfl

theorem pi [Finite ι] (hf : ∀ i, BoundedSupport (fun x => f x i)) : BoundedSupport f := by
  simp only [iff_eventually] at *
  filter_upwards [eventually_all.mpr hf] with _ h
  exact funext h
end

theorem rowApply {m n : Type*} [Zero Y] {A : X → Matrix m n Y}
    (h : BoundedSupport A) (i : m) : BoundedSupport (fun x => A x i) :=
  h.comp (g := fun B => B i) rfl

theorem entry {m n : Type*} [Zero Y] {A : X → Matrix m n Y}
    (h : BoundedSupport A) (i : m) (j : n) : BoundedSupport (fun x => A x i j) :=
  (h.rowApply i).apply j

theorem of_entry {m n : Type*} [Finite m] [Finite n] [Zero Y] {A : X → Matrix m n Y}
    (h : ∀ i j, BoundedSupport (fun x => A x i j)) : BoundedSupport A :=
  show BoundedSupport (fun x i j => A x i j) from pi fun i => pi (h i)

theorem neg [NegZeroClass Y] {f : X → Y} (hf : BoundedSupport f) :
    BoundedSupport (fun x => -f x) :=
  hf.comp neg_zero

theorem add [AddZeroClass Y] {f g : X → Y} (hf : BoundedSupport f) (hg : BoundedSupport g) :
    BoundedSupport (fun x => f x + g x) :=
  (hf.prod hg).comp (g := fun p => p.1 + p.2) (add_zero _)

theorem sub [AddGroup Y] {f g : X → Y} (hf : BoundedSupport f) (hg : BoundedSupport g) :
    BoundedSupport (fun x => f x - g x) :=
  (hf.prod hg).comp (g := fun p => p.1 - p.2) (sub_zero _)

theorem smul_left [Zero Y] [SMulZeroClass Z Y] {f : X → Y}
    (hf : BoundedSupport f) (g : X → Z) : BoundedSupport (fun x => g x • f x) :=
  hf.of_support fun _ h => by rw [h, smul_zero]

theorem smul_right [Zero Y] [Zero Z] [SMulWithZero Z Y] {g : X → Z}
    (hg : BoundedSupport g) (f : X → Y) : BoundedSupport (fun x => g x • f x) :=
  hg.of_support fun _ h => by rw [h, zero_smul]

theorem mul_left [MulZeroClass Y] {f : X → Y} (hf : BoundedSupport f) (g : X → Y) :
    BoundedSupport (fun x => g x * f x) :=
  hf.of_support fun _ h => by rw [h, mul_zero]

theorem mul_right [MulZeroClass Y] {g : X → Y} (hg : BoundedSupport g) (f : X → Y) :
    BoundedSupport (fun x => g x * f x) :=
  hg.of_support fun _ h => by rw [h, zero_mul]

theorem sum {ι : Type*} [AddCommMonoid Y] {f : ι → X → Y} {s : Finset ι}
    (hf : ∀ i ∈ s, BoundedSupport (f i)) : BoundedSupport (fun x => ∑ i ∈ s, f i x) := by
  simp only [iff_eventually] at *
  filter_upwards [(eventually_all_finset s).mpr hf] with x h
  exact Finset.sum_eq_zero h

theorem linear {R : Type*} [Semiring R]
    [AddCommMonoid Y] [AddCommMonoid Z] [Module R Y] [Module R Z] {f : X → Y}
    (hf : BoundedSupport f) (L : Y →ₗ[R] Z) : BoundedSupport (fun x => L (f x)) :=
  hf.comp (map_zero L)

end Algebra

section Topology
open Function

variable {X Y : Type*} [SeminormedAddCommGroup X] [Zero Y] {f : X → Y}

theorem iff_isBounded : BoundedSupport f ↔ IsBounded (support f) := by
  rw [isBounded_iff_forall_norm_le]
  refine exists_congr fun R => forall_congr' fun x => ?_
  change (_ → _) ↔ (_ ≠ 0 → _)
  rw [← not_imp_not, not_lt]

theorem isBounded (hf : BoundedSupport f) : IsBounded (support f) :=
  iff_isBounded.mp hf

theorem isBounded_tsupport (hf : BoundedSupport f) : IsBounded (tsupport f) :=
  hf.isBounded.closure

theorem mono_tsupport {Z : Type*} [Zero Z] {g : X → Z} (hf : BoundedSupport f)
    (hg : tsupport g ⊆ tsupport f) : BoundedSupport g :=
  iff_isBounded.mpr (hf.isBounded_tsupport.subset (subset_closure.trans hg))

end Topology

end BoundedSupport

theorem UniformSupportOn.slice {P X Y : Type*} [Norm X] [Zero Y]
    {f : P × X → Y} {s : Set P} {p : P} (hf : UniformSupportOn f s) (hp : p ∈ s) :
    BoundedSupport (fun x => f (p, x)) := by
  obtain ⟨R, h⟩ := hf
  exact ⟨R, h p hp⟩

theorem BoundedSupport.translateUniform {X Y : Type*} [SeminormedAddCommGroup X] [Zero Y]
    {f : X → Y} (hf : BoundedSupport f) (B : ℝ) :
    UniformSupportOn (fun p => f (p.2 + p.1)) (Metric.ball 0 B) := by
  obtain ⟨R, h⟩ := hf
  refine ⟨R + B, fun x hx y hy => h _ ?_⟩
  have t := norm_sub_le (y + x) x
  rw [add_sub_cancel_right] at t
  exact lt_of_add_lt_add_right
    (((add_le_add_right (mem_ball_zero_iff.mp hx).le _).trans_lt hy).trans_le t)

/-! ## Compatibility with differentiation -/

section Calculus

variable [Scale] {X Y : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

omit [Scale] in
private theorem tsupport_sub {A B C : Type} [TopologicalSpace A] [Zero B] [Zero C]
    {f : A → B} {g : A → C} (h : ∀ x ∉ tsupport f, g x = 0) :
    tsupport g ⊆ tsupport f :=
  closure_minimal (fun _ hx => by_contra fun hx' => hx (h _ hx')) isClosed_closure

theorem dirDerivWithin_of_notMem_tsupport {f : X → Y} {x} (hx : x ∉ tsupport f) (S : Set X) (v : X) :
    dirDerivWithin S v f x = 0 := by
  rw [dirDerivWithin, (notMem_tsupport_iff_eventuallyEq.mp hx).fderivWithin_eq_of_nhds,
    fderivWithin_zero]
  rfl

theorem tsupport_dirDerivWithin_subset (S : Set X) (v : X) (f : X → Y) :
    tsupport (dirDerivWithin S v f) ⊆ tsupport f :=
  tsupport_sub fun _ hx => dirDerivWithin_of_notMem_tsupport hx _ _

theorem tsupport_cds_subset (S : Set X) (vs : List X) (f : X → Y) :
    tsupport (cds S vs f) ⊆ tsupport f := by
  induction vs with
  | nil => exact subset_rfl
  | cons v vs ih => exact (tsupport_dirDerivWithin_subset S v _).trans ih

variable {d : ℕ}

theorem tsupport_cgrad_subset (S : Set (AsymptoticVector d)) (f : AsymptoticVector d → Y) :
    tsupport (cgrad S f) ⊆ tsupport f :=
  tsupport_sub fun _ hx => funext fun _ => dirDerivWithin_of_notMem_tsupport hx _ _

theorem tsupport_cdiv_subset (S : Set (AsymptoticVector d)) (f : AsymptoticVector d → Fin d → Y) :
    tsupport (cdiv S f) ⊆ tsupport f := by
  refine tsupport_sub fun _ hx => Finset.sum_eq_zero fun _ _ => ?_
  rw [dirDerivWithin_of_notMem_tsupport hx]
  rfl

theorem tsupport_ccurl_subset (S : Set AsymptoticVector3) (f : AsymptoticVector3 → Fin 3 → Y) :
    tsupport (ccurl S f) ⊆ tsupport f := by
  refine tsupport_sub fun _ hx => ?_
  simp only [ccurl, dirDerivWithin_of_notMem_tsupport hx, Pi.zero_apply, sub_self]
  funext i
  fin_cases i <;> rfl

theorem tsupport_clap_subset (S : Set (AsymptoticVector d)) (f : AsymptoticVector d → Y) :
    tsupport (clap S f) ⊆ tsupport f :=
  tsupport_sub fun _ hx => Finset.sum_eq_zero fun _ _ =>
    dirDerivWithin_of_notMem_tsupport (fun h => hx (tsupport_dirDerivWithin_subset _ _ _ h)) _ _

namespace BoundedSupport

theorem cdWithin {f : X → Y} (hf : BoundedSupport f) (S : Set X) (v : X) :
    BoundedSupport (dirDerivWithin S v f) :=
  hf.mono_tsupport (tsupport_dirDerivWithin_subset _ _ _)

theorem cdsWithin {f : X → Y} (hf : BoundedSupport f) (S : Set X) (vs : List X) :
    BoundedSupport (cds S vs f) :=
  hf.mono_tsupport (tsupport_cds_subset _ _ _)

theorem cd {f : X → Y} (hb : BoundedSupport f) (v : X) :
    BoundedSupport (dirDerivWithin univ v f) :=
  hb.cdWithin univ v

theorem cds {f : X → Y} (hb : BoundedSupport f) (vs : List X) :
    BoundedSupport (cds univ vs f) :=
  hb.cdsWithin univ vs

theorem cgrad {f : AsymptoticVector d → Y} (hf : BoundedSupport f) (S : Set (AsymptoticVector d)) :
    BoundedSupport (cgrad S f) :=
  hf.mono_tsupport (tsupport_cgrad_subset _ _)

theorem cdiv {f : AsymptoticVector d → Fin d → Y}
    (hf : BoundedSupport f) (S : Set (AsymptoticVector d)) :
    BoundedSupport (cdiv S f) :=
  hf.mono_tsupport (tsupport_cdiv_subset _ _)

theorem ccurl {f : AsymptoticVector 3 → Fin 3 → Y}
    (hf : BoundedSupport f) (S : Set (AsymptoticVector 3)) :
    BoundedSupport (ccurl S f) :=
  hf.mono_tsupport (tsupport_ccurl_subset _ _)

theorem clap {f : AsymptoticVector d → Y} (hf : BoundedSupport f) (S : Set (AsymptoticVector d)) :
    BoundedSupport (clap S f) :=
  hf.mono_tsupport (tsupport_clap_subset _ _)

end BoundedSupport

end Calculus

end SpatialIntegral

end

end OAI.Analysis.AsymptoticField
