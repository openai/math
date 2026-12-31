module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.VarSymLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize

/-!
# Analytic tools for AP evolution

* Some localization lemmas.
* `Torus.Robust k`: parametric periodic stability (proved by induction
  on `k`; see `Prolong`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Set
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-!
## Bilinear forms
-/

namespace Forms

open ContinuousLinearMap

variable {E F X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ∞ω}

variable (E) in
abbrev Bil := E →L[ℝ] E →L[ℝ] ℝ

lemma cdAt_pullback {g : X → Bil E} {a b : X → F →L[ℝ] E} {x : X}
    (cg : ContDiffAt ℝ n g x) (ca : ContDiffAt ℝ n a x) (cb : ContDiffAt ℝ n b x) :
    ContDiffAt ℝ n (fun y => (g y).bilinearComp (a y) (b y)) x :=
  ((compL ℝ F E ℝ).flip.contDiff.contDiffAt.comp x cb).clm_comp (cg.clm_comp ca)

lemma cd_pullback {g : X → Bil E} {a b : X → F →L[ℝ] E}
    (cg : ContDiff ℝ n g) (ca : ContDiff ℝ n a) (cb : ContDiff ℝ n b) :
    ContDiff ℝ n (fun y => (g y).bilinearComp (a y) (b y)) :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    cdAt_pullback cg.contDiffAt ca.contDiffAt cb.contDiffAt

end Forms

/-!
## Some localization lemmas
-/

namespace Localization

lemma uniform {ι Y X : Type} [TopologicalSpace Y] [TopologicalSpace X]
    {l : Filter ι} {K : Set Y} {D : Set X} {P : ι × Y → X → Prop}
    (k : IsCompact K) (d : IsCompact D)
    (h : ∀ z ∈ K ×ˢ D, ∀ᶠ w in l ×ˢ 𝓝 z, P (w.1, w.2.1) w.2.2) :
    ∀ᶠ y in l ×ˢ 𝓝ˢ K, ∀ x ∈ D, P y x := by
  have s : ∀ᶠ w in l ×ˢ 𝓝ˢ K ×ˢ 𝓝ˢ D, P (w.1, w.2.1) w.2.2 := by
    rw [← k.nhdsSet_prod_eq d]
    exact (k.prod d).mem_prod_nhdsSet_of_forall h
  exact (tendsto_prodAssoc.eventually s).curry.mono fun _ g => g.self_of_nhdsSet

open SmoothBranching.PDE

variable {P E ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma cut [FiniteDimensional ℝ P] {K U : Set P}
    (hk : IsClosed K) (hu : U ∈ 𝓝ˢ K) :
    ∃ a : P → ℝ, ContDiff ℝ ∞ a ∧ (∀ x, a x ∈ Icc (0 : ℝ) 1) ∧
      (∀ᶠ x in 𝓝ˢ K, a x = 1) ∧ tsupport a ⊆ U := by
  obtain ⟨a, c, r, o, z⟩ := exists_contDiff_cutoff_of_isClosed hk
    (isOpen_interior (s := U)).isClosed_compl
    (disjoint_compl_right_iff_subset.mpr (subset_interior_iff_mem_nhdsSet.mpr hu))
  refine ⟨a, c, r, o, fun x hx => interior_subset (by_contra fun f => ?_)⟩
  exact (notMem_tsupport_iff_eventuallyEq.mpr (nhds_le_nhdsSet f z)) hx

variable {flag : Prop} {k : ℕ} {l : Filter ι} {f : ι → P → E} {f₀ : P → E} {x : P}

open scoped Classical in
/-- If flagged, request smoothness in addition to the indicated
finite order of convergence. -/
def tier (flag : Prop) (k : ℕ) : ℕ∞ω := if flag then ∞ else k

lemma fin_le : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

lemma le_tier : (k : ℕ∞ω) ≤ tier flag k :=
  by unfold tier; split; exact fin_le; exact le_rfl

lemma tier_le : tier flag k ≤ ∞ :=
  by unfold tier; split; exact le_rfl; exact fin_le

lemma tier_eq (b : flag) : tier flag k = ∞ :=
  ite_eq_left b

lemma tier_mono : Monotone (tier flag) := by
  intro a b h
  unfold tier
  split
  · exact le_rfl
  · exact_mod_cast h

lemma high (h : StrongAt flag k l f f₀ x) :
    ∀ᶠ z in l ×ˢ 𝓝 x, ContDiffAt ℝ (tier flag k) (f z.1) z.2 := by
  unfold tier
  split
  · exact h.smooth ‹_›
  · exact h.reg

lemma cd_cut {n : ℕ∞ω} {a : P → ℝ} {g : P → E}
    (c : ContDiffAt ℝ n a x) (h : x ∈ tsupport a → ContDiffAt ℝ n g x) :
    ContDiffAt ℝ n (fun y => a y • g y) x := by
  by_cases m : x ∈ tsupport a
  · exact c.smul (h m)
  · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp m] with y e
    rw [e, Pi.zero_apply, zero_smul]

lemma strong_cut {a : P → ℝ} (ca : ContDiff ℝ ∞ a)
    (h : x ∈ tsupport a → StrongAt flag k l f f₀ x) :
    StrongAt flag k l (fun i y => a y • f i y) (fun y => a y • f₀ y) x := by
  by_cases m : x ∈ tsupport a
  · have s : StrongAt flag k l (fun _ => a) a x :=
      .fixed (.of_forall fun _ => ca.contDiffAt)
    exact (s.prodMk (h m)).post (contDiff_fst.smul contDiff_snd)
  · have s : StrongAt flag k l (fun _ _ => 0) (fun _ => (0 : E)) x :=
      .fixed (.of_forall fun _ => contDiffAt_const)
    have z := notMem_tsupport_iff_eventuallyEq.mp m
    refine s.congr ?_ ?_
    · filter_upwards [tendsto_snd.eventually z] with y e
      rw [e, Pi.zero_apply, zero_smul]
    · filter_upwards [z] with y e
      rw [e, Pi.zero_apply, zero_smul]

lemma near (h : StrongAt flag k l f f₀ x) :
    ∀ᶠ y in 𝓝 x, StrongAt flag k l f f₀ y := by
  by_cases b : flag
  · obtain ⟨A, hA, B, hB, e⟩ := eventually_prod_iff.mp (h.smooth b)
    filter_upwards [h.conv.eventually_nhds, hB.eventually_nhds] with y t hy
    exact ⟨t, fun _ => eventually_prod_iff.mpr ⟨A, hA, B, hy, e⟩⟩
  · exact h.conv.eventually_nhds.mono fun _ t => ⟨t, fun f => False.elim (b f)⟩

end Localization

/-!
## Symmetrizable periodic systems with passive parameters

For perturbations of an identically zero solution. We take the coefficients
global and the perturbations converging (jointly in spacetime and parameters)
on all spacetime, and ask for solutions converging on interior slabs.
-/

namespace Torus
open SmoothBranching

open SmoothBranching.PDE Function

/-- A global symmetrizable system in evolution form (`B` is a
symmetrizer). -/
structure Law (P E : Type)
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  A : Fin 3 → P × E → E →L[ℝ] E
  F : P × E → E
  B : P × E → E →L[ℝ] E →L[ℝ] ℝ
  cdA (i) : ContDiff ℝ ∞ (A i)
  cdF : ContDiff ℝ ∞ F
  cdB : ContDiff ℝ ∞ B
  energy (z) : IsEnergy (B z)
  sym (i z) : IsSym (B z) (A i z)

structure Window where
  a : ℝ
  b : ℝ
  t : ℝ
  mem : t ∈ Ioo a b

abbrev Window.span (I : Window) := Ioo I.a I.b
abbrev Window.region (I : Window) := slab I.span

variable {P E Y ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def Law.Equation (S : Law P E) (p : V 4 → P) (u : V 4 → E) (x : V 4) : Prop :=
  pd 0 u x = ∑ i : Fin 3, S.A i (p x, u x) (pd i.succ u x) + S.F (p x, u x)

/-- Zero Cauchy data, solution periodic on a slab (the functions
are defined everywhere but their values off the slab are immaterial). -/
structure Sol (S : Law P E) (I : Window) (p : V 4 → P) (u : V 4 → E) : Prop where
  cd : ContDiffOn ℝ 1 u I.region
  per : PerOn I.span u
  eqn : ∀ x ∈ I.region, S.Equation p u x
  trace : ∀ x, x 0 = I.t → u x = 0

open scoped Classical in
/-- Choose the periodic solution if possible. (We will prove uniqueness.) -/
def pick (S : Law P E) (I : Window) (p : V 4 → P) : V 4 → E :=
  if h : ∃ u, Sol S I p u then h.choose else 0

/-- Slice-by-slice solver. -/
def run (S : Law P E) (I : Window) (p : Y → V 4 → P) (y : Y) :=
  pick S I (p y)

/-- Data for convergence through order `k`, perturbing a zero solution. -/
structure Input (S : Law P E) (k : ℕ) (l : Filter ι)
    (p : ι → Y → V 4 → P) (p₀ : Y → V 4 → P) : Prop where
  conv (z) : TendsCAt (k + 30 : ℕ) l (fun i => uncurry (p i)) (uncurry p₀) z
  per₀ (y) : PerOn univ (p₀ y)
  quiet (y x) : S.F (p₀ y x, 0) = 0
  per : ∀ᶠ i in l, ContDiff ℝ (k + 30 : ℕ) (uncurry (p i)) ∧ ∀ y, PerOn univ (p i y)

/-- Solution with extra differentiability and smooth persistence. -/
structure Good (n : ℕ) (S : Law P E) (I : Window) (p : V 4 → P)
    (u : V 4 → E) : Prop extends Sol S I p u where
  high : ContDiffOn ℝ n u I.region
  smooth : ContDiff ℝ ∞ p → ContDiffOn ℝ ∞ u I.region

/-- Perturbation theorem: solutions on any prescribed finite slab,
near any prescribed passive parameter. With convergence through order
`k` jointly, and extra regularity slice by slice. -/
def Robust (k : ℕ) : Prop :=
  ∀ {P E Y ι : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {S : Law P E} {l : Filter ι} {p : ι → Y → V 4 → P} {p₀ : Y → V 4 → P},
    Input S k l p p₀ → ∀ (I : Window) (y : Y),
      (∀ x ∈ I.region, TendsCAt k l (fun i => uncurry (run S I (p i))) (fun _ => 0) (y, x)) ∧
      ∀ᶠ z in l ×ˢ 𝓝 y, Good 20 S I (p z.1 z.2) (run S I (p z.1) z.2)

end Torus

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
