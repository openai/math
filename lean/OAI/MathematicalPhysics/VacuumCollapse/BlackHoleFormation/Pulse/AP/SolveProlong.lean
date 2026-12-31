module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveAnalytic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateProofs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX

/-!
# Periodic hyperbolic evolution with passive parameters

We prove `Torus.Robust k` by induction on k, the number of orders of
joint convergence requested. The base case is joint continuity
and joint convergence of values, plus slice-by-slice periodic solvability
in high regularity.

A bookkeeping point: in this base case `0` the input convergence is
through order 30. We spend ten orders applying `VarSymAPI` on the
product filter, to get convergence plus high regularity on slices;
then we apply it a second time around individual good slices, to get
joint continuity per perturbation. Periodic uniqueness lets us do
everything with one solution operator `pick` per window.

The induction step uses a secant prolongation.

Assume stability through order k (joint derivatives up to k really exist
eventually and converge). To get order k+1, build another symmetric system
with new unknowns for the spatial derivatives and a finite difference in one
passive direction, divided by its step h. Its coefficients use divided
differences extended to h=0. Make h an additional passive parameter:
this helps keep the regularity bookkeeping simple. Inputs prolong to inputs
(`Input.lift`), spending a single derivative.

Then:
* The new slots of the prolonged solution converge through order k, by the
  inductive hypothesis. For h ≠ 0 they are locally *actual* gradients and
  difference quotients, by uniqueness (`observe`).
* Read off spatial derivatives at h=1 (`space`); get time derivative by
  the PDE (`spacetime`). For each passive direction the new slot around h=0
  gives a jointly continuous slope function (`probe`).
* This suffices by `parts` (assembling a Fréchet derivative
  from active derivatives and slopes in a passive basis).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false

noncomputable section
open SmoothBranching SmoothBranching.Extensions

open _root_.Filter _root_.Set
open scoped _root_.ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

namespace Torus
open SmoothBranching.PDE Function

variable {P E Y ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {k : ℕ} {l : Filter ι}

section Base
variable {S : Law P E} {I : Window}
  {p : ι → Y → V 4 → P} {p₀ : Y → V 4 → P}

/-!
## Periodic uniqueness
-/

section Sol
variable {r : V 4 → P} {u v : V 4 → E}

lemma Window.op (I : Window) : IsOpen I.region := isOpen_slab isOpen_Ioo

lemma Window.near {x : V 4} (hx : x ∈ I.region) : I.region ∈ 𝓝 x :=
  I.op.mem_nhds hx

lemma pick_sol (hu : Sol S I r u) : Sol S I r (pick S I r) := by
  let h : ∃ u, Sol S I r u := ⟨_, hu⟩
  rw [pick, dite_eq_left h]
  exact h.choose_spec

def system (S : Law P E) : VarSymSystem P E where
  dom := univ
  A := S.A
  F := S.F
  B := S.B
  open_dom := isOpen_univ
  smooth_A i := (S.cdA i).contDiffOn
  smooth_F := S.cdF.contDiffOn
  smooth_B := S.cdB.contDiffOn
  energy z _ := S.energy z
  sym i z _ := S.sym i z

lemma eqn_iff {x} :
    (system S).resid r u x = 0 ↔ S.Equation r u x := by
  rw [VarSymSystem.resid, sub_eq_zero, sub_eq_iff_eq_add', Law.Equation]
  rfl

variable [FiniteDimensional ℝ E]

lemma Sol.unique (hu : Sol S I r u) (hv : Sol S I r v)
    (cr : ContDiff ℝ 1 r) : EqOn u v I.region :=
  (system S).periodic_unique isOpen_Ioo isPreconnected_Ioo
    (fun _ _ => cr.contDiffAt)
    (fun _ hx => hu.cd.contDiffAt (Window.near hx))
    (fun _ hx => hv.cd.contDiffAt (Window.near hx))
    hu.per hv.per (fun _ _ => trivial)
    (fun _ hx => eqn_iff.mpr (hu.eqn _ hx))
    (fun _ hx => eqn_iff.mpr (hv.eqn _ hx))
    I.mem (funext fun _ => (hu.trace _ rfl).trans (hv.trace _ rfl).symm)

end Sol

/-!
## The legacy finite stability theorem on a smaller periodic window
-/

section Legacy

def outer (I : Window) : Window :=
  ⟨I.a - 1, I.b + 1, I.t,
    (sub_lt_self _ one_pos).trans I.mem.1, I.mem.2.trans (lt_add_one _)⟩

lemma outer_sub (I : Window) : Icc I.a I.b ⊆ (outer I).span :=
  fun _ hx => ⟨(sub_lt_self _ one_pos).trans_le hx.1, hx.2.trans_lt (lt_add_one _)⟩

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] [VarSymAPI]

/-- Perturbed parameters, zero initial data: slice-wise regularity
and convergence of values. -/
lemma perturb (I : Window) (hk : 6 ≤ k)
    {r : ι → V 4 → P} {r₀ : V 4 → P} {u₀ : V 4 → E}
    (s : Sol S (outer I) r₀ u₀) (c : ContDiffOn ℝ (k + 10) u₀ (outer I).region)
    (p₀ : PerOn univ r₀)
    (cr : ∀ x, TendsCAt (k + 10) l r r₀ x)
    (p : ∀ᶠ i in l, ContDiff ℝ 1 (r i) ∧ PerOn univ (r i)) :
    (∀ x ∈ I.region, Tendsto (fun z => pick S I (r z.1) z.2) (l ×ˢ 𝓝 x) (𝓝 (u₀ x))) ∧
    ∀ᶠ i in l, Good k S I (r i) (pick S I (r i)) := by
  have d : slice u₀ I.t = fun _ => 0 := funext fun x => s.trace _ rfl
  have hd : TendsCOn (k + 10) l (fun _ _ => 0) (slice u₀ I.t) univ := by
    rw [d]
    exact fun _ _ => contDiffAt_const.tendsCAt
  have hg : TendsCOn (k + 10) l (fun _ _ => 0) ((system S).resid r₀ u₀) (outer I).region := by
    intro x hx
    exact (contDiffAt_const (c := (0 : E))).tendsCAt.congr (.of_forall fun _ => rfl)
      (((outer I).op.eventually_mem hx).mono fun _ hy => (eqn_iff.mpr (s.eqn _ hy)).symm)
  obtain ⟨u, tu, hu⟩ := VarSymAPI.solve (system S) hk isOpen_Ioo (outer_sub I) I.mem
    (p₀.mono (subset_univ _)) s.per c (fun _ _ => trivial)
    (fun x _ => cr x) hd hg
    (p.mono fun _ h => ⟨h.2.mono (subset_univ _), isPeriodic_const _, PerOn.const _⟩)
  have g : ∀ᶠ i in l,
      EqOn (u i) (pick S I (r i)) I.region ∧
      Good k S I (r i) (pick S I (r i)) := by
    filter_upwards [hu, p] with i ⟨per, cd, _, tr, eqn', sm⟩ pc
    have v : Sol S I (r i) (u i) := {
      cd := cd.of_le (by exact_mod_cast show 1 ≤ k by omega)
      per := per
      eqn := fun _ hx => eqn_iff.mp (eqn' hx)
      trace := by
        intro x e
        have d' := congrFun tr (sp x)
        rw [← e, slice_apply, tx_sp] at d'
        exact d' }
    have e := v.unique (pick_sol v) pc.1
    exact ⟨e, pick_sol v, cd.congr e.symm, fun h =>
      (sm h.contDiffOn contDiff_const contDiffOn_const).congr e.symm⟩
  refine ⟨fun x hx => (tu x hx).tendsto.congr' ?_, g.mono fun _ h => h.2⟩
  filter_upwards [tendsto_fst.eventually g, tendsto_snd.eventually (Window.near hx)]
    with z h hz using h.1 hz

end Legacy

/-!
## Continuous dependence jointly; high regularity on slices
-/

lemma Input.weaken (h : Input S k l p p₀) {n} (le : n ≤ k) :
    Input S n l p p₀ :=
  have b : ((n + 30 : ℕ) : ℕ∞ω) ≤ (k + 30 : ℕ) := by exact_mod_cast Nat.add_le_add_right le 30
  ⟨fun z => (h.conv z).of_le b, h.per₀, h.quiet,
    h.per.mono fun _ c => ⟨c.1.of_le b, c.2⟩⟩

lemma cd_slice {r : Y → V 4 → P} {n : ℕ∞ω}
    (c : ContDiff ℝ n (uncurry r)) (y : Y) : ContDiff ℝ n (r y) :=
  c.comp (contDiff_const.prodMk contDiff_id)

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] [VarSymAPI]

/-- Joint continuity from regular solvability through a larger
window at the central parameter. -/
lemma joint {r : Y → V 4 → P} (c : ContDiff ℝ 30 (uncurry r))
    (per : ∀ y, PerOn univ (r y)) {y} {u}
    (g : Good 20 S (outer I) (r y) u) {x} (hx : x ∈ I.region) :
    ContinuousAt (uncurry (run S I r)) (y, x) := by
  have cr (x) : TendsCAt 20 (𝓝 y) r (r y) x :=
    ((tendsCAt_const tendsto_id).prodMk tendsCAt_id).andThen
      ((c.of_le (by decide)).contDiffAt.tendsCAt (x := (y, x)))
  apply continuousAt_of_tendsto_nhds (y := u x)
  rw [nhds_prod_eq]
  exact (perturb I (show 6 ≤ 10 by decide) g.toSol g.high (per y) cr
    (.of_forall fun z => ⟨cd_slice (c.of_le (by decide)) _, per z⟩)).1 _ hx

theorem base : Robust 0 := by
  intro P E Y ι _ _ _ _ _ _ _ _ _ S l p p₀ h I y
  have s W : Sol S W (p₀ y) (fun _ => 0) := by
    refine ⟨contDiffOn_const, PerOn.const _, fun x _ => ?_, fun _ _ => rfl⟩
    simp [Law.Equation, pd, h.quiet]
  have cr (x) : TendsCAt 30 (l ×ˢ 𝓝 y) (uncurry p) (p₀ y) x :=
    ((tendsCAt_const tendsto_snd).prodMk tendsCAt_id).andThen
      ((h.conv (y, x)).reindex tendsto_fst)
  have pert W := perturb W (show 6 ≤ 20 by decide) (s _) contDiffOn_const
    (h.per₀ y) cr ((tendsto_fst.eventually h.per).mono fun _ c =>
      ⟨cd_slice (c.1.of_le (by decide)) _, c.2 _⟩)
  refine ⟨fun x hx => TendsCAt.zero ?_ ?_ (.of_forall fun _ => continuousAt_const), (pert I).2⟩
  · rw [nhds_prod_eq]
    exact ((pert I).1 _ hx).comp tendsto_prodAssoc_symm
  · filter_upwards [tendsto_fst.eventually h.per,
      (tendsto_fst.prodMk (continuousAt_fst.tendsto.comp tendsto_snd)).eventually
        (pert (outer I)).2,
      (continuousAt_snd.tendsto.comp tendsto_snd).eventually (Window.near hx)]
      with z c v hz
    exact joint c.1 c.2 v hz

end Base

/-!
## Assembling partials with continuous slopes

Combine a derivative in the active variables with continuous divided
differences along a finite passive basis, by telescoping.
-/

open ContinuousLinearMap

open Asymptotics in
lemma slope_product {g : Y → E} {z : Y} {e} (c : Tendsto g (𝓝 z) (𝓝 e)) (L : Y →L[ℝ] ℝ) :
    HasFDerivAt (fun w => L (w - z) • g w) (L.smulRight e) z := by
  rw [hasFDerivAt_iff_isLittleO]
  have h : Tendsto (fun w => g w - e) (𝓝 z) (𝓝 0) := tendsto_sub_nhds_zero_iff.mpr c
  simpa only [sub_self, map_zero, zero_smul, sub_zero, smulRight_apply, smul_sub,
      smul_eq_mul, mul_one, isLittleO_norm_right] using
    (L.isBigO_sub (𝓝 z) z).norm_right.smul_isLittleO ((isLittleO_one_iff ℝ).mpr h)

variable {J : Type} [Fintype J]
  {b : J → Y} {L : J → Y × P →L[ℝ] ℝ}

lemma assemble (rep : ∀ w, ∑ j, L j w • b j = w.1)
    {f : Y → P → E} {z : Y × P} {A}
    (d : HasFDerivAt (f z.1) A z.2) {g : J → (Y × P) × ℝ → E}
    (c : ∀ j, ContinuousAt (g j) (z, 0))
    (s : ∀ j, ∀ᶠ w in 𝓝 (z, (0 : ℝ)),
      f (w.1.1 + w.2 • b j) w.1.2 = uncurry f w.1 + w.2 • g j w) :
    HasFDerivAt (uncurry f)
      (A ∘L snd .. + ∑ j, (L j).smulRight (g j (z, 0))) z := by
  classical
  let u (S : Finset J) w := z.1 + ∑ j ∈ S, L j (w - z) • b j
  have t j : Tendsto (fun w => L j (w - z)) (𝓝 z) (𝓝 0) := by
    simpa only [← map_sub] using tendsto_sub_nhds_zero_iff.mpr ((L j).continuous.tendsto z)
  have tu (S) : Tendsto (u S) (𝓝 z) (𝓝 z.1) := by
    simpa only [zero_smul, Finset.sum_const_zero, add_zero] using
      (tendsto_const_nhds (x := z.1)).add
        (tendsto_finsetSum S (fun j _ => (t j).smul (tendsto_const_nhds (x := b j))))
  have h (S : Finset J) :
      HasFDerivAt (fun w => f (u S w) w.2)
        (A ∘L snd .. + ∑ j ∈ S, (L j).smulRight (g j (z, 0))) z := by
    induction S using Finset.induction_on with
    | empty =>
      simp only [u, Finset.sum_empty, add_zero]
      exact d.comp z hasFDerivAt_snd
    | @insert j S hj ih =>
      let v w := ((u S w, w.2), L j (w - z))
      have tend : Tendsto v (𝓝 z) (𝓝 (z, 0)) :=
        ((tu S).prodMk_nhds continuousAt_snd).prodMk_nhds (t j)
      rw [Finset.sum_insert hj, add_comm ((L j).smulRight _), ← add_assoc]
      refine (ih.add (slope_product ((c j).tendsto.comp tend) _)).congr_of_eventuallyEq ?_
      filter_upwards [tend.eventually (s j)] with w e
      have ui : u (insert j S) w = u S w + L j (w - z) • b j := by
        dsimp [u]
        rw [Finset.sum_insert hj]
        abel
      rw [ui]
      exact e
  refine (h Finset.univ).congr_of_eventuallyEq (.of_forall fun w => ?_)
  simp [uncurry, u, rep, -map_sub]

lemma sum_zero {f : J → ι → Y → E} {y}
    (t : ∀ j, TendsCAt k l (f j) (fun _ => 0) y) :
    TendsCAt k l (fun i z => ∑ j, f j i z) (fun _ => 0) y := by
  simpa only [Finset.sum_const_zero] using TendsCAt.sum (s := Finset.univ) (fun j _ => t j)

/-- If the passive directional increments have jointly regular,
convergent slope functions, and the active derivatives converge with
the same regularity, get a joint derivative and convergence one order
higher. -/
lemma parts [FiniteDimensional ℝ Y]
    {f : ι → Y → P → E} {z : Y × P} {A : ι → Y × P → P →L[ℝ] E}
    (t : Tendsto (fun w => uncurry (f w.1) w.2) (l ×ˢ 𝓝 z) (𝓝 0))
    (active : TendsCAt k l A (fun _ => 0) z)
    (da : ∀ᶠ w in l ×ˢ 𝓝 z, HasFDerivAt (f w.1 w.2.1) (A w.1 w.2) w.2.2)
    (passive : ∀ v, ∃ g : ι → (Y × P) × ℝ → E,
      TendsCAt k l g (fun _ => 0) (z, 0) ∧
      ∀ᶠ w in l ×ˢ 𝓝 (z, (0 : ℝ)),
        f w.1 (w.2.1.1 + w.2.2 • v) w.2.1.2 =
          uncurry (f w.1) w.2.1 + w.2.2 • g w.1 w.2) :
    TendsCAt ((k + 1 : ℕ) : ℕ∞ω) l (fun i => uncurry (f i)) (fun _ => 0) z := by
  let b := Module.finBasis ℝ Y
  let L j : Y × P →L[ℝ] ℝ := (b.coord j).toContinuousLinearMap ∘L fst ..
  choose g tg s using fun j => passive (b j)
  have ta : TendsCAt k l (fun i w => A i w ∘L snd ℝ Y P) (fun _ => 0) z := by
    simpa using active.clm_comp (tendsCAt_fixed (c := snd ℝ Y P))
  have tj j : TendsCAt k l (fun i w => (L j).smulRight (g j i (w, 0))) (fun _ => 0) z := by
    simpa only [map_zero] using! (((tendsCAt_id.prodMk tendsCAt_fixed).andThen (tg j)).clm
      (smulRightL ℝ _ E (L j)))
  have td := ta.add (sum_zero tj)
  simp only [add_zero] at td
  rw [Nat.cast_add, Nat.cast_one]
  refine TendsCAt.succ_of_hasFDerivAt t ?_ (.of_forall fun _ => hasFDerivAt_const ..) td
  have r : Tendsto (fun w : ι × (Y × P) => (w.1, (w.2, (0 : ℝ)))) (l ×ˢ 𝓝 z) (l ×ˢ 𝓝 (z, 0)) :=
    tendsto_fst.prodMk (tendsto_snd.prodMk_nhds tendsto_const_nhds)
  filter_upwards [da, r.eventually (eventually_all.mpr fun j =>
    (tg j).eventually_continuousAt.and (s j).eventually_snd)] with w d e
  exact assemble (b := fun j => b j) (L := L)
    (fun z => b.sum_repr _) d (fun j => (e j).1) (fun j => (e j).2)

end Torus

/-!
## Block diagonal sums
-/

namespace Forms
open ContinuousLinearMap

variable {I Y E : Type} [Fintype I]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def diag (A : I → E →L[ℝ] E) : (I → E) →L[ℝ] (I → E) :=
  pi fun i => A i ∘L ContinuousLinearMap.proj i

lemma diag_apply (A : I → E →L[ℝ] E) (v i) : diag A v i = A i (v i) := rfl

lemma diag_cd {A : Y → I → E →L[ℝ] E}
    (c : ∀ i, ContDiff ℝ ∞ (fun y => A y i)) :
    ContDiff ℝ ∞ (fun y => diag (A y)) :=
  (piEquivL ℝ (I → E) (fun _ : I => E)).contDiff.comp
    (contDiff_pi.mpr fun i => (c i).clm_comp (contDiff_const (c := ContinuousLinearMap.proj i)))

def diagB (B : I → Bil E) : Bil (I → E) :=
  ∑ i, (B i).bilinearComp (ContinuousLinearMap.proj i) (ContinuousLinearMap.proj i)

lemma diagB_apply (B : I → Bil E) (v w) : diagB B v w = ∑ i, B i (v i) (w i) := by
  simp only [diagB, sum_apply]
  rfl

lemma diagB_cd {B : Y → I → Bil E}
    (c : ∀ i, ContDiff ℝ ∞ (fun y => B y i)) :
    ContDiff ℝ ∞ (fun y => diagB (B y)) :=
  ContDiff.sum fun i _ => cd_pullback (c i) contDiff_const contDiff_const

lemma diag_energy {B : I → Bil E} (h : ∀ i, PDE.IsEnergy (B i)) :
    PDE.IsEnergy (diagB B) := by
  simp only [PDE.IsEnergy, diagB_apply]
  refine ⟨fun v w => Finset.sum_congr rfl fun i _ => (h i).1 _ _, fun v hv => ?_⟩
  obtain ⟨i, ne⟩ := Function.ne_iff.mp hv
  exact Finset.sum_pos' (fun j _ => (h j).nonneg _) ⟨i, Finset.mem_univ _, (h i).2 _ ne⟩

lemma diag_sym {B : I → Bil E} {A : I → E →L[ℝ] E} (h : ∀ i, PDE.IsSym (B i) (A i)) :
    PDE.IsSym (diagB B) (diag A) := by
  simp only [PDE.IsSym, diagB_apply, diag_apply]
  exact fun v w => Finset.sum_congr rfl fun i _ => h i _ _

end Forms

/-!
## The extended difference quotient
-/

namespace Torus

open SmoothBranching.PDE Function

variable {P E Y ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {l : Filter ι} {k : ℕ} {I : Window}
  {S : Law P E}
  {p : ι → Y → V 4 → P} {p₀ : Y → V 4 → P}

/-- Extended difference quotient, by integrating on the segment. -/
def diffq (f : P → E) (x : P) (h : ℝ) (v : P) : E :=
  segDeriv f x (x + h • v) v

lemma diffq_zero [CompleteSpace E] (f : P → E) (x v : P) :
    diffq f x 0 v = fderiv ℝ f x v := by
  rw [diffq, zero_smul, add_zero, segDeriv_self]

lemma diffq_smul [CompleteSpace E] {f : P → E} (c : ContDiff ℝ 1 f)
    (x h v) : h • diffq f x h v = f (x + h • v) - f x := by
  rw [diffq, ← map_smul, ← segDeriv_apply_sub (fun _ _ => c.contDiffAt), add_sub_cancel_left]

lemma diffq_tends {n m : ℕ∞ω} {f : ι → P → E} {f₀ : P → E}
    {x : Y → P} {h : Y → ℝ} {v : Y → P}
    (le : n + 1 ≤ m) (ne : n ≠ ω)
    (c : ∀ z, TendsCAt m l f f₀ z)
    (cx : ContDiff ℝ n x) (ch : ContDiff ℝ n h) (cv : ContDiff ℝ n v) (y) :
    TendsCAt n l (fun i z => diffq (f i) (x z) (h z) (v z))
      (fun z => diffq f₀ (x z) (h z) (v z)) y :=
  (cx.contDiffAt.tendsCAt.segDeriv
    (cx.add (ch.smul cv)).contDiffAt.tendsCAt
    (fun z _ => c z) le ne).clm_apply cv.contDiffAt.tendsCAt

lemma diffq_cd {f : P → E} {x : Y → P} {h : Y → ℝ} {v : Y → P}
    (c : ContDiff ℝ ∞ f)
    (cx : ContDiff ℝ ∞ x) (ch : ContDiff ℝ ∞ h) (cv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun z => diffq f (x z) (h z) (v z)) :=
  contDiff_iff_contDiffAt.mpr fun y =>
    (diffq_tends (l := pure ()) (by simp) (by simp)
      (fun _ => c.contDiffAt.tendsCAt) cx ch cv y).contDiffAt

/-!
## First prolongation with a divided difference

State slots: the original state, a passive-parameter difference quotient,
and three spatial derivatives. Using a difference quotient (extended across
zero at the coefficient level) lets us identify actual derivatives without
assuming parameter differentiability. Including all spatial derivatives as
unknowns keeps the principal part **block diagonal**.
-/

abbrev Dir := Option (Fin 3)
abbrev Slot := Option Dir
abbrev Pack (E : Type) := Slot → E

/-- Step of a quotient (`none`: passive; `some i`: spatial, step zero). -/
def size (h : ℝ) : Dir → ℝ
  | none => h
  | some _ => 0

/-- Original unknown, passive slot, spatial derivatives. -/
def jet (u w : V 4 → E) (x : V 4) : Pack E
  | none => u x
  | some none => w x
  | some (some i) => pd i.succ u x

/-- Analogous slots for a parameter field, plus the step size. -/
def env (r d : V 4 → P) (h : ℝ) (x : V 4) :=
  (jet r d x, h)

namespace Law

def source (S : Law P E) (z : P × E) (h : ℝ) (v : P × E) (grad : Fin 3 → E) :=
  ∑ i, diffq (S.A i) z h v (grad i) + diffq S.F z h v

/-- Equation obtained by taking a difference quotient. `d` and `w`
represent the quotients of parameter and unknown respectively. At h=0
this is the differentiated equation. -/
def SlotEquation (S : Law P E) (r : V 4 → P) (u : V 4 → E)
    (h : ℝ) (d : V 4 → P) (w : V 4 → E) (x : V 4) : Prop :=
  pd 0 w x =
    ∑ i : Fin 3, S.A i ((r x, u x) + h • (d x, w x)) (pd i.succ w x) +
      S.source (r x, u x) h (d x, w x) (fun i => pd i.succ u x)

local notation "Phase" => (Pack P × ℝ) × Pack E

def atSlot (z : Phase) (j : Slot) :=
  (z.1.1 j, z.2 j)

def seat (z : Phase) : Slot → P × E
  | none => atSlot z none
  | some j => atSlot z none + size z.1.2 j • atSlot z (some j)

def longF (S : Law P E) (z : Phase) : Pack E
  | none => S.F (atSlot z none)
  | some j => S.source (atSlot z none) (size z.1.2 j) (atSlot z (some j))
      (fun i => z.2 (some (some i)))

lemma cdAtSlot (j) : ContDiff ℝ ∞ (fun z : Phase => atSlot z j) :=
  (contDiff_pi.mp contDiff_fst.fst j).prodMk (contDiff_pi.mp contDiff_snd j)

lemma cdSize (j) : ContDiff ℝ ∞ (fun z : Phase => size z.1.2 j) := by
  cases j
  · exact contDiff_fst.snd
  · exact contDiff_const

lemma cdSeat (j) : ContDiff ℝ ∞ (fun z : Phase => seat z j) := by
  cases j
  · exact cdAtSlot none
  · exact (cdAtSlot none).add ((cdSize _).smul (cdAtSlot _))

/-- `longF` uses spatial derivative slots for the lower order term in
`SlotEquation`; the principal term just uses `A` at the appropriate
argument for each slot. Use the correspondingly shifted symmetrizer. -/
def long (S : Law P E) : Law (Pack P × ℝ) (Pack E) where
  A i z := Forms.diag fun j => S.A i (seat z j)
  B z := Forms.diagB fun j => S.B (seat z j)
  F := S.longF
  cdA i := Forms.diag_cd fun j => (S.cdA i).comp (cdSeat j)
  cdB := Forms.diagB_cd fun j => S.cdB.comp (cdSeat j)
  cdF := by
    refine contDiff_pi.mpr ?_
    rintro (_ | j)
    · exact S.cdF.comp (cdAtSlot none)
    · exact (ContDiff.sum fun i _ =>
        (diffq_cd (S.cdA i) (cdAtSlot none) (cdSize j) (cdAtSlot (some j))).clm_apply
          (contDiff_pi.mp contDiff_snd _)).add
            (diffq_cd S.cdF (cdAtSlot none) (cdSize j) (cdAtSlot (some j)))
  energy _ := Forms.diag_energy fun _ => S.energy _
  sym i _ := Forms.diag_sym fun _ => S.sym i _

end Law

/-!
## Equations for divided differences and differentiated fields
-/

section

variable {r d : V 4 → P} {u w : V 4 → E} {x : V 4} {h : ℝ}

namespace Law

lemma bundle (e : S.Equation r u x)
    (passive : S.SlotEquation r u h d w x)
    (active : ∀ i : Fin 3, S.SlotEquation r u 0 (pd i.succ r) (pd i.succ u) x)
    (cd : DifferentiableAt ℝ (jet u w) x) :
    S.long.Equation (env r d h) (jet u w) x := by
  funext j
  simp only [Pi.add_apply, Finset.sum_apply, long, Forms.diag_apply, ← pd_apply cd]
  rcases j with _ | (_ | i)
  · exact e
  · exact passive
  · exact active i

variable [CompleteSpace E]

/-- Differentiate the PDE. -/
lemma active (e : ∀ᶠ y in 𝓝 x, S.Equation r u y)
    (dr : DifferentiableAt ℝ r x) (c : ContDiffAt ℝ 2 u x) (j : Fin 4) :
    S.SlotEquation r u 0 (pd j r) (pd j u) x := by
  have du := c.differentiableAt (by decide)
  have dp i : DifferentiableAt ℝ (pd i u) x :=
    (c.pd (m := 1) i (by decide)).differentiableAt (by decide)
  have dz := dr.prodMk du
  have da i := (S.cdA i).differentiable (by simp) (r x, u x)
  have df := S.cdF.differentiable (by simp) (r x, u x)
  have dai i : DifferentiableAt ℝ (fun y => S.A i (r y, u y)) x := (da i).comp x dz
  have term i : DifferentiableAt ℝ (fun y => S.A i (r y, u y) (pd i.succ u y)) x :=
    (dai i).clm_apply (dp _)
  have he : pd 0 u =ᶠ[𝓝 x]
      (fun y => ∑ i, S.A i (r y, u y) (pd i.succ u y) + S.F (r y, u y)) := e
  have dfz : DifferentiableAt ℝ (fun y => S.F (r y, u y)) x := df.comp x dz
  rw [SlotEquation, pd_comm c, he.pd_eq,
      pd_fun_add (DifferentiableAt.fun_sum (fun i _ => term i)) dfz,
      pd_fun_sum (fun i _ => term i)]
  simp only [pd_clm_apply (dai _) (dp _), pd_fun_comp (da _) dz,
    pd_fun_comp df dz, pd_prodMk dr du, source, diffq_zero, zero_smul, add_zero,
    pd_comm c j, Finset.sum_add_distrib]
  abel

/-- Take a difference quotient of the PDE. -/
lemma passive {r' : V 4 → P} {u' : V 4 → E}
    (e : S.Equation r u x) (e' : S.Equation r' u' x)
    (hh : h ≠ 0) (rp : r x + h • d x = r' x)
    (up : ∀ y, u y + h • w y = u' y)
    (du : DifferentiableAt ℝ u x) (dw : DifferentiableAt ℝ w x) :
    S.SlotEquation r u h d w x := by
  have dp (i) : h • pd i w x = pd i u' x - pd i u x := by
    have dw' : DifferentiableAt ℝ (fun y => h • w y) x := dw.const_smul h
    rw [← funext up, pd_fun_add du dw', pd_fun_const_smul, add_sub_cancel_left]
  have z : (r x, u x) + h • (d x, w x) = (r' x, u' x) :=
    Prod.ext rp (up x)
  have changeA (i) (v) : h • diffq (S.A i) (r x, u x) h (d x, w x) v =
      S.A i (r' x, u' x) v - S.A i (r x, u x) v := by
    have p := diffq_smul ((S.cdA i).of_le (by decide)) (r x, u x) h (d x, w x)
    rw [z] at p
    exact congrArg (fun L => L v) p
  unfold SlotEquation source
  apply smul_right_injective _ hh
  dsimp only
  rw [dp, e', e, z, smul_add, smul_add, Finset.smul_sum, Finset.smul_sum,
    diffq_smul (S.cdF.of_le (by decide)), z]
  simp only [changeA, ← map_smul, dp, map_sub, Finset.sum_sub_distrib]
  abel

end Law

/-!
## Identification with actual spatial gradients and difference quotients
-/

variable {r' : V 4 → P} {u' : V 4 → E}

lemma jet_per {T : Set ℝ} (o : IsOpen T) (pu : PerOn T u) (pw : PerOn T w) :
    PerOn T (jet u w) := by
  refine PerOn.pi (f := fun i x => jet u w x i) ?_
  rintro (_ | (_ | i))
  · exact pu
  · exact pw
  · exact pu.pd o _

lemma trace_pd (s : Sol S I r u) (t : x 0 = I.t) (i : Fin 3) :
    pd i.succ u x = 0 := by
  have hx : tx (x 0) (sp x) ∈ I.region :=
    show x 0 ∈ I.span from t.symm ▸ I.mem
  have a := pd_tx_right ((s.cd.contDiffAt (Window.near hx)).differentiableAt (by decide)) i
  rw [show (fun y => u (tx (x 0) y)) = (fun _ => 0) from funext fun y => s.trace _ t,
      pd_const, tx_sp] at a
  exact a.symm

lemma jet_zero : jet (fun _ => (0 : E)) (fun _ => 0) = fun _ => 0 := by
  funext x i
  rcases i with _ | (_ | i)
  · rfl
  · rfl
  · exact pd_const _

variable [CompleteSpace E]

lemma quiet_ne (cr : ContDiff ℝ 1 r)
    (q : ∀ x, S.F (r x, 0) = 0) (q' : ∀ x, S.F (r' x, 0) = 0)
    (ne : h ≠ 0) (e : r x + h • d x = r' x) :
    S.long.F (env r d h x, 0) = 0 := by
  have s (x) : S.Equation r (fun _ => 0) x := by simp [Law.Equation, pd_const, q]
  have s' : S.Equation r' (fun _ => 0) x := by simp [Law.Equation, pd_const, q']
  have a : S.long.Equation (env r d h) (fun _ => 0) x := by
    rw [← jet_zero]
    exact Law.bundle (s x)
      (Law.passive (s x) s' ne e (by simp) (differentiableAt_const _) (differentiableAt_const _))
      (fun _ => Law.active (.of_forall s) (cr.differentiable (by decide) x) contDiffAt_const _)
      (by rw [jet_zero]; exact differentiableAt_const _)
  simpa [pd_const] using a.symm

/-- Prolonging a pair of solutions gives a solution. -/
lemma actual (s : Good 20 S I r u) (s' : Sol S I r' u')
    (cr : ContDiff ℝ 1 r) (ne : h ≠ 0) (e : ∀ x, r x + h • d x = r' x) :
    Sol S.long I (env r d h) (jet u (fun x => h⁻¹ • (u' x - u x))) := by
  let w x := h⁻¹ • (u' x - u x)
  have up (x) : u x + h • w x = u' x := by simp [w, smul_inv_smul₀ ne]
  have cw : ContDiffOn ℝ 1 w I.region := contDiffOn_const.smul (s'.cd.sub s.cd)
  have cj : ContDiffOn ℝ 1 (jet u w) I.region := by
    refine contDiffOn_pi.mpr ?_
    rintro (_ | (_ | i))
    · exact s.cd
    · exact cw
    · exact s.high.pd I.op _ (by decide)
  refine ⟨cj, jet_per isOpen_Ioo s.per
    ((PerOn.const _).smul (s'.per.sub s.per)), fun x hx => ?_, ?_⟩
  · have m := Window.near hx
    have es := (I.op.eventually_mem hx).mono s.eqn
    exact Law.bundle (s.eqn x hx) (Law.passive (s.eqn x hx) (s'.eqn x hx)
      ne (e x) up ((s.cd.contDiffAt m).differentiableAt (by decide))
      ((cw.contDiffAt m).differentiableAt (by decide)))
      (fun _ => Law.active es (cr.differentiable (by decide) x)
        ((s.high.contDiffAt m).of_le (by decide)) _)
      ((cj.contDiffAt m).differentiableAt (by decide))
  · intro x t
    funext i
    rcases i with _ | (_ | i)
    · exact s.trace x t
    · change h⁻¹ • (u' x - u x) = 0
      rw [s.trace x t, s'.trace x t, sub_self, smul_zero]
    · exact trace_pd s.toSol t i

end

/-!
## Prolong the whole perturbation
-/

section
variable {r : Y → V 4 → P}

def slot (v : Y) (r : Y → V 4 → P) (y : Y) (h : ℝ) (x : V 4) :=
  diffq (uncurry r) (y, x) h (v, 0)

/-- Prolonging a family: use additional passive parameter `h` and
the corresponding extended quotient in direction `v`. -/
def raise (v : Y) (r : Y → V 4 → P) (z : Y × ℝ) :=
  env (r z.1) (slot v r z.1 z.2) z.2

lemma slot_shift [CompleteSpace P] (c : ContDiff ℝ 1 (uncurry r)) (v y h x) :
    r y x + h • slot v r y h x = r (y + h • v) x := by
  rw [slot, diffq_smul c]
  simp [uncurry]

lemma conv_raise
    (c : ∀ z, TendsCAt ((k + 1 : ℕ) : ℕ∞ω) l (fun i => uncurry (p i)) (uncurry p₀) z)
    (v) (z) :
    TendsCAt k l (fun i => uncurry (raise v (p i))) (uncurry (raise v p₀)) z := by
  have le : (k : ℕ∞ω) + 1 ≤ ((k + 1 : ℕ) : ℕ∞ω) := by simp
  have cd : ContDiff ℝ (k : ℕ∞ω) (fun w : (Y × ℝ) × V 4 => (w.1.1, w.2)) :=
    contDiff_fst.fst.prodMk contDiff_snd
  have pre := cd.contDiffAt.tendsCAt (l := l) (x := z)
  refine TendsCAt.prodMk (TendsCAt.pi ?_) tendsCAt_fst.snd
  rintro (_ | (_ | i))
  · exact pre.andThen ((c _).of_le (le_self_add.trans le))
  · exact diffq_tends le (by simp) c cd contDiff_fst.snd contDiff_const z
  · exact pre.andThen (((c _).fderiv2 le).clm_apply
      (tendsCAt_fixed (c := Pi.single i.succ 1)))

lemma cd_raise (c : ContDiff ℝ ((k + 1 : ℕ) : ℕ∞ω) (uncurry r)) (v) :
    ContDiff ℝ (k : ℕ∞ω) (uncurry (raise v r)) :=
  contDiff_iff_contDiffAt.mpr fun z =>
    (conv_raise (l := pure ()) (p := fun _ => r)
      (fun _ => c.contDiffAt.tendsCAt) v z).contDiffAt

lemma continuous_raise (c : ContDiff ℝ 1 (uncurry r)) (v y x) :
    Continuous (fun s => raise v r (y, s) x) :=
  (cd_raise (k := 0) c v).continuous.comp
    ((continuous_const.prodMk continuous_id).prodMk continuous_const)

variable [CompleteSpace P]

lemma per_raise (c : ContDiff ℝ 1 (uncurry r))
    (per : ∀ y, PerOn univ (r y)) (v z) :
    PerOn univ (raise v r z) := by
  obtain ⟨y, h⟩ := z
  have pn s (ne : s ≠ 0) : PerOn univ (raise v r (y, s)) := by
    refine (jet_per isOpen_univ (per y) ?_).prodMk (PerOn.const _)
    refine ((PerOn.const s⁻¹).smul ((per (y + s • v)).sub (per y))).congr fun x _ => ?_
    dsimp only
    rw [← slot_shift c, add_sub_cancel_left, inv_smul_smul₀ ne]
  exact PerOn.mk fun x hx n =>
    EqOn.closure (fun s ne => (pn s ne).add_latt4 hx n)
      (continuous_raise c v y _) (continuous_raise c v y x)
      (dense_compl_singleton 0 h)

variable [CompleteSpace E]

lemma quiet_raise (c : ContDiff ℝ 1 (uncurry r))
    (q : ∀ y x, S.F (r y x, 0) = 0) (v y h x) :
    S.long.F (raise v r (y, h) x, 0) = 0 :=
  EqOn.closure (fun s ne => quiet_ne (cd_slice c y) (q y) (q _) ne (slot_shift c v y s x))
    (S.long.cdF.continuous.comp ((continuous_raise c v y x).prodMk continuous_const))
    continuous_const (dense_compl_singleton 0 h)

/-- Prolonged parameters meet the requirements of the induction
hypothesis on convergence, regularity, periodicity and the quiet solution.
In verifying the last two properties above, we use continuity and density
in the h variable. -/
lemma Input.lift (c : Input S (k + 1) l p p₀) (v) :
    Input S.long k l (fun i => raise v (p i)) (raise v p₀) := by
  have le : (1 : ℕ∞ω) ≤ (k + 1 + 30 : ℕ) := by
    exact_mod_cast show 1 ≤ k + 1 + 30 by omega
  have c₀ := (contDiff_iff_contDiffAt.mpr fun z => (c.conv z).contDiffAt).of_le le
  exact ⟨conv_raise c.conv v, per_raise c₀ c.per₀ v,
    fun z x => quiet_raise c₀ c.quiet v z.1 z.2 x,
    c.per.mono fun _ hr => ⟨cd_raise hr.1 v, per_raise (hr.1.of_le le) hr.2 v⟩⟩

end

/-!
## Stability by induction on the convergence order
-/

lemma Input.cd1 (c : Input S k l p p₀) :
    ∀ᶠ i in l, ContDiff ℝ 1 (uncurry (p i)) :=
  c.per.mono fun _ h => h.1.of_le (by exact_mod_cast show 1 ≤ k + 30 by omega)

section

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] [FiniteDimensional ℝ Y]
  (ih : Robust k) (c : Input S (k + 1) l p p₀)
  {z : Y × V 4} (hz : z.2 ∈ I.region)
include ih c hz

-- Abbreviation local to the proof: these are precisely the canonical choices
-- at both levels of the induction, not unrelated witnesses.

local notation "u" => fun i => run S I (p i)

/-- Convergent prolongation slots. For nonzero increment the picked solutions
agree with the actual prolongations. -/
lemma observe (v : Y) (h : ℝ) :
    ∃ g : ι → (Y × V 4) × ℝ → Pack E,
      TendsCAt k l g (fun _ => 0) (z, h) ∧
      ∀ᶠ r in l ×ˢ 𝓝 (z, h), r.2.2 ≠ 0 →
        g r.1 r.2 =
          let y := r.2.1.1
          let t := r.2.2
          jet (u r.1 y) (fun x => t⁻¹ • (u r.1 (y + t • v) x - u r.1 y x)) r.2.1.2 := by
  have lift := c.lift v
  have good y := (ih (c.weaken k.le_succ) I y).2
  have tg := ((tendsCAt_fst.fst.prodMk tendsCAt_snd).prodMk tendsCAt_fst.snd).andThen
    (x := (z, h)) ((ih lift I (z.1, h)).1 _ hz)
  refine ⟨_, tg, ?_⟩
  have shift : ContinuousAt (fun w => w.1.1 + w.2 • v) (z, h) :=
    continuousAt_fst.fst.add (continuousAt_snd.smul continuousAt_const)
  filter_upwards [tendsto_fst.eventually c.cd1, tendsto_fst.eventually lift.cd1,
    (tendsto_fst.prodMk (continuousAt_fst.fst.tendsto.comp tendsto_snd)).eventually (good z.1),
    (tendsto_fst.prodMk (shift.tendsto.comp tendsto_snd)).eventually (good _),
    (continuousAt_fst.snd.tendsto.comp tendsto_snd).eventually (Window.near hz)]
    with r c₁ c₂ s s' hx ne
  have a := actual s s'.toSol (cd_slice c₁ _) ne (slot_shift c₁ v _ _)
  exact (pick_sol a).unique a (cd_slice c₂ (_, _)) hx

lemma probe (v : Y) :
    ∃ g : ι → (Y × V 4) × ℝ → E, TendsCAt k l g (fun _ => 0) (z, 0) ∧
      ∀ᶠ r in l ×ˢ 𝓝 (z, (0 : ℝ)),
        u r.1 (r.2.1.1 + r.2.2 • v) r.2.1.2 = u r.1 r.2.1.1 r.2.1.2 + r.2.2 • g r.1 r.2 := by
  obtain ⟨g, t, e⟩ := observe ih c hz v 0
  refine ⟨_, t.apply (some none), ?_⟩
  filter_upwards [e] with r er
  by_cases z : r.2.2 = 0
  · rw [z, zero_smul, zero_smul, add_zero, add_zero]
  · rw [er z]
    simp [jet, smul_inv_smul₀ z]

lemma space (j : Fin 3) :
    TendsCAt k l (fun i w => pd j.succ (u i w.1) w.2) (fun _ => 0) z := by
  -- Read spatial slots at a fixed nonzero increment.
  obtain ⟨g, t, e⟩ := observe ih c hz 0 1
  have a := (tendsCAt_id.prodMk (tendsCAt_fixed (c := (1 : ℝ)))).andThen
    (x := z) (t.apply (some (some j)))
  refine a.congr ?_ .rfl
  filter_upwards [(tendsto_fst.prodMk
    (tendsto_snd.prodMk_nhds tendsto_const_nhds)).eventually e] with r er
  rw [er one_ne_zero]
  rfl

lemma valid :
    ∀ᶠ w in l ×ˢ 𝓝 z,
      S.Equation (p w.1 w.2.1) (u w.1 w.2.1) w.2.2 ∧
      DifferentiableAt ℝ (u w.1 w.2.1) w.2.2 := by
  filter_upwards [(tendsto_fst.prodMk (continuousAt_fst.tendsto.comp tendsto_snd)).eventually
    ((ih (c.weaken k.le_succ) I z.1).2),
    (continuousAt_snd.tendsto.comp tendsto_snd).eventually (Window.near hz)] with w s hx
  exact ⟨s.eqn _ hx, (s.cd.contDiffAt (Window.near hx)).differentiableAt (by decide)⟩

lemma spacetime (i : Fin 4) :
    TendsCAt k l (fun r w => pd i (u r w.1) w.2) (fun _ => 0) z := by
  refine Fin.cases ?_ (space ih c hz) i
  have le : (k : ℕ∞ω) ≤ (k + 1 + 30 : ℕ) := by
    exact_mod_cast show k ≤ k + 1 + 30 by omega
  have le' : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have tq := ((c.conv z).of_le le).prodMk ((ih (c.weaken k.le_succ) I z.1).1 _ hz)
  have ts := TendsCAt.sum (s := Finset.univ) fun j _ =>
    (tq.post ((S.cdA j).of_le le').contDiffAt).clm_apply (space ih c hz j)
  refine (ts.add (tq.post (S.cdF.of_le le').contDiffAt)).congr
    ((valid ih c hz).mono fun _ w => Eq.symm w.1) (.of_forall fun w => ?_)
  simp [uncurry, c.quiet]

open ContinuousLinearMap in
lemma joint_step :
    TendsCAt ((k + 1 : ℕ) : ℕ∞ω) l (fun i => uncurry (u i)) (fun _ => 0) z := by
  let L (j : Fin 4) := smulRightL ℝ (V 4) E (ContinuousLinearMap.proj j)
  have term j :
      TendsCAt k l (fun i w => L j (pd j (u i w.1) w.2)) (fun _ => 0) z := by
    simpa only [map_zero] using (spacetime ih c hz j).clm (L j)
  refine parts (((ih (c.weaken k.le_succ) I z.1).1 _ hz).tendsto)
    (sum_zero term) ?_ (probe ih c hz)
  filter_upwards [valid ih c hz] with w hw
  refine hw.2.hasFDerivAt.congr_fderiv ?_
  ext v
  rw [sum_apply]
  exact fderiv_apply_eq_sum_pd ..

end

public theorem robust [VarSymAPI] (n : ℕ) : Robust n := by
  induction n with
  | zero => exact base
  | succ k ih =>
    intro P E Y ι _ _ _ _ _ _ _ _ _ S l p p₀ c I y
    exact ⟨fun x hx => joint_step ih c (z := (y, x)) hx, (ih (c.weaken k.le_succ) I y).2⟩

end Torus

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
