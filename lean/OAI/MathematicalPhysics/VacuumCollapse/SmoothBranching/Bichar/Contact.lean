module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Plot
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEParam
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Regularity and first variation of rays

Smooth convergence, including Banach external parameters.
The first variation (contact and action) identity.
Symplecticity even at low regularity (C² metric, C¹ flow).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar

set_option autoImplicit false

open SmoothBranching.Extensions

open _root_.Set _root_.Filter
open scoped _root_.Matrix Matrix.Norms.Elementwise Topology _root_.ContDiff
open scoped FastInstances FastInstances.Elementwise

/-- The terminal spacetime event. -/
def event (g : Met) (s : ℝ) (e : Phase) (t : ℝ) : V 4 :=
  tx t (ray g s e t).1

/-- Test a condition on base points along the segment. -/
def Along (g : Met) (s : ℝ) (e : Phase) (t : ℝ) (P : V 4 → Prop) : Prop :=
  ∀ u ∈ uIcc s t, P (event g s e u)

variable {g : Met} {s t u : ℝ} {e : Phase}

@[simp] lemma event_self (g : Met) (s : ℝ) (e : Phase) : event g s e s = tx s e.1 := by
  rw [event, ray_self]

section
variable {P : V 4 → Prop}

lemma Along.start (h : Along g s e t P) : P (tx s e.1) := by simpa using h s left_mem_uIcc

lemma Along.finish (h : Along g s e t P) : P (event g s e t) := h t right_mem_uIcc

lemma Along.sub (h : Along g s e t P) (hu : u ∈ uIcc s t) : Along g s e u P :=
  fun v hv => h v (uIcc_subset_uIcc_left hu hv)
end

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
variable {ι : Type*} {l : Filter ι} {k : ℕ∞ω}

/-- Joint metric regularity with external parameter. -/
structure FamilyAt (k : ℕ∞ω) (G : A → Met) (x : A × V 4) : Prop where
  cd : ContDiffAt ℝ k (fun y => G y.1 y.2) x
  sliced_near : ∀ᶠ y in 𝓝 x, Sliced (G y.1 y.2)

variable {G : A → Met} {Gi : ι → A → Met} {a : A}

lemma PlotAt.family {x : A × V 4} (h : PlotAt k l Gi G x) : FamilyAt k G x :=
  ⟨h.tends.contDiffAt, h.regular.mono fun _ hy => hy.sliced⟩

lemma FamilyAt.plot {x : A × V 4} (h : FamilyAt k G x) (hk : 2 ≤ k) :
    PlotAt k l (fun _ => G) G x :=
  plotAt_const h.cd hk h.sliced_near

/-! ## Flow regularity and stability -/

namespace Lives

variable [CompleteSpace A]

/-- Joint smooth convergence and existence locally at segment data. -/
lemma tends_param (h : Lives (G a) s e t)
    (hk : 1 ≤ k) (hk' : k ≠ ω)
    (ht : Along (G a) s e t (fun z => PlotAt (k + 1) l Gi G (a, z))) :
    TendsCAt k l (fun i y => inputs (ray (Gi i y.1)) y.2)
      (fun y => inputs (ray (G y.1)) y.2) (a, s, e, t) ∧
    (∀ᶠ y in l ×ˢ 𝓝 (a, s, e, t),
      Lives (Gi y.1 y.2.1) y.2.2.1 y.2.2.2.1 y.2.2.2.2) ∧
    (∀ᶠ y in 𝓝 (a, s, e, t), Lives (G y.1) y.2.1 y.2.2.1 y.2.2.2) := by
  refine tendsCAt_flowMap_param
    (D := fun b => domain (G b)) (v := fun b => field (G b))
    (D' := fun i b => domain (Gi i b)) (w := fun i b => field (Gi i b))
    h (Eventually.of_forall fun _ => good _) (Eventually.of_forall fun _ => good _)
    hk hk' ?_ ?_ ?hv
  all_goals
    intro u hu
    have he := (h.sub hu).finish
  case hv => exact tends_field_param (ht u hu).tends he.1.sliced he.2
  all_goals
    have hz : Tendsto (fun y : A × ℝ × Phase => (y.1, tx y.2.1 y.2.2.1))
        (𝓝 (a, u, ray (G a) s e u)) (𝓝 (a, event (G a) s e u)) :=
      (continuous_fst.prodMk ((txCLE 3).continuous.comp
        (continuous_snd.fst.prodMk continuous_snd.snd.fst))).tendsto _
    have hp : ∀ᶠ y in 𝓝 (a, u, ray (G a) s e u), y.2.2.2 ≠ 0 :=
      (continuous_snd.snd.snd.tendsto _).eventually (eventually_ne_nhds he.2)
  · exact (hz.eventually (ht u hu).regular).and hp
  · exact ((tendsto_fst.prodMk (hz.comp tendsto_snd)).eventually
      (ht u hu).eventually_regular).and (tendsto_snd.eventually hp)

lemma cd_param (h : Lives (G a) s e t) (hk : 1 ≤ k) (hk' : k ≠ ω)
    (hc : Along (G a) s e t (fun z => FamilyAt (k + 1) G (a, z))) :
    ContDiffAt ℝ k (fun y => inputs (ray (G y.1)) y.2) (a, s, e, t) :=
  (h.tends_param (l := pure ()) hk hk'
    (fun u hu => (hc u hu).plot (add_le_add_left hk 1))).1.contDiffAt

lemma eventually_param (h : Lives (G a) s e t)
    (hc : Along (G a) s e t (fun z => FamilyAt 2 G (a, z))) :
    ∀ᶠ y in 𝓝 (a, s, e, t), Lives (G y.1) y.2.1 y.2.2.1 y.2.2.2 :=
  (h.tends_param (l := pure ()) le_rfl (by simp)
    (fun u hu => (hc u hu).plot le_rfl)).2.2

lemma tends {gi : ι → Met} (h : Lives g s e t) (hk : 1 ≤ k) (hk' : k ≠ ω)
    (ht : Along g s e t (fun z => TendsCAt (k + 1) l gi g z))
    (hr : Along g s e t (fun z => ∀ᶠ y in l ×ˢ 𝓝 z, Regular (gi y.1) y.2)) :
    TendsCAt k l (fun i => inputs (ray (gi i))) (inputs (ray g)) (s, e, t) ∧
    ∀ᶠ y in l ×ˢ 𝓝 (s, e, t),
      Lives (gi y.1) y.2.1 y.2.2.1 y.2.2.2 := by
  obtain ⟨hf, hl, -⟩ := tends_param (a := (0 : ℝ)) (G := fun _ => g)
    (Gi := fun i _ => gi i) h hk hk' (fun u hu =>
      plotAt_dummy (ht u hu) (h.sub hu).finish.1 (hr u hu) _)
  exact ⟨((tendsCAt_fixed (c := (0 : ℝ))).prodMk tendsCAt_id).andThen hf,
    (tendsto_fst.prodMk (tendsto_const_nhds.prodMk_nhds tendsto_snd)).eventually hl⟩

lemma cd (h : Lives g s e t) (hk : 1 ≤ k) (hk' : k ≠ ω)
    (hc : Along g s e t (fun z => ContDiffAt ℝ (k + 1) g z)) :
    ContDiffAt ℝ k (inputs (ray g)) (s, e, t) :=
  (h.tends (l := pure ()) hk hk' (fun u hu => (hc u hu).tendsCAt)
    (fun _ hu => tendsto_snd.eventually (h.sub hu).finish.1.eventually)).1.contDiffAt

lemma cd1 (h : Lives g s e t) : ContDiffAt ℝ 1 (inputs (ray g)) (s, e, t) :=
  h.cd le_rfl (by simp) (fun _ hu => (h.sub hu).finish.1.cd)

end Lives

lemma eventually_through {gi : ι → Met} {si ti : ι → ℝ}
    {ei : ι → Phase} {Ui : ι → Set (V 4)}
    (hs : Tendsto si l (𝓝 s)) (ht : Tendsto ti l (𝓝 t))
    (hl : ∀ᶠ i in l, Lives (gi i) (si i) (ei i) (ti i))
    (hf : ∀ u ∈ uIcc s t,
      Tendsto (fun y => ray (gi y.1) (si y.1) (ei y.1) y.2) (l ×ˢ 𝓝 u) (𝓝 (ray g s e u)))
    (hm : Along g s e t (fun z => ∀ᶠ y in l ×ˢ 𝓝 z, y.2 ∈ Ui y.1)) :
    ∀ᶠ i in l, Through (gi i) (Ui i) (si i) (ei i) (ti i) := by
  have hb : ∀ᶠ i in l, ∀ u ∈ uIcc (si i) (ti i), event (gi i) (si i) (ei i) u ∈ Ui i := by
    refine Evolution.eventually_uIcc hs ht (fun u hu => ?_)
    have hz := ((txCLE 3).continuous.tendsto _).comp
      (tendsto_snd.prodMk_nhds (hf u hu).fst_nhds)
    exact (tendsto_fst.prodMk hz).eventually (hm u hu)
  exact (hl.and hb).mono fun _ h => ⟨h.1, h.2⟩

lemma Through.eventually_param {U : Set (V 4)} [CompleteSpace A]
    (h : Through (G a) U s e t) (ho : IsOpen U)
    (hc : Along (G a) s e t (fun z => PlotAt 2 l Gi G (a, z))) :
    ∀ᶠ y in l ×ˢ 𝓝 (a, s, e, t),
      Through (Gi y.1 y.2.1) U y.2.2.1 y.2.2.2.1 y.2.2.2.2 := by
  let L := l ×ˢ 𝓝 (a, s, e, t)
  have hj : Tendsto Prod.snd L (𝓝 (a, s, e, t)) := tendsto_snd
  refine eventually_through (g := G a) (e := e) hj.snd_nhds.fst_nhds
    hj.snd_nhds.snd_nhds.snd_nhds
    (h.lives.tends_param le_rfl (by simp) hc).2.1 ?_ ?_
  · intro u hu
    have hi : Tendsto Prod.fst (L ×ˢ 𝓝 u) L := tendsto_fst
    have hh := hj.comp hi
    have h' := ((h.lives.sub hu).tends_param le_rfl (by simp) (hc.sub hu)).1.tendsto.comp
      ((tendsto_fst.comp hi).prodMk (hh.fst_nhds.prodMk_nhds
        (hh.snd_nhds.fst_nhds.prodMk_nhds
          (hh.snd_nhds.snd_nhds.fst_nhds.prodMk_nhds tendsto_snd))))
    exact h'
  · exact fun u hu => tendsto_snd.eventually (ho.eventually_mem (h.mem u hu))

/-! ## Action -/

/-- Action density on phase space for a metric perturbation. -/
def actionRate (g h : Met) (s : ℝ) (e : Phase) : ℝ :=
  hamVar (g (tx s e.1)) e.2 (h (tx s e.1))

def action (g h : Met) (s : ℝ) (e : Phase) (t : ℝ) : ℝ :=
  ∫ r in s..t, actionRate g h r (ray g s e r)

variable {m m' : Met}

lemma action_congr (h : Along g s e t (fun z => m z = m' z)) :
    action g m s e t = action g m' s e t :=
  intervalIntegral.integral_congr fun u hu => congrArg (hamVar _ _) (h u hu)

@[simp] lemma action_zero (g : Met) (s : ℝ) (e : Phase) (t : ℝ) :
    action g 0 s e t = 0 := by simp [action, actionRate]

lemma hamVar_add (G : Mat 4 4) (p : V 3) (M N : Mat 4 4) :
    hamVar G p (M + N) = hamVar G p M + hamVar G p N := by
  simp only [hamVar, bil, Matrix.add_mulVec, dotProduct_add, mul_add]

lemma hamVar_smul (G : Mat 4 4) (p : V 3) (r : ℝ) (M : Mat 4 4) :
    hamVar G p (r • M) = r * hamVar G p M := by
  simp only [hamVar, bil, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  ring

lemma actionRate_rescale (g m : Met) (s : ℝ) (e : Phase) {r : ℝ} (hr : 0 < r) :
    actionRate g m s (rescale r e) = r * actionRate g m s e := by
  simp only [actionRate, rescale, hamVar, aff_smul _ _ hr.le, tang_smul _ _ hr]
  ring

lemma action_smul (r : ℝ) :
    action g (r • m) s e t = r * action g m s e t := by
  simp only [action, actionRate, Pi.smul_apply, hamVar_smul, intervalIntegral.integral_const_mul]

lemma action_rescale {r : ℝ} (hr : 0 < r) :
    action g m s (rescale r e) t = r * action g m s e t := by
  simp only [action, ray_rescale hr, actionRate_rescale _ _ _ _ hr,
    intervalIntegral.integral_const_mul]

/-- Compose smooth functions (inner-first elaboration). -/
lemma cdComp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : A → E} {g : E → F} {x : A}
    (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g (f x)) :
    ContDiffAt ℝ k (g ∘ f) x :=
  hg.comp x hf

lemma cd_hamVar {G : Mat 4 4} {p : V 3} (h : Sliced G) (hp : p ≠ 0)
    {N : Mat 4 4} :
    ContDiffAt ℝ k (fun y => hamVar y.1 y.2.1 y.2.2) (G, p, N) := by
  have hpj : ContDiffAt ℝ k (fun y => (y.1, y.2.1)) (G, p, N) :=
    contDiffAt_fst.prodMk contDiffAt_snd.fst
  have ht := cdComp hpj (cd_tang h hp)
  exact ((cdComp hpj (cd_aff h hp)).div_const 2).neg.mul (contDiffAt_snd.snd.bil ht ht)

namespace Lives

lemma continuous_actionRate (h : Lives g s e t)
    (hm : Along g s e t (fun z => ContinuousAt m z)) :
    ContinuousOn (fun u => actionRate g m u (ray g s e u)) (uIcc s t) := by
  intro u hu
  have he := (h.sub hu).finish
  have hz := (h.sub hu).base_deriv.continuousAt
  have hq := (h.sub hu).deriv.continuousAt.snd
  exact ((cd_hamVar (k := 0) he.1.sliced he.2).continuousAt.comp_of_eq
    ((he.1.cd.continuousAt.comp_of_eq hz rfl).prodMk
      (hq.prodMk ((hm u hu).comp_of_eq hz rfl))) rfl).continuousWithinAt

lemma integrable_actionRate (h : Lives g s e t)
    (hm : Along g s e t (fun z => ContinuousAt m z)) :
    IntervalIntegrable (fun u => actionRate g m u (ray g s e u)) MeasureTheory.volume s t :=
  (h.continuous_actionRate hm).intervalIntegrable

lemma action_add (h : Lives g s e t)
    (hm : Along g s e t (fun z => ContinuousAt m z))
    (hm' : Along g s e t (fun z => ContinuousAt m' z)) :
    action g (m + m') s e t = action g m s e t + action g m' s e t := by
  unfold action
  rw [← intervalIntegral.integral_add (h.integrable_actionRate hm)
    (h.integrable_actionRate hm')]
  exact intervalIntegral.integral_congr fun _ _ => hamVar_add ..

lemma action_comp (h : Lives g s e t) (hu : Lives g s e u)
    (hm : Along g s e t (fun z => ContinuousAt m z))
    (hm' : Along g s e u (fun z => ContinuousAt m z)) :
    action g m s e t + action g m t (ray g s e t) u = action g m s e u := by
  have hi := h.integrable_actionRate hm
  unfold action
  refine Eq.trans (congrArg (Add.add _) ?_) (intervalIntegral.integral_add_adjacent_intervals hi
    (hi.symm.trans (hu.integrable_actionRate hm')))
  refine intervalIntegral.integral_congr fun v hv => ?_
  rw [h.comp (h.trans ((h.changeStart hu).sub hv))]

lemma action_rev (h : Lives g s e t) :
    action g m t (ray g s e t) s = -action g m s e t := by
  unfold action
  rw [intervalIntegral.integral_symm]
  exact congrArg Neg.neg (intervalIntegral.integral_congr fun u hu => by rw [h.comp (h.sub hu)])

end Lives

/-! ## A mixed derivative lemma -/

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Differentiate the derivative in an available direction. -/
lemma mixed {f v : A → E} {w : A} {c : ℝ → A}
    (hv : ContDiffAt ℝ 1 v (c t))
    (hc : ∀ᶠ r in 𝓝 t, HasDerivAt c w r)
    (hf : ∀ᶠ x in 𝓝 (c t), DifferentiableAt ℝ f x ∧ fderiv ℝ f x w = v x) :
    HasDerivAt (fun r => fderiv ℝ f (c r)) (fderiv ℝ v (c t)) t := by
  have ht := hc.self_of_nhds.continuousAt
  let z (p : ℝ × A) := c p.1 + p.2
  have hz : Tendsto z (𝓝 (t, 0)) (𝓝 (c t)) := by
    simpa using ((ht.tendsto.comp continuous_fst.continuousAt
      : Tendsto _ (𝓝 (t, (0 : A))) _).add continuous_snd.continuousAt)
  have e : c t = z (t, 0) := (add_zero _).symm
  nth_rw 1 [e]
  refine mixed_deriv (x := (0 : A)) (f := f ∘ z) (g := v ∘ z)
    (A := fun p => fderiv ℝ v (z p)) ?_ ?_ ?_
  · filter_upwards [continuous_fst.continuousAt.eventually hc, hz.eventually hf,
      hz.eventually (hv.eventually (by simp))] with p hp hp' hp''
    refine ⟨?_, ?_⟩
    · change HasDerivAt _ (v (z p)) _
      rw [← hp'.2]
      exact hp'.1.hasFDerivAt.comp_hasDerivAt p.1 (hp.add_const p.2)
    · exact (hp''.differentiableAt (by simp)).hasFDerivAt.comp p.2
        ((hasFDerivAt_id p.2).const_add (c p.1))
  · rw [ContinuousAt, ← e]
    exact (hv.continuousAt_fderiv (by simp)).tendsto.comp hz
  · filter_upwards [ht.eventually hf] with r hr
    rw [show c r = c r + 0 by simp]
    rw [show c r = c r + 0 by simp] at hr
    exact hr.1.hasFDerivAt.comp 0 ((hasFDerivAt_id (0 : A)).const_add (c r))

end

/-! ## Metric variations -/

/-- Variation in external parameter only. -/
def varMet (G : A → Met) (a b : A) : Met :=
  fun z => fderiv ℝ (fun x => G x z) a b

lemma cd_varMet {z : V 4} (h : ContDiffAt ℝ (k + 1) (fun y => G y.1 y.2) (a, z)) (b : A) :
    ContDiffAt ℝ k (varMet G a b) z :=
  (ContDiffAt.fderiv (f := fun z x => G x z)
    (h.comp (z, a) (f := Prod.swap) (contDiffAt_snd.prodMk contDiffAt_fst))
    contDiffAt_const le_rfl).clm_apply contDiffAt_const

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma prod_left {f : A × E → F} {x : E} (h : DifferentiableAt ℝ f (a, x)) (b : A) :
    fderiv ℝ f (a, x) (b, 0) = fderiv ℝ (fun y => f (y, x)) a b :=
  (DFunLike.congr_fun (h.hasFDerivAt.comp (f := fun y => (y, x)) a
    ((hasFDerivAt_id a).prodMk (hasFDerivAt_const x a))).fderiv b).symm

lemma prod_right {f : A × E → F} {x : E} (h : DifferentiableAt ℝ f (a, x)) (v : E) :
    fderiv ℝ f (a, x) (0, v) = fderiv ℝ (fun y => f (a, y)) x v :=
  (DFunLike.congr_fun (h.hasFDerivAt.comp x
    ((hasFDerivAt_const a x).prodMk (hasFDerivAt_id x))).fderiv v).symm

lemma prod_split {f : A × E → F} {x : E} (h : DifferentiableAt ℝ f (a, x)) (b : A) (v : E) :
    fderiv ℝ f (a, x) (b, v) =
      fderiv ℝ (fun y => f (y, x)) a b + fderiv ℝ (fun y => f (a, y)) x v := by
  rw [← prod_left h b, ← prod_right h v, ← map_add]
  simp

end

lemma wav_deriv_tang {G : A → Mat 4 4} {p : A → V 3}
    (hs : ∀ᶠ x in 𝓝 a, Sliced (G x) ∧ p x ≠ 0)
    (hg : DifferentiableAt ℝ G a)
    (hd : DifferentiableAt ℝ (fun x => tang (G x) (p x)) a)
    (b : A) :
    wav (G a) (p a) ⬝ᵥ fderiv ℝ (fun x => tang (G x) (p x)) a b =
      hamVar (G a) (p a) (fderiv ℝ G a b) := by
  obtain ⟨c, rfl, hc⟩ := exists_curve a b
  have hv := hd.hasFDerivAt.comp_hasDerivAt 0 hc
  have he := hc.continuousAt.eventually hs
  have hn := ((hg.hasFDerivAt.comp_hasDerivAt 0 hc).bil hv hv).unique
    ((hasDerivAt_const 0 0).congr_of_eventuallyEq
      (he.mono fun _ hr => tang_null hr.1 hr.2))
  obtain ⟨hs', hp⟩ := hs.self_of_nhds
  simp only [Function.comp_apply] at hn
  rw [bil_comm hs'.isSymm (fderiv ℝ _ _ _)] at hn
  rw [wav_dot hs' hp, hamVar]
  linear_combination (aff (G (c 0)) (p (c 0)) / 2) * hn

/-! ## First variation -/

namespace Lives

private abbrev All (A : Type*) := A × ℝ × Phase × ℝ

private def point (G : A → Met) (y : All A) : V 4 :=
  inputs (event (G y.1)) y.2

private def momentum (G : A → Met) (y : All A) : V 3 :=
  (inputs (ray (G y.1)) y.2).2

private def finalMetric (G : A → Met) (y : All A) : Mat 4 4 :=
  G y.1 (point G y)

private def vector (G : A → Met) (y : All A) : V 4 :=
  tang (finalMetric G y) (momentum G y)

private def pairing (G : A → Met) (w : All A) (y : All A) : ℝ :=
  wav (finalMetric G y) (momentum G y) ⬝ᵥ fderiv ℝ (point G) y w

private def τ : All A := (0, 0, 0, 1)

private lemma insert_time (a : A) (s : ℝ) (e : Phase) (t : ℝ) :
    HasDerivAt (fun r => (a, s, e, r)) τ t :=
  (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk
    ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _)))

private lemma point_time (h : Lives (G a) s e t)
    (hd : DifferentiableAt ℝ (point G) (a, s, e, t)) :
    fderiv ℝ (point G) (a, s, e, t) τ = vector G (a, s, e, t) :=
  (hd.hasFDerivAt.comp_hasDerivAt (f := fun r => (a, s, e, r)) t
    (insert_time a s e t)).unique h.base_deriv

variable [CompleteSpace A]
variable (h : Lives (G a) s e t)
variable (hc : Along (G a) s e t (fun z => FamilyAt 2 G (a, z)))
include h hc

lemma cd_event :
    ContDiffAt ℝ 1 (fun y => inputs (event (G y.1)) y.2) (a, s, e, t) :=
  contDiffAt_snd.snd.snd.tx (h.cd_param le_rfl (by simp) hc).fst

private lemma cd_finalMetric :
    ContDiffAt ℝ 1 (finalMetric G) (a, s, e, t) := by
  have hz : ContDiffAt ℝ 1 (point G) (a, s, e, t) := h.cd_event hc
  exact cdComp (contDiffAt_fst.prodMk hz) (hc.finish.cd.of_le (by simp))

private lemma cd_vector :
    ContDiffAt ℝ 1 (vector G) (a, s, e, t) := by
  have hp : ContDiffAt ℝ 1 (momentum G) (a, s, e, t) :=
    (h.cd_param le_rfl (by simp) hc).snd
  have hc' := cdComp ((h.cd_finalMetric hc).prodMk hp) (cd_tang h.finish.1.sliced h.finish.2)
  exact hc'

private lemma deriv_finalMetric (w : All A) :
    fderiv ℝ (finalMetric G) (a, s, e, t) w =
      varMet G a w.1 (point G (a, s, e, t)) +
      fderiv ℝ (G a) (point G (a, s, e, t)) (fderiv ℝ (point G) (a, s, e, t) w) := by
  have hz : DifferentiableAt ℝ (point G) (a, s, e, t) :=
    (h.cd_event hc).differentiableAt (by simp)
  have hd := hc.finish.cd.differentiableAt (by simp)
  have he := hd.hasFDerivAt.comp (a, s, e, t) (f := fun y => (y.1, point G y))
    ((hasFDerivAt_fst (𝕜 := ℝ)).prodMk hz.hasFDerivAt)
  exact (DFunLike.congr_fun he.fderiv w).trans (prod_split hd w.1 _)

/-- The slice-time derivative of the pairing. -/
private lemma deriv_pairing (w : All A) :
    HasDerivAt (fun r => pairing G w (a, s, e, r))
      (actionRate (G a) (varMet G a w.1) t (ray (G a) s e t)) t := by
  let x := (a, s, e, t)
  have hz : ContDiffAt ℝ 1 (point G) x := h.cd_event hc
  have hv := h.cd_vector hc
  have hl := h.eventually_param hc
  -- Variational equation for base variation
  have hm : HasDerivAt (fun r => fderiv ℝ (point G) (a, s, e, r))
      (fderiv ℝ (vector G) x) t := by
    refine mixed hv (Eventually.of_forall (insert_time a s e)) ?_
    filter_upwards [hl, hz.eventually (by simp)] with y hy hd
    have hd' := hd.differentiableAt (by simp)
    exact ⟨hd', point_time hy hd'⟩
  have hd := hm.clm_apply (hasDerivAt_const t w)
  simp only [map_zero, add_zero] at hd
  -- Pair
  have hw : wav (finalMetric G x) (momentum G x) ⬝ᵥ fderiv ℝ (vector G) x w =
      hamVar (finalMetric G x) (momentum G x) (fderiv ℝ (finalMetric G) x w) :=
    wav_deriv_tang (hl.mono fun _ hy => ⟨hy.finish.1.sliced, hy.finish.2⟩)
      ((h.cd_finalMetric hc).differentiableAt (by simp)) (hv.differentiableAt (by simp)) w
  convert! h.deriv_cov.dotProduct hd using 1
  change _ =
    pushCov (G a) (point G x) (momentum G x) ⬝ᵥ fderiv ℝ (point G) x w +
    wav (finalMetric G x) (momentum G x) ⬝ᵥ fderiv ℝ (vector G) x w
  have hr : Regular (G a) (point G x) := h.finish.1
  have hp : momentum G x ≠ 0 := h.finish.2
  rw [hw, h.deriv_finalMetric hc, hamVar_add, pushCov_dot hr hp,
    add_comm, add_assoc]
  unfold finalMetric
  rw [add_neg_cancel, add_zero]
  rfl

private lemma initial_pairing (b : A) (ds : ℝ) (de : Phase) (dt : ℝ) :
    pairing G (b, ds, de, dt) (a, s, e, s) = cov (G a) s e ⬝ᵥ tx ds de.1 := by
  have hl := h.sub left_mem_uIcc
  let x := (a, s, e, s)
  have hd : DifferentiableAt ℝ (point G) x :=
    (hl.cd_event (hc.sub left_mem_uIcc)).differentiableAt (by simp)
  have hz : fderiv ℝ (point G) x (b, ds, de, ds) = tx ds de.1 := by
    obtain ⟨f, rfl, hf⟩ := exists_curve a b
    obtain ⟨r, rfl, hr⟩ := exists_curve s ds
    obtain ⟨q, rfl, hq⟩ := exists_curve e de
    have hh := hd.hasFDerivAt.comp_hasDerivAt 0 (f := fun i => (f i, r i, q i, r i))
      (hf.prodMk (hr.prodMk (hq.prodMk hr)))
    simp only [Function.comp_def, point, inputs, event_self] at hh
    exact hh.unique (hr.tx hq.fst)
  have he : ((b, ds, de, dt) : All A) = (b, ds, de, ds) + (dt - ds) • τ := by
    simp [τ]
  rw [he, pairing, map_add, map_smul, hz, point_time hl hd, dotProduct_add, dotProduct_smul]
  simp only [vector, finalMetric, momentum, point, inputs, event_self, ray_self]
  rw [wav_tang h.start.1.sliced h.start.2, smul_zero, add_zero]
  rfl

/-- First variation, including variable times and metric variation.
The difference between the terminal and initial covector pairings
is the action of the perturbation. -/
lemma variation (b : A) (ds : ℝ) (de : Phase) (dt : ℝ) :
    cov (G a) t (ray (G a) s e t) ⬝ᵥ
      fderiv ℝ (fun y => inputs (event (G y.1)) y.2) (a, s, e, t) (b, ds, de, dt) =
    cov (G a) s e ⬝ᵥ tx ds de.1 + action (G a) (varMet G a b) s e t := by
  have hi := h.integrable_actionRate (fun u hu =>
    (cd_varMet (k := 1) (hc u hu).cd b).continuousAt)
  unfold action
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r => pairing G (b, ds, de, dt) (a, s, e, r)) _ hi,
    h.initial_pairing hc, add_sub_cancel]
  · rfl
  · exact fun _ hu => (h.sub hu).deriv_pairing (hc.sub hu) _

end Lives

namespace Lives

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

section

variable [CompleteSpace A]

lemma variation_curve {x : ℝ} {a : ℝ → A} {s t : ℝ → ℝ} {e : ℝ → Phase}
    {b : A} {ds dt : ℝ} {de : Phase}
    (h : Lives (G (a x)) (s x) (e x) (t x))
    (hc : Along (G (a x)) (s x) (e x) (t x) (fun z => FamilyAt 2 G (a x, z)))
    (ha : HasDerivAt a b x) (hs : HasDerivAt s ds x)
    (he : HasDerivAt e de x) (ht : HasDerivAt t dt x)
    {w : V 4} (hw : HasDerivAt (fun y => event (G (a y)) (s y) (e y) (t y)) w x) :
    cov (G (a x)) (t x) (ray (G (a x)) (s x) (e x) (t x)) ⬝ᵥ w =
    cov (G (a x)) (s x) (e x) ⬝ᵥ tx ds de.1 +
      action (G (a x)) (varMet G (a x) b) (s x) (e x) (t x) := by
  have hd := (h.cd_event hc).differentiableAt (by simp)
  have hh := hd.hasFDerivAt.comp_hasDerivAt x (f := fun y => (a y, s y, e y, t y))
    (ha.prodMk (hs.prodMk (he.prodMk ht)))
  rw [hw.unique hh, h.variation hc]

lemma variation_comp {x : B} {a : B → A} {s t : B → ℝ} {e : B → Phase}
    (h : Lives (G (a x)) (s x) (e x) (t x))
    (hc : Along (G (a x)) (s x) (e x) (t x) (fun z => FamilyAt 2 G (a x, z)))
    (ha : DifferentiableAt ℝ a x) (hs : DifferentiableAt ℝ s x)
    (he : DifferentiableAt ℝ e x) (ht : DifferentiableAt ℝ t x) (v : B) :
    cov (G (a x)) (t x) (ray (G (a x)) (s x) (e x) (t x)) ⬝ᵥ
      fderiv ℝ (fun y => event (G (a y)) (s y) (e y) (t y)) x v =
    cov (G (a x)) (s x) (e x) ⬝ᵥ tx (fderiv ℝ s x v) (fderiv ℝ e x v).1 +
      action (G (a x)) (varMet G (a x) (fderiv ℝ a x v)) (s x) (e x) (t x) := by
  have hd := (h.cd_event hc).differentiableAt (by simp)
  have hh := hd.hasFDerivAt.comp (f := fun y => (a y, s y, e y, t y)) x
    (ha.hasFDerivAt.prodMk (hs.hasFDerivAt.prodMk (he.hasFDerivAt.prodMk ht.hasFDerivAt)))
  exact (congrArg (_root_.dotProduct _) (DFunLike.congr_fun hh.fderiv v)).trans
    (h.variation hc (fderiv ℝ a x v) _ _ _)

end

private lemma fixed_family (h : Lives g s e t) :
    Along g s e t (fun z => FamilyAt 2 (fun _ => g) ((0 : ℝ), z)) := by
  intro u hu
  have hr := (h.sub hu).finish.1
  exact ⟨hr.cd.comp (0, event g s e u) (f := Prod.snd) contDiffAt_snd,
    (continuous_snd.tendsto ((0 : ℝ), event g s e u)).eventually hr.sliced_near⟩

private lemma var_fixed (g : Met) (b : ℝ) : varMet (fun _ => g) 0 b = 0 := by
  unfold varMet
  simp
  rfl

lemma cd1_event (h : Lives g s e t) :
    ContDiffAt ℝ 1 (inputs (event g)) (s, e, t) :=
  contDiffAt_snd.snd.tx h.cd1.fst

lemma contact_curve {x : ℝ} {s t : ℝ → ℝ} {e : ℝ → Phase} {ds dt : ℝ} {de : Phase}
    (h : Lives g (s x) (e x) (t x)) (hs : HasDerivAt s ds x)
    (he : HasDerivAt e de x) (ht : HasDerivAt t dt x)
    {w : V 4} (hw : HasDerivAt (fun y => event g (s y) (e y) (t y)) w x) :
    cov g (t x) (ray g (s x) (e x) (t x)) ⬝ᵥ w = cov g (s x) (e x) ⬝ᵥ tx ds de.1 := by
  simpa [var_fixed] using variation_curve (G := fun _ : ℝ => g) (a := fun _ => 0) h
    h.fixed_family (hasDerivAt_const x 0) hs he ht hw

lemma contact_comp {x : B} {s t : B → ℝ} {e : B → Phase}
    (h : Lives g (s x) (e x) (t x)) (hs : DifferentiableAt ℝ s x)
    (he : DifferentiableAt ℝ e x) (ht : DifferentiableAt ℝ t x) (v : B) :
    cov g (t x) (ray g (s x) (e x) (t x)) ⬝ᵥ
      fderiv ℝ (fun y => event g (s y) (e y) (t y)) x v =
    cov g (s x) (e x) ⬝ᵥ tx (fderiv ℝ s x v) (fderiv ℝ e x v).1 := by
  simpa [var_fixed] using variation_comp (G := fun _ : ℝ => g) (a := fun _ => 0) h
    h.fixed_family (differentiableAt_const _) hs he ht v

lemma contact (h : Lives g s e t) (ds : ℝ) (de : Phase) (dt : ℝ) :
    cov g t (ray g s e t) ⬝ᵥ fderiv ℝ (inputs (event g)) (s, e, t) (ds, de, dt) =
      cov g s e ⬝ᵥ tx ds de.1 := by
  obtain ⟨S, rfl, hs⟩ := exists_curve s ds
  obtain ⟨E, rfl, he⟩ := exists_curve e de
  obtain ⟨T, rfl, ht⟩ := exists_curve t dt
  exact h.contact_curve hs he ht
    ((h.cd1_event.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
      (f := fun x => (S x, E x, T x)) (hs.prodMk (he.prodMk ht)))

end Lives

/-! ## Exterior derivative trick

Passing to exterior derivatives under a C¹ map when a pullback
identity gives unexpected differentiability. We use this to obtain
symplecticity directly from contact.
-/

section

open Asymptotics ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma clm_comp_error
    {b : A → E →L[ℝ] ℝ} {L : A → A →L[ℝ] E} {b' : A →L[ℝ] E →L[ℝ] ℝ}
    (hb : HasFDerivAt b b' a) (hL : ContinuousAt L a) :
    HasFDerivAt (fun y => (b y - b a).comp (L y))
      (((compL ℝ A E ℝ).flip (L a)).comp b') a := by
  have h₁ : HasFDerivAt (𝕜 := ℝ) (fun y => (b y - b a).comp (L y - L a)) 0 a := by
    have he : (fun y => L y - L a) =o[𝓝 a] fun _ => (1 : ℝ) :=
      (isLittleO_one_iff ℝ).mpr (by simpa using hL.tendsto.sub (tendsto_const_nhds (x := L a)))
    have ho : (fun y => ‖b y - b a‖ * ‖L y - L a‖) =o[𝓝 a] (fun y => y - a) := by
      simpa using hb.isBigO_sub.norm_left.norm_right.mul_isLittleO he.norm_left
    rw [hasFDerivAt_iff_isLittleO]
    simp only [sub_self, zero_comp, sub_zero, zero_apply]
    refine IsBigO.trans_isLittleO (isBigO_of_le _ (fun y => ?_)) ho
    exact (opNorm_comp_le _ _).trans (le_abs_self _)
  have h₂ : HasFDerivAt (fun y => (b y - b a).comp (L a))
      (((compL ℝ A E ℝ).flip (L a)).comp b') a :=
    ((compL ℝ A E ℝ).flip (L a)).hasFDerivAt.comp a (hb.sub_const (b a))
  simpa only [comp_sub, sub_add_cancel, zero_add] using h₁.fun_add h₂

lemma pullback_skew
    {α : A → A →L[ℝ] ℝ} {β : E → E →L[ℝ] ℝ} {f : A → E}
    {α' : A →L[ℝ] A →L[ℝ] ℝ} {β' : E →L[ℝ] E →L[ℝ] ℝ}
    (ha : HasFDerivAt α α' a) (hb : HasFDerivAt β β' (f a))
    (hf : ContDiffAt ℝ 1 f a)
    (he : ∀ᶠ y in 𝓝 a, ∀ v, β (f y) (fderiv ℝ f y v) = α y v) (v w : A) :
    β' (fderiv ℝ f a v) (fderiv ℝ f a w) - β' (fderiv ℝ f a w) (fderiv ℝ f a v) =
      α' v w - α' w v := by
  -- Freeze β and take scalar second derivative
  have hd : ∀ᶠ y in 𝓝 a, HasFDerivAt (fun x => β (f a) (f x))
      (α y - (β (f y) - β (f a)).comp (fderiv ℝ f y)) y := by
    filter_upwards [hf.eventually (by simp), he] with y hy he'
    have e : α y - (β (f y) - β (f a)).comp (fderiv ℝ f y) =
        (β (f a)).comp (fderiv ℝ f y) := by
      ext u
      rw [sub_apply, comp_apply, sub_apply, he', sub_sub_cancel, comp_apply]
    rw [e]
    exact (β (f a)).hasFDerivAt.comp y (hy.differentiableAt (by simp)).hasFDerivAt
  have hd' := ha.sub (clm_comp_error
    (hb.comp a (hf.differentiableAt (by simp)).hasFDerivAt)
    (hf.continuousAt_fderiv (by simp)))
  have h := second_derivative_symmetric_of_eventually_of_real hd hd' v w
  change α' v w - β' (fderiv ℝ f a v) (fderiv ℝ f a w) =
    α' w v - β' (fderiv ℝ f a w) (fderiv ℝ f a v) at h
  linear_combination -h

end

section

open ContinuousLinearMap

def tautB : Phase →L[ℝ] Phase →L[ℝ] ℝ :=
  dotProductB.bilinearComp (snd ℝ _ _) (fst ℝ _ _)

def dtautB : Phase →L[ℝ] Phase →L[ℝ] ℝ :=
  tautB - tautB.flip

lemma taut_eq (e v : Phase) : taut e v = tautB e v := rfl

lemma dtaut_eq (v w : Phase) : dtaut v w = dtautB v w := rfl

lemma dtaut_skew (v w : Phase) : dtaut v w = -dtaut w v := by simp [dtaut]

@[simp] lemma dtaut_self (v : Phase) : dtaut v v = 0 := sub_self _

lemma dtaut_of_legendrian {f : A → Phase} (hf : ContDiffAt ℝ 1 f a)
    (he : ∀ᶠ y in 𝓝 a, ∀ v, taut (f y) (fderiv ℝ f y v) = 0) (v w : A) :
    dtaut (fderiv ℝ f a v) (fderiv ℝ f a w) = 0 :=
  (pullback_skew (hasFDerivAt_const (0 : A →L[ℝ] ℝ) a)
    tautB.hasFDerivAt hf he v w).trans (sub_self _)

lemma dtaut_of_taut {f : Phase → Phase} (hf : ContDiffAt ℝ 1 f e)
    (he : ∀ᶠ y in 𝓝 e, ∀ v, taut (f y) (fderiv ℝ f y v) = taut y v) (v w : Phase) :
    dtaut (fderiv ℝ f e v) (fderiv ℝ f e w) = dtaut v w :=
  pullback_skew tautB.hasFDerivAt tautB.hasFDerivAt hf he v w

lemma dtaut_of_contact {f : Phase → Phase} {l : Phase → ℝ}
    (hf : ContDiffAt ℝ 1 f e) (hl : DifferentiableAt ℝ l e)
    (he : ∀ᶠ y in 𝓝 e, ∀ v, taut (f y) (fderiv ℝ f y v) = l y * taut y v)
    (v w : Phase) :
    dtaut (fderiv ℝ f e v) (fderiv ℝ f e w) =
      l e * dtaut v w + fderiv ℝ l e v * taut e w - fderiv ℝ l e w * taut e v := by
  refine (pullback_skew (hl.hasFDerivAt.smul tautB.hasFDerivAt)
    tautB.hasFDerivAt hf he v w).trans ?_
  simp only [dtaut, taut_eq, add_apply, smul_apply, smulRight_apply, smul_eq_mul]
  ring

end

/-! ## Phase differential -/

lemma cd_phase {F : ℝ → Phase → ℝ → A}
    (h : ContDiffAt ℝ k (inputs F) (s, e, t)) :
    ContDiffAt ℝ k (fun x => F s x t) e :=
  h.comp e (f := fun x => (s, x, t))
    (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))

lemma phaseD_deriv {F : ℝ → Phase → ℝ → Phase}
    (h : ContDiffAt ℝ 1 (inputs F) (s, e, t)) :
    HasFDerivAt (fun x => F s x t) (phaseD F s e t) e :=
  ((cd_phase h).differentiableAt (by simp)).hasFDerivAt

section

variable {F : ℝ → Phase → ℝ → Phase}

lemma phaseD_eq (h : ContDiffAt ℝ 1 (inputs F) (s, e, t)) (v : Phase) :
    phaseD F s e t v = fderiv ℝ (inputs F) (s, e, t) (0, v, 0) :=
  DFunLike.congr_fun (((h.differentiableAt (by simp)).hasFDerivAt.comp
    (f := fun x => (s, x, t)) e
    ((hasFDerivAt_const _ _).prodMk ((hasFDerivAt_id _).prodMk
      (hasFDerivAt_const _ _)))).fderiv) v

lemma tends_phaseD {Fi : ι → ℝ → Phase → ℝ → Phase}
    (h : TendsCAt (k + 1) l (fun i => inputs (Fi i)) (inputs F) (s, e, t)) :
    TendsCAt k l (fun i => inputs (phaseD (Fi i))) (inputs (phaseD F)) (s, e, t) := by
  have hh := (((tendsCAt_fst (p := ((s, t), e))).fst.prodMk
    (tendsCAt_snd.prodMk tendsCAt_fst.snd)).andThen h).fderiv2 le_rfl
  have hz := ((tendsCAt_fst.prodMk tendsCAt_snd.snd).prodMk tendsCAt_snd.fst).andThen
    (x := (s, e, t)) hh
  exact hz

lemma cd_phaseD (h : ContDiffAt ℝ (k + 1) (inputs F) (s, e, t)) :
    ContDiffAt ℝ k (inputs (phaseD F)) (s, e, t) :=
  (tends_phaseD (l := pure ()) h.tendsCAt).contDiffAt

lemma continuous_phaseD (h : ContDiffAt ℝ 1 (inputs F) (s, e, t)) :
    ContinuousAt (inputs (phaseD F)) (s, e, t) :=
  (cd_phaseD (k := 0) h).continuousAt

lemma phaseD_comp (h : ContDiffAt ℝ 1 (inputs F) (s, e, t))
    (hu : ContDiffAt ℝ 1 (inputs F) (t, F s e t, u))
    (he : ∀ᶠ x in 𝓝 e, F t (F s x t) u = F s x u) :
    (phaseD F t (F s e t) u).comp (phaseD F s e t) = phaseD F s e u :=
  (((phaseD_deriv hu).comp e (f := fun x => F s x t) (phaseD_deriv h))
    |>.congr_of_eventuallyEq (f₁ := fun x => F s x u) (he.mono fun _ hx => hx.symm)
    |>.fderiv).symm

/-- Variational equation, optionally after projecting output. -/
lemma deriv_phaseD_proj (P : Phase →L[ℝ] A) {v : ℝ × Phase → A}
    (h : ContDiffAt ℝ 1 (inputs F) (s, e, t))
    (hv : ContDiffAt ℝ 1 v (t, F s e t))
    (hd : ∀ᶠ p in 𝓝 (t, e), HasDerivAt (fun u => P (F s p.2 u))
      (v (p.1, F s p.2 p.1)) p.1) :
    HasDerivAt (fun u => P.comp (phaseD F s e u))
      ((fderiv ℝ (fun y => v (t, y)) (F s e t)).comp (phaseD F s e t)) t := by
  let g (p : ℝ × Phase) := (p.1, F s p.2 p.1)
  let D (p : ℝ × Phase) := fderiv ℝ (fun y => v (p.1, y)) p.2

  have hq : Tendsto (fun p => (s, p.2, p.1)) (𝓝 (t, e)) (𝓝 (s, e, t)) :=
    (continuous_const.prodMk (continuous_snd.prodMk continuous_fst)).tendsto _
  have hg : ContinuousAt g (t, e) :=
    continuous_fst.continuousAt.prodMk (h.continuousAt.tendsto.comp hq)
  refine mixed_deriv (x := e) (f := fun p => P (F s p.2 p.1)) (g := v ∘ g)
    (A := fun p => (D (g p)).comp (phaseD F s p.2 p.1)) ?_ ?_ ?_
  · filter_upwards [hd, hg.eventually (hv.eventually (by simp)),
      hq.eventually (h.eventually (by simp))] with p hp hpv hp'
    have hd' : DifferentiableAt ℝ (fun y => v (p.1, y)) (F s p.2 p.1) :=
      (hpv.differentiableAt (by simp)).comp (f := fun y => (p.1, y)) _
        ((differentiableAt_const _).prodMk differentiableAt_id)
    exact ⟨hp, hd'.hasFDerivAt.comp (f := fun y => F s y p.1) p.2 (phaseD_deriv hp')⟩
  · have hc : ContinuousAt D (g (t, e)) :=
      (hv.tendsCAt (l := pure ()) |>.fderiv2 (m := 0) le_rfl).contDiffAt.continuousAt
    have hc' : ContinuousAt (fun p => phaseD F s p.2 p.1) (t, e) :=
      (continuous_phaseD h).tendsto.comp hq
    exact (hc.comp hg).clm_comp hc'

  · have hu : Tendsto (fun u => (s, e, u)) (𝓝 t) (𝓝 (s, e, t)) :=
      tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)
    exact (hu.eventually (h.eventually (by simp))).mono fun _ hu' =>
      P.hasFDerivAt.comp e (phaseD_deriv hu')

lemma deriv_phaseD {v : ℝ × Phase → Phase}
    (h : ContDiffAt ℝ 1 (inputs F) (s, e, t))
    (hv : ContDiffAt ℝ 1 v (t, F s e t))
    (hd : ∀ᶠ p in 𝓝 (t, e), HasDerivAt (F s p.2) (v (p.1, F s p.2 p.1)) p.1) :
    HasDerivAt (phaseD F s e)
      ((fderiv ℝ (fun y => v (t, y)) (F s e t)).comp (phaseD F s e t)) t :=
  deriv_phaseD_proj (.id ℝ Phase) h hv hd

lemma fderiv_inputs (h : ContDiffAt ℝ 1 (inputs F) (s, e, t))
    {v w : Phase} {q : ℝ → Phase} (hq : q s = e)
    (hv : HasDerivAt q v s) (hw : HasDerivAt (F s e) w t)
    (he : ∀ᶠ r in 𝓝 s, F r (q r) t = F s e t)
    (ds : ℝ) (de : Phase) (dt : ℝ) :
    fderiv ℝ (inputs F) (s, e, t) (ds, de, dt) =
      phaseD F s e t (de - ds • v) + dt • w := by
  subst e
  have hd := (h.differentiableAt (by simp)).hasFDerivAt
  have hs := hd.comp_hasDerivAt s (f := fun r => (r, q r, t))
    ((hasDerivAt_id s).prodMk (hv.prodMk (hasDerivAt_const s t)))
  have ht := hd.comp_hasDerivAt t (f := fun r => (s, q s, r))
    ((hasDerivAt_const t s).prodMk ((hasDerivAt_const t (q s)).prodMk (hasDerivAt_id t)))
  have hz := hs.unique ((hasDerivAt_const s (F s (q s) t)).congr_of_eventuallyEq he)
  rw [show (ds, de, dt) = ((0, de - ds • v, 0) + ds • (1, v, 0)) + dt • (0, 0, 1) by simp,
    map_add, map_add, map_smul, hz, smul_zero, add_zero, map_smul, ht.unique hw, phaseD_eq h]

end

namespace Lives

variable (h : Lives g s e t)
include h

lemma eventually_phase : ∀ᶠ y in 𝓝 e, Lives g s y t :=
  (tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)).eventually
    h.eventually

lemma eventually_end : ∀ᶠ r in 𝓝 t, Lives g s e r :=
  (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)).eventually
    h.eventually

lemma eventually_end_phase : ∀ᶠ y in 𝓝 (t, e), Lives g s y.2 y.1 :=
  ((continuous_const.prodMk (continuous_snd.prodMk continuous_fst)).tendsto (t, e)).eventually
    h.eventually

lemma comp_phaseD (hu : Lives g s e u) :
    (phaseD (ray g) t (ray g s e t) u).comp (phaseD (ray g) s e t) =
      phaseD (ray g) s e u :=
  phaseD_comp h.cd1 (h.changeStart hu).cd1
    ((h.eventually_phase.and hu.eventually_phase).mono fun _ hx => hx.1.comp hx.2)

lemma deriv_phaseD_ray :
    HasDerivAt (phaseD (ray g) s e)
      ((fderiv ℝ (fun y => field g (t, y)) (ray g s e t)).comp (phaseD (ray g) s e t)) t :=
  deriv_phaseD h.cd1 (cd1_field h.finish)
    (h.eventually_end_phase.mono fun _ hy => hy.deriv)

lemma fderiv_ray (ds : ℝ) (de : Phase) (dt : ℝ) :
    fderiv ℝ (inputs (ray g)) (s, e, t) (ds, de, dt) =
      phaseD (ray g) s e t (de - ds • field g (s, e)) +
        dt • field g (t, ray g s e t) := by
  have hl := lives_refl h.start
  exact fderiv_inputs h.cd1 (ray_self ..) (by simpa using hl.deriv) h.deriv
    (hl.eventually_end.mono fun _ hr => hr.comp h) ds de dt

lemma taut_ray (v : Phase) :
    taut (ray g s e t) (phaseD (ray g) s e t v) = taut e v := by
  obtain ⟨c, rfl, hc⟩ := exists_curve e v
  have hd := (phaseD_deriv h.cd1).comp_hasDerivAt 0 hc
  have hi := h.contact_curve (hasDerivAt_const _ _) hc (hasDerivAt_const _ _)
    ((hasDerivAt_const 0 t).tx hd.fst)
  simp only [cov, dot_tx_zero, sp_wav] at hi
  exact hi

lemma symplectic (v w : Phase) :
    dtaut (phaseD (ray g) s e t v) (phaseD (ray g) s e t w) = dtaut v w :=
  dtaut_of_taut (cd_phase h.cd1) (h.eventually_phase.mono fun _ hy => hy.taut_ray) v w

end Lives

lemma phaseD_self (g : Met) (s : ℝ) (e : Phase) :
    phaseD (ray g) s e s = .id ℝ Phase := by simp [phaseD]

lemma phaseD_shift (a : ℝ) (g : Met) (s : ℝ) (e : Phase) (t : ℝ) :
    phaseD (ray (shift a g)) s e t = phaseD (ray g) (s + a) e (t + a) := by
  simp only [phaseD, ray_shift]

/-! ## Homogeneity -/

open ContinuousLinearMap

def rescaleL (r : ℝ) : Phase →L[ℝ] Phase :=
  (fst ℝ _ _).prod (r • snd ℝ _ _)

lemma rescaleL_apply (r : ℝ) (v : Phase) : rescaleL r v = rescale r v := rfl

/-- Infinitesimal momentum rescaling. -/
def radial (e : Phase) : Phase := (0, e.2)

lemma deriv_rescale (e : Phase) (r : ℝ) :
    HasDerivAt (fun r => rescale r e) (radial e) r :=
  (hasDerivAt_const r e.1).prodMk
    (((hasDerivAt_id' r).smul_const e.2).congr_deriv (one_smul ℝ _))

lemma fderiv_radial {f : Phase → Phase} (hd : DifferentiableAt ℝ f e)
    (he : ∀ r : ℝ, 0 < r → f (rescale r e) = rescale r (f e)) :
    fderiv ℝ f e (radial e) = radial (f e) := by
  have h := hd.hasFDerivAt
  have hd' : HasFDerivAt f (fderiv ℝ f e) (rescale 1 e) := by rwa [rescale_one]
  exact (hd'.comp_hasDerivAt 1 (deriv_rescale e 1)).unique
    ((deriv_rescale _ _).congr_of_eventuallyEq
      ((eventually_gt_nhds zero_lt_one).mono fun r => he r))

lemma Lives.phaseD_radial (h : Lives g s e t) :
    phaseD (ray g) s e t (radial e) = radial (ray g s e t) :=
  fderiv_radial (phaseD_deriv h.cd1).differentiableAt fun _ => ray_rescale

lemma square {B C D : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    {f : A → B} {g : B → D} {h : A → C} {i : C → D}
    {f' : A →L[ℝ] B} {g' : B →L[ℝ] D} {h' : A →L[ℝ] C} {i' : C →L[ℝ] D}
    (hf : HasFDerivAt f f' a) (hg : HasFDerivAt g g' (f a))
    (hh : HasFDerivAt h h' a) (hi : HasFDerivAt i i' (h a))
    (he : ∀ᶠ x in 𝓝 a, g (f x) = i (h x)) (v : A) :
    g' (f' v) = i' (h' v) :=
  DFunLike.congr_fun ((hg.comp a hf).unique ((hi.comp a hh).congr_of_eventuallyEq he)) v

lemma Lives.phaseD_rescale (h : Lives g s e t) {r : ℝ} (hr : 0 < r) (v : Phase) :
    phaseD (ray g) s (rescale r e) t (rescale r v) = rescale r (phaseD (ray g) s e t v) :=
  square (rescaleL r).hasFDerivAt (phaseD_deriv ((lives_rescale hr).mpr h).cd1)
    (phaseD_deriv h.cd1) (rescaleL r).hasFDerivAt
    (Eventually.of_forall fun _ => ray_rescale hr) v

lemma diff_normed (he : e.2 ≠ 0) : DifferentiableAt ℝ normed e :=
  (cd_normed (n := 1) he).differentiableAt (by simp)

lemma fderiv_normed (he : e.2 ≠ 0) (v : Phase) :
    fderiv ℝ normed e v = (v.1, fderiv ℝ dir e.2 v.2) :=
  DFunLike.congr_fun (hasFDerivAt_fst.prodMk
    ((differentiableAt_dir he).hasFDerivAt.comp e hasFDerivAt_snd)).fderiv v

lemma fderiv_normed_rescale (he : e.2 ≠ 0) {r : ℝ} (hr : 0 < r) (v : Phase) :
    fderiv ℝ normed (rescale r e) (rescale r v) = fderiv ℝ normed e v :=
  square (rescaleL r).hasFDerivAt
    (diff_normed (e := rescale r e) (smul_ne_zero hr.ne' he)).hasFDerivAt
    (diff_normed he).hasFDerivAt (hasFDerivAt_id _)
    (Eventually.of_forall fun _ => normed_rescale hr _) v

lemma fderiv_normed_radial (he : e.2 ≠ 0) :
    fderiv ℝ normed e (radial e) = 0 := by
  have hd : HasFDerivAt normed (fderiv ℝ normed e) (rescale 1 e) := by
    rw [rescale_one]; exact (diff_normed he).hasFDerivAt
  exact (hd.comp_hasDerivAt 1 (f := fun r => rescale r e) (deriv_rescale e 1)).unique
    ((hasDerivAt_const 1 (normed e)).congr_of_eventuallyEq
      ((eventually_gt_nhds zero_lt_one).mono fun _ hr => normed_rescale hr e))

lemma fderiv_normed_dot (he : e.2 ≠ 0) (v : Phase) :
    (normed e).2 ⬝ᵥ (fderiv ℝ normed e v).2 = 0 := by
  rw [normed_snd, fderiv_normed he]
  simp [fderiv_dir he, dotProduct_smul, dotProduct_sub, rad_eq_one.mp (rad_dir he)]

lemma fderiv_normed_unit (he : rad e.2 = 1) (v : Phase) :
    fderiv ℝ normed e v = v - (e.2 ⬝ᵥ v.2) • radial e := by
  have hn := rad_pos_iff.mp (he ▸ one_pos : 0 < rad e.2)
  rw [fderiv_normed hn, fderiv_dir hn, dir_eq he, he, inv_one, one_smul]
  exact Prod.ext (by simp [radial]) rfl

lemma fderiv_normed_fix (he : rad e.2 = 1) {v : Phase} (hv : e.2 ⬝ᵥ v.2 = 0) :
    fderiv ℝ normed e v = v := by rw [fderiv_normed_unit he, hv, zero_smul, sub_zero]

lemma taut_normed (he : e.2 ≠ 0) (v : Phase) :
    taut (normed e) (fderiv ℝ normed e v) = (rad e.2)⁻¹ * taut e v := by
  rw [taut, normed_snd, dir, fderiv_normed he, smul_dotProduct]
  rfl

/-! ## Projective flow -/

def pField (g : Met) (q : ℝ × Phase) : Phase :=
  fderiv ℝ normed q.2 (field g q)

lemma pField_rescale (he : e.2 ≠ 0) {r : ℝ} (hr : 0 < r) :
    pField g (s, rescale r e) = pField g (s, e) := by
  unfold pField
  rw [field_rescale hr]
  exact fderiv_normed_rescale he hr _

lemma pField_normed (he : e.2 ≠ 0) :
    pField g (s, normed e) = pField g (s, e) := by
  obtain ⟨_, hr, hh⟩ := exists_rescale e
  rw [hh, pField_rescale he hr]

lemma pField_fst (he : e.2 ≠ 0) :
    (pField g (s, e)).1 = vel (g (tx s e.1)) e.2 := by
  simp only [pField, fderiv_normed he]; rfl

lemma cd1_pField {q : ℝ × Phase} (hq : q ∈ domain g) :
    ContDiffAt ℝ 1 (pField g) q := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ normed) q.2 :=
    (cd_normed hq.2).fderiv_right le_rfl
  exact (hd.comp q contDiffAt_snd).clm_apply (cd1_field hq)

lemma phaseD_p_self (g : Met) (s : ℝ) (e : Phase) :
    phaseD (pRay g) s e s = fderiv ℝ normed e := by simp only [phaseD, pRay_self]

lemma phaseD_p_shift (a : ℝ) (g : Met) (s : ℝ) (e : Phase) (t : ℝ) :
    phaseD (pRay (shift a g)) s e t = phaseD (pRay g) (s+a) e (t+a) := by
  simp only [phaseD, pRay_shift]

namespace Lives

variable (h : Lives g s e t)
include h

lemma p_cd (hc : ContDiffAt ℝ k (inputs (ray g)) (s, e, t)) :
    ContDiffAt ℝ k (inputs (pRay g)) (s, e, t) := by
  have hd := cdComp hc (cd_normed h.finish.2)
  exact hd

lemma p_cd1 : ContDiffAt ℝ 1 (inputs (pRay g)) (s, e, t) :=
  h.p_cd h.cd1

lemma mult_cd (hc : ContDiffAt ℝ k (inputs (ray g)) (s, e, t)) :
    ContDiffAt ℝ k (inputs (mult g)) (s, e, t) := by
  have hd := cdComp hc.snd (contDiffAt_rad h.finish.2)
  have hn := (contDiffAt_rad (k := k) h.start.2).comp (s, e, t)
    (f := fun y => y.2.1.2) contDiffAt_snd.fst.snd
  exact hn.div hd h.rad_pos.ne'

lemma mult_cd1 : ContDiffAt ℝ 1 (inputs (mult g)) (s, e, t) :=
  h.mult_cd h.cd1

lemma p_deriv : HasDerivAt (pRay g s e) (pField g (t, pRay g s e t)) t := by
  rw [show pRay g s e t = normed (ray g s e t) from rfl, pField_normed h.finish.2]
  exact (diff_normed h.finish.2).hasFDerivAt.comp_hasDerivAt t (f := ray g s e) h.deriv

lemma p_phaseD_eq :
    phaseD (pRay g) s e t = (fderiv ℝ normed (ray g s e t)).comp (phaseD (ray g) s e t) :=
  ((diff_normed h.finish.2).hasFDerivAt.comp e (f := fun x => ray g s x t)
    (phaseD_deriv h.cd1)).fderiv

lemma p_phaseD_fst (v : Phase) :
    (phaseD (pRay g) s e t v).1 = (phaseD (ray g) s e t v).1 := by
  rw [h.p_phaseD_eq, comp_apply, fderiv_normed h.finish.2]

lemma p_phaseD_dot (v : Phase) :
    (pRay g s e t).2 ⬝ᵥ (phaseD (pRay g) s e t v).2 = 0 := by
  rw [h.p_phaseD_eq]
  exact fderiv_normed_dot h.finish.2 _

lemma p_phaseD_radial : phaseD (pRay g) s e t (radial e) = 0 := by
  rw [h.p_phaseD_eq, comp_apply, h.phaseD_radial, fderiv_normed_radial h.finish.2]

lemma p_phaseD_rescale {r : ℝ} (hr : 0 < r) (v : Phase) :
    phaseD (pRay g) s (rescale r e) t (rescale r v) = phaseD (pRay g) s e t v :=
  square (rescaleL r).hasFDerivAt (phaseD_deriv ((lives_rescale hr).mpr h).p_cd1)
    (phaseD_deriv h.p_cd1) (hasFDerivAt_id _)
    (Eventually.of_forall fun _ => pRay_rescale hr) v

lemma p_comp_phaseD (hu : Lives g s e u) :
    (phaseD (pRay g) t (pRay g s e t) u).comp (phaseD (pRay g) s e t) =
      phaseD (pRay g) s e u :=
  phaseD_comp h.p_cd1 (h.p_iff.mpr hu).p_cd1
    ((h.eventually_phase.and hu.eventually_phase).mono fun _ hx => hx.1.p_comp hx.2)

lemma p_back_phaseD :
    (phaseD (pRay g) t (pRay g s e t) s).comp (phaseD (pRay g) s e t) =
      fderiv ℝ normed e := by rw [h.p_comp_phaseD (lives_refl h.start), phaseD_p_self]

lemma deriv_phaseD_pRay :
    HasDerivAt (phaseD (pRay g) s e)
      ((fderiv ℝ (fun y => pField g (t, y)) (pRay g s e t)).comp (phaseD (pRay g) s e t)) t :=
  deriv_phaseD h.p_cd1 (cd1_pField h.p_finish)
    (h.eventually_end_phase.mono fun _ hy => hy.p_deriv)

lemma fderiv_pRay (ds : ℝ) (de : Phase) (dt : ℝ) :
    fderiv ℝ (inputs (pRay g)) (s, e, t) (ds, de, dt) =
      phaseD (pRay g) s e t (de - ds • field g (s, e)) +
        dt • pField g (t, pRay g s e t) := by
  have hl := lives_refl h.start
  refine fderiv_inputs h.p_cd1 (ray_self ..) (by simpa using hl.deriv) h.p_deriv ?_ ds de dt
  exact hl.eventually_end.mono fun _ hr => congrArg normed (hr.comp h)

lemma taut_pRay (v : Phase) :
    taut (pRay g s e t) (phaseD (pRay g) s e t v) =
      (rad (ray g s e t).2)⁻¹ * taut e v := by
  rw [h.p_phaseD_eq, comp_apply, show pRay g s e t = normed (ray g s e t) from rfl,
    taut_normed h.finish.2, h.taut_ray]

lemma taut_pRay_unit (he : rad e.2 = 1) (v : Phase) :
    taut (pRay g s e t) (phaseD (pRay g) s e t v) = mult g s e t * taut e v := by
  rw [h.taut_pRay, mult, he, one_div]

lemma dtaut_pRay {v w : Phase} (hv : taut e v = 0) (hw : taut e w = 0) :
    dtaut (phaseD (pRay g) s e t v) (phaseD (pRay g) s e t w) =
      (rad (ray g s e t).2)⁻¹ * dtaut v w := by
  have hd := (cdComp (cd_phase h.cd1).snd (contDiffAt_rad h.finish.2)).inv h.rad_pos.ne'
  have he := dtaut_of_contact (cd_phase h.p_cd1) (hd.differentiableAt (by simp))
    (h.eventually_phase.mono fun _ hx => hx.taut_pRay) v w
  simpa only [hv, hw, mul_zero, add_zero, sub_zero] using! he

lemma dtaut_pRay_unit (he : rad e.2 = 1) {v w : Phase}
    (hv : taut e v = 0) (hw : taut e w = 0) :
    dtaut (phaseD (pRay g) s e t v) (phaseD (pRay g) s e t w) =
      mult g s e t * dtaut v w := by
  rw [h.dtaut_pRay hv hw, mult, he, one_div]

end Lives

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar
