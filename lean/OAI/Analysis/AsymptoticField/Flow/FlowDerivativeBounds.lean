module

public import OAI.Analysis.AsymptoticField.Flow.Regularity
public import OAI.Analysis.AsymptoticField.DirectionalJets
public import OAI.Analysis.AsymptoticField.Chain
import OAI.Analysis.AsymptoticField.JetScale
import OAI.Analysis.AsymptoticField.Derivative
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Quantitative bounds for Col flows

We propagate on a rectangle: interval × open parameter domain.
Propagation of parameter jets uses stability of the linearized field
along one trajectory, plus forcing bounds in suitable scales:
the parameter derivative of the field, and all mixed derivatives of
parameters and state of total order at least two, should be small enough
to absorb duration and linear amplification.

At the endpoint we can upgrade to joint jets locally.
We also state the specialization to `cflow` on an open time interval.
Proof of the propagation statement by induction on the number of
directions. To upgrade to joint jets we reuse propagation on dummy time,
advancing the endpoint time linearly. At the central parameter no time
passes and stability is trivial.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

public section
namespace Flow

open Set Function Metric Filter
open scoped Topology FastCol

section
variable [Scale] {P X : Type} {P₀ X₀ : ℕ → Type}
  [Model P P₀] [Model X X₀]
  [NormedAddCommGroup P] [NormedSpace 𝓡 P] [ModelVectorSpace P P₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]
  {a b : 𝓡} {S D : Set P} {p : P} {y F : 𝓡 → P → X}

/-- Differentiating an ODE by parameters (the velocity `F` may be the field
already composed with the solution). The speed identity remains valid for
all parameter derivatives of position and velocity; we also get NI.
Only need joint regularity of the position. -/
theorem cds_traj (hy : RegularOn (uncurry y) (uIcc a b ×ˢ S))
    (hd : ∀ q ∈ S, ∀ t ∈ uIcc a b, HasDerivWithinAt (fun s => y s q) (F t q) (uIcc a b) t)
    (hs : IsOpen S) (hp : p ∈ S) (ds : List P) :
    NearlyInternalOn (fun t => cds univ ds (y t) p) (uIcc a b) ∧
    NearlyInternalOn (fun t => cds univ ds (F t) p) (uIcc a b) ∧
    ∀ t ∈ uIcc a b,
      HasDerivWithinAt (fun s => cds univ ds (y s) p) (cds univ ds (F t) p) (uIcc a b) t := by
  by_cases h : a = b
  · subst b
    exact ⟨(cTraj_self (v := fun _ x => x)).ni, (cTraj_self (v := fun _ x => x)).ni,
      (cTraj_self (v := fun t _ => cds univ ds (F t) p)).deriv⟩
  let T := uIcc a b ×ˢ S
  have hi := col_uniqueDiffOn_uIcc h
  have hu : UniqueDiffOn 𝓡 T := hi.prod hs.uniqueDiffOn
  have time {g : 𝓡 × P → X} (hg : RegularOn g T) {q} (hq : q ∈ S) {t} (ht : t ∈ uIcc a b) :
      HasDerivWithinAt (fun s => g (s, q)) (dirDerivWithin T (1, 0) g (t, q)) (uIcc a b) t :=
    dirDerivWithin_along (hg.diff _ ⟨ht, hq⟩)
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t q)).hasDerivWithinAt (fun _ hz => ⟨hz, hq⟩)
  let ws := ds.map (fun d => ((0 : 𝓡), d))
  let g := cds T ws (uncurry y)
  have hg : RegularOn g T := hy.cds hu ws
  have hn {t} (ht : t ∈ uIcc a b) : ∀ᶠ q in 𝓝 p, (t, q) ∈ T :=
    (hs.eventually_mem hp).mono fun _ hq => ⟨ht, hq⟩
  have e {t} (ht : t ∈ uIcc a b) : cds univ ds (y t) p = g (t, p) :=
    hy.cds_right hu (hn ht) ds
  have e' {t} (ht : t ∈ uIcc a b) : cds univ ds (F t) p = dirDerivWithin T (1, 0) g (t, p) := by
    have he : F t =ᶠ[𝓝 p] fun q => dirDerivWithin T (1, 0) (uncurry y) (t, q) :=
      (hs.eventually_mem hp).mono fun q hq =>
        (hi _ ht).eq_deriv _ (hd q hq t ht) (time hy hq ht)
    rw [cds_congr_nhds he, (hy.cd hu (1, 0)).cds_right hu (hn ht)]
    have hc : (t, p) ∈ closure (interior T) := by
      unfold T
      rw [interior_prod_eq, hs.interior_eq, closure_prod_eq]
      refine ⟨?_, subset_closure hp⟩
      rw [uIcc, interior_Icc]
      change t ∈ closure (uIoo a b)
      rwa [closure_uIoo h]
    have hp' := hy.cds_perm hu ⟨ht, hp⟩ hc (List.perm_append_comm (l₁ := ws) (l₂ := [(1, 0)]))
    rw [cds_append, cds_append, cds_singleton, cds_singleton] at hp'
    exact hp'
  have ni {f : 𝓡 × P → X} (hf : RegularOn f T) : NearlyInternalOn (fun t => f (t, p)) (uIcc a b) :=
    hf.ni.comp (f := fun t => (t, p)) (by fun_prop) fun _ ht => ⟨ht, hp⟩
  refine ⟨(ni hg).congr (fun _ ht => e ht),
    (ni (hg.cd hu (1, 0))).congr (fun _ ht => e' ht), fun t ht => ?_⟩
  rw [e' ht]
  exact (time hg hp ht).congr (fun _ hs => e hs) (e ht)

/-- Jet propagation from a forced linear estimate on one reference trajectory. -/
theorem traj_jetNorm {B B₀ A : Set X} {v : 𝓡 → P → X → X}
    (hs : IsOpen S) (hp : p ∈ S)
    (hy : RegularOn (uncurry y) (uIcc a b ×ˢ S))
    (hd : ∀ q ∈ S, ∀ t ∈ uIcc a b,
      HasDerivWithinAt (fun s => y s q) (v t q (y t q)) (uIcc a b) t)
    (hv : ∀ t ∈ uIcc a b, RegularAt (uncurry (v t)) (p, y t p))
    (hi : PositiveOrderJetBound D (y a) p B₀)
    (hd0 : 0 ∈ D) (ha0 : 0 ∈ A) (ha : ∀ x ∈ A, ∀ z ∈ A, x + z ∈ A)
    (h1 : ∀ t ∈ uIcc a b, ∀ d ∈ D, dirDerivWithin univ (d, 0) (uncurry (v t)) (p, y t p) ∈ A)
    (h2 : ∀ t ∈ uIcc a b, ∀ ds, (∀ d ∈ ds, d ∈ D ×ˢ B) → 2 ≤ ds.length →
      cds univ ds (uncurry (v t)) (p, y t p) ∈ A)
    (hlin : ∀ z z' : 𝓡 → X, NearlyInternalOn z (uIcc a b) → NearlyInternalOn z' (uIcc a b) →
      (∀ t ∈ uIcc a b, HasDerivWithinAt z (z' t) (uIcc a b) t) → z a ∈ B₀ →
      (∀ t ∈ uIcc a b, z' t - fderiv 𝓡 (v t p) (y t p) (z t) ∈ A) →
      ∀ t ∈ uIcc a b, z t ∈ B) :
    ∀ t ∈ uIcc a b, PositiveOrderJetBound D (y t) p B := by
  have reg t (ht : t ∈ uIcc a b) : RegularAt (y t) p :=
    (hy.comp (f := fun q => (t, q)) (S := S) (by fun_prop) (fun _ h => ⟨ht, h⟩)).regAt
      (hs.mem_nhds hp)
  have j : PositiveOrderJetBound D (fun q => q) p D := .refl _ hd0
  refine fun t ht => ⟨reg t ht, fun ds hds hn => ?_⟩
  induction ds using (measure List.length).wf.induction generalizing t with
  | h ds ih =>
    have hc := cds_traj hy (F := fun s q => v s q (y s q)) hd hs hp ds
    refine hlin _ _ hc.1 hc.2.1 hc.2.2 (hi.maps ds hds hn) ?_ t ht
    intro s hst
    -- Remove the entire derivative-order linear term first.
    have h := cds_comp_sub_mem (j.reg.prod (reg s hst)) (hv s hst)
      (Q := D ×ˢ B) ha0 ha ds hds hn
      (fun es he ne hlt => by
        rw [j.reg.cdr.cds_prod (reg s hst).cdr]
        exact ⟨j.maps es he ne, ih es hlt s hst he ne⟩)
      (fun es he hge _ => h2 s hst es he hge)
    -- We need its parameter-direction part as well for the forcing bound.
    let d := cds univ ds (fun q => q) p
    let z := cds univ ds (y s) p
    have pair : (d, z) = (0, z) + (d, 0) := Prod.ext (zero_add _).symm (add_zero _).symm
    rw [j.reg.cdr.cds_prod (reg s hst).cdr, pair, dirDerivWithin_add_dir,
      ← (hv s hst).dirDerivWithin_right, dirDerivWithin_univ, ← sub_sub] at h
    have hh := ha _ h _ (h1 s hst d (j.maps ds hds hn))
    rw [sub_add_cancel] at hh
    exact hh

end

namespace CFlowJetTheory

variable [Scale] {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]
  {P : Type} {P₀ : ℕ → Type} [Model P P₀]
  [NormedAddCommGroup P] [NormedSpace 𝓡 P] [ModelVectorSpace P P₀]

/-- Jet propagation: norm-budget specialization with a linear stability bound. -/
theorem propagate {y : 𝓡 → P → X} {v : 𝓡 → P × X → X}
    {a b : 𝓡} {S : Set P} {p : P}
    (hs : IsOpen S) (hp : p ∈ S)
    (hy : RegularOn (uncurry y) (uIcc a b ×ˢ S))
    (hd : ∀ q ∈ S, ∀ t ∈ uIcc a b,
      HasDerivWithinAt (fun s => y s q) (v t (q, y t q)) (uIcc a b) t)
    {D : Set P} (hD : 0 ∈ D) {B₀ B A M : ℝ} (hA : 0 ≤ A)
    (stable : LinStable (clin (fun t x => v t (p, x)) (fun t => y t p)) a b M)
    (initial : PositiveOrderJetBound D (y a) p (closedBall 0 B₀))
    (hv : ∀ t ∈ uIcc a b, RegularAt (v t) (p, y t p))
    (low : ∀ t ∈ uIcc a b, ∀ d ∈ D,
      ‖dirDerivWithin univ (d, 0) (v t) (p, y t p)‖ ≤ A)
    (high : ∀ t ∈ uIcc a b, ∀ ds : List (P × X), 2 ≤ ds.length →
      (∀ d ∈ ds, d ∈ D ×ˢ closedBall 0 B) →
      ‖cds univ ds (v t) (p, y t p)‖ ≤ A)
    (cost₀ : M * B₀ ≤ B) (cost : ‖b - a‖ * M * A ≤ B) :
    PositiveOrderJetBound D (y b) p (closedBall 0 B) := by
  have : IsUltrametricDist X := ModelVectorSpace.ultraDist
  refine traj_jetNorm (v := fun t q x => v t (q, x)) (A := {x | ‖x‖ ≤ A})
    hs hp hy hd hv initial hD (by simpa using hA)
    (fun _ hx _ hz => um_add hx hz)
    low (fun t ht ds hd hl => high t ht ds hl hd) ?_ b right_mem_uIcc
  intro z z' ni _ hd h₀ he t ht
  rw [mem_closedBall_zero_iff] at h₀ ⊢
  have left := uIcc_subset_uIcc_left ht
  refine ((stable.left ht).forced_bound
    (f := fun r => z' r - clin (fun s x => v s (p, x)) (fun s => y s p) r (z r))
    (ni.mono left) ?_ (fun r hr => he _ (left hr))).trans ?_
  · intro r hr
    rw [add_sub_cancel]
    exact (hd _ (left hr)).mono left
  · have span := col_span left
    apply max_le
    · exact (mul_le_mul_of_nonneg_left h₀ stable.nonneg).trans cost₀
    · rw [mul_assoc] at cost
      exact (mul_le_mul_of_nonneg_right span (mul_nonneg stable.nonneg hA)).trans cost

private theorem stretch {v : 𝓡 → P × X → X}
    {D : Set P} (hD : 0 ∈ D) {p : P} {b : 𝓡} {x : X}
    {B F T : ℝ} (hB : 0 ≤ B) (hT : 0 ≤ T)
    (field : JetBound (closedBall 0 T ×ˢ D ×ˢ closedBall 0 B)
      (uncurry v) (b, p, x) F) {s : 𝓡} (hs : ‖s‖ ≤ 1) :
    JetBound ((closedBall 0 T ×ˢ D) ×ˢ closedBall 0 B)
      (fun q => (q.1.1 - b) • v (b + s * (q.1.1 - b)) (q.1.2, q.2))
      ((b, p), x) (T * F) := by
  let S := ((closedBall (0 : 𝓡) T ×ˢ D) ×ˢ closedBall (0 : X) B)
  have hS : 0 ∈ S := ⟨⟨mem_closedBall_self hT, hD⟩, mem_closedBall_self hB⟩
  have m := PositiveOrderJetBound.refl ((b, p), x) hS
  have jt : JetBound S (fun q => q.1.1 - b) ((b, p), x) T :=
    ((m.fst.fst.sub_const b).mono (fun _ => mem_closedBall_zero_iff.mp)).cjet (by simpa)
  have k := ((JetBound.const s).mono hs).mul_one_left jt
  have km := k.map.mono (fun _ => mem_closedBall_zero_iff.mpr)
  refine jt.smul (JetBound.comp (g := uncurry v) ?_
    ((km.const_add b).prod (m.fst.snd.prod m.snd)))
  simpa using field

/-- Recovering joint jets at a point from parameter jets there.
No duration or linear stability hypothesis needed for this local upgrade. -/
theorem joint {y : 𝓡 → P → X} {v : 𝓡 → P × X → X} {U : Set (𝓡 × P)}
    (hU : IsOpen U) (hy : RegularOn (uncurry y) U)
    (eqn : ∀ t q, (t, q) ∈ U →
      HasDerivAt (fun s => y s q) (v t (q, y t q)) t)
    {D : Set P} (hD : 0 ∈ D) {p : P}
    {b : 𝓡} (hp : (b, p) ∈ U)
    {B F T : ℝ} (hB : 0 ≤ B) (hT : 0 ≤ T)
    (slice : PositiveOrderJetBound D (y b) p (closedBall 0 B))
    (field : JetBound (closedBall 0 T ×ˢ D ×ˢ closedBall 0 B)
      (uncurry v) (b, p, y b p) F)
    (cost : T * F ≤ B) :
    PositiveOrderJetBound (closedBall 0 T ×ˢ D) (uncurry y) (b, p) (closedBall 0 B) := by
  have : IsUltrametricDist X := ModelVectorSpace.ultraDist
  let z (r : 𝓡 × 𝓡 × P) := (b + r.1 * (r.2.1 - b), r.2.2)
  let Y (s : 𝓡) (q : 𝓡 × P) := uncurry y (z (s, q))
  let V (s : 𝓡) (q : (𝓡 × P) × X) :=
    (q.1.1 - b) • v (b + s * (q.1.1 - b)) (q.1.2, q.2)
  have hr : RegularOn (uncurry Y) (z ⁻¹' U) :=
    hy.comp (f := z) (by unfold z; fun_prop) fun _ h => h
  let D' := closedBall (0 : 𝓡) T ×ˢ D
  have hD' : 0 ∈ D' := ⟨mem_closedBall_self hT, hD⟩
  obtain ⟨ε, hε, sub⟩ := Metric.isOpen_iff.mp hU _ hp
  have near : uIcc (0 : 𝓡) 1 ×ˢ ball (b, p) ε ⊆ z ⁻¹' U := by
    rintro ⟨s, q⟩ ⟨hs, hq⟩
    apply sub
    rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm_sub] at hq ⊢
    refine ⟨?_, hq.2⟩
    change ‖b + s * (q.1 - b) - b‖ < ε
    rw [add_sub_cancel_left, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      ((dc_norm_step hs).trans_eq norm_one)).trans_lt hq.1
  have hv (s) (hs : s ∈ uIcc (0 : 𝓡) 1) :
      JetBound (D' ×ˢ closedBall 0 B) (V s) ((b, p), Y s (b, p)) (T * F) := by
    rw [show Y s (b, p) = y b p by simp [Y, z]]
    exact stretch hD hB hT field ((dc_norm_step hs).trans_eq norm_one)
  rw [show uncurry y = Y 1 from funext fun q => by simp [Y, z, uncurry]]
  refine propagate (B₀ := B) (M := 1) (v := V)
    isOpen_ball (mem_ball_self hε) (hr.mono near) ?_ hD'
    (mul_nonneg hT field.nonneg)
    ?_ ?_ (fun s hs => (hv s hs).reg) ?_
    (fun s hs ds _ hd => (hv s hs).bound ds hd) (by simp) (by simpa)
  · intro q hq s hs
    let t (r : 𝓡) := b + r * (q.1 - b)
    have dy := eqn (t s) q.2 (near (a := (s, q)) ⟨hs, hq⟩)
    have dt : HasDerivAt t (q.1 - b) s := dc_affine ..
    exact (dy.scomp s dt).hasDerivWithinAt
  · have e : (fun s x => V s ((b, p), x)) = fun _ _ => 0 := by simp [V]
    rw [e]
    exact linStable_zero.congr (fun _ _ => funext fun _ => by simp [clin])
  · rw [show Y 0 = (fun q => y b q.2) from funext fun q => by simp [Y, z]]
    refine PositiveOrderJetBound.comp (f := Prod.snd) slice
      (PositiveOrderJetBound.refl _ hD').snd ?_
    intro x hx x' hx'
    rw [mem_closedBall_zero_iff] at hx hx' ⊢
    exact um_add hx hx'
  · intro s hs d hd
    exact ((hv s hs).cd (v := (d, 0)) ⟨hd, mem_closedBall_self hB⟩).norm

omit [ModelVectorSpace X X₀] [ModelVectorSpace P P₀] in
private theorem proj {p : P} {x : X} {v : X → X} (hv : RegularAt v x)
    (ds : List (P × X)) :
    cds univ ds (fun q => v q.2) (p, x) =
      cds univ (ds.map Prod.snd) v x :=
  hv.cds_comp_const_fderiv (f := Prod.snd) (x := (p, x)) (.snd ..)
    (fun _ => hasFDerivAt_snd) ds

private theorem stable_data {v : 𝓡 → X → X} {a b : 𝓡}
    (hv : RegularOn (uncurry v) (uIcc a b ×ˢ univ)) {y} (hy : CTraj v y (uIcc a b))
    {M} (stable : LinStable (clin v y) a b M) :
    StableFlow v a b (y a) ∧ EqOn (fun t => cflow v a t (y a)) y (uIcc a b) :=
  have hs : StableFlow v a b (y a) := ⟨y, hy, rfl, M, stable⟩
  ⟨hs, ((hs.good hv).eq hy rfl).symm⟩

/-- Propagate spatial jets of the flow to the terminal time. Here F is a bound
on positive-order spatial derivatives of the field in directions of size S.
The gain is quadratic in B / S on the field jets of order ≥2; this gives
the indicated cost in the propagation step. -/
theorem spatial {v : 𝓡 → X → X} {a b : 𝓡}
    (hv : RegularOn (uncurry v) (uIcc a b ×ˢ univ)) {y} (hy : CTraj v y (uIcc a b))
    {M} (stable : LinStable (clin v y) a b M)
    {R B S F : ℝ} (hR : 0 ≤ R) (hB : 0 < B) (hS : B ≤ S)
    (field : ∀ t ∈ uIcc a b, PositiveOrderJetBound (closedBall 0 S) (v t) (y t) (closedBall 0 F))
    (small : M * R ≤ B)
    (cost : ‖b - a‖ * M * F * B ≤ S ^ 2) :
    PositiveOrderJetBound (closedBall 0 R) (cflow v a b) (y a) (closedBall 0 B) := by
  -- The solution family over the open set of stable seeds
  let U := (fun x => (a, b, x)) ⁻¹' stableDom v (uIcc a b)
  have f := RegOn.flowRegularity hv ordConnected_uIcc
  have o : IsOpen U := isOpen_iff_mem_nhds.mpr fun x hx =>
    ((tendsto_nhdsWithin_iff (s := uIcc a b ×ˢ uIcc a b ×ˢ univ)).mpr
      ⟨tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id),
        .of_forall fun _ => ⟨left_mem_uIcc, right_mem_uIcc, trivial⟩⟩).eventually
      (f.nhds (a, b, x) hx)
  obtain ⟨hs, ee⟩ := stable_data hv hy stable
  have mem : y a ∈ U := ⟨left_mem_uIcc, right_mem_uIcc, hs⟩
  have r : RegularOn (uncurry (cflow v a)) (uIcc a b ×ˢ U) :=
    f.reg.comp ((RegularOn.const a).prod RegularOn.id)
      (fun _ h => ⟨left_mem_uIcc, h.1, h.2.2.2.left h.1⟩)

  have hpos := hB.trans_le hS
  have ff : 0 ≤ F := Metric.nonempty_closedBall.mp
    ⟨_, (field b right_mem_uIcc).maps [0]
      (List.forall_mem_singleton.mpr (mem_closedBall_self hpos.le)) (by simp)⟩
  have e : ∀ ⦃t⦄, t ∈ uIcc a b → cflow v a t (y a) = y t := ee
  refine propagate (v := fun t q => v t q.2) (A := (B / S) ^ 2 * F)
    o mem r (fun _ hx => (hx.2.2.good hv).traj.deriv)
    (mem_closedBall_self hR) (by positivity)
    (stable.clin_congr ee) ?_ ?_ ?_ ?_ small ?_
  · rw [show cflow v a a = (fun x => x) from funext fun _ => cflow_self]
    exact .id_closedBall _ hR
  · intro t ht
    rw [e ht]
    exact (field t ht).reg.comp (f := Prod.snd) RegularAt.id.snd
  · intro t ht x _
    rw [e ht, ← cds_singleton, proj (field t ht).reg [(x, 0)]]
    simpa [cds_singleton, dirDerivWithin] using (by positivity : 0 ≤ (B / S) ^ 2 * F)
  · intro t ht ds hl hd
    rw [e ht, proj (field t ht).reg]
    have ft := field t ht
    rw [← um_box_eq, ← um_box_eq] at ft
    have len : 2 ≤ (ds.map Prod.snd).length := by simpa
    refine ft.shrink_pow (by positivity) ((div_le_one hpos).mpr hS) _ ?_
      (List.ne_nil_of_length_pos (by omega)) 2 len
    intro _ hi
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hi
    rw [div_mul_cancel₀ _ hpos.ne']
    exact mem_closedBall_zero_iff.mp (hd _ hv).2
  · field_simp
    rwa [mul_right_comm _ B F]

/-- Joint jet of the flow on an open time interval. -/
theorem flow {I : Set 𝓡} (openI : IsOpen I) (ordI : I.OrdConnected)
    {v : 𝓡 → X → X} (hv : RegularOn (uncurry v) (I ×ˢ univ))
    {a b : 𝓡} (ha : a ∈ I) (hb : b ∈ I)
    {y : 𝓡 → X} (hy : CTraj v y (uIcc a b))
    {M : ℝ} (stable : LinStable (clin v y) a b M)
    {R B S F T : ℝ}
    (hR : 0 ≤ R) (hB : 0 < B) (hS : B ≤ S) (hT : 0 ≤ T)
    (field : ∀ t ∈ uIcc a b, JetBound (closedBall 0 S) (v t) (y t) F)
    (endfield : JetBound (closedBall 0 T ×ˢ closedBall 0 B)
      (uncurry v) (b, y b) F)
    (cost₀ : M * R ≤ B)
    (cost : ‖b - a‖ * M * F * B ≤ S ^ 2)
    (costT : T * F ≤ B) :
    PositiveOrderJetBound (closedBall 0 T ×ˢ closedBall 0 R)
      (uncurry (cflow v a)) (b, y a) (closedBall 0 B) := by
  have hv' := hv.mono (prod_mono (ordI.uIcc_subset ha hb) Subset.rfl)
  obtain ⟨hs, e⟩ := stable_data hv' hy stable
  have f := RegOn.flowRegularity hv ordI
  let U := Prod.mk a ⁻¹' stableDom v I
  have o : IsOpen U := (f.isOpen openI).preimage (continuous_const.prodMk continuous_id)
  have mem : (b, y a) ∈ U := ⟨ha, hb, hs⟩
  have r : RegularOn (uncurry (cflow v a)) U :=
    f.reg.comp ((RegularOn.const a).prod RegularOn.id) fun _ h => h
  let w := fun t (q : X × X) => v t q.2
  have ee : ∀ ⦃t⦄, t ∈ uIcc a b → cflow v a t (y a) = y t := e
  refine joint (v := w) o r (fun _ _ => f.speed openI)
    (mem_closedBall_self hR) mem hB.le hT ?_ ?_ costT
  · exact spatial hv' hy stable hR hB hS (fun t ht =>
      (field t ht).map.mono fun _ h => mem_closedBall_zero_iff.mpr h) cost₀ cost
  · rw [ee right_mem_uIcc]
    let D := closedBall (0 : 𝓡) T ×ˢ closedBall (0 : X) R ×ˢ closedBall (0 : X) B
    have hD : 0 ∈ D :=
      ⟨mem_closedBall_self hT, mem_closedBall_self hR, mem_closedBall_self hB.le⟩
    have j := PositiveOrderJetBound.refl (b, y a, y b) hD
    exact JetBound.comp (f := fun q : 𝓡 × X × X => (q.1, q.2.2)) endfield (j.fst.prod j.snd.snd)

end CFlowJetTheory

end Flow

end

end OAI.Analysis.AsymptoticField
