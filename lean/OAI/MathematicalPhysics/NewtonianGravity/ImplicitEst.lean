module

public import OAI.MathematicalPhysics.NewtonianGravity.Estimates
public import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
import OAI.MathematicalPhysics.NewtonianGravity.CompDiff
import OAI.MathematicalPhysics.NewtonianGravity.ImplicitConv
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Implicit functions with estimates

Asymptotic implicit function theorem for `CEst`. Given an approximate solution at the
center and suitable conditioning of the vertical derivative, we get a solution branch
on a tube, with estimates and local uniqueness. The branch is selected with `rootNear`.

After a linear normalization in the target, the vertical derivative tends to the identity
on a tube. We apply the local implicit charts of `ImplicitConv` and bootstrap estimates
on the graph by implicit differentiation. For stability estimates, simply add a parameter
for the value in the target.
-/

public section

open Set Filter Metric Asymptotics
open scoped Topology OAI.MathematicalPhysics.NewtonianGravity.FastNormed

namespace OAI.MathematicalPhysics.NewtonianGravity

variable {E F G ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {k : ℕ} {l : Filter ι} {x : ι → E} {y : ι → F}
  {r w δ : ι → ℝ} {f : ι → E × F → G} {g : ι → E → F}

/-- Solution of an implicit system near an approximate root, with estimates. -/
structure ImplicitEst (k : ℕ) (l : Filter ι) (x : ι → E) (y : ι → F) (r : ι → ℝ)
    (f : ι → E × F → G) (g : ι → E → F) : Prop where
  mov : CMov k l x r g r
  center : (fun i => g i (x i) - y i) =o[l] r
  tendsto : Tendsto (fun z => (z.1, z.2, g z.1 z.2))
    (near l x r) (near l (fun i => (x i, y i)) r)
  solves : ∀ᶠ z in near l x r, f z.1 (z.2, g z.1 z.2) = 0
  unique : ∀ᶠ z in near l (fun i => (x i, y i)) r,
    f z.1 z.2 = 0 → z.2.2 = g z.1 z.2.1

/-! ### Graphs in tubes -/

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
private theorem proj_near :
    Tendsto (fun z => (z.1, z.2.1)) (near l (fun i => (x i, y i)) r) (near l x r) ∧
    Tendsto (fun z => (z.1, z.2.2)) (near l (fun i => (x i, y i)) r) (near l y r) :=
  tendsto_near_prod_iff.mp tendsto_id

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
private theorem graph_iff :
    Tendsto (fun z => (z.1, z.2, g z.1 z.2))
        (near l x r) (near l (fun i => (x i, y i)) r) ↔
      (fun z => g z.1 z.2 - y z.1) =o[near l x r] (fun z => r z.1) := by
  rw [tendsto_near_prod_iff]
  exact ⟨fun h => (tendsto_near_iff.mp h.2).2.2, fun h => ⟨tendsto_id,
    tendsto_near_iff.mpr ⟨tendsto_fst_near, near_pos, h⟩⟩⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
private theorem vertical_ball {P : ι × (E × F) → Prop}
    (h : ∀ᶠ z in near l (fun i => (x i, y i)) r, P z) :
    ∃ d > 0, ∀ᶠ z in near l x r, ∀ v ∈ closedBall (y z.1) (d * r z.1), P (z.1, z.2, v) := by
  obtain ⟨d, hd, hb⟩ := eventually_near.mp h
  refine ⟨_, half_pos hd, ?_⟩
  filter_upwards [tendsto_fst_near.eventually hb, near_ball hd, near_pos] with z hb hz hp v hv
  apply hb
  rw [← ball_prod_same]
  exact ⟨hz, closedBall_subset_ball (mul_lt_mul_of_pos_right (half_lt_self hd) hp) hv⟩

omit [NormedSpace ℝ G] in
private theorem mk_est (hm : CMov k l x r g r)
    (ht : Tendsto (fun z => (z.1, z.2, g z.1 z.2))
      (near l x r) (near l (fun i => (x i, y i)) r))
    (hs : ∀ᶠ z in near l x r, f z.1 (z.2, g z.1 z.2) = 0)
    (hu : ∀ᶠ z in near l (fun i => (x i, y i)) r, f z.1 z.2 = 0 → z.2.2 = g z.1 z.2.1) :
    ImplicitEst k l x y r f g :=
  ⟨hm, (graph_iff.mp ht).comp_tendsto (tendsto_center_near hm.pos), ht, hs, hu⟩

omit [NormedSpace ℝ G] in
private theorem change_g {p : ι → E → F} (h : ImplicitEst k l x y r f g)
    (he : ∀ᶠ z in near l x r, p z.1 z.2 = g z.1 z.2) :
    ImplicitEst k l x y r f p := by
  refine mk_est (h.mov.congr he) (h.tendsto.congr' (he.mono fun _ hi => by rw [← hi]))
    ((he.and h.solves).mono fun _ hi => by rw [hi.1]; exact hi.2) ?_
  exact (h.unique.and (proj_near.1.eventually he)).mono fun _ hi h0 => (hi.1 h0).trans hi.2.symm

-- Target scalar action unused here; kept in the signature for API stability.
set_option linter.unusedSectionVars false in
theorem ImplicitEst.replace_root
    {b : ι → E → F} (h : ImplicitEst k l x y r f g)
    (hb : (fun z => b z.1 z.2 - y z.1) =o[near l x r] (fun z => r z.1)) :
    ImplicitEst k l x y r f
      (fun i a => rootNear (fun z => f i (a, z)) (b i a)) := by
  obtain ⟨d, hd, hu⟩ := vertical_ball h.unique
  have hd8 : 0 < d/8 := by positivity
  refine change_g h ?_
  filter_upwards [h.solves, hu, lt_of_littleO hb near_pos hd8,
    lt_of_littleO (graph_iff.mp h.tendsto) near_pos hd8] with z hs hu hb hg
  rw [← dist_eq_norm, ← mul_div_right_comm] at hb hg
  exact rootNear_eq_of_unique hs hb hg hu

private theorem transfer_root {p : ι → E × F → F} (h : ImplicitEst k l x y r p g)
    (he : ∀ᶠ i in l, ∀ z, p i z = 0 ↔ f i z = 0) :
    ImplicitEst k l x y r f
      (fun i a => rootNear (fun z => f i (a, z)) (y i)) := by
  have h' : ImplicitEst k l x y r f g :=
    mk_est h.mov h.tendsto
      ((h.solves.and (tendsto_fst_near.eventually he)).mono fun _ hi => (hi.2 _).mp hi.1)
      ((h.unique.and (tendsto_fst_near.eventually he)).mono fun _ hi h0 => hi.1 ((hi.2 _).mpr h0))
  exact h'.replace_root (b := fun i _ => y i) (isLittleO_refl_left ..)

/-! ### Some estimates, including for the implicit differentiation formula -/

private theorem mov_zero (hr : ∀ᶠ i in l, 0 < r i)
    (hg : ∀ᶠ z in near l x r, ContDiffAt ℝ (0 : ℕ) (g z.1) z.2)
    (ht : (fun z => g z.1 z.2 - y z.1) =o[near l x r] (fun z => r z.1)) :
    CMov 0 l x r g r := by
  have he : CEst 0 l x r (fun i a => g i a - y i) r := by
    refine CEst.of_jet hr (CJet.of_bound near_pos ht.isBigO.norm_left
      (hg.mono fun z hz => ⟨hz.sub contDiffAt_const, ?_⟩))
    intro j hj
    obtain rfl := Nat.eq_zero_of_le_zero hj
    simp only [norm_iteratedFDeriv_zero, pow_zero, mul_one, le_refl]
  simpa only [CMov, sub_sub_sub_cancel_right] using he.mov

private theorem post_fixed {p : F → G} {b : F} (hp : ContDiffAt ℝ k p b)
    (hg : CEst k l x r g (fun _ => 1)) (ht : Tendsto (fun z => g z.1 z.2) (near l x r) (𝓝 b)) :
    CEst k l x r (fun i a => p (g i a)) (fun _ => 1) :=
  (CEst.fixed hp (tendsto_const_nhds (x := b))).comp_mov_tendsto hg.mov
    (by rw [near_const]; exact tendsto_fst_near.prodMk ht)

open ImplicitAux ContinuousLinearMap

private theorem neg_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a : ι → E → Lin G X} {b : ι → E → Lin F G}
    (ha : CEst k l x r a (fun _ => 1)) (hb : CEst k l x r b (fun _ => 1)) :
    CEst k l x r (fun i z => -((a i z).comp (b i z))) (fun _ => 1) := by
  let B : Lin (Lin G X) (Lin (Lin F G) (Lin F X)) := compL ℝ F G X
  have h := (ha.bilin B hb).neg
  simp only [mul_one] at h
  exact h

private theorem slope_est [CompleteSpace F] {D : ι → G → Lin (E × F) F} {z : ι → G}
    (hd : CEst k l z r D (fun _ => 1))
    (ht : Tendsto (fun a => vert (D a.1 a.2)) (near l z r) (𝓝 (ContinuousLinearMap.id ℝ F))) :
    CEst k l z r (fun i a => blockSlope (D i a)) (fun _ => 1) := by
  have hp : ContDiffAt ℝ k inverse (ContinuousLinearMap.id ℝ F) :=
    contDiffAt_map_inverse (.refl ℝ F)
  exact neg_comp (post_fixed hp (hd.clm vert) ht) (hd.clm hor)

private noncomputable def V (p : E × F → G) (z : E × F) : Lin F G :=
  vert (fderiv ℝ p z)

private theorem V_eq {p : E × F → G} {a : E} {b : F}
    (hp : DifferentiableAt ℝ p (a, b)) :
    V p (a, b) = fderiv ℝ (fun z => p (a, z)) b :=
  (hasFDeriv_vertical hp).fderiv.symm

private theorem diff_near (hg : CEst k l x r g w) (hk : 1 ≤ k) :
    ∀ᶠ z in near l x r, DifferentiableAt ℝ (g z.1) z.2 :=
  hg.contDiffAt.mono fun _ h => h.differentiableAt (Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt hk))

private theorem ratio (hr : ∀ᶠ i in l, 0 < r i) :
    (fun i => r i / r i) =ᶠ[l] (fun _ => 1) :=
  hr.mono fun _ hi => div_self hi.ne'

private theorem deriv_one (hg : CEst k l x r g r) {j : ℕ} (hj : j + 1 ≤ k) :
    CEst j l x r (fun i => fderiv ℝ (g i)) (fun _ => 1) :=
  (hg.fderiv hj).mono ((isBigO_refl ..).trans_eventuallyEq (ratio hg.pos))

/-! ### After linear normalization -/

section

variable {p : ι → E × F → F}

/-- Scales equal and vertical derivative tends to identity. -/
private structure Normalized (k : ℕ) (l : Filter ι) (x : ι → E) (y : ι → F) (r : ι → ℝ)
    (p : ι → E × F → F) : Prop where
  order : 1 ≤ k
  est : CEst k l (fun i => (x i, y i)) r p r
  center : (fun i => p i (x i, y i)) =o[l] r
  tendsto : Tendsto (fun z => V (p z.1) z.2) (near l (fun i => (x i, y i)) r)
    (𝓝 (ContinuousLinearMap.id ℝ F))

private theorem Normalized.residual (h : Normalized k l x y r p) :
    (fun z => p z.1 (z.2, y z.1)) =o[near l x r] (fun z => r z.1) := by
  have ht := (graph_iff (y := y) (g := fun i _ => y i) (x := x) (r := r) (l := l)).mpr
    (isLittleO_refl_left ..)
  exact (((h.est.littleO h.order).comp_tendsto ht).add
    (h.center.comp_tendsto tendsto_fst_near)).congr (fun _ => sub_add_cancel ..) (fun _ => rfl)

variable [CompleteSpace F]

private theorem bootstrap {s : ι → ℝ} (h : Normalized k l x y r p)
    (ht : Tendsto (fun z => (z.1, z.2, g z.1 z.2))
      (near l x r) (near l (fun i => (x i, y i)) r))
    (hg : ∀ᶠ z in near l x r, RootData k (p z.1) (y z.1) (s z.1) (g z.1) z.2)
    {j : ℕ} (hj : j ≤ k) :
    CMov j l x r g r := by
  have hr := h.est.pos
  induction j with
  | zero =>
    exact mov_zero hr (hg.mono fun _ hi => hi.smooth.of_le (Nat.cast_le.mpr hj))
      (graph_iff.mp ht)
  | succ j ih =>
    have hi := (CMov.id hr).prodMk (ih ((Nat.le_succ j).trans hj))
    have hD := slope_est (deriv_one h.est hj) h.tendsto
    have hn : (k : WithTop ℕ∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt h.order)
    exact CMov.mk_fderiv
      (((hD.comp_mov_tendsto hi ht).mono ((isBigO_refl ..).trans_eventuallyEq
        (ratio hr).symm)).congr (hg.mono fun _ hi => hi.deriv))
      (hg.mono fun _ hi => hi.smooth.differentiableAt hn)

private theorem normalized_of_data {d : ℝ} (hd : 0 < d) (h : Normalized k l x y r p)
    (hg : ∀ᶠ z in near l x r, RootData k (p z.1) (y z.1) (d * r z.1) (g z.1) z.2) :
    ImplicitEst k l x y r p g := by
  have hx : (fun z => g z.1 z.2 - y z.1) =o[near l x r] (fun z => r z.1) := by
    refine IsBigO.trans_isLittleO (IsBigO.of_bound 2 ?_) h.residual
    filter_upwards [hg, near_pos] with z hg hr
    rw [← dist_eq_norm]
    exact hg.err _ (mem_closedBall_self (mul_pos hd hr).le)
  have ht := graph_iff.mpr hx
  refine mk_est (bootstrap (s := fun i => d * r i) h ht hg le_rfl) ht
    (hg.mono fun _ hi => hi.solves) ?_
  filter_upwards [proj_near.1.eventually hg, proj_near.2.eventually (near_ball hd)] with z hg hz
  exact hg.unique _ (ball_subset_closedBall hz)

private theorem Normalized.solve [CompleteSpace E] (h : Normalized k l x y r p) :
    ImplicitEst k l x y r p (fun i a => rootNear (fun z => p i (a, z)) (y i)) := by
  obtain ⟨d, hd, hv⟩ := vertical_ball
    (h.est.contDiffAt.and (h.tendsto.eventually regular_nhds))
  have hc : ∀ᶠ z in near l x r, Chart k (p z.1) (y z.1) (d * r z.1) z.2 := by
    filter_upwards [near_pos, lt_of_littleO h.residual near_pos
      (show 0 < d / 16 by positivity), hv] with z hr hz hv
    rw [← mul_div_right_comm] at hz
    exact ⟨Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt h.order), mul_pos hd hr, hz,
      fun _ ha => (hv _ ha).1, fun _ ha => (hv _ ha).2⟩
  refine normalized_of_data hd h ?_
  filter_upwards [eventually_near_nhds hc, near_pos] with z hc hr
  apply rootData hc
  exact Eventually.of_forall fun _ => by rw [dist_self]; positivity

end

/-! ### Main implicit function theorem -/

private theorem limit_of_center {a : F} (hg : CEst 1 l x r g (fun _ => 1))
    (ha : ∀ᶠ i in l, g i (x i) = a) :
    Tendsto (fun z => g z.1 z.2) (near l x r) (𝓝 a) := by
  rw [← tendsto_sub_nhds_zero_iff, ← isLittleO_one_iff ℝ]
  exact (hg.littleO le_rfl).congr'
    ((tendsto_fst_near.eventually ha).mono fun _ hi => congrArg (_ - ·) hi) .rfl

private theorem left_identity {q : E × F → G} {a : E} {b : F} {A : Lin G F}
    (hq : DifferentiableAt ℝ q (a, b))
    (ha : ∀ v, A (fderiv ℝ (fun z => q (a, z)) b v) = v) :
    V (fun z => A (q z)) (a, b) = ContinuousLinearMap.id ℝ F := by
  have hD := hasFDeriv_vertical hq
  rw [hD.fderiv] at ha
  exact (V_eq (A.differentiableAt.comp _ hq)).trans
    ((A.hasFDerivAt.comp b hD).fderiv.trans (ContinuousLinearMap.ext ha))

private theorem weight_cancel (r : ι → ℝ) (hw : ∀ᶠ i in l, 0 < w i) :
    (fun i => (r i / w i) * w i) =ᶠ[l] r :=
  hw.mono fun _ hi => div_mul_cancel₀ _ hi.ne'

variable [CompleteSpace E] [CompleteSpace F] [CompleteSpace G]

-- Completeness of G redundant; kept for API stability.
set_option linter.unusedSectionVars false in
/-- Asymptotic implicit function theorem. -/
theorem CEst.implicit
    (hf : CEst k l (fun i => (x i, y i)) r f w) (hk : 2 ≤ k)
    (hw : ∀ᶠ i in l, 0 < w i)
    (h0 : (fun i => f i (x i, y i)) =o[l] w)
    (hd : ∀ᶠ i in l, (fderiv ℝ (fun z => f i (x i, z)) (y i)).IsInvertible)
    (hi : (fun i => (fderiv ℝ (fun z => f i (x i, z)) (y i)).inverse)
      =O[l] (fun i => r i / w i)) :
    ImplicitEst k l x y r f
      (fun i a => rootNear (fun z => f i (a, z)) (y i)) := by
  let D i := fderiv ℝ (fun z => f i (x i, z)) (y i)
  let A i := (D i).inverse
  let p i z := A i (f i z)
  have hk1 : 1 ≤ k := Nat.le_trans (by decide) hk
  have he := weight_cancel r hw
  have hp : CEst k l (fun i => (x i, y i)) r p r :=
    ((CEst.const hf.pos hi).clm_apply hf).mono ((isBigO_refl ..).trans_eventuallyEq he)
  have h : Normalized k l x y r p := by
    refine ⟨hk1, hp, ?_, limit_of_center (g := fun i => V (p i)) ((deriv_one hp hk).clm vert) ?_⟩
    · exact (IsBigO.of_norm_le (fun i => (A i).le_opNorm _)).trans_isLittleO
        ((hi.norm_left.mul_isLittleO h0.norm_left).trans_eventuallyEq he)
    · filter_upwards [(tendsto_center_near hf.pos).eventually (diff_near hf hk1), hd]
        with i hq hi
      exact left_identity hq hi.inverse_apply_self
  refine transfer_root h.solve (hd.mono fun i hi z => ?_)
  change A i (f i z) = 0 ↔ _
  constructor
  · intro hz
    have h' : D i (A i (f i z)) = f i z := hi.self_apply_inverse _
    rw [hz, map_zero] at h'
    exact h'.symm
  · intro hz
    rw [hz, map_zero]

/-! ### Tiny fixed point -/

omit [CompleteSpace E] [CompleteSpace F] in
private theorem V_sub {p : E × F → F} {z : E × F} (hp : DifferentiableAt ℝ p z) :
    V (fun q => q.2 - p q) z = ContinuousLinearMap.id ℝ F - V p z :=
  (V_eq (differentiableAt_snd.sub hp)).trans
    ((hasFDerivAt_id _).sub (hasFDeriv_vertical hp)).fderiv

/-- Tiny fixed-point problem. -/
theorem CEst.tiny_fixed
    {f : ι → E × F → F}
    (hf : CEst k l (fun i => (x i, 0)) r f w) (hk : 1 ≤ k)
    (hw : w =o[l] r) :
    let g := fun i a => rootNear (fun z => z - f i (a, z)) 0
    CEst k l x r g w ∧
    (∀ᶠ z in near l x r, g z.1 z.2 = f z.1 (z.2, g z.1 z.2)) ∧
    (∀ᶠ z in near l (fun i => (x i, 0)) r, z.2.2 = f z.1 z.2 → z.2.2 = g z.1 z.2.1) := by
  intro g
  let p i z := z.2 - f i z
  have h : Normalized k l x (fun _ => 0) r p := by
    refine ⟨hk, ?_, ?_, ?_⟩
    · exact (((CMov.id hf.pos).snd).toEst (isBigO_zero ..)).sub (hf.mono hw.isBigO)
    · simpa only [p, zero_sub] using (hf.isBigO.trans_isLittleO hw).neg_left
    · have hv : Tendsto (fun z => V (f z.1) z.2) (near l (fun i => (x i, 0)) r) (𝓝 0) :=
        ((hf.fderiv (j := 0) hk).clm vert).jet_near.isBigO.trans_tendsto
          (hw.tendsto_div_nhds_zero.comp tendsto_fst_near)
      have ht := (tendsto_const_nhds (x := ContinuousLinearMap.id ℝ F)).sub hv
      rw [sub_zero] at ht
      exact ht.congr' ((diff_near hf hk).mono fun _ hi => (V_sub hi).symm)
  have H := h.solve
  have he := H.solves.mono fun _ hi => sub_eq_zero.mp hi
  exact ⟨(hf.comp_mov_tendsto ((CMov.id hf.pos).prodMk H.mov) H.tendsto).congr he, he,
    H.unique.mono fun _ hi he => hi (sub_eq_zero.mpr he)⟩

/-! ### Stability -/

omit [CompleteSpace E] [CompleteSpace G] in
/-- Perturb a parameter (centered at zero). -/
private theorem perturb
    {p : ι → (E × G) × F → G} {q : ι → E × G → F} {e : ι → E → G}
    (h : ImplicitEst (k+1) l (fun i => (x i, 0)) y r p q)
    (hg : (fun z => g z.1 z.2 - y z.1) =o[near l x r] (fun z => r z.1))
    (he : CEst k l x r e δ) (hδ : δ =o[l] r) (hk : 1 ≤ k)
    (hp : ∀ᶠ z in near l x r, p z.1 ((z.2, e z.1 z.2), g z.1 z.2) = 0) :
    CEst k l x r (fun i a => q i (a, 0) - g i a) δ := by
  have ht : Tendsto (fun z => (z.1, (z.2, e z.1 z.2), g z.1 z.2)) (near l x r)
      (near l (fun i => ((x i, 0), y i)) r) := by
    refine tendsto_near_prod_iff.mpr ⟨tendsto_near_prod_iff.mpr ⟨tendsto_id,
      tendsto_near_iff.mpr ⟨tendsto_fst_near, near_pos, ?_⟩⟩,
      tendsto_near_iff.mpr ⟨tendsto_fst_near, near_pos, hg⟩⟩
    simp only [sub_zero]
    exact he.jet_near.isBigO.trans_isLittleO (hδ.comp_tendsto tendsto_fst_near)
  have hd : CEst k l x r (fun i a => (a, e i a) - (a, 0)) δ := by
    simp only [Prod.mk_sub_mk, sub_self, sub_zero]
    exact (CEst.zero he.pos).prodMk he
  have hc := h.mov.comp_sub (b := fun _ a => (a, 0)) (a := fun i a => (a, e i a))
    ((CMov.id he.pos).prodMk (CMov.zero he.pos)) hd hδ hk
  refine (hc.neg.mono ((isBigO_refl ..).trans_eventuallyEq
    (he.pos.mono fun _ hi => mul_div_cancel_left₀ _ hi.ne'))).congr ?_
  filter_upwards [ht.eventually h.unique, hp] with z hu hp
  rw [neg_sub, hu hp]

/-- Stability in terms of residual, losing one derivative. -/
theorem CEst.implicit_error
    (hf : CEst (k+1) l (fun i => (x i, y i)) r f w) (hk : 1 ≤ k)
    (hw : ∀ᶠ i in l, 0 < w i)
    (h0 : (fun i => f i (x i, y i)) =o[l] w)
    (hd : ∀ᶠ i in l, (fderiv ℝ (fun z => f i (x i, z)) (y i)).IsInvertible)
    (hi : (fun i => (fderiv ℝ (fun z => f i (x i, z)) (y i)).inverse)
      =O[l] (fun i => r i / w i))
    (hg : (fun z => g z.1 z.2 - y z.1) =o[near l x r] (fun z => r z.1))
    (he : CEst k l x r (fun i a => f i (a, g i a)) δ)
    (hδ : δ =o[l] w) :
    CEst k l x r (fun i a => rootNear (fun z => f i (a, z)) (y i) - g i a)
      (fun i => r i * δ i / w i) := by
  -- Add a parameter prescribing the value of f.
  let p (i) (z : (E × G) × F) := f i (z.1.1, z.2) - (w i / r i) • z.1.2
  let q i a := rootNear (fun z => p i (a, z)) (y i)
  have peq i a z : p i ((a, 0), z) = f i (a, z) := by simp only [p, smul_zero, sub_zero]
  have hr := hf.pos
  have hp : CEst (k+1) l (fun i => ((x i, 0), y i)) r p w := by
    let X i := ((x i, (0 : G)), y i)
    have hm := CMov.id (k := k+1) (x := X) hr
    exact (hf.comp_mov (x := X) (f := fun _ z => (z.1.1, z.2))
      (hm.fst.fst.prodMk hm.snd) (Nat.succ_pos _)).sub
      (((CEst.const hr (isBigO_refl ..)).smul (hm.fst.snd.toEst (isBigO_zero ..))).mono
        ((isBigO_refl ..).trans_eventuallyEq (weight_cancel w hr)))
  have h : ImplicitEst (k+1) l (fun i => (x i, 0)) y r p q := by
    apply hp.implicit (Nat.succ_le_succ hk) hw
    · simp only [peq]; exact h0
    · simp only [peq]; exact hd
    · simp only [peq]; exact hi
  let e i a := (r i / w i) • f i (a, g i a)
  have hδ' := ((isBigO_refl (fun i => r i / w i) l).mul_isLittleO hδ).trans_eventuallyEq
    (weight_cancel r hw)
  have heq : ∀ᶠ z in near l x r, p z.1 ((z.2, e z.1 z.2), g z.1 z.2) = 0 := by
    filter_upwards [near_pos, tendsto_fst_near.eventually hw] with z hr hw
    simp only [p, e, smul_smul]
    rw [div_mul_div_cancel₀ hr.ne', div_self hw.ne', one_smul, sub_self]
  have hc := perturb h hg ((CEst.const hr (isBigO_refl ..)).smul he) hδ' hk heq
  simpa only [q, peq, ← mul_div_right_comm] using hc

end OAI.MathematicalPhysics.NewtonianGravity
