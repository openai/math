module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Dynamics.Tame
public import OAI.Analysis.AsymptoticField.SpatialIntegral.Param


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.Signature OAI.Analysis.AsymptoticField.SpatialIntegral
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.BufferedCylinder.Dynamics
open Analysis.AsymptoticField Set Voxel Filter
open scoped FastCol Matrix Matrix.Norms.Elementwise Topology

variable [Scale]

/-!
## Closure of the state box: linear inequalities

A way to give the same proof once for additivity, scalar stability,
limits and integration. We check that observables commute with these
operations on nearly-internal families. For scalar inequalities on
their norms, conclude stability immediately (`Fence`).

The box will be cut out on tame fields this way. The weak tests are
observables, as are point evaluations. We'll capture divergence via
quadratic cancellation on finite samples.
-/

section
variable {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀] [NormedAddCommGroup Z]
  [NormedSpace 𝓡 Z]

variable (T : Tube)

/-- Test on the state commuting with the operations of `LocalBox`. -/
structure Obs (F : State → Z) : Prop where
  add {X Y} : NearlyInternalOn X T.dom → NearlyInternalOn Y T.dom → F (X + Y) = F X + F Y
  smul {X} (a : 𝓡) : NearlyInternalOn X T.dom → F (a • X) = a • F X
  lim {X : ℕ → State} {Y} : (∀ n, NearlyInternalOn (X n) T.dom) → NearlyInternalOn Y T.dom →
    TendstoUniformlyOn X Y atTop T.dom → Tendsto (fun n => F (X n)) atTop (𝓝 (F Y))
  avg {X : 𝓡 → State} : NearlyInternalOn (fun p => X p.1 p.2) (uIcc 0 1 ×ˢ T.dom) →
    NearlyInternalOn (fun t => F (X t)) (uIcc 0 1) ∧
    F (fun p => intervalIntegral 0 1 (fun t => X t p)) = intervalIntegral 0 1 (fun t => F (X t))

variable {T} {F G : State → Z}

lemma Obs.zero (h : Obs T F) : F 0 = 0 := by
  simpa using h.smul 0 (X := 0) (NearlyInternalOn.const 0)

variable [ModelVectorSpace Z Z₀]

lemma obs_eval (L : Voxel →L[𝓡] Z) {p} (hp : p ∈ T.dom) :
    Obs T (fun X => L (X p)) where
  add _ _ := L.map_add ..
  smul _ _ := L.map_smul ..
  lim _ _ h := L.continuous.continuousAt.tendsto.comp (h.tendsto_at hp)
  avg {X} n := by
    have u : NearlyInternalOn (fun t => X t p) (uIcc 0 1) :=
      n.comp (NearlyInternalOn.id.prod (NearlyInternalOn.const p)) fun _ ht => ⟨ht, hp⟩
    exact ⟨u.clm L, (intervalIntegral_clm u L).symm⟩

lemma Obs.sub (h : Obs T F) (g : Obs T G) : Obs T (fun X => F X - G X) where
  add x y := by rw [h.add x y, g.add x y, add_sub_add_comm]
  smul a x := by rw [h.smul a x, g.smul a x, smul_sub]
  lim x y e := (h.lim x y e).sub (g.lim x y e)
  avg n := by
    obtain ⟨u, e⟩ := h.avg n
    obtain ⟨v, f⟩ := g.avg n
    exact ⟨u.sub v, by rw [intervalIntegral_sub u v, e, f]⟩

lemma Obs.plus (h : Obs T F) (g : Obs T G) : Obs T (fun X => F X + G X) := by
  simpa using h.sub ((h.sub h).sub g)

lemma obs_sum3 {L : Fin 3 → State → Z} (h : ∀ i, Obs T (L i)) :
    Obs T (fun X => ∑ i, L i X) := by
  simp only [Fin.sum_univ_three]
  exact ((h 0).plus (h 1)).plus (h 2)

/-! ### Inequalities -/

variable [Params]

/-- Enclose a set in all linear tests, on nearly-internal tame states. -/
structure Fence (T : Tube) (B : State → Prop) (X : State) : Prop where
  ni : NearlyInternalOn X T.dom
  tame : T.Tame X
  test {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀] [NormedAddCommGroup Z]
    [NormedSpace 𝓡 Z] [ModelVectorSpace Z Z₀] {F : State → Z} {b : ℝ}
    (o : Obs T F) : 0 ≤ b → (∀ Y, B Y → ‖F Y‖ ≤ b) → ‖F X‖ ≤ b

variable {B : State → Prop} {X Y : State}

lemma Fence.vanish (h : Fence T B X) (o : Obs T F) (p : ∀ Y, B Y → F Y = 0) :
    F X = 0 :=
  norm_le_zero_iff.mp (h.test o le_rfl (fun Y hy => norm_le_zero_iff.mpr (p Y hy)))

lemma fence_zero (T : Tube) (B) : Fence T B 0 where
  ni := NearlyInternalOn.const 0
  tame := fun _ _ _ => Disc.const 0
  test o hn _ := by rw [o.zero, norm_zero]; exact hn

lemma Fence.add (h : Fence T B X) (g : Fence T B Y) : Fence T B (X + Y) where
  ni := h.ni.add g.ni
  tame := fun P x hx => (h.tame P x hx).add (g.tame P x hx)
  test {Z} _ _ _ _ _ _ _ o hn p := by
    have : IsUltrametricDist Z := ModelVectorSpace.ultraDist
    rw [o.add h.ni g.ni]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (h.test o hn p) (g.test o hn p))

lemma Fence.smul (h : Fence T B X) {a : 𝓡} (ha : ‖a‖ ≤ 1) : Fence T B (a • X) where
  ni := (NearlyInternalOn.const a).smul h.ni
  tame := fun P x hx => (Disc.const a).smul (h.tame P x hx)
  test o hn p := by
    rw [o.smul _ h.ni, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans (h.test o hn p)

variable [FarApart]

lemma fence_lim (r : T.Ready) {U : ℕ → State} (h : ∀ i, Fence T B (U i))
    (e : TendstoUniformlyOn U Y atTop T.dom) : Fence T B Y := by
  have n := fun i => (h i).ni
  have ny := niOn_of_tendstoUniformlyOn n e
  exact {
    ni := ny
    tame := fun P x hx => Disc.of_tendsto (fun i => (h i).tame P x hx)
      (fun _ hz => e.tendsto_at (act_mem r P hz hx))
    test := fun o hn p => le_of_tendsto (o.lim n ny e).norm
      (Eventually.of_forall fun i => (h i).test o hn p) }

lemma fence_avg (r : T.Ready) {U : 𝓡 → State} (h : ∀ t ∈ uIcc 0 1, Fence T B (U t))
    (n : NearlyInternalOn (fun p => U p.1 p.2) (uIcc 0 1 ×ˢ T.dom)) :
    Fence T B (fun p => intervalIntegral 0 1 (fun t => U t p)) where
  ni := NearlyInternalOn.intervalIntegral_const
    (n.comp (NearlyInternalOn.id.snd.prod NearlyInternalOn.id.fst) fun _ h => ⟨h.2, h.1⟩)
  tame := fun P x hx => Disc.ci (f := fun z t => U t (P.act T z x))
    (fun t ht => (h t ht).tame P x hx) (fun _ hz =>
      n.comp (NearlyInternalOn.id.prod
        (NearlyInternalOn.const _)) fun _ ht => ⟨ht, act_mem r P hz hx⟩)
  test o hn p := by
    obtain ⟨u, e⟩ := o.avg n
    rw [e]
    simpa using norm_intervalIntegral_le u (fun t ht => (h t ht).test o hn p)

end

/-! ### Weak tests are observables -/

section
variable {T : Tube}

/-- A nearly-internal point retriever, staying accurate in a small ball. -/
lemma clip {x : AsymptoticVector3} (hx : x ∈ T.space) {r : ℝ} (hr : r < 1) :
    ∃ f : AsymptoticVector3 → AsymptoticVector3, NearlyInternal f ∧ (∀ y, f y ∈ T.space) ∧
      ∀ y ∈ Metric.closedBall x r, f y = y := by
  obtain ⟨b, hrb, hb⟩ := exists_between (max_lt hr zero_lt_one)
  obtain ⟨f, h, bnd, fix⟩ := exists_ballClip x (max_lt_iff.mp hrb).2
  refine ⟨f, h.ni, fun y => Tube.space_near hx ?_,
    fun y hy => fix y (hy.trans_lt (max_lt_iff.mp hrb).1)⟩
  rw [← dist_eq_norm]; exact lt_of_le_of_lt (bnd y) hb

private lemma norm_vort (x : Voxel) : ‖vort x‖ ≤ ‖x‖ :=
  (norm_fst_le x.2).trans (norm_snd_le _)

/-- A point observation smeared with a nearly-internal test. -/
private lemma obs_int {p : AsymptoticVector3 → Pair} {φ : AsymptoticVector3 → AsymptoticVector3}
    (np : NearlyInternal p) (hp : ∀ x, p x ∈ T.dom)
    (nφ : NearlyInternal φ) (b : ∀ x, ‖φ x‖ ≤ 1) (supp : ∀ x, 1 < ‖x‖ → φ x = 0) :
    Obs T (fun X => spaceIntegral (fun x => φ x ⬝ᵥ vort (X (p x)))) := by
  let f := fun (X : State) x => φ x ⬝ᵥ vort (X (p x))
  have van (X : State) x (hx : 1 < ‖x‖) : f X x = 0 := by
    change φ x ⬝ᵥ _ = 0
    rw [supp x hx, zero_dotProduct]
  have sp {X} (n : NearlyInternalOn X T.dom) : Spaceable (f X) :=
    ⟨nφ.dot ((n.comp np (fun x _ => hp x)).clm vort), 1, van X⟩
  change Obs T (fun X => spaceIntegral (f X))
  constructor
  · intro X Y n m
    rw [← spaceIntegral_add (sp n) (sp m)]
    congr 1
    funext x
    simp only [f, Pi.add_apply, ContinuousLinearMap.map_add, dotProduct_add]
  · intro X a n
    rw [← spaceIntegral_smul (sp n)]
    congr 1
    funext x
    simp only [f, Pi.smul_apply, ContinuousLinearMap.map_smul, dotProduct_smul]
  · intro X Y n m e
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp e (ε/2) (half_pos hε)] with i hi
    rw [dist_eq_norm, ← spaceIntegral_sub (sp (n i)) (sp m)]
    apply lt_of_le_of_lt _ (half_lt_self hε)
    rw [← one_mul (ε/2), ← one_pow 3 (M := ℝ)]
    refine norm_spaceIntegral_le ((sp (n i)).ni.sub (sp m).ni) zero_le_one
      (fun x hx => by rw [van _ x hx, van _ x hx, sub_self]) ?_
    intro x
    unfold f
    rw [← dotProduct_sub, ← ContinuousLinearMap.map_sub]
    refine (norm_dotProduct_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) (b x)).trans
      ((norm_vort _).trans ?_))
    rw [← dist_eq_norm, dist_comm]
    exact (hi _ (hp x)).le
  · intro X n
    have u : NearlyInternalOn (fun q => f (X q.1) q.2) (uIcc 0 1 ×ˢ univ) :=
      (nφ.after NearlyInternalOn.id.snd).dot
        ((n.comp (NearlyInternalOn.id.fst.prod (np.after NearlyInternalOn.id.snd))
          (fun x hx => ⟨hx.1, hp x.2⟩)).clm vort)
    have s : UniformSupportOn (fun q => f (X q.1) q.2) (uIcc 0 1) :=
      ⟨1, fun t _ => van (X t)⟩
    refine ⟨NearlyInternalOn.spaceIntegral u s, ?_⟩
    rw [← spaceIntegral_intervalIntegral (f := fun x t => f (X t) x)
      (u.comp (NearlyInternalOn.id.snd.prod NearlyInternalOn.id.fst) (fun _ h => ⟨h.2, h.1⟩)) s]
    congr 1
    funext x
    have px : NearlyInternalOn (fun t => X t (p x)) (uIcc 0 1) :=
      n.comp (NearlyInternalOn.id.prod (NearlyInternalOn.const (p x))) (fun _ h => ⟨h, hp x⟩)
    unfold f
    rw [← intervalIntegral_clm px vort]
    simp only [← dotBiLinear_apply]
    exact (intervalIntegral_clm (px.clm vort) _).symm

lemma obs_weak {x} (hx : x ∈ T.space) {r : ℝ} (hr : r < 1) {δ} (hδ : δ ∈ phases)
    {φ : AsymptoticVector3 → AsymptoticVector3} (nφ : NearlyInternal φ)
    (supp : Function.support φ ⊆ Metric.closedBall x r) (b : ∀ y, ‖φ y‖ ≤ 1) :
    Obs T (fun X => spaceIntegral (fun y => φ y ⬝ᵥ vort (X (δ, y)))) := by
  obtain ⟨f, n, h, e⟩ := clip hx hr
  have e' (X : State) (y) :
      φ y ⬝ᵥ vort (X (δ, y)) = φ y ⬝ᵥ vort (X (δ, f y)) := by
    by_cases hy : φ y = 0
    · simp [hy]
    rw [e y (supp hy)]
  have g (X) := congrArg spaceIntegral (funext (e' X))
  rw [funext g]
  apply obs_int ((NearlyInternalOn.const δ).prod n) (fun y => ⟨hδ, h y⟩) nφ b
  intro y hy
  by_contra he
  have near : ‖y - x‖ < 1 := by
    rw [← dist_eq_norm]
    exact lt_of_le_of_lt (supp he) hr
  exact hy.not_ge (Tube.norm_le_one (Tube.space_near hx near))

end

/-!
## Closure of the dynamics box
-/

section

variable [Params] {T : Tube} {s : Straight} {X : State}

lemma fenced (h : Box T s X) : Fence T (Box T s) X where
  ni := h.reg.ni
  tame := h.tame
  test _ _ p := p X h

lemma boxBound_aux [FarApart] (r : T.Ready) :
    Sig.BoxBound T.dom (Box T s) 1 := by
  intro X h x hx
  have u : dn (-0.04) ≤ 1 := by trop []
  have v : T.radius x.2 * dn (-0.04) ≤ 1 :=
    (mul_le_of_le_one_left (Real.exp_pos _).le (r.ell_le hx.2.1)).trans u
  exact voxel_le ((h.shift hx).trans (by trop [])) ((h.disp hx).trans u)
    ((h.vort hx).size.trans v) ((h.tangent hx).size.trans v) ((h.weight hx).trans u)

/-! ### Divergence tests -/

private def sample (x : AsymptoticVector3) (z : 𝓡) (i : Fin 3) : AsymptoticVector3 :=
  x + z • (dscale (-300) • asymptoticUnitVec i)

private def divTest (x : AsymptoticVector3) (w : AsymptoticVector3 → AsymptoticVector3) (z : 𝓡) : 𝓡 :=
  ∑ i : Fin 3, w (sample x z i) i

private lemma divTest_deriv {x : AsymptoticVector3}
    {w : AsymptoticVector3 → AsymptoticVector3} (h : RegularAt w x) :
    deriv (divTest x w) 0 = dscale (-300) * cdiv univ w x := by
  rw [cdiv, Finset.mul_sum]
  unfold divTest
  refine HasDerivAt.deriv (HasDerivAt.fun_sum (fun i _ => ?_))
  have hi : HasDerivAt (fun z => w (sample x z i))
    (dscale (-300) • dirDerivWithin univ (asymptoticUnitVec i) w x) 0 := by
    rw [dirDerivWithin_univ, ← ContinuousLinearMap.map_smul]
    exact h.diff.hasFDerivAt.hasLineDerivAt _
  exact (ContinuousLinearMap.proj (R := 𝓡) i).hasFDerivAt.comp_hasDerivAt _ hi

omit [Params] in
private lemma divTest_quad {f : 𝓡 → 𝓡} (h : BDisc f 1) :
    deriv f 0 = 0 ↔ ∀ z, ‖z‖ < 1 → ‖f z - f 0‖ ≤ ‖z‖ ^ 2 := by
  have e z (hz : ‖z‖ < 1) : ‖f z - f 0 - z • deriv f 0‖ ≤ ‖z‖ ^ 2 := by
    simpa only [sub_zero, mul_one] using
      h.norm_sub_sub_deriv_le (x := z) hz (y := 0) (by simp)
  constructor
  · intro hd z hz
    simpa only [hd, smul_zero, sub_zero] using e z hz
  · intro b
    by_contra hd
    obtain ⟨z, hz, hlt⟩ := NormedField.exists_norm_lt 𝓡
      (lt_min zero_lt_one (norm_pos_iff.mpr hd))
    have hz' := (lt_min_iff.mp hlt).1
    trop [b z hz', e z hz', hlt, hz]

variable [FarApart]

lemma Fence.bound (h : Fence T (Box T s) X) (r : T.Ready) {p} (hp : p ∈ T.dom) :
    ‖X p‖ ≤ 1 :=
  h.test (obs_eval (.id ..) hp) zero_le_one (fun _ g => boxBound_aux r g _ hp)

lemma Fence.reg (h : Fence T (Box T s) X) (r : T.Ready) : RegularOn X T.dom :=
  tame_reg h.tame h.ni (fun _ => h.bound r)

private lemma sample_mem {x : AsymptoticVector3} {z : 𝓡} (hx : x ∈ T.space) (hz : ‖z‖ < 1) (i) :
    sample x z i ∈ T.space := by
  apply Tube.space_near hx
  rw [sample, add_sub_cancel_left, norm_smul, norm_smul, norm_asymptoticUnitVec]
  trop [hz]

section
variable (r : T.Ready) (L : Voxel →L[𝓡] AsymptoticVector3) (b : ∀ v, ‖L v‖ ≤ ‖v‖)
    {δ : 𝓡} {x : AsymptoticVector3}
include r b

private lemma div_test (hδ : δ ∈ phases) (hx : x ∈ T.space)
    (h : Fence T (Box T s) X) :
    let w := fun y => L (X (δ, y))
    cdiv univ w x = 0 ↔ ∀ z, ‖z‖ < 1 → ‖divTest x w z - divTest x w 0‖ ≤ ‖z‖ ^ 2 := by
  intro w
  have reg : RegularAt w x :=
    ((reg_slice (h.reg r) hδ).clm L).regAt (T.isOpen_space.mem_nhds hx)
  rw [← divTest_quad, divTest_deriv reg, mul_eq_zero_iff_left]
  · exact norm_pos_iff.mp (by trop [])
  · unfold divTest
    apply Disc.bdisc
    · refine Disc.sum _ (fun i _ => Disc.apply ((Disc.const L).clm_apply ?_) i)
      have d := tame_line h.tame (p := (δ, x)) ⟨hδ, hx⟩
        (v := (0, dscale (-300) • asymptoticUnitVec i)) (by
        rw [Prod.norm_mk, norm_zero, norm_smul, norm_asymptoticUnitVec]
        trop [])
      simpa only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, sample] using d
    · intro z hz
      apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
      exact fun i _ => (norm_le_pi_norm _ i).trans
        ((b _).trans (h.bound r ⟨hδ, sample_mem hx hz i⟩))

lemma fence_div (h : Fence T (Box T s) X) (hδ : δ ∈ phases) (hx : x ∈ T.space)
    (zero : ∀ Y, Box T s Y → cdiv univ (fun y => L (Y (δ, y))) x = 0) :
    cdiv univ (fun y => L (X (δ, y))) x = 0 := by
  have o z (hz : ‖z‖ < 1) : Obs T (fun Y => divTest x (fun y => L (Y (δ, y))) z) := by
    unfold divTest
    apply obs_sum3
    intro i
    exact obs_eval ((ContinuousLinearMap.proj i).comp L)
      (p := (δ, sample x z i)) ⟨hδ, sample_mem hx hz i⟩
  refine (div_test r L b hδ hx h).mpr fun z hz => ?_
  exact h.test ((o z hz).sub (o 0 (by simp))) (sq_nonneg _)
    fun Y hy => (div_test r L b hδ hx (fenced hy)).mp (zero Y hy) z hz

end

/-! ### Box recovery -/

section
variable (r : T.Ready) (h : Fence T (Box T s) X)
include r h

private lemma fence_admissible : Admissible T s X where
  reg := h.reg r
  tame := h.tame
  axis {δ x y} hδ hx hy e := by
    rw [← sub_eq_zero]
    exact h.vanish ((obs_eval shift (p := (δ, x)) ⟨hδ, hx⟩).sub
      (obs_eval shift (p := (δ, y)) ⟨hδ, hy⟩))
      fun _ g => sub_eq_zero.mpr (g.axis hδ hx hy e)
  support hx he :=
    h.vanish (obs_eval (ContinuousLinearMap.snd ..) hx)
      fun _ g => g.support hx he
  guard hx ne := by
    by_contra ng
    exact ne (h.vanish (obs_eval weight hx) fun _ g => not_ne_iff.mp
      fun n => ng (g.guard hx n))
  div_vort hδ hx := fence_div r vort norm_vort h hδ hx
    (fun _ g => g.div_vort hδ hx)
  div_tangent hδ hx := fence_div r tangent
    (fun v => (norm_fst_le v.2.2).trans ((norm_snd_le _).trans (norm_snd_le _))) h hδ hx
    (fun _ g => g.div_tangent hδ hx)

omit [FarApart] in
private lemma fence_narrow (L : Voxel →L[𝓡] AsymptoticVector3) {p} (hp : p ∈ T.dom)
    (b : ∀ Y, Box T s Y → Narrow T p.2 (L (Y p))) :
    Narrow T p.2 (L (X p)) where
  size := h.test (obs_eval L hp) (by trop [levels r hp.2]) (fun Y g => (b Y g).size)
  vert := h.test (obs_eval (vert.comp L) hp) (by trop [levels r hp.2]) (fun Y g => (b Y g).vert)
  normal := by
    rw [← normalk_apply]
    refine h.test (obs_eval ((normalk T p.2).comp L) hp) (Real.exp_pos _).le (fun Y g => ?_)
    rw [ContinuousLinearMap.comp_apply, normalk_apply]
    exact (b Y g).normal

lemma fence_box : Box T s X where
  toAdmissible := fence_admissible r h
  shift hx := h.test (obs_eval shift hx) (Real.exp_pos _).le (fun _ g => g.shift hx)
  disp hx := h.test (obs_eval disp hx) (Real.exp_pos _).le (fun _ g => g.disp hx)
  weight hx := h.test (obs_eval weight hx) (Real.exp_pos _).le (fun _ g => g.weight hx)
  vort hx := fence_narrow r h vort hx (fun _ g => g.vort hx)
  tangent hx := fence_narrow r h tangent hx (fun _ g => g.tangent hx)
  weak hδ x hx q hq qs φ n k b :=
    h.test (obs_weak hx (by trop [qs]) hδ n.ni k (fun y => (b y).norm))
      (by trop [hq]) fun _ g => g.weak hδ x hx q hq qs φ n k b

end

theorem localBox_aux (r : T.Ready) : Sig.LocalBox T.dom (Box T s) where
  zero := fence_box r (fence_zero ..)
  add := fun _ _ h g => fence_box r ((fenced h).add (fenced g))
  smul := fun _ _ ha h => fence_box r ((fenced h).smul ha)
  bound := ⟨1, boxBound_aux r⟩
  closed := fun _ _ h e => fence_box r (fence_lim r (fun i => fenced (h i)) e)
  ni := fun _ h => h.reg.ni
  avg := fun _ h n => by
    rw [← uIcc_of_le zero_le_one] at h n
    exact fence_box r (fence_avg r (fun t ht => fenced (h t ht)) n)

end

end HarmonicTransfer.BufferedCylinder.Dynamics

end

end OAI.MathematicalPhysics.NavierStokes
