module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Time
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Rules
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.RuleAux
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLeibniz
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcColumns
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDom
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections

/-!
# Rectangular regularity: auxiliary lemmas
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.TimeAux

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Topology
open scoped Accelerate FastAdditive

/-! ## Mixed regularity via difference quotients

We use spatial equicontinuity locally in the parameters. This lets us upgrade
pointwise continuity in time to joint continuity, and to continuity in time
of a partial derivative via difference quotients converging locally uniformly.

The same uniform convergence argument commutes partials with time derivatives.
-/

section
open Extensions
variable {A E F ι : Type} [TopologicalSpace A]
  [NormedAddCommGroup E] [NormedAddCommGroup F]

def Joint (s : Set A) (f : A → E → F) :=
  ∀ t ∈ s, ∀ x, ContinuousAt (Function.uncurry f) (t, x)

/-- Equicontinuity in space, locally in the parameter. -/
def Equi (s : Set A) (f : A → E → F) :=
  ∀ t ∈ s, ∀ x, Tendsto (fun p => f p.1 p.2 - f p.1 x) (𝓝 (t, x)) (𝓝 0)

variable {s : Set A} {f : A → E → F}

lemma Joint.equi (hf : Joint s f) : Equi s f := by
  intro t ht x
  have h : Tendsto (fun p : A × E => (p.1, x)) (𝓝 (t, x)) (𝓝 (t, x)) :=
    continuousAt_fst.prodMk_nhds continuousAt_const
  simpa only [sub_self] using! (hf t ht x).tendsto.sub ((hf t ht x).tendsto.comp h)

lemma Equi.joint (hf : Equi s f) (hc : ∀ t ∈ s, ∀ x, ContinuousAt (f · x) t) :
    Joint s f := by
  intro t ht x
  have h : Tendsto (fun p => f p.1 x) (𝓝 (t, x)) (𝓝 (f t x)) :=
    (hc t ht x).tendsto.comp continuousAt_fst
  simpa only [sub_add_cancel, zero_add] using! (hf t ht x).add h

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

lemma equi_of_fderiv (hs : IsOpen s)
    (hd : ∀ t ∈ s, Differentiable ℝ (f t))
    {C : E → ℝ} (hc : Continuous C)
    (hb : ∀ t ∈ s, ∀ x, ‖fderiv ℝ (f t) x‖ ≤ C x) :
    Equi s f := by
  intro t ht x
  let B := C x + 1
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp
    ((hc.continuousAt (x := x)).preimage_mem_nhds (gt_mem_nhds (show C x < B from lt_add_one _)))
  apply squeeze_zero_norm' (a := fun p => B * ‖p.2 - x‖)
  · filter_upwards [prod_mem_nhds (hs.mem_nhds ht) (Metric.ball_mem_nhds x hr)] with p hp
    exact (convex_ball x r).norm_image_sub_le_of_norm_fderiv_le (fun z _ => hd _ hp.1 z)
      (fun z hz => (hb _ hp.1 z).trans (show C z < B from h hz).le)
      (Metric.mem_ball_self hr) hp.2
  · have h : ContinuousAt (fun p : A × E => B * ‖p.2 - x‖) (t, x) := by fun_prop
    simpa using h.tendsto

variable [Axes E ι]

lemma equi_of_pd [Fintype ι] (hs : IsOpen s) (hd : ∀ t ∈ s, Differentiable ℝ (f t))
    (h : ∀ i, ∃ C : E → ℝ, Continuous C ∧
      ∀ t ∈ s, ∀ x, ‖pd i (f t) x‖ ≤ C x) :
    Equi s f := by
  choose C hc hb using h
  refine equi_of_fderiv hs hd (C := fun x => ∑ i, ‖columnL E F i‖ * C i x)
    (continuous_finsetSum _ fun i _ => continuous_const.mul (hc i)) ?_
  intro t ht x
  rw [← sum_columnL_pd]
  exact (norm_sum_le _ _).trans <| Finset.sum_le_sum fun i _ =>
    ((columnL E F i).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb i t ht x) (norm_nonneg _))

private def quot (g : E → F) (i : ι) (x : E) (h : ℝ) : F :=
  h⁻¹ • (g (x + h • axis E i) - g x)

private lemma quot_error {g : E → F} (hg : Differentiable ℝ g)
    {x : E} {i : ι} {r : ℝ} (hr : 0 < r) {ε : ℝ}
    (hb : ∀ h ∈ Metric.ball (0 : ℝ) r,
      dist (pd i g (x + h • axis E i)) (pd i g x) ≤ ε)
    {h : ℝ} (hh : h ∈ Metric.ball 0 r) (hn : h ≠ 0) :
    dist (pd i g x) (quot g i x h) ≤ ε := by
  let G (h : ℝ) := g (x + h • axis E i) - h • pd i g x
  have hd (h : ℝ) : HasDerivAt G (pd i g (x + h • axis E i) - pd i g x) h :=
    ((hg _).along_path (hasDerivAt_affine x (axis E i) h) rfl).sub
      (by simpa only [one_smul] using (hasDerivAt_id' h).smul_const (pd i g x))
  have hmv := (convex_ball _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hd t).hasDerivWithinAt) (C := ε)
    (fun t ht => by rw [← dist_eq_norm]; exact hb t ht) (Metric.mem_ball_self hr) hh
  rw [dist_comm, dist_eq_norm]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hn)
  rw [mul_comm _ ‖h‖, ← norm_smul, smul_sub, quot, smul_inv_smul₀ hn, sub_right_comm]
  simpa only [G, zero_smul, add_zero, sub_zero] using hmv

private lemma locally_quot (hd : ∀ t ∈ s, Differentiable ℝ (f t)) (x : E) {i : ι}
    (he : Equi s (fun t => pd i (f t))) :
    TendstoLocallyUniformlyOn (fun h t => quot (f t) i x h)
      (fun t => pd i (f t) x) (𝓝[≠] 0) s := by
  apply Metric.tendstoLocallyUniformlyOn_iff.mpr
  intro ε hε t ht
  have hx : Tendsto (fun p : A × ℝ => (p.1, x + p.2 • axis E i)) (𝓝 (t, 0)) (𝓝 (t, x)) := by
    have h : ContinuousAt (fun p : A × ℝ => (p.1, x + p.2 • axis E i)) (t, 0) := by fun_prop
    simpa using h.tendsto
  obtain ⟨u, hu, v, hv, h⟩ := mem_nhds_prod_iff.mp
    ((he t ht x).norm.comp hx
      (gt_mem_nhds (show ‖(0 : F)‖ < ε / 2 by simpa only [norm_zero] using half_pos hε)))
  obtain ⟨r, hr, hrv⟩ := Metric.mem_nhds_iff.mp hv
  refine ⟨s ∩ u, inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hu), ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 hr)]
    with z hz hz' a ha
  refine (quot_error (hd a ha.1) hr ?_ hz' hz).trans_lt (half_lt_self hε)
  intro y hy
  rw [dist_eq_norm]
  exact le_of_lt (h (a := (a, y)) ⟨ha.2, hrv hy⟩)

lemma continuousOn_pd (hd : ∀ t ∈ s, Differentiable ℝ (f t)) {i : ι}
    (hc : ∀ x, ContinuousOn (f · x) s)
    (he : Equi s (fun t => pd i (f t))) (x : E) :
    ContinuousOn (fun t => pd i (f t) x) s :=
  (locally_quot hd x he).continuousOn
    (Eventually.of_forall (fun _ => continuousOn_const.smul ((hc _).sub (hc _)))).frequently

lemma hasDeriv_pd {s : Set ℝ} (hs : IsOpen s) {f g : ℝ → E → F}
    (hf : ∀ t ∈ s, Differentiable ℝ (f t)) (hg : ∀ t ∈ s, Differentiable ℝ (g t))
    (hd : ∀ t ∈ s, ∀ x, HasDerivAt (f · x) (g t x) t)
    {i : ι} (hc : Joint s (fun t => pd i (g t))) :
    ∀ t ∈ s, ∀ x, HasDerivAt (fun v => pd i (f v) x) (pd i (g t) x) t :=
  fun _ ht x => hasDerivAt_of_tendstoLocallyUniformlyOn
    (f := fun h t => quot (f t) i x h)
    hs (locally_quot hg x hc.equi)
    (Eventually.of_forall fun _ t ht => ((hd t ht _).sub (hd t ht _)).const_smul _)
    (fun t ht => ((hf t ht x).hasFDerivAt.hasLineDerivAt _).tendsto_slope_zero) ht

end

/-! ## Ordinary calculus in the time variable -/

variable {d : ℕ} {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

section
variable {I : Set ℝ} {f : ℝ → E} {k : ℕ∞}

private lemma cOn_conv (h : IsOpen I) : COn k f I ↔ ContDiffOn ℝ k f I :=
  ⟨fun hf t ht => (hf t ht).contDiffWithinAt, fun hf _ ht => hf.contDiffAt (h.mem_nhds ht)⟩

lemma cOn_zero (h : IsOpen I) : COn 0 f I ↔ ContinuousOn f I := by
  rw [cOn_conv h]; exact contDiffOn_zero

lemma cOn_succ (h : IsOpen I) : COn (k + 1) f I ↔
    DifferentiableOn ℝ f I ∧ COn k (deriv f) I := by
  rw [cOn_conv h, cOn_conv h, WithTop.coe_add, WithTop.coe_one,
    contDiffOn_succ_iff_deriv_of_isOpen h]
  simp only [WithTop.coe_ne_top, false_implies, true_and]

variable {a b : ℝ → Symb d E}

lemma dts_add_order (i j : ℕ) (a : ℝ → Symb d E) :
    dts i (dts j a) = dts (i + j) a := by
  induction i with
  | zero => simp only [dts, zero_add]
  | succ i ih => rw [dts, ih, Nat.succ_add]; rfl

lemma eqOn_dt (h : IsOpen I) (hab : Set.EqOn a b I) :
    Set.EqOn (dt a) (dt b) I := by
  intro t ht
  funext z
  apply EventuallyEq.deriv_eq
  exact (h.eventually_mem ht).mono fun t ht => congrFun (hab ht) z

lemma eqOn_dts (h : IsOpen I) (hab : Set.EqOn a b I) (j : ℕ) :
    Set.EqOn (dts j a) (dts j b) I := by
  induction j with
  | zero => exact hab
  | succ _ ih => exact eqOn_dt h ih

lemma cOn_dts (h : IsOpen I) (j : ℕ) {z : X d × X d}
    (ha : COn (k + j) (a · z) I) :
    COn k (fun t => dts j a t z) I := by
  induction j generalizing k with
  | zero =>
    rw [Nat.cast_zero, add_zero] at ha
    exact ha
  | succ j ih =>
    rw [Nat.cast_succ, add_comm _ 1, ← add_assoc] at ha
    exact ((cOn_succ h).mp (ih ha)).2

end

/-! ## Towers of derivatives

Build a `TS` estimate by independently producing the tower of time derivatives.
Each level must be continuous with symbol estimates (`Base`), with a single-step
relationship to the next (`Step`).
-/

variable {P : Plan d} {T : Clock} {q k k' : ℕ∞} {m n : ℝ} {s t : ℋ ℝ}
  {a a' b b' : ℋ (ℝ → Symb d E)}

structure Base (P : Plan d) (T : Clock) (m : ℝ) (s : ℋ ℝ)
    (a : ℋ (ℝ → Symb d E)) (k : ℕ∞) : Prop where
  eval (t : ℋ ℝ) : Ev (t ∈ T.dom) → P.S m s (a t) k
  joint (w : List (Letter d)) : w.length ≤ k →
    Ev (Joint T.dom (fun t => pds w (a t)))

def Step (T : Clock) (a b : ℋ (ℝ → Symb d E)) :=
  Ev (∀ t ∈ T.dom, ∀ z, HasDerivAt (a · z) (b t z) t)

lemma Step.eq (h : Step T a b) : Ev (Set.EqOn (dt a) b T.dom) := by
  evt [h]
  exact fun t ht => funext fun z => (h t ht z).deriv

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma Joint.congr {I : Set ℝ} {f g : ℝ → E → F} (hf : Joint I f)
    (hI : IsOpen I) (h : Set.EqOn f g I) :
    Joint I g := by
  intro t ht z
  apply (hf t ht z).congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.preimage_mem_nhds (hI.mem_nhds ht)] with p hp
  exact congrFun (h hp).symm p.2

lemma Base.congr (ha : Base P T m s a k) (h : Ev (Set.EqOn a b T.dom)) :
    Base P T m s b k where
  eval t ht := (ha.eval t ht).congr (by evt [h, ht]; exact h ht)
  joint w hw := by
    evt [ha.joint w hw, T.isOpen, h] with ha ho h
    exact ha.congr ho fun _ ht => congrArg _ (h ht)

lemma Base.cont (ha : Base P T m s a k) :
    Ev (∀ z, ContinuousOn (a · z) T.dom) := by
  evt [ha.joint [] (by simp)] with h
  intro z t ht
  exact ((h t ht z).comp (f := fun t => (t, z))
    (continuousAt_id.prodMk_nhds continuousAt_const)).continuousWithinAt

lemma base_dts (ha : P.TS T q m s a k) (j : ℕ) (hj : j ≤ q) :
    Base P T (m + j * T.cost) (s * T.scale ^ j) (dts j a) k :=
  ⟨ha.symbol j hj, ha.joint j hj⟩

lemma step_dts (ha : P.TS T q m s a k) (j : ℕ) (hj : (j + 1 : ℕ) ≤ q) :
    Step T (dts j a) (dts (j + 1) a) := by
  evt [ha.time (j + 1) hj, T.isOpen] with h ho
  intro t ht z
  have hh := h z
  rw [Nat.cast_succ, add_comm] at hh
  exact ((cOn_dts ho j hh) t ht).diff1.hasDerivAt

lemma chain_dts (A : ℕ → ℋ (ℝ → Symb d E))
    (hs : ∀ j : ℕ, (j + 1 : ℕ) ≤ q → Step T (A j) (A (j + 1)))
    (j : ℕ) (hj : j ≤ q) :
    Ev (Set.EqOn (dts j (A 0)) (A j) T.dom) := by
  induction j with
  | zero => exact Ev.all fun [_] {_} _ => rfl
  | succ j ih =>
    evt [ih ((Nat.cast_le.mpr (Nat.le_succ j)).trans hj), T.isOpen, (hs j hj).eq]
      with ih ho hd
    exact (eqOn_dt ho ih).trans hd

private lemma chain_time (A : ℕ → ℋ (ℝ → Symb d E)) (n : ℕ)
    (hc : ∀ j : ℕ, j ≤ n → Ev (∀ z, ContinuousOn (A j · z) T.dom))
    (hs : ∀ j : ℕ, j + 1 ≤ n → Step T (A j) (A (j + 1))) :
    Ev (∀ z, COn n (A 0 · z) T.dom) := by
  induction n generalizing A with
  | zero =>
    evt [hc 0 le_rfl, T.isOpen] with hc ho
    rw [Nat.cast_zero]
    exact fun z => (cOn_zero ho).mpr (hc z)
  | succ n ih =>
    have next := ih (fun j => A (j + 1))
      (fun j hj => hc (j + 1) (Nat.succ_le_succ hj))
      (fun j hj => hs (j + 1) (Nat.succ_le_succ hj))
    evt [hs 0 (by omega), T.isOpen, next] with hd ho next
    intro z
    rw [Nat.cast_succ, cOn_succ ho]
    refine ⟨fun t ht => (hd t ht z).differentiableAt.differentiableWithinAt,
      fun t ht => CAt.congr (next z t ht) ?_⟩
    exact (ho.eventually_mem ht).mono fun t ht => (hd t ht z).deriv

lemma tower (A : ℕ → ℋ (ℝ → Symb d E))
    (hb : ∀ j : ℕ, j ≤ q → Base P T (m + j * T.cost) (s * T.scale ^ j) (A j) k)
    (hs : ∀ j : ℕ, (j + 1 : ℕ) ≤ q → Step T (A j) (A (j + 1))) :
    P.TS T q m s (A 0) k := by
  have h (j : ℕ) (hj : j ≤ q) :
      Base P T (m + j * T.cost) (s * T.scale ^ j) (dts j (A 0)) k :=
    (hb j hj).congr ((chain_dts A hs j hj).mono fun he => he.symm)
  exact
    { time := fun j hj => chain_time A j
        (fun i hi => (hb i ((Nat.cast_le.mpr hi).trans hj)).cont)
        (fun i hi => hs i ((Nat.cast_le.mpr hi).trans hj))
      joint := fun j hj => (h j hj).joint
      symbol := fun j hj => (h j hj).eval }

/-! ## Spatial derivatives -/

lemma cAt_ev (ha : ∀ t : ℋ ℝ, Ev (t ∈ T.dom) → P.S m s (a t) k)
    (j : ℕ) (hj : j ≤ k) :
    Ev (∀ t ∈ T.dom, ∀ z, CAt j (a t) z) :=
  Ev.forall_iff.mpr fun t => Ev.imp_iff.mpr fun ht => (ha t ht).cAt j hj

lemma Base.pds (ha : Base P T m s a k)
    (w : List (Letter d)) (hw : k' + w.length ≤ k) :
    Base P T (m + P.deg w) s (fun t => pds w (a t)) k' where
  eval t ht := (ha.eval t ht).pds' w hw
  joint v hv := by
    simp_rw [← pds_append]
    apply ha.joint
    rw [List.length_append, Nat.cast_add]
    exact (add_le_add_left hv _).trans hw

/-- Apply phase derivatives to the whole tower of time derivatives.
Difference quotients, converging locally uniformly one level up, give commutation. -/
lemma step_pds (h : P.TS T q m s a k)
    (w : List (Letter d)) (hw : w.length ≤ k) :
    ∀ j : ℕ, (j + 1 : ℕ) ≤ q →
      Step T (fun t => pds w (dts j a t)) (fun t => pds w (dts (j + 1) a t)) := by
  intro j hj
  have ha := base_dts h j ((Nat.cast_le.mpr (Nat.le_succ _)).trans hj)
  have hb := base_dts h _ hj
  induction w with
  | nil => exact step_dts h j hj
  | cons i w ih =>
    evt [ih ((Nat.cast_le.mpr (Nat.le_succ _)).trans hw), cAt_ev ha.eval _ hw,
      cAt_ev hb.eval _ hw, hb.joint _ hw, T.isOpen] with ih ha hb hc ho
    refine hasDeriv_pd ho
      (fun t ht z => ((ha t ht z).pds w ?_).diff1)
      (fun t ht z => ((hb t ht z).pds w ?_).diff1)
      ih hc
    all_goals rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_comm]

/-! ## Algebra -/

lemma base_const {a : ℋ (Symb d E)} (ha : P.S m s a k) :
    Base P T m s (fun _ => a) k where
  eval _ _ := ha
  joint w hw := by
    evt [ha.cAt _ hw] with h
    intro _ _ z
    exact ((h z).pds w (l := 0) (zero_add _).le).continuousAt.comp
      (f := Prod.snd) continuousAt_snd

lemma Base.add (ha : Base P T m s a k) (hb : Base P T m s b k) :
    Base P T m s (a + b) k where
  eval t ht := (ha.eval t ht).add (hb.eval t ht)
  joint w hw := by
    evt [ha.joint w hw, hb.joint w hw, cAt_ev ha.eval _ hw, cAt_ev hb.eval _ hw,
      T.isOpen] with ja jb ca cb ho
    exact Joint.congr (f := fun t z => StableAttractors.pds w (a t) z + StableAttractors.pds w (b t) z)
      (fun t ht z => (ja t ht z).add (jb t ht z)) ho
      (fun t ht => funext fun z => (pds_add w (ca t ht z) (cb t ht z)).symm)

lemma Step.add (ha : Step T a a') (hb : Step T b b') :
    Step T (a + b) (a' + b') := by
  evt [ha, hb]
  exact fun t ht z => (ha t ht z).add (hb t ht z)

lemma Base.map (ha : Base P T m s a k) (L : E →L[ℝ] F) :
    Base P T m s (fun t z => L (a t z)) k where
  eval t ht := (ha.eval t ht).map L
  joint w hw := by
    evt [ha.joint w hw, cAt_ev ha.eval _ hw, T.isOpen] with ja ca ho
    exact Joint.congr (f := fun t z => L (StableAttractors.pds w (a t) z))
      (fun t ht z => L.continuous.continuousAt.comp (ja t ht z)) ho
      (fun t ht => funext fun z => (pds_clm L w (ca t ht z)).symm)

lemma Step.map (ha : Step T a a') (L : E →L[ℝ] F) :
    Step T (fun t z => L (a t z)) (fun t z => L (a' t z)) := by
  evt [ha]
  exact fun t ht z => L.hasFDerivAt.comp_hasDerivAt t (ha t ht z)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
private lemma joint_sum {α : Type} (l : List α) (f : ℋ (α → ℝ → E → F))
    (h : ∀ i ∈ l, Ev (Joint T.dom (f i))) :
    Ev (Joint T.dom (fun t x => (l.map (fun i => f i t x)).sum)) := by
  induction l with
  | nil => exact Ev.all fun _ _ _ => continuousAt_const
  | cons i l ih =>
    evt [h i List.mem_cons_self, ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]
      with h ih
    intro t ht x
    simp only [List.map_cons, List.sum_cons]
    exact (h t ht x).add (ih t ht x)

lemma Base.bilin (ha : Base P T m s a k) {b : ℋ (ℝ → Symb d F)}
    (hb : Base P T n t b k) (L : E →L[ℝ] F →L[ℝ] G) :
    Base P T (m + n) (s * t) (fun t z => L (a t z) (b t z)) k where
  eval t ht := (ha.eval t ht).bilin (hb.eval t ht) L
  joint w hw := by
    have hj (p : List (Letter d) × List (Letter d)) (hp : p ∈ splits w) :
        Ev (Joint T.dom (fun t z => L (StableAttractors.pds p.1 (a t) z) (StableAttractors.pds p.2 (b t) z))) := by
      have hp' := (splits_perm hp).length_eq
      rw [List.length_append] at hp'
      evt [ha.joint p.1 ((Nat.cast_le.mpr (by omega)).trans hw),
        hb.joint p.2 ((Nat.cast_le.mpr (by omega)).trans hw)] with ja jb
      exact fun t ht z =>
        (L.continuous.continuousAt.comp (ja t ht z)).clm_apply (jb t ht z)
    evt [joint_sum (splits w) _ hj, cAt_ev ha.eval _ hw, cAt_ev hb.eval _ hw,
      T.isOpen] with hj ca cb ho
    exact hj.congr ho fun t ht => funext fun z =>
      (pds_bilinear L w (ca t ht z) (cb t ht z)).symm

lemma Step.bilin (ha : Step T a a') {b b' : ℋ (ℝ → Symb d F)}
    (hb : Step T b b') (L : E →L[ℝ] F →L[ℝ] G) :
    Step T (fun t z => L (a t z) (b t z))
      (fun t z => L (a' t z) (b t z) + L (a t z) (b' t z)) := by
  evt [ha, hb]
  exact fun t ht z => (L.hasFDerivAt.comp_hasDerivAt t (ha t ht z)).clm_apply (hb t ht z)

/-! ## Recovering joint continuity -/

lemma envelope (ha : ∀ t : ℋ ℝ, Ev (t ∈ T.dom) → P.S m s (a t) k) :
    Ev (∃ C : X d × X d → ℝ, Continuous C ∧ ∀ t ∈ T.dom, ∀ z, ‖a t z‖ ≤ C z) := by
  obtain ⟨c, _, hc⟩ := Gauge.Dom.uniform (G := P.g)
    (x := fun p : ℝ × (X d × X d) => a p.1 p.2)
    (a := fun p => s * P.L p.2.2 ^ m) (p := fun p => p.1 ∈ T.dom)
    (fun p hp => (ha p.1 hp).val p.2)
  evt [hc, P.one_le_R] with hc hR
  have hL : Continuous fun z : X d × X d => P.L z.2 :=
    (continuous_const.add (continuous_snd.dotProduct continuous_snd)).sqrt
  refine ⟨fun z => c * |s * P.L z.2 ^ m|, ?_, fun t ht z => hc.2 (t, z) ht⟩
  exact continuous_const.mul (continuous_const.mul (hL.rpow_const fun z =>
    Or.inl (zero_lt_one.trans_le (hR.trans (P.R_le_L z.2))).ne')).abs

open RuleAux

/-- Upgrade to joint continuity of all phase derivatives using smooth symbol bounds,
hence spatial equicontinuity of all these derivatives. -/
lemma base_of_time (ha : ∀ t : ℋ ℝ, Ev (t ∈ T.dom) → P.S m s (a t))
    (hc : Ev (∀ z, ContinuousOn (a · z) T.dom)) :
    Base P T m s a ⊤ := by
  have hd (w : List (Letter d)) :
      Ev (∀ t ∈ T.dom, Differentiable ℝ (pds w (a t))) :=
    Ev.forall_iff.mpr fun t => Ev.imp_iff.mpr fun ht => ((ha t ht).pds w).diff le_top
  have he (w : List (Letter d)) :
      Ev (Equi T.dom (fun t => pds w (a t))) := by
    have hb : Ev (∀ i, ∃ C : X d × X d → ℝ, Continuous C ∧
        ∀ t ∈ T.dom, ∀ z, ‖pd i (pds w (a t)) z‖ ≤ C z) :=
      ev_all.mpr fun i => envelope (a := fun t => pds (i :: w) (a t))
        (fun t ht => (ha t ht).pds _)
    evt [T.isOpen, hd w, hb] with ho hd hb
    exact equi_of_pd ho hd hb
  have hcp (w : List (Letter d)) :
      Ev (∀ z, ContinuousOn (fun t => pds w (a t) z) T.dom) := by
    induction w with
    | nil => exact hc
    | cons i w ih =>
      evt [hd w, ih, he (i :: w)] with hd ih he
      exact continuousOn_pd hd ih he
  refine ⟨ha, fun w _ => ?_⟩
  evt [he w, T.isOpen, hcp w] with he ho hc
  exact he.joint fun _ ht z => (hc z).continuousAt (ho.mem_nhds ht)

lemma time_dom {U : Clock} {ξ : ℋ (X d)}
    (h : P.g.Dom (s * P.L ξ ^ m) (t * P.L ξ ^ n))
    (hc : P.g.Dom (T.scale * P.L ξ ^ T.cost) (U.scale * P.L ξ ^ U.cost)) (j : ℕ) :
    P.g.Dom (s * T.scale ^ j * P.L ξ ^ (m + j * T.cost))
      (t * U.scale ^ j * P.L ξ ^ (n + j * U.cost)) := by
  have e (s : ℋ ℝ) (m : ℝ) (T : Clock) :
      Ev (s * P.L ξ ^ m * (T.scale * P.L ξ ^ T.cost) ^ j =
        s * T.scale ^ j * P.L ξ ^ (m + j * T.cost)) := by
    evt [P.L_pos ξ] with hp
    rw [mul_comm _ T.cost, Real.rpow_add hp, Real.rpow_mul_natCast hp.le, mul_pow,
      mul_mul_mul_comm]
  exact ((h.mul (hc.pow j)).congr (e s m T)).congr_right (e t n U)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.TimeAux
