module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Spin.Differential
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEBanach
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Screen transport

Parallel transport in spatial representatives via ordinary spacetime
transport, using parallelism of the raised null covector and metric
compatibility along the Hamilton ODE. Pointwise rotation law on the
screen, integrated angles on momentum patches.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Spin

set_option autoImplicit false
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix
open Bichar _root_.Set _root_.Filter
open scoped Topology _root_.Matrix Matrix.Norms.Elementwise _root_.ContDiff
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable {g f : Met} {z : V 4} {p : V 3} {s t u r : ℝ} {a : Phase}
variable {e : Pair} {k : Fin 3} {n : ℕ∞ω}

section Coefficients

lemma cd_coeffJet {G : Mat 4 4} (hs : Sliced G) (hp : p ≠ 0) (D : V 4 →L[ℝ] Mat 4 4) :
    ContDiffAt ℝ n (fun x => Matrix.of fun i j =>
      -connection x.1 x.2.1 (tang x.1 x.2.2) (Pi.single j 1) i) (G, D, p) := by
  have dt : ContDiffAt ℝ n (fun x => tang x.1 x.2.2) (G, D, p) :=
    (cd_tang hs hp).comp (G, D, p) (f := fun y => (y.1, y.2.2))
      (contDiffAt_fst.prodMk contDiffAt_snd.snd)
  refine contDiffAt_matrix.mpr fun i j => ?_
  have dc := cd_connection contDiffAt_fst contDiffAt_snd.fst dt
    (contDiffAt_const (c := Pi.single j 1)) hs.det_ne
  exact (contDiffAt_pi.mp dc i).neg

variable {ι : Type*} {l : Filter ι}
  {gi : ι → Met}

lemma tends_parCoeff
    (hg : TendsCAt (n + 1) l gi g z) (hs : Sliced (g z)) (hp : p ≠ 0) :
    TendsCAt n l (fun i y => parCoeff (gi i) y.1 y.2)
      (fun y => parCoeff g y.1 y.2) (z, p) := by
  have d := tendsCAt_id (n := n) (l := l) (x := (z, p))
  exact ((d.fst.andThen (hg.of_le (by simp))).prodMk
    ((d.fst.andThen (hg.fderiv_right le_rfl)).prodMk d.snd)).post
    (cd_coeffJet hs hp _)

lemma cd_parCoeff (hg : Regular g z) (hp : p ≠ 0) :
    ContDiffAt ℝ 1 (fun y => parCoeff g y.1 y.2) (z, p) :=
  (tends_parCoeff (l := pure ()) hg.cd.tendsCAt hg.sliced hp).contDiffAt

lemma tends_system
    (hg : TendsCAt (n + 1) l gi g (tx s a.1)) (hs : Sliced (g (tx s a.1))) (hp : a.2 ≠ 0) (X) :
    TendsCAt n l (fun i => system (gi i)) (system g) (s, a, X) := by
  have d := tendsCAt_id (n := n) (l := l) (x := (s, a, X))
  have dc := (((d.fst.prodMk d.snd.fst.fst).post (txCLE 3).contDiff.contDiffAt).prodMk
    d.snd.fst.snd).andThen (tends_parCoeff hg hs hp)
  exact ((d.fst.prodMk d.snd.fst).andThen (tends_field hg hs hp)).prodMk
    ((dc.prodMk d.snd.snd).post isBoundedBilinearMap_matrix_mul.contDiff.contDiffAt)

lemma cd_system (hg : ContDiffAt ℝ (n + 1) g (tx s a.1))
    (hs : Sliced (g (tx s a.1))) (hp : a.2 ≠ 0) (X) :
    ContDiffAt ℝ n (system g) (s, a, X) :=
  (tends_system (l := pure ()) hg.tendsCAt hs hp X).contDiffAt

lemma evolution_open (g : Met) : IsOpen (evolution g).domain :=
  (isOpen_domain g).preimage (continuous_fst.prodMk continuous_snd.fst)

lemma cd1_system {q} (hq : q ∈ (evolution g).domain) : ContDiffAt ℝ 1 (system g) q :=
  cd_system hq.1.cd hq.1.sliced hq.2 _

lemma evolution_good (g : Met) : (evolution g).Good :=
  ode_good_of_contDiffOn (evolution_open g) fun _ h => (cd1_system h).contDiffWithinAt

lemma parCoeff_mulVec (g : Met) (z p x) :
    parCoeff g z p *ᵥ x = -Coord.christApply g z (tang (g z) p) x := by
  let L := (Coord.christApply_linear2 (g := g) (x := z) (a := tang (g z) p)).mk' _
  change _ = - L x
  have hx : x = ∑ j, x j • Pi.single j (1 : ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  rw [hx, Matrix.mulVec_sum, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mulVec_smul, Matrix.mulVec_single_one, map_smul, ← smul_neg]
  rfl

end Coefficients

/-- Momentum of the ray from time `s` and phase `a`. -/
abbrev momentum (g : Met) (s : ℝ) (a : Phase) (t : ℝ) := (ray g s a t).2
abbrev coeff (g : Met) (s : ℝ) (a : Phase) (t : ℝ) :=
  parCoeff g (event g s a t) (momentum g s a t)

lemma coeff_continuous (h : Lives g s a t) : ContinuousAt (coeff g s a) t :=
  (cd_parCoeff h.finish.1 h.finish.2).continuousAt.comp
    (f := fun u => (event g s a u, momentum g s a u))
    (h.base_deriv.continuousAt.prodMk h.deriv.continuousAt.snd)

lemma evolution_lives (h : Lives g s a t) (X) : (evolution g).Lives s (a, X) t := by
  have hc : ContinuousOn (coeff g s a) (uIcc s t) :=
    fun _ hu => (coeff_continuous (h.sub hu)).continuousWithinAt
  obtain ⟨B, hs, hd⟩ := exists_homogeneous_ode isPreconnected_uIcc
    (matrixMulB.continuous.comp_continuousOn hc) left_mem_uIcc X
  exact ⟨fun u => (ray g s a u, B u),
    fun _ hu => ⟨(h.sub hu).finish, (h.sub hu).deriv.hasDerivWithinAt.prodMk (hd _ hu)⟩,
    Prod.ext (ray_self ..) hs⟩

lemma ray_of_evolution {X} (h : (evolution g).Lives s (a, X) t) :
    Lives g s a t ∧ ray g s a t = ((evolution g).flow s (a, X) t).1 := by
  obtain ⟨B, d, hs, ht⟩ := h.exists_sol
  rw [← ht]
  exact follows (c := fun u => (B u).1) (fun _ hu => ⟨(d _ hu).1, (d _ hu).2.fst⟩)
    (congrArg _ hs)

@[simp] lemma par_self (g : Met) (s : ℝ) (a : Phase) : par g s a s = 1 := by
  rw [par, Evolution.flow_self]

lemma par_deriv (h : Lives g s a t) :
    HasDerivAt (par g s a) (coeff g s a t * par g s a t) t := by
  have hl := evolution_lives h 1
  have d := ((evolution_good g).sol_flow _ _ _ hl).2.hasDerivAt
    (((evolution_good g).isOpen_life _ _).mem_nhds hl)
  unfold coeff event momentum
  rw [(ray_of_evolution hl).2]
  exact d.snd

lemma par_follows {X : ℝ → Mat 4 4} (h : Lives g s a t)
    (d : ∀ u ∈ uIcc s t, HasDerivAt X (coeff g s a u * X u) u)
    (hs : X s = 1) : par g s a t = X t := by
  have sol : (evolution g).Sol (fun u => (ray g s a u, X u)) (uIcc s t) :=
    fun _ hu => ⟨(h.sub hu).finish, ((h.sub hu).deriv.prodMk (d _ hu)).hasDerivWithinAt⟩
  have w := (evolution_good g).eq_of_sol isPreconnected_uIcc sol left_mem_uIcc right_mem_uIcc
  rw [ray_self, hs] at w
  exact congrArg Prod.snd w

lemma evolution_flow (h : Lives g s a t) (X) :
    (evolution g).flow s (a, X) t = (ray g s a t, par g s a t * X) := by
  have sol : (evolution g).Sol (fun u => (ray g s a u, par g s a u * X)) (uIcc s t) := by
    intro u hu
    have d : HasDerivAt (fun v => par g s a v * X)
        (coeff g s a u * (par g s a u * X)) u := by
      rw [← mul_assoc]
      exact (matrixMulB.flip X).hasFDerivAt.comp_hasDerivAt _ (par_deriv (h.sub hu))
    exact ⟨(h.sub hu).finish, ((h.sub hu).deriv.prodMk d).hasDerivWithinAt⟩
  have w := (evolution_good g).eq_of_sol isPreconnected_uIcc sol left_mem_uIcc right_mem_uIcc
  rwa [ray_self, par_self, one_mul] at w

lemma par_comp (h : Lives g s a t) (hu : Lives g s a u) :
    par g t (ray g s a t) u * par g s a t = par g s a u := by
  have w := (evolution_good g).flow_flow (evolution_lives h 1) (evolution_lives hu 1)
  rw [evolution_flow h, evolution_flow (h.changeStart hu), mul_one] at w
  exact congrArg Prod.snd w

lemma par_mulVec_deriv (h : Lives g s a t) (x) :
    HasDerivAt (fun u => par g s a u *ᵥ x) (coeff g s a t *ᵥ par g s a t *ᵥ x) t := by
  rw [Matrix.mulVec_mulVec]
  exact (mulVecB.flip x).hasFDerivAt.comp_hasDerivAt _ (par_deriv h)

lemma covariant_par (h : Lives g s a t) (x) :
    covariant g (event g s a) (fun u => par g s a u *ᵥ x) t = 0 := by
  have hz : HasDerivAt (event g s a) (tang (g (event g s a t)) _) t := h.base_deriv
  rw [covariant, hz.deriv, (par_mulVec_deriv h _).deriv, coeff, parCoeff_mulVec, neg_add_cancel]

lemma parallel_follows {X : ℝ → V 4} (h : Lives g s a t)
    (dx : ∀ u ∈ uIcc s t, DifferentiableAt ℝ X u)
    (d : ∀ u ∈ uIcc s t, covariant g (event g s a) X u = 0) :
    par g s a t *ᵥ X s = X t := by
  have hc : ContinuousOn (coeff g s a) (uIcc s t) :=
    fun _ hu => (coeff_continuous (h.sub hu)).continuousWithinAt
  refine unique_homogeneous_ode isPreconnected_uIcc (mulVecB.continuous.comp_continuousOn hc)
    (γ := fun u => par g s a u *ᵥ X s) (δ := X)
    (fun _ hu => (par_mulVec_deriv (h.sub hu) _).hasDerivWithinAt)
    ?_ left_mem_uIcc (by simp) right_mem_uIcc
  intro u hu
  have hz : HasDerivAt (event g s a) (tang (g (event g s a u)) _) u := (h.sub hu).base_deriv
  have e := d u hu
  rw [covariant, hz.deriv, add_eq_zero_iff_eq_neg] at e
  change HasDerivWithinAt X (coeff g s a u *ᵥ X u) _ _
  rw [coeff, parCoeff_mulVec, ← e]
  exact (dx _ hu).hasDerivAt.hasDerivWithinAt

private lemma const_of_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : ℝ → E} (d : ∀ u ∈ uIcc s t, HasDerivAt F 0 u) :
    F t = F s := by
  simpa only [intervalIntegral.integral_zero, sub_eq_zero] using
    (intervalIntegral.integral_eq_sub_of_hasDerivAt d intervalIntegrable_const).symm

section Connection
variable [CurvatureAPI]

lemma par_isometric (h : Lives g s a t) :
    pull (g (event g s a t)) (par g s a t) = g (tx s a.1) := by
  have e (x y) : bil (pull (g (event g s a t)) (par g s a t)) x y = bil (g (tx s a.1)) x y := by
    rw [bil_pull]
    have w := const_of_deriv (s := s) (t := t) (F := fun u =>
      bil (g (event g s a u)) (par g s a u *ᵥ x) (par g s a u *ᵥ y))
    rw [w, par_self, Matrix.one_mulVec, Matrix.one_mulVec, event, ray_self]
    intro u hu
    have l := h.sub hu
    have d := hasDerivAt_bil (z := event g s a) l.finish.1 l.base_deriv.differentiableAt
      (par_mulVec_deriv l x).differentiableAt (par_mulVec_deriv l y).differentiableAt
    simpa [covariant_par l, bil] using d
  ext i j
  simpa [bil] using e (Pi.single i 1) (Pi.single j 1)

lemma par_tang (h : Lives g s a t) :
    par g s a t *ᵥ tang (g (tx s a.1)) a.2 =
      (aff (g (event g s a t)) (momentum g s a t) / aff (g (tx s a.1)) a.2) •
        tang (g (event g s a t)) (momentum g s a t) := by
  have e := parallel_follows (X := fun u => aff (g (event g s a u)) (momentum g s a u) •
    tang (g (event g s a u)) (momentum g s a u)) h
    (fun _ hu => (rayJet_of_lives (h.sub hu)).diff_aff.smul
      (rayJet_of_lives (h.sub hu)).diff_tang)
    (fun _ hu => (rayJet_of_lives (h.sub hu)).affine)
  rw [Matrix.mulVec_smul, event, momentum, ray_self] at e
  rw [div_eq_inv_mul, mul_smul, ← e, inv_smul_smul₀ (aff_neg h.start.1.sliced h.start.2).ne]

lemma par_link (h : Lives g s a t) :
    Link (g (tx s a.1)) a.2 (g (event g s a t)) (momentum g s a t) (par g s a t) :=
  Link.of_lift ⟨h.start.1.sliced, h.start.2⟩ (rayJet_of_lives h).beam (par_isometric h)
    (par_tang h)

lemma par_det_pos (h : Lives g s a t) : 0 < (par g s a t).det := by
  by_contra! ht
  have c : ContinuousOn (fun u => (par g s a u).det) (uIcc s t) :=
    fun _ hu => (par_deriv (h.sub hu)).continuousAt.matrix_det.continuousWithinAt
  obtain ⟨u, hu, e⟩ := isPreconnected_uIcc.intermediate_value right_mem_uIcc left_mem_uIcc c
    (show (0 : ℝ) ∈ _ from ⟨ht, by simp⟩)
  exact (par_link (h.sub hu)).det e

lemma move_trans (h : Lives g s a t) {x} (hx : Trans a.2 x) :
    Trans (ray g s a t).2 (move g s a t x) :=
  (par_link h).send_trans hx

lemma moved_pos (h : Lives g s a t) (he : Pos (g (tx s a.1)) a.2 e) :
    Pos (g (tx t (ray g s a t).1)) (ray g s a t).2 (moved g s a t e) :=
  (par_link h).pos he (par_det_pos h)

lemma move_comp (h : Lives g s a t) (hu : Lives g s a u) (x) :
    move g t (ray g s a t) u (move g s a t x) = move g s a u x := by
  have w := ((par_link (h.changeStart hu)).send_mul (par g s a t) x).symm
  rw [par_comp h hu] at w
  simpa only [move, send, event, momentum, h.comp hu] using w

lemma moved_comp (h : Lives g s a t) (hu : Lives g s a u) (e) :
    moved g t (ray g s a t) u (moved g s a t e) = moved g s a u e :=
  funext fun _ => move_comp h hu _

lemma move_diff (h : Lives g s a t) (x) :
    DifferentiableAt ℝ (fun u => move g s a u x) t :=
  (rayJet_of_lives h).straight.proj_diff (par_mulVec_deriv h x).differentiableAt

lemma move_parallel (h : Lives g s a t) (x) :
    proj (g (event g s a t)) (momentum g s a t)
      (covariant g (event g s a) (fun u => move g s a u x) t) = 0 := by
  have w : Straight g (event g s a) (momentum g s a) t := (rayJet_of_lives h).straight
  have eq := w.proj_covariant (par_mulVec_deriv h x).differentiableAt
  rw [covariant_par h, proj_eq (x := 0) _ _ rfl] at eq
  exact eq

lemma turns_moved (h : Lives g s a t) (he : Pos (g (tx s a.1)) a.2 e) :
    Turns g (event g s a) (momentum g s a) (fun u => moved g s a u e) t 0 :=
  ⟨moved_pos h he, fun _ => move_diff h _,
    by rw [zero_smul, neg_zero]; exact move_parallel h _,
    by rw [zero_smul]; exact move_parallel h _⟩

end Connection

lemma moved_rot (g : Met) (s : ℝ) (a : Phase) (t e w) :
    moved g s a t (rot e w) = rot (moved g s a t e) w :=
  sent_rot ..

lemma move_self (g : Met) (s : ℝ) (a : Phase) (x) :
    move g s a s x = proj (g (tx s a.1)) a.2 x := by
  simp [move]

lemma moved_self (he : Pos (g (tx s a.1)) a.2 e) : moved g s a s e = e :=
  funext fun i => (move_self ..).trans (proj_eq _ _ (he.trans i).time)

lemma turns_unique [CurvatureAPI] {z : ℝ → V 4} {p : ℝ → V 3} {e f : ℝ → Pair} {w : ℝ → ℝ}
    (hg : ∀ u ∈ uIcc s t, Regular g (z u))
    (dz : ∀ u ∈ uIcc s t, DifferentiableAt ℝ z u)
    (he : ∀ u ∈ uIcc s t, Turns g z p e u (w u))
    (hf : ∀ u ∈ uIcc s t, Turns g z p f u (w u))
    (hs : e s = f s) :
    e t = f t := by
  have eq : ratio (g (z t)) (e t) (f t) = 1 := by
    rw [const_of_deriv (F := fun u => ratio (g (z u)) (e u) (f u)) (s := s), hs,
      (hf _ left_mem_uIcc).pos.ratio_self]
    intro u hu
    simpa using (he _ hu).ratio_deriv (hg _ hu) (dz _ hu) (hf _ hu)
  have h := (he _ right_mem_uIcc).pos.rot_ratio (hf _ right_mem_uIcc).pos
  rwa [eq, rot_one] at h

lemma moved_follows [CurvatureAPI] (h : Lives g s a t) {E : ℝ → Pair}
    (he : ∀ u ∈ uIcc s t, Turns g (event g s a) (momentum g s a) E u 0) :
    moved g s a t (E s) = E t := by
  have hp := (he _ left_mem_uIcc).pos
  rw [event, momentum, ray_self] at hp
  exact turns_unique (e := fun u => moved g s a u (E s)) (w := fun _ => 0)
    (fun _ hu => (h.sub hu).finish.1) (fun _ hu => (h.sub hu).base_deriv.differentiableAt)
    (fun _ hu => turns_moved (h.sub hu) hp) he (moved_self hp)

/-! ## Local angle -/

/-- Ray in a standard screen patch. -/
structure InPatch (k : Fin 3) (g : Met) (s : ℝ) (a : Phase) (t : ℝ) : Prop where
  lives : Lives g s a t
  ne : ∀ u ∈ uIcc s t, (ray g s a u).2 k ≠ 0

abbrev rate (k : Fin 3) (g : Met) (s : ℝ) (a : Phase) (u : ℝ) :=
  turn k g (event g s a u) (momentum g s a u)

@[simp] lemma turnAngle_self (k g s a) : turnAngle k g s a s = 0 := by simp [turnAngle]

namespace InPatch
variable (h : InPatch k g s a t)
include h

lemma finish : (ray g s a t).2 k ≠ 0 := h.ne _ right_mem_uIcc

lemma start : a.2 k ≠ 0 := by simpa using h.ne _ left_mem_uIcc

lemma sub (hu : u ∈ uIcc s t) : InPatch k g s a u :=
  ⟨h.lives.sub hu, fun _ hv => h.ne _ (uIcc_subset_uIcc left_mem_uIcc hu hv)⟩

lemma eventually :
    ∀ᶠ q in 𝓝 (s, a, t), InPatch k g q.1 q.2.1 q.2.2 := by
  have hs : IsOpen {x : ℝ × Phase | x.2.2 k ≠ 0} :=
    isOpen_ne_fun ((continuous_apply k).comp continuous_snd.snd) continuous_const
  have hseg := (good g).eventually_segment h.lives
    (fun u hu => hs.mem_nhds (h.ne u hu))
  filter_upwards [h.lives.eventually, hseg] with q hl hm
  exact ⟨hl, hm⟩

lemma continuous : ContinuousAt (rate k g s a) t :=
  (cd_turn (m := 1) h.lives.finish.1.cd h.lives.finish.1.sliced h.finish).continuousAt.comp
    (f := fun u => (event g s a u, momentum g s a u))
    (h.lives.base_deriv.continuousAt.prodMk h.lives.deriv.continuousAt.snd)

lemma integrable : IntervalIntegrable (rate k g s a) MeasureTheory.volume s t :=
  ContinuousOn.intervalIntegrable (fun _ hu => (h.sub hu).continuous.continuousWithinAt)

lemma deriv : HasDerivAt (turnAngle k g s a) (rate k g s a t) t := by
  have ho : IsOpen {u | InPatch k g s a u} :=
    isOpen_iff_mem_nhds.mpr fun _ (hu : InPatch ..) =>
      (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)).eventually
        hu.eventually
  exact intervalIntegral.integral_hasDerivAt_right h.integrable
    (ContinuousAt.stronglyMeasurableAtFilter ho (fun _ hu => continuous hu) t h) h.continuous

lemma moved_std [CurvatureAPI] :
    moved g s a t (std k (g (tx s a.1)) a.2) =
      rot (std k (g (tx t (ray g s a t).1)) (ray g s a t).2) (cis (turnAngle k g s a t)) := by
  have w := moved_follows h.lives (E := fun u =>
    rot (std k (g (event g s a u)) (momentum g s a u)) (cis (turnAngle k g s a u)))
    (fun u hu => by
      have j := h.sub hu
      have d := ((rayJet_of_lives j.lives).turns_std j.finish).rotate j.deriv
      unfold rate event momentum at d
      rw [sub_self] at d
      exact d)
  simpa [event, momentum, cis_zero, rot_one] using w

lemma rev : InPatch k g t (ray g s a t) s := by
  refine ⟨h.lives.rev, fun u hu => ?_⟩
  rw [uIcc_comm] at hu
  rw [h.lives.comp (h.lives.sub hu)]
  exact h.ne u hu

lemma trans (j : InPatch k g t (ray g s a t) u) : InPatch k g s a u := by
  refine ⟨h.lives.trans j.lives, fun v hv => ?_⟩
  rcases uIcc_subset_uIcc_union_uIcc (b := t) hv with hv | hv
  · exact h.ne v hv
  · rw [← h.lives.comp (h.lives.trans (j.lives.sub hv))]
    exact j.ne v hv

lemma changeStart (j : InPatch k g s a u) : InPatch k g t (ray g s a t) u :=
  h.rev.trans (by rwa [h.lives.back])

lemma comp (j : InPatch k g s a u) :
    turnAngle k g s a t + turnAngle k g t (ray g s a t) u = turnAngle k g s a u := by
  have he : turnAngle k g t (ray g s a t) u = ∫ v in t..u, rate k g s a v :=
    intervalIntegral.integral_congr fun v hv => by
      have l := (h.changeStart j).lives.sub hv
      rw [h.lives.comp (h.lives.trans l)]
      rfl
  rw [he]
  exact intervalIntegral.integral_add_adjacent_intervals h.integrable
    (h.integrable.symm.trans j.integrable)

end InPatch

/-! ## Homogeneity -/

lemma par_dead (h : ¬ Lives g s a t) : par g s a t = 1 := by
  rw [par, Evolution.flow, dite_eq_right (fun l => h (ray_of_evolution l).1)]

lemma par_rescale (hr : 0 < r) : par g s (rescale r a) t = par g s a t := by
  by_cases h : Lives g s a t
  · refine par_follows ((lives_rescale hr).mpr h) (fun u hu => ?_) (par_self ..)
    have e : coeff g s (rescale r a) u = coeff g s a u := by
      simp [coeff, event, momentum, parCoeff, ray_rescale hr, tang_smul _ _ hr]
    rw [e]
    exact par_deriv (h.sub hu)
  · rw [par_dead h, par_dead ((lives_rescale hr).not.mpr h)]

lemma move_rescale (hr : 0 < r) : move g s (rescale r a) t = move g s a t := by
  funext x
  simp [move, ray_rescale hr, par_rescale hr, proj, tang_smul _ _ hr]

lemma moved_rescale (hr : 0 < r) : moved g s (rescale r a) t = moved g s a t := by
  funext e i
  simp only [moved, move_rescale hr]

@[simp] lemma moved_normed (g s a t) : moved g s (normed a) t = moved g s a t := by
  obtain ⟨_, hr, e⟩ := exists_rescale a
  rw [e, moved_rescale hr]

lemma inPatch_rescale (hr : 0 < r) : InPatch k g s (rescale r a) t ↔ InPatch k g s a t := by
  have e (u) : (ray g s (rescale r a) u).2 k ≠ 0 ↔ (ray g s a u).2 k ≠ 0 := by
    simp [ray_rescale hr, hr.ne']
  exact ⟨fun h => ⟨(lives_rescale hr).mp h.lives, fun _ hu => (e _).mp (h.ne _ hu)⟩,
    fun h => ⟨(lives_rescale hr).mpr h.lives, fun _ hu => (e _).mpr (h.ne _ hu)⟩⟩

lemma InPatch.angle_rescale [CurvatureAPI] (h : InPatch k g s a t) (hr : 0 < r) :
    turnAngle k g s (rescale r a) t = turnAngle k g s a t := by
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [ray_rescale hr]
  exact turn_rescale (h.lives.sub hu).finish.1 (h.ne _ hu) hr

lemma InPatch.angle_normed [CurvatureAPI] (h : InPatch k g s a t) :
    turnAngle k g s (normed a) t = turnAngle k g s a t := by
  obtain ⟨_, hr, e⟩ := exists_rescale a
  rw [e, h.angle_rescale hr]

/-! ## Germs -/

lemma christ_congr (h : f =ᶠ[𝓝 z] g) : Coord.christApply f z = Coord.christApply g z := by
  rw [← connection_jet, ← connection_jet, h.eq_of_nhds, h.fderiv_eq]

lemma turn_congr (h : f =ᶠ[𝓝 z] g) : turn k f z p = turn k g z p := by
  rw [turn, turn, christ_congr h, h.eq_of_nhds, h.fderiv_eq, force_congr h]

variable {U : Set (V 4)}

lemma par_congr (h : Through g U s a t) (he : ∀ z ∈ U, f =ᶠ[𝓝 z] g) :
    par f s a t = par g s a t := by
  refine par_follows (h.congr he).1.lives (fun u hu => ?_) (par_self ..)
  have e := he _ (h.mem u hu)
  rw [coeff, event, momentum, ((h.sub hu).congr he).2, parCoeff,
    christ_congr e, e.eq_of_nhds]
  exact par_deriv (h.lives.sub hu)

lemma moved_congr (h : Through g U s a t) (he : ∀ z ∈ U, f =ᶠ[𝓝 z] g) :
    moved f s a t = moved g s a t := by
  funext e i
  simp only [moved, move, par_congr h he, (h.congr he).2, (he _ h.finish).eq_of_nhds]

lemma turnAngle_congr (h : Through g U s a t) (he : ∀ z ∈ U, f =ᶠ[𝓝 z] g) :
    turnAngle k f s a t = turnAngle k g s a t := by
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [((h.sub hu).congr he).2]
  exact turn_congr (he _ (h.mem u hu))

/-! ## Time translations -/

lemma christ_translate (b z) : Coord.christApply (fun y => g (y + b)) z =
    Coord.christApply g (z + b) := by
  rw [← connection_jet, ← connection_jet, fderiv_comp_add_right]

lemma turn_translate (b z) : turn k (fun y => g (y + b)) z p = turn k g (z + b) p := by
  rw [turn, turn, christ_translate, fderiv_comp_add_right, force_translate]

lemma coeff_shift (g s a t b) :
    coeff (shift b g) s a t = coeff g (s + b) a (t + b) := by
  simp only [coeff, event, momentum, ray_shift, parCoeff]
  unfold shift
  rw [christ_translate, tx_shift]

lemma par_shift (g s a t b) :
    par (shift b g) s a t = par g (s + b) a (t + b) := by
  by_cases h : Lives (shift b g) s a t
  · refine par_follows (X := fun u => par g (s + b) a (u + b)) h
      (fun u hu => ?_) (par_self ..)
    rw [coeff_shift]
    exact (par_deriv ((lives_shift b).mp (h.sub hu))).comp_add_const _ _
  · rw [par_dead h, par_dead ((lives_shift b).not.mp h)]

lemma moved_shift (g s a t b) :
    moved (shift b g) s a t = moved g (s + b) a (t + b) := by
  funext e i
  simp only [moved, move, ray_shift, par_shift, shift_tx]

lemma turnAngle_shift (k g s a t b) :
    turnAngle k (shift b g) s a t = turnAngle k g (s + b) a (t + b) := by
  unfold turnAngle
  rw [← intervalIntegral.integral_comp_add_right]
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [ray_shift]
  unfold shift
  rw [turn_translate, tx_shift]

/-! ## Conformal invariance -/

lemma Turns.germ {x y : ℝ → V 4} {p q : ℝ → V 3} {E : ℝ → Pair}
    (h : Turns g x p E t r) (he : x =ᶠ[𝓝 t] y) (hp : p t = q t) :
    Turns g y q E t r := by
  refine ⟨?_, h.diff, ?_, ?_⟩
  · rw [← he.eq_of_nhds, ← hp]
    exact h.pos
  · rw [covariant, ← he.eq_of_nhds, ← hp, ← he.deriv_eq]
    exact h.first
  · rw [covariant, ← he.eq_of_nhds, ← hp, ← he.deriv_eq]
    exact h.second

section Conformal
variable [ConformalAPI] [CurvatureAPI]

lemma turnAngle_conformal (h : InPatch k g s a t) (l : Through g U s a t)
    (ho : IsOpen U) (hf : ∀ z ∈ U, Regular f z)
    (hc : ∀ z ∈ U, ∃ r : ℝ, 0 < r ∧ f z = r • g z) :
    turnAngle k f s a t = turnAngle k g s a t := by
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [((l.sub hu).conformal ho hf hc).2]
  exact turn_conformal (hf _ (l.mem u hu)) (h.lives.sub hu).finish.1
    ((ho.eventually_mem (l.mem u hu)).mono hc) (h.ne u hu)

lemma moved_conformal (h : Through g U s a t)
    (ho : IsOpen U) (hf : ∀ z ∈ U, Regular f z)
    {c : V 4 → ℝ} (dc : ∀ z ∈ U, ContDiffAt ℝ 1 c z) (hc : ∀ z ∈ U, c z ≠ 0)
    (eq : ∀ z ∈ U, g z = c z ^ 2 • f z) (he : Pos (g (tx s a.1)) a.2 e) :
    moved f s a t (c (tx s a.1) • e) =
      c (tx t (ray g s a t).1) • moved g s a t e := by
  have hs (z) (hz : z ∈ U) : ∃ r : ℝ, 0 < r ∧ f z = r • g z :=
    ⟨_, inv_pos.mpr (sq_pos_of_ne_zero (hc z hz)),
      by rw [eq z hz, inv_smul_smul₀ (pow_ne_zero _ (hc z hz))]⟩
  let E (u) := c (event g s a u) • moved g s a u e
  have e₀ : E s = c (tx s a.1) • e := by unfold E; rw [event, ray_self, moved_self he]
  rw [← e₀]
  refine moved_follows ((h.conformal ho hf hs).1.lives) (fun u hu => ?_)
  have m := h.mem u hu
  have l := (h.sub hu).lives
  have w := (turns_moved l he).conformal l.finish.1 (hf _ m) (dc _ m) (hc _ m)
    ((ho.eventually_mem m).mono eq) l.base_deriv
  refine w.germ ?_ (congrArg Prod.snd ((h.sub hu).conformal ho hf hs).2.symm)
  have ev : ∀ᶠ v in 𝓝 u, Through g U s a v :=
    (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)).eventually
      ((h.sub hu).eventually ho)
  filter_upwards [ev] with v hv
  rw [event, event, (hv.conformal ho hf hs).2]

end Conformal

/-! ## Convergent metric families -/

variable {A ι : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {l : Filter ι}
  {G : A → Met} {Gi : ι → A → Met} {x : A}

lemma tends_turn_param (hg : PlotAt (n + 1) l Gi G (x, z)) (hp : p k ≠ 0) :
    TendsCAt n l (fun i y => turn k (Gi i y.1.1) y.1.2 y.2)
      (fun y => turn k (G y.1.1) y.1.2 y.2) ((x, z), p) := by
  have d := tendsCAt_id (n := n) (l := l) (x := ((x, z), p))
  have dp : ∀ᶠ y in 𝓝 ((x, z), p), y.2 k ≠ 0 :=
    ((continuous_apply k).comp continuous_snd).continuousAt.eventually_ne hp
  refine (((d.fst.andThen (hg.tends.of_le (by simp))).prodMk
    ((d.fst.andThen (hg.tends.fderiv2 le_rfl)).prodMk d.snd)).post
    (cd_turnJet hg.regular.self_of_nhds.sliced hp _)).congr ?_ ?_
  · filter_upwards [(tendsto_fst.prodMk d.fst.tendsto).eventually hg.eventually_regular,
      tendsto_snd.eventually dp] with y hy he
    exact (turn_jet (patch hy.sliced he) (hy.cd.differentiableAt (by simp))).symm
  · filter_upwards [continuous_fst.continuousAt.eventually hg.regular, dp] with y hy he
    exact (turn_jet (patch hy.sliced he) (hy.cd.differentiableAt (by simp))).symm

/- To include low-regularity convergence, use the affine reparametrization
of each integration interval on [0,1] and the solution operator there. -/

open scoped unitInterval

section Terminal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private def terminal (x : E) (C : C(I, E →L[ℝ] E)) : E :=
  (pathVolterra (nemCLM C)).inverse (.const I x) 1

private lemma invertible (C : C(I, E →L[ℝ] E)) :
    (pathVolterra (nemCLM C)).IsInvertible :=
  (pathVolterra_inverse C.continuous (nemCLM_apply C) C.norm_coe_le_norm).1

private lemma cd_terminal (x : E) (C : C(I, E →L[ℝ] E)) :
    ContDiffAt ℝ n (terminal x) C := by
  have dn := ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := C(I, E →L[ℝ] E))
    (F := C(I, E) →L[ℝ] C(I, E)) (n := n) nemCLM
  have d : ContDiffAt ℝ n (fun A => pathVolterra (nemCLM A)) C :=
    contDiffAt_const.sub (contDiffAt_const.clm_comp dn.contDiffAt)
  have di : ContDiffAt ℝ n ContinuousLinearMap.inverse (pathVolterra (nemCLM C)) := by
    obtain ⟨e, he⟩ := invertible C
    rw [← he]
    exact contDiffAt_map_inverse e
  exact (ContinuousMap.evalCLM ℝ (1 : I)).contDiff.contDiffAt.comp C
    ((di.comp C d).clm_apply contDiffAt_const)

private lemma terminal_eq (C : C(I, E →L[ℝ] E)) (γ : C(I, E))
    (h : PathDeriv γ (fun u => C u (γ u))) : terminal (γ 0) C = γ 1 := by
  have e : pathVolterra (nemCLM C) γ = .const I (γ 0) :=
    sub_eq_iff_eq_add.mpr (eq_pathPrimitive_iff.mpr ⟨h, rfl⟩)
  rw [terminal, ← e, (invertible C).inverse_apply_self]

end Terminal

private def scaled (g : Met) (s : ℝ) (a : Phase) (t r : ℝ) :
    Mat 4 4 →L[ℝ] Mat 4 4 :=
  (t - s) • matrixMulB (coeff g s a (s + r * (t - s)))

private lemma terminal_par (h : Lives g s a t) :
    terminal 1 (ContinuousMap.mkD (fun r : I => scaled g s a t r) 0) = par g s a t := by
  have cc : ContinuousOn (coeff g s a) (uIcc s t) :=
    fun _ hu => (coeff_continuous (h.sub hu)).continuousWithinAt
  have cp : ContinuousOn (par g s a) (uIcc s t) :=
    fun _ hu => (par_deriv (h.sub hu)).continuousAt.continuousWithinAt
  have cs : Continuous (fun r : I => scaled g s a t r) :=
    (continuous_const (y := t - s)).smul (matrixMulB.continuous.comp (cc.comp_continuous
      (pathTime s t).continuous (pathTime_mem s t)))
  rw [ContinuousMap.mkD_of_continuous cs]
  let γ : C(I, Mat 4 4) := ⟨_, cp.comp_continuous (pathTime s t).continuous (pathTime_mem s t)⟩
  have d := pathDeriv_rescale (γ := γ)
    (fun u hu => (par_deriv (h.sub hu)).hasDerivWithinAt) (fun _ => rfl)
  have e := terminal_eq ⟨_, cs⟩ γ d
  change terminal (par g s a (pathTime s t 0)) _ = par g s a (pathTime s t 1) at e
  rwa [pathTime_zero, par_self, pathTime_one] at e

attribute [local irreducible] scaled terminal

lemma tends_par_of_param (h : Lives (G x) s a t) (hn : n ≠ ω)
    (ht : Along (G x) s a t (fun z => PlotAt (n + 1) l Gi G (x, z)))
    (hr : ∀ u ∈ uIcc s t, TendsCAt n l (fun i y => inputs (ray (Gi i y.1)) y.2)
      (fun y => inputs (ray (G y.1)) y.2) (x, s, a, u))
    (hi : ∀ᶠ y in l ×ˢ 𝓝 (x, s, a, t),
      Lives (Gi y.1 y.2.1) y.2.2.1 y.2.2.2.1 y.2.2.2.2)
    (hl : ∀ᶠ y in 𝓝 (x, s, a, t), Lives (G y.1) y.2.1 y.2.2.1 y.2.2.2) :
    TendsCAt n l (fun i y => inputs (par (Gi i y.1)) y.2)
      (fun y => inputs (par (G y.1)) y.2) (x, s, a, t) := by
  have w (r : I) : TendsCAt n l
      (fun i y => scaled (Gi i y.1.1) y.1.2.1 y.1.2.2.1 y.1.2.2.2 y.2)
      (fun y => scaled (G y.1.1) y.1.2.1 y.1.2.2.1 y.1.2.2.2 y.2)
      ((x, s, a, t), (r : ℝ)) := by
    have m := pathTime_mem s t r
    have d := tendsCAt_id (n := n) (l := l) (x := ((x, s, a, t), (r : ℝ)))
    have dt := d.fst.snd.snd.snd.sub d.fst.snd.fst
    have du := d.fst.snd.fst.add (d.snd.mul dt)
    have dr := (d.fst.fst.prodMk (d.fst.snd.fst.prodMk (d.fst.snd.snd.fst.prodMk du))).andThen
      (hr _ m)
    have dz := d.fst.fst.prodMk ((du.prodMk dr.fst).post (txCLE 3).contDiff.contDiffAt)
    have dg := (ht _ m).tends
    have hf := (h.sub m).finish
    have dc := ((dz.andThen (dg.of_le (by simp))).prodMk
      ((dz.andThen (dg.fderiv2 le_rfl)).prodMk dr.snd)).post (cd_coeffJet hf.1.sliced hf.2 _)
    unfold scaled
    have db := dc.clm (G := Mat 4 4 →L[ℝ] Mat 4 4) matrixMulB
    exact dt.smul db
  have b := TendsCAt.mkD (γ := ⟨_, continuous_subtype_val⟩) w hn
  exact (b.post (cd_terminal 1 _)).congr (hi.mono fun _ hy => terminal_par hy)
    (hl.mono fun _ hy => terminal_par hy)

lemma tends_par_param [CompleteSpace A] (h : Lives (G x) s a t) (hn : 1 ≤ n) (hn' : n ≠ ω)
    (ht : Along (G x) s a t (fun z => PlotAt (n + 1) l Gi G (x, z))) :
    TendsCAt n l (fun i y => inputs (par (Gi i y.1)) y.2)
      (fun y => inputs (par (G y.1)) y.2) (x, s, a, t) :=
  tends_par_of_param h hn' ht
    (fun _ hu => ((h.sub hu).tends_param hn hn' (ht.sub hu)).1)
    (h.tends_param hn hn' ht).2.1 (h.tends_param hn hn' ht).2.2

lemma tends_moved_of_param (h : Lives (G x) s a t)
    (ht : PlotAt n l Gi G (x, event (G x) s a t))
    (hr : TendsCAt n l (fun i y => inputs (ray (Gi i y.1)) y.2)
      (fun y => inputs (ray (G y.1)) y.2) (x, s, a, t))
    (hp : TendsCAt n l (fun i y => inputs (par (Gi i y.1)) y.2)
      (fun y => inputs (par (G y.1)) y.2) (x, s, a, t)) (e) :
    TendsCAt n l (fun i y => inputs (moved (Gi i y.1.1)) y.1.2 y.2)
      (fun y => inputs (moved (G y.1.1)) y.1.2 y.2) ((x, s, a, t), e) := by
  have d := tendsCAt_id (n := n) (l := l) (x := (x, s, a, t))
  have dz := (d.fst.prodMk ((d.snd.snd.snd.prodMk hr.fst).post
    (txCLE 3).contDiff.contDiffAt)).andThen ht.tends
  have b := tendsCAt_id (n := n) (l := l) (x := ((x, s, a, t), e))
  exact ((b.fst.andThen dz).prodMk
    ((b.fst.andThen hr.snd).prodMk ((b.fst.andThen hp).prodMk b.snd))).post
    ((rayJet_of_lives h).beam.cd_sent _ _)

-- Reduce unfolding during integral elaboration.

attribute [local irreducible] turn

lemma tends_angle_of_param (h : InPatch k (G x) s a t) (hn : n ≠ ω)
    (ht : Along (G x) s a t (fun z => PlotAt (n + 1) l Gi G (x, z)))
    (hr : ∀ u ∈ uIcc s t, TendsCAt n l (fun i y => inputs (ray (Gi i y.1)) y.2)
      (fun y => inputs (ray (G y.1)) y.2) (x, s, a, u)) :
    TendsCAt n l (fun i y => inputs (turnAngle k (Gi i y.1)) y.2)
      (fun y => inputs (turnAngle k (G y.1)) y.2) (x, s, a, t) := by
  have d := tendsCAt_id (n := n) (l := l) (x := (x, s, a, t))
  refine d.snd.fst.integral (r := fun i y => rate k (Gi i y.1.1) y.1.2.1 y.1.2.2.1 y.2)
    (r₀ := fun y => rate k (G y.1.1) y.1.2.1 y.1.2.2.1 y.2) d.snd.snd.snd ?_ hn
  intro u hu
  have b := tendsCAt_id (n := n) (l := l) (x := ((x, s, a, t), u))
  have r := (b.fst.fst.prodMk (b.fst.snd.fst.prodMk (b.fst.snd.snd.fst.prodMk b.snd))).andThen
    (hr u hu)
  have z := (b.snd.prodMk r.fst).post (txCLE 3).contDiff.contDiffAt
  exact ((b.fst.fst.prodMk z).prodMk r.snd).andThen (tends_turn_param (ht u hu) (h.ne u hu))

lemma cd_par_param [CompleteSpace A] (h : Lives (G x) s a t) (hn : 1 ≤ n) (hn' : n ≠ ω)
    (ht : Along (G x) s a t (fun z => FamilyAt (n + 1) G (x, z))) :
    ContDiffAt ℝ n (fun y => inputs (par (G y.1)) y.2) (x, s, a, t) :=
  (tends_par_param (l := pure ()) h hn hn'
    (fun _ hu => (ht _ hu).plot (add_le_add_left hn 1))).contDiffAt

lemma tends_moved_param [CompleteSpace A] (h : Lives (G x) s a t) (hn : 1 ≤ n) (hn' : n ≠ ω)
    (ht : Along (G x) s a t (fun z => PlotAt (n + 1) l Gi G (x, z))) (e) :
    TendsCAt n l (fun i y => inputs (moved (Gi i y.1.1)) y.1.2 y.2)
      (fun y => inputs (moved (G y.1.1)) y.1.2 y.2) ((x, s, a, t), e) :=
  tends_moved_of_param h ((ht.finish).of_le (by simp))
    (Lives.tends_param h hn hn' ht).1 (tends_par_param h hn hn' ht) e

lemma cd_moved_param [CompleteSpace A] (h : Lives (G x) s a t) (hn : 1 ≤ n) (hn' : n ≠ ω)
    (ht : Along (G x) s a t (fun z => FamilyAt (n + 1) G (x, z))) (e) :
    ContDiffAt ℝ n (fun y => inputs (moved (G y.1.1)) y.1.2 y.2) ((x, s, a, t), e) :=
  (tends_moved_param (l := pure ()) h hn hn'
    (fun _ hu => (ht _ hu).plot (add_le_add_left hn 1)) e).contDiffAt

lemma tends_angle_param [CompleteSpace A] (h : InPatch k (G x) s a t) (hn : 1 ≤ n) (hn' : n ≠ ω)
    (ht : Along (G x) s a t (fun z => PlotAt (n + 1) l Gi G (x, z))) :
    TendsCAt n l (fun i y => inputs (turnAngle k (Gi i y.1)) y.2)
      (fun y => inputs (turnAngle k (G y.1)) y.2) (x, s, a, t) :=
  tends_angle_of_param h hn' ht fun _ hu => ((h.lives.sub hu).tends_param hn hn' (ht.sub hu)).1

lemma cd_angle_param [CompleteSpace A] (h : InPatch k (G x) s a t) (hn : 1 ≤ n) (hn' : n ≠ ω)
    (ht : Along (G x) s a t (fun z => FamilyAt (n + 1) G (x, z))) :
    ContDiffAt ℝ n (fun y => inputs (turnAngle k (G y.1)) y.2) (x, s, a, t) :=
  (tends_angle_param (l := pure ()) h hn hn'
    (fun _ hu => (ht _ hu).plot (add_le_add_left hn 1))).contDiffAt

variable {gi : ι → Met}

lemma tends_par (h : Lives g s a t) (hn : 1 ≤ n) (hn' : n ≠ ω)
    (ht : Along g s a t (TendsCAt (n + 1) l gi g))
    (hr : Along g s a t (fun z => ∀ᶠ y in l ×ˢ 𝓝 z, Regular (gi y.1) y.2)) :
    TendsCAt n l (fun i => inputs (par (gi i)))
      (inputs (par g)) (s, a, t) := by
  have w := tends_par_param (x := (0 : ℝ)) (G := fun _ => g) (Gi := fun i _ => gi i)
    h hn hn' (fun _ hu => plotAt_dummy (ht _ hu) (h.sub hu).finish.1 (hr _ hu) 0)
  have d := tendsCAt_id (x := (s, a, t)) (l := l) (n := n)
  have b := (tendsCAt_fixed (c := (0 : ℝ))).prodMk d
  exact b.andThen w

lemma cd_par (h : Lives g s a t) (hn : 1 ≤ n) (hn' : n ≠ ω)
    (hc : Along g s a t (ContDiffAt ℝ (n + 1) g)) :
    ContDiffAt ℝ n (inputs (par g)) (s, a, t) :=
  (tends_par (l := pure ()) h hn hn' (fun _ hu => (hc _ hu).tendsCAt)
    (fun _ hu => tendsto_snd.eventually (h.sub hu).finish.1.eventually)).contDiffAt

lemma cd1_par (h : Lives g s a t) :
    ContDiffAt ℝ 1 (inputs (par g)) (s, a, t) :=
  cd_par h le_rfl (by simp) (fun _ hu => (h.sub hu).finish.1.cd)

lemma tends_moved (h : Lives g s a t) (hn : 1 ≤ n) (hn' : n ≠ ω)
    (ht : Along g s a t (TendsCAt (n + 1) l gi g))
    (hr : Along g s a t (fun z => ∀ᶠ y in l ×ˢ 𝓝 z, Regular (gi y.1) y.2)) (e) :
    TendsCAt n l (fun i y => inputs (moved (gi i)) y.1 y.2)
      (fun y => inputs (moved g) y.1 y.2) ((s, a, t), e) := by
  have w := tends_moved_param (x := (0 : ℝ)) (G := fun _ => g) (Gi := fun i _ => gi i)
    h hn hn' (fun _ hu => plotAt_dummy (ht _ hu) (h.sub hu).finish.1 (hr _ hu) 0) e
  have d := tendsCAt_id (x := ((s, a, t), e)) (l := l) (n := n)
  have b := (tendsCAt_fixed (c := (0 : ℝ))).prodMk d.fst
  exact (b.prodMk d.snd).andThen w

lemma cd_moved (h : Lives g s a t) (hn : 1 ≤ n) (hn' : n ≠ ω)
    (hc : Along g s a t (ContDiffAt ℝ (n + 1) g)) (e) :
    ContDiffAt ℝ n (fun y => inputs (moved g) y.1 y.2) ((s, a, t), e) :=
  (tends_moved (l := pure ()) h hn hn' (fun _ hu => (hc _ hu).tendsCAt)
    (fun _ hu => tendsto_snd.eventually (h.sub hu).finish.1.eventually) e).contDiffAt

lemma cd1_moved (h : Lives g s a t) (e) :
    ContDiffAt ℝ 1 (fun y => inputs (moved g) y.1 y.2) ((s, a, t), e) :=
  cd_moved h le_rfl (by simp) (fun _ hu => (h.sub hu).finish.1.cd) e

lemma tends_angle (h : InPatch k g s a t) (hn : 1 ≤ n) (hn' : n ≠ ω)
    (ht : Along g s a t (TendsCAt (n + 1) l gi g))
    (hr : Along g s a t (fun z => ∀ᶠ y in l ×ˢ 𝓝 z, Regular (gi y.1) y.2)) :
    TendsCAt n l (fun i => inputs (turnAngle k (gi i)))
      (inputs (turnAngle k g)) (s, a, t) := by
  have w := tends_angle_param (x := (0 : ℝ)) (G := fun _ => g) (Gi := fun i _ => gi i)
    h hn hn' (fun _ hu => plotAt_dummy (ht _ hu) (h.lives.sub hu).finish.1 (hr _ hu) 0)
  have d := tendsCAt_id (x := (s, a, t)) (l := l) (n := n)
  have b := (tendsCAt_fixed (c := (0 : ℝ))).prodMk d
  exact b.andThen w

lemma cd_angle (h : InPatch k g s a t) (hn : 1 ≤ n) (hn' : n ≠ ω)
    (hc : Along g s a t (ContDiffAt ℝ (n + 1) g)) :
    ContDiffAt ℝ n (inputs (turnAngle k g)) (s, a, t) :=
  (tends_angle (l := pure ()) h hn hn' (fun _ hu => (hc _ hu).tendsCAt)
    (fun _ hu => tendsto_snd.eventually (h.lives.sub hu).finish.1.eventually)).contDiffAt

lemma cd1_angle (h : InPatch k g s a t) :
    ContDiffAt ℝ 1 (inputs (turnAngle k g)) (s, a, t) :=
  cd_angle h le_rfl (by simp) (fun _ hu => (h.lives.sub hu).finish.1.cd)

/-! ### Low convergence

Ray convergence as a hypothesis (`Lite`), plus metric C¹ at the base points.
-/

variable (hl : Lite l gi g U) (h : Through g U s a t)
  (ht : Along g s a t (TendsCAt 1 l gi g))
include hl h ht

private lemma plot_low :
    Along g s a t (fun z =>
      PlotAt 1 l (fun i _ => gi i) (fun _ => g) ((0 : ℝ), z)) :=
  fun _ hu => plotAt_dummy (ht _ hu) (h.sub hu).lives.finish.1
    (hl.eventually_regular _ (h.mem _ hu)) _

lemma tends_par_low :
    TendsCAt 0 l (fun i => inputs (par (gi i))) (inputs (par g)) (s, a, t) := by
  have d := continuous_snd.tendsto ((0 : ℝ), s, a, t)
  have w := tends_par_of_param (n := 0) (x := (0 : ℝ)) (G := fun _ => g)
    (Gi := fun i _ => gi i) h.lives (by simp) (plot_low hl h ht)
    (fun u hu => (tendsCAt_id (x := ((0 : ℝ), s, a, u))).snd.andThen (hl.flow _ (h.sub hu)))
    ((tendsto_fst.prodMk (d.comp tendsto_snd)).eventually (hl.lives _ h))
    (d.eventually h.lives.eventually)
  exact ((tendsCAt_fixed (c := (0 : ℝ))).prodMk tendsCAt_id).andThen w

lemma tends_moved_low (e) :
    TendsCAt 0 l (fun i y => inputs (moved (gi i)) y.1 y.2)
      (fun y => inputs (moved g) y.1 y.2) ((s, a, t), e) := by
  have d := tendsCAt_id (n := 0) (l := l) (x := ((0 : ℝ), s, a, t))
  have w := tends_moved_of_param (G := fun _ => g) h.lives
    ((plot_low hl h ht).finish.of_le bot_le) (d.snd.andThen (hl.flow _ h))
    (d.snd.andThen (tends_par_low hl h ht)) e
  have b := tendsCAt_id (x := ((s, a, t), e)) (l := l) (n := 0)
  exact (((tendsCAt_fixed (c := (0 : ℝ))).prodMk b.fst).prodMk b.snd).andThen w

lemma tends_angle_low (hp : InPatch k g s a t) :
    TendsCAt 0 l (fun i => inputs (turnAngle k (gi i)))
      (inputs (turnAngle k g)) (s, a, t) := by
  have w := tends_angle_of_param (n := 0) (G := fun _ => g) (Gi := fun i _ => gi i) hp
    (by simp) (plot_low hl h ht)
    (fun u hu => (tendsCAt_id (x := ((0 : ℝ), s, a, u))).snd.andThen (hl.flow _ (h.sub hu)))
  exact ((tendsCAt_fixed (c := (0 : ℝ))).prodMk tendsCAt_id).andThen w

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Spin
