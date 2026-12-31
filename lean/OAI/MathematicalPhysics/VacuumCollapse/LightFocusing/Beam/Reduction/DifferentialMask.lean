module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.DifferentialBasic
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RFTransferGlue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.LinearPath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOExact

/-!
# Windowed arrays and differential operators

This module finishes the basic interface of storing sections in the analytic system:
* decoding on a wider radius,
* time-dependent sections,
* cancellation of first derivatives hitting the windows.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

open SmoothBranching.Micro

/-!
## Decoding a regular section

On real packed arrays, a right inverse to `store`: use readout
in the atlas, giving an actual coherent field on slightly larger disks.
-/

section

variable {Y : Mfd 3} [Pack Y] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Axis E] [Turns E] [Body E] {a : Auxiliary Y}

lemma SectionAt.proj_store [DeliveryAPI] {r} {f : V 3 → E}
    (h : SectionAt a r f) (hr : 0.5 ≤ r) :
    (a.bundle E).proj (store Y f) = store Y f :=
  ((a.coh_enc_iff ..).mpr (h.mono hr).coh).proj_pack h.encoded.cd.continuous h.encoded.per

def decode (a : Auxiliary Y) (u : FSeq 3 (Idx E)) (x : V 3) : E :=
  probe 1 ((a.bundle E).read (pcut Y) (vsynth u) x)

variable (a)

lemma section_decode {u : FSeq 3 (Idx E)} (hu : VRapid u) : SectionAt a 0.9 (decode a u) where
  cd := (probe 1).contDiff.comp ((a.bundle E).read_cd (pmask_pcut Y) (smooth_vsynth hu))
  per := fun _ _ => congrArg (probe 1) ((a.bundle E).read_per (pmask_pcut Y) (tper_vsynth u) ..)
  coh := by
    intro i j x hx
    rw [decode, decode, ← probe_mtx (rotate _).isLinear, ← a.cmat_bundle,
      (a.bundle E).read_coh (pmask_pcut' Y) _ hx]

lemma store_decode [DeliveryAPI] {u : FSeq 3 (Idx E)} (hu : VRapid u)
    (hr : vflipConj u = u) (hp : (a.bundle E).proj u = u) :
    store Y (decode a u) = u := by
  have hv := (a.bundle E).vsynth_proj (hu 2)
  rw [hp, (a.bundle E).glueView_joined (pmask_pcut' Y)] at hv
  have he (x) : joined (pcut Y) x • enc (decode a u x) = vsynth u x := by
    rw [decode, ← map_smul, ← map_smul]
    rw [show joined (pcut Y) x • (a.bundle E).read _ _ x = _ from (congrFun hv x).symm]
    exact probe_star_fixed (congrFun (by rw [← vsynth_vflipConj, hr] :
      star (vsynth u) = vsynth u) x)
  rw [store_eq, funext he]
  apply vanalyze_vsynth'
  exact (hu 2).summable_vsob (by norm_num)

private def gather (p : V 3 × (Disk Y → Disk Y → CV E)) : E :=
  probe 1 (∑ i, pad Y 0.9 1 i p.1 • ∑ j, pcut Y j (Pack.move i j p.1) •
    ((a.bundle E).cmat i j p.1 *ᵥ p.2 i j))

private lemma cd_gather : ContDiff ℝ ∞ (gather (E := E) a) := by
  have hout := pmask_pad Y (by norm_num : (0.9:ℝ) < 1) le_rfl
  exact (probe 1).contDiff.comp (ContDiff.sum fun i _ =>
    ((hout.cd i).comp contDiff_fst).smul (ContDiff.sum fun j _ =>
      ((pmask_pcut Y).cd j |>.comp ((Pack.move_cd i j).comp contDiff_fst)).smul
        (cd_cmulVec (((a.bundle E).cmat_cd i j).comp contDiff_fst)
          (contDiff_pi.mp (contDiff_pi.mp contDiff_snd i) j))))

private lemma decode_gather (u : FSeq 3 (Idx E)) (x) :
    decode a u x = gather a (x, fun i j => vsynth u (Pack.move i j x)) := rfl

lemma cd_decode {u : ℝ → FSeq 3 (Idx E)}
    (hu : ContDiff ℝ ∞ (fun z : ℝ × V 3 => vsynth (u z.1) z.2)) :
    ContDiff ℝ ∞ (fun z : ℝ × V 3 => decode a (u z.1) z.2) := by
  simp only [decode_gather]
  refine (cd_gather a).fun_comp ?_
  refine contDiff_snd.prodMk (contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_)
  exact hu.comp (contDiff_fst.prodMk ((Pack.move_cd i j).comp contDiff_snd))

variable (E) in
lemma small_decode {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ u : FSeq 3 (Idx E), (∀ x, ‖vsynth u x‖ ≤ δ) →
      ∀ x, ‖decode a u x‖ ≤ ε := by
  have hp : TPer (fun x v => gather (E := E) a (x,v)) := by
    have hout := pmask_pad Y (by norm_num : (0.9:ℝ) < 1) le_rfl
    intro x k; funext v
    simp only [gather, Pack.move_grid, hout.per _ _ k, (pmask_pcut Y).per _ _ k,
      (a.bundle E).cmat_per _ _ _ k]
  obtain ⟨δ,hδ,h⟩ := periodic_tube (by exact (cd_gather a).continuous)
    (by simp [gather]) hp hε
  refine ⟨δ,hδ, fun u hu x => ?_⟩
  rw [decode_gather]
  apply h
  simp only [pi_norm_le_iff_of_nonneg hδ.le]
  exact fun _ _ _ => norm_le_pi_norm _ _ |>.trans (hu _)

end

/-!
## Store along a path

Sobolev bounds and differentiation for spacetime-smooth inputs.
-/

section
open SmoothBranching.Extensions

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma torBall_param {f : ℝ × V 3 → E} (hf : ContDiff ℝ ∞ f)
    (hp : ∀ t, TPer (fun x => f (t,x))) {T : Set ℝ} (hT : IsCompact T) (s : ℝ) :
    ∃ C, ∀ t ∈ T, TorBall (sob s) (fun x => f (t,x)) C := by
  obtain ⟨n, hn⟩ := exists_nat_ge s
  let L := ContinuousLinearMap.inr ℝ ℝ (V 3)
  have hd : ContDiff ℝ (n : ℕ∞ω) f := hf.of_le (WithTop.coe_le_coe.mpr le_top)
  have hc : IsCompact (T ×ˢ Set.Icc 0 (0+1 : V 3)) := hT.prod isCompact_Icc
  obtain ⟨C, hC⟩ := (hc.image hd.continuous_jnorm).bddAbove
  let B := max 1 ‖L‖ ^ n * C
  refine ⟨((3 : ℕ) + (1 : ℝ)) ^ n * B, fun t ht => ?_⟩
  refine TorBall.wmono (torBall_of_jnorm (hp t)
    (hd.comp (contDiff_const.prodMk contDiff_id)) ?_) (sob_mono hn)
  intro x
  obtain ⟨k, hk⟩ := exists_grid_Icc 0 x
  rw [← tper_jnorm (hp t) n x k]
  have hd' : ContDiff ℝ (n : ℕ∞ω) (fun z => f ((t, 0) + z)) :=
    hd.comp (contDiff_const.add contDiff_id)
  have hL (y) : (t, (0 : V 3)) + L y = (t, y) := Prod.ext (add_zero _) (zero_add _)
  have h := jnorm_comp_clm (y := x + grid k) L hd'.contDiffAt
  rw [jnorm_comp_add_left] at h
  simp only [hL] at h
  exact h.trans (mul_le_mul_of_nonneg_left (hC ⟨_, ⟨ht, hk⟩, rfl⟩) (by positivity))

variable {f : V 4 → E} {Y : Mfd 3} [Pack Y]

lemma smoothPer_slice (hf : ContDiff ℝ ∞ f)
    (hp : ∀ t, TPer (fun x => f (tx t x))) (t) :
    SmoothPer (fun x => f (tx t x)) :=
  ⟨hf.comp (contDiff_const.tx contDiff_id), hp t⟩

lemma time_per (hf : Differentiable ℝ f)
    (hp : ∀ t, TPer (fun x => f (tx t x))) (t) :
    TPer (fun x => pd 0 f (tx t x)) := by
  intro x k
  have he : (fun s => f (tx s (x + grid k))) = fun s => f (tx s x) :=
    funext fun s => hp s x k
  have h := hasDerivAt_tx_left (hf (tx t (x + grid k)))
  rw [he] at h
  exact h.unique (hasDerivAt_tx_left (hf _))

lemma time_coh [Turns E] (hf : Differentiable ℝ f) {a : Auxiliary Y} {r}
    (hc : ∀ t, a.Coh r (fun x => f (tx t x))) (t) :
    a.Coh r (fun x => pd 0 f (tx t x)) := by
  intro i j x hx
  let L : E →L[ℝ] E := ⟨rotate (a.rot i j x),
    (Turns.cd_rotate.comp (contDiff_const.prodMk contDiff_id)).continuous⟩
  have he : (fun s => L (f (tx s (Pack.move i j x)))) =
      fun s => f (tx s x) :=
    funext fun s => hc s hx
  have h := L.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_tx_left (hf (tx t (Pack.move i j x))))
  rw [Function.comp_def, he] at h
  exact h.unique (hasDerivAt_tx_left (hf _))

variable [Axis E] (Y)

private lemma cd_store_input (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun z : ℝ × V 3 => joined (pcut Y) z.2 • enc (f (tx z.1 z.2))) :=
  ((pmask_pcut Y).joined_cd.comp contDiff_snd).smul
    (enc.contDiff.comp (hf.comp (contDiff_fst.tx contDiff_snd)))

lemma fitsOn_store (hf : ContDiff ℝ ∞ f) (hp : ∀ t, TPer (fun x => f (tx t x)))
    {T} (hT : IsCompact T) (s : ℝ) :
    FitsOn T (vsob s) (fun t => store Y (fun x => f (tx t x))) := by
  obtain ⟨_, h⟩ := torBall_param (cd_store_input Y hf)
    (fun t => ((smoothPer_slice hf hp t).encoded.window Y).per) hT s
  exact ⟨_, fun _ ht => (h _ ht).vanalyze_sob⟩

lemma pathDerivOn_store (hf : ContDiff ℝ ∞ f) (T : Set ℝ) :
    PathDerivOn T (fun t => store Y (fun x => f (tx t x)))
      (fun t => store Y (fun x => pd 0 f (tx t x))) := by
  refine PathDerivOn.mono (T := Set.univ) ?_ (Set.subset_univ T)
  intro i t ht
  simp only [store_eq]
  refine vanalyze_param_deriv (f := fun t x => joined (pcut Y) x • enc (f (tx t x)))
    (g := fun t x => joined (pcut Y) x • enc (pd 0 f (tx t x))) isPreconnected_univ
    (cd_store_input Y hf).continuous.continuousOn
    (cd_store_input Y (hf.pd 0 (by simp))).continuous.continuousOn ?_ ht i
  intro s _ x
  exact ((enc.hasFDerivAt.comp_hasDerivAt s
    (hasDerivAt_tx_left (hf.differentiable (by simp) _))).const_smul (joined (pcut Y) x)).hasDerivWithinAt

end

/-!
## Differentiating partitioned sections

Our arrays representing bundle sections contain a partition window.
After applying a differential operator we project back. This gives the
exact section operator. Indeed, on summing across the atlas the
derivatives of windows cancel by the quadratic partition identity.
-/

namespace FirstOrder

open SmoothBranching.CEFE

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FirstOrder E F}

lemma Regular.eval_smul (h : D.Regular) (t) {x} {g : V 3 → ℝ} {f}
    (hg : DifferentiableAt ℝ g x) (hf : DifferentiableAt ℝ f x) :
    D.eval t (fun y => g y • f y) x =
      g x • D.eval t f x + D.top t x (parts3 g x) (f x) := by
  have he : parts3 (fun y => g y • f y) x =
      long3 (parts3 g x) (f x) + g x • parts3 f x :=
    funext fun _ => pd_smul hg hf
  rw [eval, eval, top, he, (h.lin_K ..).map_smul,
    (h.lin_L ..).map_add, (h.lin_L ..).map_smul, smul_add]
  abel

variable {Y : Mfd 3} [Pack Y]
open Pack

private def cutGrad (i j : Disk Y) (x : V 3) : V 3 :=
  (jmat i j x)ᵀ *ᵥ parts3 (pcut Y j) (move i j x)

private lemma sum_cutGrad {i : Disk Y} {x} (hx : x ∈ orbit i 1) :
    ∑ j, pcut Y j (move i j x) • cutGrad i j x = 0 := by
  funext k
  rw [Finset.sum_apply, Pi.zero_apply, ← pcut_d hx (Pi.single k 1)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, cutGrad, fderiv_apply_eq_sum_pd]
  rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul]; rfl

variable [Turns E] [Turns F] {a : Auxiliary Y}

private lemma Symbolic.cut_term (h : D.Symbolic a) (t) {f} (hf : SectionAt a 0.5 f)
    (hd : a.Coh 0.5 (D.eval t f))
    {i j : Disk Y} {x} (hx : x ∈ orbit i 0.5) :
    pcut Y j (move i j x) • rotate (a.rot i j x)
      (D.eval t (fun y => joined (pcut Y) y • f y) (move i j x)) =
      pcut Y j (move i j x) ^ 2 • D.eval t f x +
      pcut Y j (move i j x) • D.top t x (cutGrad i j x) (f x) := by
  by_cases hz : pcut Y j (move i j x) = 0
  · simp [hz]
  have ho : Overlap i j 0.5 x := ⟨hx, (pmask_pcut Y).mem hz⟩
  have he := (pmask_pcut Y).joined_eventually (by norm_num)
    (orbit_mono (by norm_num : (0.5 : ℝ) ≤ 1) ho.2)
  have he' : parts3 (joined (pcut Y)) (move i j x) =
      parts3 (pcut Y j) (move i j x) := by
    funext k; rw [parts3, parts3, pd, pd, he.fderiv_eq]
  rw [h.eval_smul _ (((pmask_pcut Y).joined_cd.differentiable (by simp)) _) (hf.diff _),
    map_add, map_smul, smul_add, he.self_of_nhds, he', sq, mul_smul,
    hd ho,
    ← h.top_rotate t (ho.mono (by norm_num)), hf.coh ho]
  rfl

lemma Symbolic.read_eval [Axis F] [Body F] (h : D.Symbolic a) (t) {f} (hf : SectionAt a 0.5 f)
    (hd : a.Coh 0.5 (D.eval t f))
    {i : Disk Y} {x} (hx : x ∈ orbit i 0.5) :
    (a.bundle F).readAt (pcut Y)
      (fun y => enc (D.eval t (fun z => joined (pcut Y) z • f z) y)) i x =
      enc (D.eval t f x) := by
  have hx' := orbit_mono (by norm_num : (0.5 : ℝ) ≤ 1) hx
  simp only [PBun.readAt, a.cmat_bundle, mtx_enc (rotate _).isLinear,
    ← enc.map_smul, ← map_sum, h.cut_term t hf hd hx]
  rw [Finset.sum_add_distrib, ← Finset.sum_smul, pcut_square hx', one_smul]
  let L := (h.lin_top_freq t x (f x)).mk' _
  have hz : ∑ j, pcut Y j (move i j x) • D.top t x (cutGrad i j x) (f x) = 0 := by
    change ∑ j, pcut Y j (move i j x) • L (cutGrad i j x) = 0
    simp_rw [← L.map_smul, ← map_sum, sum_cutGrad hx', map_zero]
  rw [hz, add_zero]

variable [Axis E] [Axis F] [Body F]

lemma Symbolic.proj_raw_store [DeliveryAPI] (h : D.Symbolic a) (t)
    {f} (hf : SectionAt a 0.5 f)
    (hd : a.Coh 0.5 (D.eval t f)) :
    (a.bundle F).proj (D.raw t (store Y f)) = store Y (D.eval t f) := by
  have hg := h.smoothPer_eval t (hf.window Y)
  rw [← parse_window, h.raw_parse t (hf.window Y), parse_eq,
    (a.bundle F).proj_vanalyze hg.encoded.cd.continuous hg.encoded.per, store_eq]
  congr 1
  funext x
  rw [PBun.glueView, joined, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hz : pcut Y i x = 0
  · rw [hz, zero_smul, zero_smul]
  · rw [h.read_eval t hf hd ((pmask_pcut Y).mem hz)]

end FirstOrder

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction
