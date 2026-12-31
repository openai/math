module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.LC.WaveTransport
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray

/-!
# Calculus of matrix-valued ray transport

The two transport conventions in `WaveTransport` have cocycle and
other laws on segments where the first-order coefficient is continuous,
with the usual `Bichar.Lives` condition on the principal part.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.LC

set_option autoImplicit false

@[expose] public section

noncomputable section
open SmoothBranching.Extensions Micro.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Bichar _root_.Filter _root_.Set
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise Topology
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

variable {I : Type} {l m : V 4 → LC I ℝ} {z : V 4} {s t u : ℝ} {e : Phase}

/-! ## Pointwise generator -/

lemma inv_met (hz : Sliced (met l z)) : (met l z)⁻¹ = (l z).a :=
  mat_inv_inv (det_inv_ne_iff.mp hz.det_ne)

lemma a_cd2 (hz : Regular (met l) z) : ContDiffAt ℝ 2 (fun x => (l x).a) z :=
  (hz.cd.matrix_inv hz.sliced.det_ne).congr_of_eventuallyEq <|
    hz.sliced_near.mono fun _ h => (inv_met h).symm

lemma speed_pos (h : (s, e) ∈ domain (met l)) : 0 < speed l s e := by
  rw [speed, neg_pos, ← inv_met h.1.sliced]
  exact (wav_spec h.1.sliced h.2).neg

lemma speed_cd (h : (s, e) ∈ domain (met l)) :
    ContDiffAt ℝ 2 (Function.uncurry (speed l)) (s, e) := by
  have z : ContDiffAt ℝ 2 (fun d : ℝ × Phase => tx d.1 d.2.1) (s, e) :=
    contDiffAt_fst.tx contDiffAt_snd.fst
  exact (contDiffAt_pi.mp (((a_cd2 h.1).comp (s, e) z).matrix_mulVec
    ((cd_wav h.1.sliced h.2).comp (s, e)
      ((h.1.cd.comp (s, e) z).prodMk contDiffAt_snd.snd))) 0).neg

variable {n : ℕ∞ω}

lemma divA_cd (h : ContDiffAt ℝ (n + 1) (fun x => (l x).a) z) :
    ContDiffAt ℝ n (divA l) z :=
  contDiffAt_pi.mpr fun j =>
    ContDiffAt.sum fun i _ => (h.pd i le_rfl).cmat_entry i j

variable [Fintype I]

/-- Fundamental matrix is defined along these segments. -/
abbrev Along (l : V 4 → LC I ℝ) (s : ℝ) (e : Phase) (t : ℝ) : Prop :=
  Through (met l) {z | ContinuousAt (fun x => (l x).b) z} s e t

variable [DecidableEq I]

lemma rate_cd {A : Mat 4 4} {d : V 4} {B : Fin 4 → Matrix I I ℝ} {k : V 4}
    (h : (A *ᵥ k) 0 ≠ 0) :
    ContDiffAt ℝ n (fun p => rate p.1 p.2.1 p.2.2.1 p.2.2.2) (A, d, B, k) := by
  have i := contDiffAt_id (𝕜 := ℝ) (n := n) (x := (A, d, B, k))
  have s := contDiffAt_pi.mp (i.fst.matrix_mulVec i.snd.snd.snd) 0
  refine ((contDiffAt_const.mul s).inv (mul_ne_zero (by norm_num) h)).smul ?_
  refine ((i.snd.fst.dotProduct i.snd.snd.snd).smul contDiffAt_const).sub ?_
  exact ContDiffAt.sum fun j _ => (contDiffAt_pi.mp i.snd.snd.snd j).smul
    (contDiffAt_pi.mp i.snd.snd.fst j)

private lemma post {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f : X → Y} {g : Y → Z} {x : X}
    (hf : ContinuousAt f x) (hg : ContinuousAt g (f x)) :
    ContinuousAt (fun x => g (f x)) x :=
  hg.comp hf

lemma fiberRate_cont (h : (s, e) ∈ domain (met l))
    (hb : ContinuousAt (fun x => (l x).b) (tx s e.1)) :
    ContinuousAt (fun p => fiberRate l p.1 p.2) (s, e) := by
  have a := a_cd2 h.1
  have z : ContDiffAt ℝ 2 (fun d : ℝ × Phase => tx d.1 d.2.1) (s, e) :=
    contDiffAt_fst.tx contDiffAt_snd.fst
  have w := ((cd_wav h.1.sliced h.2).comp (s, e)
    ((h.1.cd.comp (s, e) z).prodMk contDiffAt_snd.snd))
  have q : ((l (tx s e.1)).a *ᵥ cov (met l) s e) 0 < 0 := neg_pos.mp (speed_pos h)
  have hd := divA_cd (n := 1) a
  unfold fiberRate
  exact post ((post z.continuousAt a.continuousAt).prodMk <|
    (post z.continuousAt hd.continuousAt).prodMk <|
    (post z.continuousAt hb).prodMk w.continuousAt)
    (rate_cd (n := 0) q.ne).continuousAt

namespace Along

lemma cont (h : Along l s e t) :
    ContinuousAt (fun u => fiberRate l u (ray (met l) s e u)) t :=
  post (continuousAt_id.prodMk h.lives.deriv.continuousAt)
    (fiberRate_cont h.lives.finish h.finish)

lemma contOn (h : Along l s e t) :
    ContinuousOn (fun u => fiberRate l u (ray (met l) s e u)) (uIcc s t) :=
  fun _ hu => (cont (h.sub hu)).continuousWithinAt

omit [DecidableEq I] [Fintype I] in
lemma conn (l : V 4 → LC I ℝ) (s : ℝ) (e : Phase) :
    IsPreconnected {u | Along l s e u} := by
  rw [isPreconnected_iff_ordConnected, ordConnected_iff_uIcc_subset]
  intro x hx y hy t ht
  change Along l s e x at hx
  exact hx.trans ((hx.changeStart hy).sub ht)

lemma derivWithin (h : Along l s e t) :
    HasDerivWithinAt (transportHalf l s e)
      (fiberRate l t (ray (met l) s e t) * transportHalf l s e t)
      {u | Along l s e u} t :=
  Micro.ampAlong_hasDerivWithinAt (conn l s e)
    (fun _ hu => (cont hu).continuousWithinAt)
    (h.sub left_mem_uIcc) h

lemma deriv (h : ∀ᶠ u in 𝓝 t, Along l s e u) :
    HasDerivAt (transportHalf l s e)
      (fiberRate l t (ray (met l) s e t) * transportHalf l s e t) t :=
  h.self_of_nhds.derivWithin.hasDerivAt h

lemma cocycle (h : Along l s e t) (hu : Along l s e u) :
    transportHalf l t (ray (met l) s e t) u * transportHalf l s e t =
      transportHalf l s e u := by
  have c := conn l s e
  have hc : ContinuousOn (fun v => fiberRate l v (ray (met l) s e v)) {v | Along l s e v} :=
    fun _ hv => (cont hv).continuousWithinAt
  have ce : transportHalf l t (ray (met l) s e t) u =
      Micro.ampAlong (fun v => fiberRate l v (ray (met l) s e v)) t u :=
    (Micro.ampAlong_congr c hc
      (fun _ hv => by rw [h.lives.comp (Through.lives hv)]) h hu).symm
  rw [ce]
  exact Micro.ampAlong_cocycle c hc (h.sub left_mem_uIcc) h hu

lemma cocycle0 (h : Along l s e t) (hu : Along l s e u) :
    transport0 l t (ray (met l) s e t) u * transport0 l s e t = transport0 l s e u := by
  have pt := speed_pos h.lives.finish
  have pu := speed_pos hu.lives.finish
  rw [transport0, transport0, transport0, smul_mul_assoc, mul_smul_comm,
    h.cocycle hu, smul_smul, h.lives.comp hu.lives,
    ← Real.sqrt_mul (div_nonneg pt.le pu.le)]
  congr 2
  field_simp

end Along

lemma transport0_self (h : (s, e) ∈ domain (met l)) :
    transport0 l s e s = 1 := by
  rw [transport0, transportHalf_self, ray_self, div_self (speed_pos h).ne', Real.sqrt_one, one_smul]

/-! ## Homogeneity -/

section
variable {r : ℝ}

omit [Fintype I] [DecidableEq I] in
lemma speed_rescale (hr : 0 < r) :
    speed l s (rescale r e) = r * speed l s e := by
  rw [speed, speed, cov, cov, rescale_fst, rescale_snd, wav_smul _ _ hr.le,
    Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_neg]

omit [Fintype I] in
lemma rate_smul (A : Mat 4 4) (d : V 4) (B : Fin 4 → Matrix I I ℝ) (k : V 4) (hr : r ≠ 0) :
    rate A d B (r • k) = rate A d B k := by
  simp only [rate, Matrix.mulVec_smul, dotProduct_smul, Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm 2, mul_inv, mul_comm r⁻¹, mul_smul]
  simp only [mul_smul, ← Finset.smul_sum, ← smul_sub, inv_smul_smul₀ hr]

omit [Fintype I] in
lemma fiberRate_rescale (hr : 0 < r) :
    fiberRate l s (rescale r e) = fiberRate l s e := by
  simp only [fiberRate, cov, rescale_fst, rescale_snd, wav_smul _ _ hr.le, rate_smul _ _ _ _ hr.ne']

lemma transportHalf_rescale (hr : 0 < r) :
    transportHalf l s (rescale r e) t = transportHalf l s e t := by
  simp only [transportHalf, ray_rescale hr, fiberRate_rescale hr]

lemma transport0_rescale (hr : 0 < r) :
    transport0 l s (rescale r e) t = transport0 l s e t := by
  rw [transport0, transport0, transportHalf_rescale hr, ray_rescale hr, speed_rescale hr,
    speed_rescale hr, mul_div_mul_left _ _ hr.ne']

lemma transportHalf_normed :
    transportHalf l s (normed e) t = transportHalf l s e t := by
  obtain ⟨r, hp, he⟩ := exists_rescale e
  rw [he, transportHalf_rescale hp]

lemma transport0_normed :
    transport0 l s (normed e) t = transport0 l s e t := by
  obtain ⟨r, hp, he⟩ := exists_rescale e
  rw [he, transport0_rescale hp]

end

/-! ## Locality -/

section
omit [Fintype I]

omit [DecidableEq I] in
lemma speed_congr (he : l (tx s e.1) = m (tx s e.1)) :
    speed l s e = speed m s e := by
  simp only [speed, cov, met, he]

omit [DecidableEq I] in
lemma divA_congr (he : l =ᶠ[𝓝 z] m) :
    divA l z = divA m z := by
  have h : (fun x => (l x).a) =ᶠ[𝓝 z] fun x => (m x).a :=
    he.mono fun _ h => congrArg a h
  funext j
  simp only [divA, (h.pd _).self_of_nhds]

lemma fiberRate_congr (he : l =ᶠ[𝓝 (tx s e.1)] m) :
    fiberRate l s e = fiberRate m s e := by
  simp only [fiberRate, cov, met, divA_congr he, he.self_of_nhds]

end

lemma Along.transport_congr (h : Along l s e t)
    (he : ∀ u ∈ uIcc s t, m =ᶠ[𝓝 (tx u (ray (met l) s e u).1)] l) :
    Along m s e t ∧ ray (met m) s e t = ray (met l) s e t ∧
      transportHalf m s e t = transportHalf l s e t ∧ transport0 m s e t = transport0 l s e t := by
  let U := {z | ContinuousAt (fun x => (l x).b) z ∧ m =ᶠ[𝓝 z] l}
  have hl : Through (met l) U s e t := ⟨h.lives, fun u hu => ⟨h.mem u hu, he u hu⟩⟩
  have g : ∀ z ∈ U, met m =ᶠ[𝓝 z] met l :=
    fun _ hz => hz.2.mono fun _ h => by rw [met, met, h]
  obtain ⟨hm, r⟩ := hl.congr g
  have eqn : transportHalf m s e t = transportHalf l s e t :=
    (Micro.ampAlong_congr isPreconnected_uIcc h.contOn (fun u hu => by
      rw [((hl.sub hu).congr g).2, fiberRate_congr (he u hu)]) left_mem_uIcc right_mem_uIcc).symm
  refine ⟨hm.mono ?_, r, eqn, ?_⟩
  · intro z hz
    change ContinuousAt (fun x => (m x).b) z
    exact hz.1.congr (hz.2.symm.mono fun _ h => congrArg b h)
  · rw [transport0, transport0, eqn, r,
      speed_congr hl.start.2.self_of_nhds, speed_congr hl.finish.2.self_of_nhds]

/-! ## Time shift -/

section
omit [Fintype I] [DecidableEq I]

lemma met_shift (r : ℝ) (l : V 4 → LC I ℝ) :
    met (shift r l) = shift r (met l) := rfl

lemma speed_shift (r : ℝ) :
    speed (shift r l) s e = speed l (s + r) e := by
  rw [speed, speed, shift_tx, met_shift, cov_shift]

lemma divA_shift (r : ℝ) (l : V 4 → LC I ℝ) :
    divA (shift r l) = shift r (divA l) := by
  funext z j
  simp only [divA, shift, pd, fderiv_comp_add_right (f := fun x => (l x).a)]

lemma Along.shift {r : ℝ} (h : Along l (s + r) e (t + r)) :
    Along (shift r l) s e t := by
  refine ⟨(lives_shift r).mpr h.lives, ?_⟩
  intro u hu
  rw [met_shift, ray_shift]
  have c := h.mem _ ((mem_shift r).mpr hu)
  change ContinuousAt (fun x => (l x).b) (tx _ _) at c
  rw [← tx_shift] at c
  exact post (g := fun x => (l x).b) (continuousAt_id.add_const (tx r 0)) c

end

omit [Fintype I] in
lemma fiberRate_shift (r : ℝ) :
    fiberRate (shift r l) s e = fiberRate l (s + r) e := by
  simp only [fiberRate, shift_tx, divA_shift, met_shift, cov_shift]

lemma transportHalf_shift (r : ℝ) (h : Along l (s + r) e (t + r)) :
    transportHalf (shift r l) s e t = transportHalf l (s + r) e (t + r) := by
  refine Micro.ampAlong_eq (g := fun u => transportHalf l (s + r) e (u + r))
    isPreconnected_uIcc h.shift.contOn ?_ left_mem_uIcc (transportHalf_self ..) right_mem_uIcc
  intro u hu
  rw [met_shift, ray_shift, fiberRate_shift]
  have sub {v} (hv : v ∈ uIcc s t) : Along l (s + r) e (v + r) :=
    h.sub ((mem_shift r).mpr hv)
  simpa only [one_smul, id_eq, Function.comp_def] using!
    (sub hu).derivWithin.scomp_of_eq u ((hasDerivWithinAt_id _ _).add_const r)
      (show MapsTo (fun v => v + r) (uIcc s t) _ from fun _ hv => sub hv) rfl

lemma transport0_shift (r : ℝ) (h : Along l (s + r) e (t + r)) :
    transport0 (shift r l) s e t = transport0 l (s + r) e (t + r) := by
  rw [transport0, transport0, transportHalf_shift r h,
    met_shift, ray_shift, speed_shift, speed_shift]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.LC
