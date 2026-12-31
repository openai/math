module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Zoom.Flow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TaylorTendsJet

/-!
# Geometry of the zoom

V.F1.4–5, Hb2. Completes `ZoomAPI`.

* The center and the criterion for being labeled.
* First variation on the angular column modes.
* The echo technique : in aligned coordinates the sheet projection
  has a sharp estimate under iterated dilation-conjugation. So it is
  locally invertible, with the inverse obeying sharp estimates too.
  Pin Taylor coefficients by observing their scaling.
* Exact coordinates as that local inverse. The implicit function
  theorem controls the local branch and its persistence in families.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

noncomputable section
section
namespace Frame.Zoom
open SmoothBranching.Extensions Zoom.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith

open _root_.Set _root_.Filter Bichar
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

variable {a k : ℕ} {t : ℝ} {l e : Phase} {ι : Type} {L : Filter ι}

section
variable {P : ℝ} {g : Met} {r : Rates} {s : ℝ → Slot a}

def axis : V 3 := tx 1 0

@[simp] lemma axis_zero : axis 0 = 1 := rfl
@[simp] lemma axis_succ (i : Fin 2) : axis i.succ = 0 := by simp [axis]
lemma axis_eq : axis = Pi.single 0 1 := by
  funext i
  cases i using Fin.cases <;> simp

lemma plain_pos (x : V 3) : 0 < (plain x).2 0 := zero_lt_one
lemma plain_cd {n : ℕ∞ω} : ContDiff ℝ n plain := contDiff_id.prodMk contDiff_const

lemma dil_plain (t : ℝ) (x : V 3) :
    rescale (r.dil t 0) (r.dilPhase t (plain x)) = plain (r.dil t * x) := by
  refine Prod.ext rfl ?_
  change _ • ((r.dil t)⁻¹ * axis) = axis
  funext i
  cases i using Fin.cases <;> simp [(r.dil_pos _ _).ne']

lemma center_normed : normed (center r s t) = normed (s t).ray :=
  normed_rescale (Real.exp_pos _) _

lemma center_comove (hs : (s t).OK) :
    comoving r s t (center r s t) = plain 0 := by
  have h : (s t).back (s t).ray = plain 0 := by
    have he := hs.mulVec_normal 0
    rw [sp_zero, ← axis_eq] at he
    simp only [Slot.back, Slot.ray, hs.inv_X, he, axis, plain]
  rw [center, rescale_comove, comoving, h]
  exact (dil_plain (r := r) (-t) 0).trans (congrArg plain (mul_zero _))

lemma norm_labeled (h : HasLabel g r s t e) :
    HasLabel g r s t (normed e) := by
  obtain ⟨b, hb, he⟩ := exists_rescale e
  rw [he]; exact (rescale_label h.spec hb).hasLabel

lemma denorm_labeled (h : HasLabel g r s t (normed e)) :
    HasLabel g r s t e := by
  obtain ⟨b, hb, he⟩ := exists_rescale e
  rw [he] at h
  simpa [← rescale_mul, hb.ne'] using
    (rescale_label h.spec (inv_pos.mpr hb)).hasLabel

variable [ReadingAPI]

lemma center_line (h : Aligned P g r s) (t u : ℝ) :
    Lives g t (center r s t) u ∧ ray g t (center r s t) u = center r s u := by
  let b := rad (s 0).ray.2
  have hb : 0 < b := rad_pos_iff.mpr ((h.good 0).ok.normal_ne _)
  let e₀ := rescale b (seam s)
  have l (t : ℝ) : Lives g 0 e₀ t :=
    (lives_rescale hb).mpr (h.facts.red.facts.lives t)
  have f (t : ℝ) : center r s t = ray g 0 e₀ t := by
    rw [center, h.facts.ray_eq, ← rescale_mul, ray_rescale hb, mul_left_comm,
      ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
  rw [f, f]
  exact ⟨(l t).rev.trans (by rw [(l t).back]; exact l u), (l t).comp (l u)⟩

lemma label_center (h : Aligned P g r s) (t : ℝ) :
    Label g r s t (center r s t) (plain 0) :=
  ⟨plain_pos _, fun _ _ => (center_line h _ _).1,
    tendsto_const_nhds.congr fun u => by
      rw [(center_line h t u).2, center_comove (h.good u).ok]⟩

lemma labeled_column (h : Aligned P g r s) (t : ℝ) :
    HasLabel g r s t (normed (s t).ray) := by
  rw [← center_normed (r := r)]
  exact norm_labeled (label_center h t).hasLabel

end

lemma past_times {P : ℝ} (hp : 0 < P) :
    Tendsto (fun n : ℤ => n • P) atBot atBot := by
  simp only [zsmul_eq_mul]
  have h : Tendsto (fun n : ℤ => (n : ℝ)) atBot atBot := by
    simpa only [Function.comp_def, Int.cast_neg, neg_neg] using
      tendsto_neg_atTop_atBot.comp
        ((tendsto_intCast_atTop_atTop (R := ℝ)).comp tendsto_neg_atBot_atTop)
  exact h.atBot_mul_const hp

lemma shrink {r : Rates} (h : r.Valid a) :
    Tendsto r.dil atBot (𝓝 0) :=
  tendsto_pi_nhds.mpr fun i => Real.tendsto_exp_atBot.comp
    (tendsto_id.atBot_mul_const (h.speed_pos i))

lemma gap {r : Rates} (h : r.Valid a) (i : Fin 2) : r.b i < r.κ := by
  rw [← h.κ_mul_α]
  exact mul_lt_of_lt_one_right h.κ_pos ((h.α_small i).trans (by norm_num))

lemma shrink_label {r : Rates} (h : r.Valid a) (hl : 0 < l.2 0) :
    Tendsto (fun t => rescale (r.dil t 0 / l.2 0) (r.dilPhase t l))
      atBot (𝓝 (plain 0)) := by
  refine Tendsto.prodMk_nhds (y := axis) ?_ (tendsto_pi_nhds.mpr ?_)
  · simpa only [zero_mul, Rates.dilPhase] using (shrink h).mul_const l.1
  intro i
  cases i using Fin.cases with
  | zero =>
    refine tendsto_const_nhds.congr fun t => ?_
    change 1 = r.dil t 0 / l.2 0 * ((r.dil t 0)⁻¹ * l.2 0)
    field_simp [(r.dil_pos t 0).ne', hl.ne']
  | succ i =>
    have d : Tendsto (fun t => Real.exp (t * (r.κ - r.b i))) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.atBot_mul_const (sub_pos.mpr (gap h i)))
    rw [axis_succ, ← zero_mul (l.2 i.succ / l.2 0)]
    refine (d.mul_const _).congr fun t => ?_
    rw [mul_sub, Real.exp_sub]
    change _ = r.dil t 0 / l.2 0 * ((r.dil t i.succ)⁻¹ * l.2 i.succ)
    simp only [Rates.dil, Rates.speed_zero, Rates.speed_succ]
    ring

lemma wrap_ultra {P : ℝ} (hp : 0 < P) (U : Ultrafilter ι) (t : ι → ℝ) :
    ∃ n : ι → ℤ, ∃ u ∈ Icc 0 P, Tendsto (fun i => t i + n i • P) U (𝓝 u) := by
  choose n hn using fun i => (existsUnique_add_zsmul_mem_Ico hp (t i) 0).exists
  simp only [zero_add] at hn
  refine ⟨n, isCompact_Icc.ultrafilter_le_nhds' (U.map (fun i => t i + n i • P)) ?_⟩
  change ∀ᶠ i in U.toFilter, _ ∈ Icc 0 P
  exact Eventually.of_forall fun i => Ico_subset_Icc_self (hn i)

section
variable {P : ℝ} {g : Met} {r : Rates} {s : ℝ → Slot a}
variable [ReadingAPI] [InstantAPI] [ComoveAPI]

theorem approached_label (h : Ready P g r s) (ha : Approaches g s t e) :
    HasLabel g r s t e := by
  have hs := facts h (labeled_column h.toAligned 0).spec
  have hp := past_times h.pos
  have hh : Tendsto (fun n : ℤ => pRay g t e (n • P)) atBot
      (𝓝 (normed (s 0).ray)) := by
    rw [← zero_add (normed _)]
    refine ((ha.tends.comp hp).add tendsto_const_nhds).congr fun n => ?_
    have he := h.periodic.zsmul n 0
    simp only [zero_add] at he
    rw [Function.comp_apply, he, sub_add_cancel]
  obtain ⟨n, hn, hl⟩ := ((hp.eventually (eventually_le_atBot t)).and
    ((tendsto_const_nhds.prodMk_nhds hh).eventually hs.eventually_hasLabel)).exists
  have hq := (echo_label h hl.spec n).hasLabel
  rw [zero_add] at hq
  have ht := ha.lives _ hn
  have hc := shift_label (denorm_labeled hq).spec ht.rev
  rw [ht.back] at hc
  exact hc.hasLabel

lemma center_norm_limit (h : Ready P g r s) {T : ι → ℝ} {li ei : ι → Phase}
    (ht : Tendsto T L (𝓝 t)) (hl : Tendsto li L (𝓝 (plain 0)))
    (he : ∀ᶠ i in L, Label g r s (T i) (ei i) (li i)) :
    Tendsto (fun i => normed (ei i)) L (𝓝 (normed (s t).ray)) := by
  have hc := label_center h.toAligned t
  have hf := facts h hc
  have ht := hf.cd_ofLabel.continuousAt.tendsto.comp (ht.prodMk_nhds hl)
  have ht' : Tendsto ei L (𝓝 (center r s t)) := by
    rw [← hf.ofLabel_eq]
    exact ht.congr' (he.mono fun i hi => unique h hi)
  rw [← center_normed (r := r)]
  exact (diff_normed (hc.lives t le_rfl).start.2).continuousAt.tendsto.comp ht'

theorem label_approaches (h : Ready P g r s) (hl : Label g r s t e l) :
    Approaches g s t e := by
  refine ⟨hl.lives, (tendsto_iff_ultrafilter ..).mpr fun U hU => ?_⟩
  obtain ⟨n, u, -, hu⟩ := wrap_ultra h.pos U id
  have hp : Tendsto (fun v => -(n v • P)) U atBot :=
    ((tendsto_id.mono_left hU).atBot_add hu.neg).congr fun _ => by dsimp; abel
  have hc := center_norm_limit h hu tendsto_const_nhds
    (.of_forall fun v => label_center h.toAligned (v + n v • P))
  simp only [center_normed, h.periodic.zsmul _ _] at hc
  let b v := r.dil (-(n v • P)) 0 / l.2 0
  have bp (v) : 0 < b v := div_pos (r.dil_pos ..) hl.pos
  have hr := center_norm_limit (ei := fun v => rescale (b v) (ray g t e v)) h hu
    ((shrink_label h.valid hl.pos).comp hp)
    (((eventually_le_atBot t).filter_mono hU).mono fun v hv =>
      rescale_label (echo_label h (shift_label hl (hl.lives v hv)) (n v)) (bp v))
  simp only [normed_rescale (bp _)] at hr
  rw [← sub_self (normed (s u).ray)]
  exact hr.sub hc

end

/-! Angular column calculation -/

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma Extensions.DifferentiableAt.plusZ {f : E → F} {g : F → G} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (f x)) :
    DifferentiableAt ℝ (fun x => g (f x)) x := hg.comp x hf

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCAt.viaZ {n : ℕ∞ω} {f : ι → E → F} {g : ι → F → G}
    {f₀ : E → F} {g₀ : F → G} {x : E} {y : F}
    (hf : TendsCAt n L f f₀ x) (he : f₀ x = y) (hg : TendsCAt n L g g₀ y) :
    TendsCAt n L (fun i x => g i (f i x)) (fun x => g₀ (f₀ x)) x :=
  hf.andThen (he.symm ▸ hg)

lemma chain {f : E → F} {g : F → G} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g (f x)) (v : E) :
    fderiv ℝ (fun x => g (f x)) x v = fderiv ℝ g (f x) (fderiv ℝ f x v) := by
  rw [fderiv_fun_comp x hg hf]; rfl

lemma chain_fst {f : E → F × G} {x : E} (hf : DifferentiableAt ℝ f x) (v : E) :
    fderiv ℝ (fun x => (f x).1) x v = (fderiv ℝ f x v).1 := by
  rw [fderiv.fst hf]; rfl

lemma chain_lin {f : E → F} {x : E} (hf : DifferentiableAt ℝ f x)
    (g : F →L[ℝ] G) (v : E) :
    fderiv ℝ (fun x => g (f x)) x v = g (fderiv ℝ f x v) := by
  rw [chain hf g.differentiableAt, g.fderiv]

end

lemma pCol_proj {s : Slot a} (h : s.OK) (i : Fin 2) :
    (s.pCol i).1 = pd i s.profile 0 := by
  rw [Slot.pCol, fderiv_normed (show s.ray.2 ≠ 0 from h.normal_ne _)]
  exact (chain_fst (((Slot.cd_profile contDiffAt_const contDiffAt_id).prodMk
    (Slot.cd_normal contDiffAt_const contDiffAt_id h)).differentiableAt one_ne_zero) _).symm

lemma inv_pCol {s : Slot a} (h : s.OK) (i : Fin 2) :
    fderiv ℝ s.inv s.ray.1 (s.pCol i).1 = Pi.single i.succ 1 := by
  have hd : DifferentiableAt ℝ s.profile 0 :=
    (Slot.cd_profile contDiffAt_const contDiffAt_id).differentiableAt one_ne_zero
  have he : s.profile 0 = s.ray.1 := by rw [s.profile_eq, tx_zero_zero]; rfl
  rw [pCol_proj h, pd, ← he, ← chain hd (h.diff_inv _)]
  change pd i _ 0 = _
  simp only [s.profile_eq, h.inv_X]
  change pd i (fun x => tx 0 (id x)) 0 = _
  rw [pd_tx (differentiableAt_const _) differentiableAt_id, pd_const, pd_id]
  funext j
  cases j using Fin.cases <;> simp [Pi.single_apply]

section
variable {P : ℝ} {g : Met} {r : Rates} {s : ℝ → Slot a}

variable [ReadingAPI]

lemma column (h : Aligned P g r s) (t u : ℝ) (i : Fin 2) :
    phaseD (pRay g) t (normed (s t).ray) u
      (Real.exp (t * r.b i) • (s t).pCol i) =
    Real.exp (u * r.b i) • (s u).pCol i := by
  have l := h.facts.red.facts.lives
  rw [h.facts.pRay_eq, h.facts.pCol, h.facts.pCol,
    map_smul, ← (l t).p_comp_phaseD (l u)]
  rfl

lemma ride_fst (h : Aligned P g r s) {u : ℝ} (hl : Lives g t e u) (v : Phase) :
    (fderiv ℝ (fun e => comoving r s u (ray g t e u)) e v).1 =
    r.dil (-u) * fderiv ℝ (s u).inv (pRay g t e u).1
      (phaseD (pRay g) t e u v).1 := by
  have hd := (differentiableAt_const (𝕜 := ℝ) (x := e) t).prodMk
    (differentiableAt_id.prodMk (differentiableAt_const u))
  have hd' : DifferentiableAt ℝ (fun e => comoving r s u (ray g t e u)) e :=
    (Al.diff_comoving h _ _).comp e (hd.plusZ (hl.cd1.differentiableAt one_ne_zero))
  have hp : DifferentiableAt ℝ (fun e => pRay g t e u) e :=
    hd.plusZ (hl.p_cd1.differentiableAt one_ne_zero)
  rw [← chain_fst hd', phaseD, ← chain_fst hp, ← chain hp.fst ((h.good u).ok.diff_inv _)]
  exact chain_lin (((h.good u).ok.diff_inv _).comp e hp.fst) (times (r.dil (-u))) v

variable [InstantAPI] [ComoveAPI]

theorem label_column (h : Ready P g r s) (t : ℝ) (i : Fin 2) :
    (fderiv ℝ (label g r s t) (normed (s t).ray) ((s t).pCol i)).1 =
      Pi.single i.succ (Real.exp (-t * r.b i)) := by
  have ha := h.toAligned
  have l := (labeled_column ha t).spec
  have lim := ((facts h l).deriv (Real.exp (t * r.b i) • (s t).pCol i)).fst_nhds
  rw [map_smul, Prod.smul_fst] at lim
  apply smul_right_injective _ (Real.exp_pos (t * r.b i)).ne'
  refine tendsto_nhds_unique lim (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_le_atBot t] with u hu
  have hl := ha.facts.red.facts.lives
  have he : (pRay g t (normed (s t).ray) u).1 = (s u).ray.1 := by
    rw [ha.facts.pRay_eq, (hl t).p_comp (hl u), ← ha.facts.pRay_eq]; rfl
  rw [ride_fst ha (l.lives u hu), column ha, he, Prod.smul_fst, map_smul,
    inv_pCol (h.good u).ok]
  funext j
  by_cases hj : j = i.succ
  · subst j
    simp [Rates.dil, Real.exp_neg]
  · simp [hj]

end

/-! Smooth blowup of germs, with rate -/

def blow (r : Rates) (f : V 3 → V 3) (t : ℝ) (x : V 3) : V 3 :=
  r.dil (-t) * f (r.dil t * x)

/-- Smooth convergence to identity under blowup, with the zoom decay rate. -/
structure Sharp (k a : ℕ) (r : Rates) (L : Filter ι) (T : ι → ℝ) (f : V 3 → V 3) : Prop where
  valid : r.Valid a
  time : Tendsto T L atBot
  error : TendsCAt k L
    (fun i x => Real.exp (-T i * r.gain a) • (blow r f (T i) x - x)) (fun _ => 0) 0

lemma dil_cancel (r : Rates) (t : ℝ) (x : V 3) :
    r.dil (-t) * (r.dil t * x) = x := by
  rw [← mul_assoc, ← r.dil_add, neg_add_cancel, r.dil_zero, one_mul]

lemma dil_cancel' (r : Rates) (t : ℝ) (x : V 3) :
    r.dil t * (r.dil (-t) * x) = x := by
  rw [mul_left_comm, dil_cancel]

lemma shrunk {r : Rates} (h : r.Valid a) {T : ι → ℝ} {X : ι → V 3} {x : V 3}
    (ht : Tendsto T L atBot) (hx : Tendsto X L (𝓝 x)) :
    Tendsto (fun i => r.dil (T i) * X i) L (𝓝 0) := by
  simpa only [zero_mul, Function.comp_apply] using ((shrink h).comp ht).mul hx

namespace Sharp

variable {r : Rates} {T : ι → ℝ} {f g : V 3 → V 3}

lemma converges (h : Sharp k a r L T f) :
    TendsCAt k L (fun i => blow r f (T i)) id 0 := by
  have ht : Tendsto (fun i => Real.exp (T i * r.gain a)) L (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (h.time.atBot_mul_const (gain_pos h.valid))
  refine (((tendsCAt_const ht).smul h.error).add tendsCAt_id).congr (.of_forall ?_)
    (.of_forall fun _ => by simp only [zero_smul, zero_add, id_eq])
  intro z
  rw [smul_smul, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero,
    one_smul, sub_add_cancel]

lemma id_inv : (fderiv ℝ id (0 : V 3)).IsInvertible := by
  rw [fderiv_id]
  exact ⟨.refl .., rfl⟩

lemma inverse (h : Sharp k a r L T f) (hk : 1 ≤ k)
    (he : ∀ᶠ x in 𝓝 0, g (f x) = x) :
    Sharp k a r L T g := by
  obtain ⟨Gi, G, hG, -, -, hf, hf'⟩ := h.converges.exists_inverse (order1 hk) id_inv
  rw [id_eq] at hG hf hf'
  replace hG := hG.congr (.of_forall fun _ => rfl) (show G =ᶠ[𝓝 0] id from hf')
  refine ⟨h.valid, h.time, (hG.andThen h.error).neg.congr ?_ (.of_forall fun _ => neg_zero)⟩
  filter_upwards [hf, (shrunk h.valid (h.time.comp tendsto_fst) hG.tendsto).eventually he]
    with z hfz hez
  have e : blow r g (T z.1) z.2 = Gi z.1 z.2 := by
    simp only [Function.comp_apply] at hez
    conv_lhs => rw [← hfz]
    rw [blow, blow, dil_cancel', hez, dil_cancel]
  rw [e, hfz, ← smul_neg, neg_sub]

lemma pre_dil (r : Rates) (t : ℝ) : DifferentiableAt ℝ (fun x => r.dil t * x) 0 :=
  (times (r.dil t)).differentiableAt

lemma blow_deriv (r : Rates) (hd : DifferentiableAt ℝ f 0) (t : ℝ) (v : V 3) :
    fderiv ℝ (blow r f t) 0 v = r.dil (-t) * fderiv ℝ f 0 (r.dil t * v) := by
  let M := times (r.dil t)
  have h : DifferentiableAt ℝ f (M 0) := by rw [map_zero]; exact hd
  change fderiv ℝ (fun x => times (r.dil (-t)) (f (M x))) 0 v = _
  rw [chain_lin (M.differentiableAt.plusZ h), chain M.differentiableAt h, M.fderiv, map_zero]
  rfl

lemma injective [L.NeBot] (h : Sharp k a r L T f) (hk : 1 ≤ k)
    (hd : DifferentiableAt ℝ f 0) : Function.Injective (fderiv ℝ f 0) := by
  have he := h.converges.eventually_invertible (order1 hk) id_inv
  obtain ⟨i, hi⟩ := ((tendsto_id.prodMk tendsto_const_nhds).eventually he).exists
  change (fderiv ℝ (blow r f (T i)) 0).IsInvertible at hi
  intro v w hv
  have e : r.dil (-T i) * v = r.dil (-T i) * w :=
    hi.injective (by rw [blow_deriv r hd, blow_deriv r hd, dil_cancel', dil_cancel', hv])
  rw [← dil_cancel' r (T i) v, e, dil_cancel']

end Sharp

open Taylor

variable {n : ℕ}

/-- Multiset weight. -/
def weight (d : V n) (m : Multiset (Fin n)) : ℝ := (m.map d).sum

def factors (d : V n) (t : ℝ) : V n := fun i => Real.exp (t * d i)

lemma factors_speed (r : Rates) (t : ℝ) : factors r.speed t = r.dil t := rfl

@[simp] lemma weight_zero (d : V n) : weight d 0 = 0 := by simp [weight]
@[simp] lemma weight_cons (d : V n) (i : Fin n) (m : Multiset (Fin n)) :
    weight d (i ::ₘ m) = d i + weight d m := by simp [weight]

lemma weight_le (d : V n) (m : Multiset (Fin n)) {b : ℝ} (h : ∀ i, d i ≤ b) :
    weight d m ≤ b * m.card := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons i m ih =>
    rw [weight_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    rarith [ih, h i]

lemma powMon_factors (d : V n) (t : ℝ) (m : Multiset (Fin n)) :
    powMon m (factors d t) = Real.exp (t * weight d m) := by
  induction m using Multiset.induction_on with
  | empty => simp [powMon]
  | @cons i m ih =>
    rw [weight_cons, mul_add, Real.exp_add, powMon_cons, ih]; rfl

namespace Sharp
variable {r : Rates} {T : ι → ℝ} {f : V 3 → V 3}

lemma pin [L.NeBot] (h : Sharp k a r L T f) (d : V n) (X : V n → V 3)
    (hc : ContDiffAt ℝ k X 0) (hz : X 0 = 0)
    (he : ∀ t x, X (factors d t * x) = r.dil t * X x)
    (j : Fin 3) (q : V n → ℝ) (hq : ∀ x, f (X x) j - X x j = q x)
    (hd : ContDiffAt ℝ k q 0)
    (m : Multiset (Fin n)) (hm : m.card ≤ k) (hw : weight d m < r.speed j + r.gain a) :
    coeff q m = 0 := by
  let c := r.speed j + r.gain a
  have tc : TendsCAt k L
      (fun i x => Real.exp (-T i * c) • q (factors d (T i) * x)) (fun _ => 0) 0 := by
    refine ((hc.tendsCAt.viaZ hz h.error).apply j).congr (.of_forall ?_) .rfl
    intro ⟨i, x⟩
    rw [blow, ← hq, he]
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul, c, mul_add, Real.exp_add]
    rw [mul_comm (Real.exp (-T i * r.speed j)), mul_assoc, mul_sub (Real.exp (-T i * r.speed j)),
      ← mul_assoc (Real.exp _) (r.dil (T i) j)]
    simp [Rates.dil, Real.exp_neg]
  have lt := tc.tendsto_coeff (Nat.cast_le.mpr hm)
  rw [coeff_zero] at lt
  have l : Tendsto (fun i => Real.exp (T i * (c - weight d m))) L (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (h.time.atBot_mul_const (sub_pos.mpr hw))
  rw [← mul_zero (0 : ℝ)]
  refine tendsto_nhds_unique tendsto_const_nhds ((l.mul lt).congr fun i => ?_)
  rw [coeff_const_smul, coeff_diag _ (hd.of_le (Nat.cast_le.mpr hm)), powMon_factors,
    smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
  ring_nf; simp

variable {g : V 3 → V 3}

lemma first [L.NeBot] (h : Sharp 1 a r L T f) (w : V 3)
    (he : ∀ x, f (w * x) = g x) (hg : ContDiffAt ℝ 1 g 0) {i j : Fin 3}
    (hw : r.speed i < r.speed j + r.gain a) :
    pd i g 0 j = (Pi.single i (w i) : V 3) j := by
  let X := times w
  have hd : ContDiffAt ℝ 1 (g - ⇑X) 0 := hg.sub X.contDiff.contDiffAt
  have q := contDiffAt_pi.mp hd j
  have z := h.pin r.speed X X.contDiff.contDiffAt (map_zero _)
    (fun t x => mul_left_comm w (r.dil t) x)
    j (fun x => (g - ⇑X) x j)
    (fun x => by rw [show f (X x) = _ from he x]; rfl)
    (by simpa only [Nat.cast_one] using q)
    (i ::ₘ 0) (by simp) (by rw [weight_cons, weight_zero, add_zero]; exact hw)
  rw [← coeff_pd _ (by simpa using q), coeff_empty,
    pd_apply (hd.differentiableAt one_ne_zero), pd_sub (hg.differentiableAt one_ne_zero)
      X.differentiableAt, pd_clm, Pi.sub_apply, sub_eq_zero] at z
  rw [z]
  change w j * _ = _
  by_cases e : j = i <;> simp [e]

lemma angular_weight (hr : r.Valid a) (m : Multiset (Fin 2)) (hm : m.card ≤ a) :
    weight r.b m < r.κ := by
  have he (i : Fin 2) : r.b i ≤ r.b 1 := by
    rw [← hr.κ_mul_α, ← hr.κ_mul_α]
    exact mul_le_mul_of_nonneg_left (hr.α_max _) hr.κ_pos.le
  refine (weight_le _ _ he).trans_lt
    ((mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hm) (hr.b_pos 1).le).trans_lt ?_)
  rw [← hr.κ_mul_α, mul_assoc]
  exact mul_lt_of_lt_one_right hr.κ_pos ((hr.α_mul_a _).trans_lt
    (sub_lt_self _ (mul_pos (by norm_num) (common_pos _))))

lemma pure_cut [L.NeBot] (h : Sharp a a r L T f) (w : V 3)
    (he : ∀ x, f (w * x) = g x) (hg : ContDiffAt ℝ a g 0) :
    Taylor.cut a (fun y : V 2 => g (tx 0 y) 0) = 0 := by
  have hz : Taylor.cut a (fun _ : V 2 => (0 : ℝ)) = 0 := by
    funext x; simp [cut_apply]
  refine Eq.trans (cut_eq_iff.mpr ?_) hz
  have hc : ContDiffAt ℝ a (fun y : V 2 => tx 0 y) 0 :=
    contDiffAt_const.tx contDiffAt_id
  intro m hm
  rw [coeff_zero]
  refine h.pin r.b (fun y => w * tx 0 y) (contDiffAt_const.mul hc) (by simp)
    ?_ 0 _ (fun x => by rw [he]; simp)
    (contDiffAt_pi.mp (hc.followZ (by simpa only [tx_zero_zero] using hg)) 0) _ hm
    ((angular_weight h.valid m hm).trans (lt_add_of_pos_right _ (gain_pos h.valid)))
  intro t x
  rw [mul_left_comm (r.dil _)]
  congr 1
  funext i
  cases i using Fin.cases <;> simp [Rates.dil, factors]

end Sharp

lemma angular_gap {r : Rates} (hr : r.Valid a) (i : Fin 2) (j : Fin 3) :
    r.speed i.succ < r.speed j + r.gain a := by
  cases j using Fin.cases with
  | zero => rw [Rates.speed_succ]; exact (gap hr i).trans (lt_add_of_pos_right _ (gain_pos hr))
  | succ j =>
    rw [Rates.speed_succ, Rates.speed_succ, ← hr.κ_mul_α, ← hr.κ_mul_α, Rates.gain]
    have hu := hr.α_upper' i
    have hl := hr.α_lower' j
    norm_num1 at hu hl
    rarith [hr.κ_pos * hu, hr.κ_pos * hl, hr.κ_pos * common_pos a]

/-! The label-position sheet in aligned coordinates -/

section

/-- Projection to the comoving spatial plane. -/
def surface (g : Met) (r : Rates) (s : ℝ → Slot a) (t : ℝ) (x : V 3) : V 3 :=
  r.dil (-t) * (s t).inv (sheet g r s t x).1

variable {P : ℝ} {g : Met} {r : Rates} {s : ℝ → Slot a}

lemma echo_plain (h : Ready P g r s) {x : V 3} (hl : Label g r s t e (plain x)) (n : ℤ) :
    Label g r s (t + n • P) (rescale (r.dil (-(n • P)) 0) e)
      (plain (r.dil (-(n • P)) * x)) := by
  rw [← dil_plain]
  exact rescale_label (echo_label h hl n) (r.dil_pos ..)

variable [ReadingAPI] [InstantAPI] [ComoveAPI]

lemma sheet_center (h : Ready P g r s) (t : ℝ) :
    sheet g r s t 0 = center r s t :=
  unique h (label_center h.toAligned _)

lemma sheet_event (h : Ready P g r s) (t : ℝ) :
    ∀ᶠ x in 𝓝 (0 : V 3), Reaches g r s t (plain x) :=
  (tendsto_const_nhds.prodMk_nhds (plain_cd (n := 1)).continuous.continuousAt).eventually
    (facts h (label_center h.toAligned t)).eventually_reaches

lemma sheet_cd (h : Ready P g r s) (t : ℝ) :
    ContDiffAt ℝ 1 (sheet g r s t) 0 :=
  (contDiffAt_const.prodMk plain_cd.contDiffAt).followZ
    (facts h (label_center h.toAligned t)).cd_ofLabel

lemma blow_eq (h : Ready P g r s) (t : ℝ) :
    ∀ᶠ z in (atBot : Filter ℤ) ×ˢ 𝓝 0,
      surface g r s (t + z.1 • P) z.2 = blow r (surface g r s t) (z.1 • P) z.2 := by
  filter_upwards [(shrunk h.valid ((past_times h.pos).comp tendsto_fst)
    tendsto_snd).eventually (sheet_event h t)] with ⟨n, x⟩ hr
  simp only [Function.comp_apply] at hr
  have he := unique h (echo_plain h hr.spec n)
  rw [dil_cancel] at he
  change sheet g r s (t + n • P) x = rescale _ (sheet g r s t _) at he
  rw [surface, he, rescale_fst, h.periodic.zsmul n, blow, surface, neg_add_rev,
    Rates.dil_add, mul_assoc]

theorem sharp_surface (h : Ready P g r s) (hk : 1 ≤ k)
    (hg : RayReg P g (seam s) (k + a + 4 : ℕ)) (t : ℝ) :
    Sharp k a r atBot (fun n : ℤ => n • P) (surface g r s t) := by
  have hp := past_times h.pos
  refine ⟨h.valid, hp, ?_⟩
  have ht : Tendsto (fun n : ℤ => t + n • P) atBot atBot :=
    (hp.atBot_add (tendsto_const_nhds (x := t))).congr fun _ => add_comm _ _
  have hb := (Window.tail (h.toAligned.zoomPlot_const (x := (0 : ℝ)) hk hg)
    hk ht (plain_pos 0)).back_est
  have tc := (((contDiffAt_const.prodMk plain_cd.contDiffAt).tendsCAt).andThen hb).fst
  simp only [add_zero, backError, Prod.smul_fst, Prod.fst_sub] at tc
  refine ((tendsCAt_const (tendsto_const_nhds (x := Real.exp (t * r.gain a)))).smul tc).congr
    ?_ (.of_forall fun _ => smul_zero _)
  filter_upwards [blow_eq h t] with z he
  rw [← he, smul_smul, ← Real.exp_add, ← add_mul, neg_add, ← add_assoc,
    add_neg_cancel, zero_add]
  rfl

omit [ReadingAPI] [InstantAPI] [ComoveAPI] in
lemma invertible_of_injective {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : E →L[ℝ] E} (h : Function.Injective M) :
    M.IsInvertible :=
  ⟨(LinearEquiv.ofBijective M.toLinearMap
    ⟨h, LinearMap.injective_iff_surjective.mp h⟩).toContinuousLinearEquiv, rfl⟩

omit [ReadingAPI] [InstantAPI] [ComoveAPI] in
lemma low (h : Ready P g r s) : RayReg P g (seam s) (1 + a + 4 : ℕ) := by
  rw [Nat.add_comm 1]
  exact h.reg

theorem sheet_invertible (h : Ready P g r s) (t : ℝ) :
    (fderiv ℝ (fun x => (sheet g r s t x).1) 0).IsInvertible := by
  let q x := times (r.dil (-t)) ((s t).inv x)
  have dq : Differentiable ℝ q := fun _ =>
    ((h.good t).ok.diff_inv _).plusZ (times _).differentiableAt
  have ds := (sheet_cd h t).fst.differentiableAt one_ne_zero
  have hd : DifferentiableAt ℝ (surface g r s t) 0 := ds.plusZ (dq _)
  refine invertible_of_injective fun v w he =>
    (sharp_surface h le_rfl (low h) t).injective le_rfl hd ?_
  change fderiv ℝ (fun x => q (sheet g r s t x).1) 0 v =
    fderiv ℝ (fun x => q (sheet g r s t x).1) 0 w
  rw [chain ds (dq _), chain ds (dq _), he]

end

/-! Gradient on the branch -/

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma pair {f : E → F} {g : E → G} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (v : E) :
    fderiv ℝ (fun x => (f x, g x)) x v = (fderiv ℝ f x v, fderiv ℝ g x v) := by
  rw [(hf.hasFDerivAt.prodMk hg.hasFDerivAt).fderiv]; rfl

lemma split_time {f : ℝ × E → F} {x : E} (hf : DifferentiableAt ℝ f (t, x))
    {d : F} (ht : HasDerivAt (fun u => f (u, x)) d t) (σ : ℝ) (v : E) :
    fderiv ℝ f (t, x) (σ, v) = σ • d + fderiv ℝ (fun x => f (t, x)) x v := by
  have e : d = fderiv ℝ f (t, x) (1, 0) :=
    ht.unique (hf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id _).prodMk (hasDerivAt_const _ x)))
  change _ = σ • d + fderiv ℝ (fun x => f (t, id x)) x v
  rw [chain (f := fun x => (t, id x)) ((differentiableAt_const _).prodMk differentiableAt_id) hf,
    pair (differentiableAt_const _) differentiableAt_id,
    id_eq, e, ← map_smul, ← map_add]
  congr 1; simp

end

section
variable {P : ℝ} {g : Met} {r : Rates} {s : ℝ → Slot a}
variable [ReadingAPI] [InstantAPI] [ComoveAPI]

variable {z : V 4}

lemma geometry (h : Ready P g r s)
    (hd : DifferentiableAt ℝ (coords g r s) z)
    (hl : ∀ᶠ z in 𝓝 z, Projects g r s z (coords g r s z)) :
    CoordinatesAt g r s z := by
  let p := pen g r s z
  let c := coords g r s
  let F (x : ℝ × Phase) := ofLabel g r s x.1 x.2
  let yc y := ((y : V 4) 0, plain (c y))
  have he : (spCLM 3) =ᶠ[𝓝 z] fun y => (F (yc y)).1 := by
    filter_upwards [hl] with y hy
    obtain ⟨w, hw⟩ := hy
    exact congrArg Prod.fst (unique h hw).symm
  have label : Label g r s (z 0) (sp z, p) (plain (c z)) := by
    obtain ⟨w, hw⟩ := hl.self_of_nhds
    rw [show p = w from congrArg Prod.snd (unique h hw)]
    exact hw
  have hb := facts h label
  let M : V 3 →L[ℝ] V 3 := ContinuousLinearMap.fst ℝ _ _ ∘L
    fderiv ℝ (fun x => F (z 0, x)) (yc z).2 ∘L ContinuousLinearMap.inl ℝ _ _
  have ta (x : V 3) : p ⬝ᵥ M x = x 0 := by
    refine (hb.ofLabel_taut (x, 0)).trans ?_
    change axis ⬝ᵥ x = _
    simp [axis_eq]
  let D := fderiv ℝ c z
  have eq (v : V 4) : sp v = v 0 • Bichar.vel (g z) p + M (D v) := by
    let T : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
    have dt := hd.prodMk (differentiableAt_const axis)
    have dy : DifferentiableAt ℝ yc z := T.differentiableAt.prodMk dt
    have dF : DifferentiableAt ℝ F (yc z) := hb.cd_ofLabel.differentiableAt one_ne_zero
    have yp : fderiv ℝ yc z v = (v 0, D v, 0) := by
      refine (pair T.differentiableAt dt v).trans ?_
      rw [pair hd (differentiableAt_const _), T.fderiv, fderiv_const_apply]
      rfl
    change spCLM 3 v = _
    rw [← (spCLM 3).fderiv (x := z), he.fderiv_eq, chain_fst (dy.plusZ dF),
      chain dy dF, yp, split_time dF hb.ofLabel_ray, Bichar.field]
    dsimp only
    rw [tx_sp]; rfl
  have sl : Sliced (g z) := by
    simpa only [tx_sp] using (label.lives _ le_rfl).start.1.sliced
  have pn : p ≠ 0 := (label.lives _ le_rfl).start.2
  have wave (v : V 4) : wav (g z) p ⬝ᵥ v = D v 0 := by
    conv_lhs => rw [← tx_sp v]
    rw [dot_tx, sp_wav, wav_time, eq, dotProduct_add, dotProduct_smul, dot_vel sl pn,
      ta, smul_eq_mul]
    ring
  have eg : grad (optical g r s) z = wav (g z) p := by
    funext i
    unfold optical
    rw [grad, pd, fderiv_apply hd]
    change D _ 0 = _
    rw [← wave]
    simp
  have mi : Function.Injective M := by
    apply (LinearMap.injective_iff_surjective (f := M.toLinearMap)).mpr
    intro x
    refine ⟨D (tx 0 x), ?_⟩
    simpa using (eq (tx 0 x)).symm
  have ct : D (tang (g z) p) = 0 := by
    apply mi
    simpa [tang] using (eq (tang (g z) p)).symm
  refine ⟨label, eg, ?_, fun i => ?_⟩
  · rw [Optical, eg]
    exact ⟨(wav_spec sl pn).null, (wav_spec sl pn).neg⟩
  · rw [eg, bil_comm sl.isSymm.inv, bil, raise_wav sl pn, dotProduct_smul, grad_dot,
      fderiv_apply hd]
    change _ • D _ i = 0
    rw [ct, Pi.zero_apply, smul_zero]

end

/-! The implicit sheet projection problem -/

def residual (g : Met) (r : Rates) (s : ℝ → Slot a) (z : V 4) (x : V 3) : V 3 :=
  (sheet g r s (z 0) x).1 - sp z

variable [ReadingAPI] [InstantAPI] [ComoveAPI]

section
variable {P : ℝ} {g : Met} {r : Rates} {s : ℝ → Slot a}

variable {z : V 4} {x : V 3}

lemma projects_iff (h : Ready P g r s) :
    Projects g r s z x ↔ Reaches g r s (z 0) (plain x) ∧ residual g r s z x = 0 := by
  rw [residual, sub_eq_zero]
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨hp.reaches, congrArg Prod.fst (unique h hp)⟩
  · rintro ⟨hr, he⟩
    exact ⟨(sheet g r s (z 0) x).2, by rw [← he]; exact hr.spec⟩

omit [ReadingAPI] [InstantAPI] [ComoveAPI] in
lemma pick (hx : Projects g r s z x) (hu : ∀ y, Projects g r s z y → ‖y‖ ≤ ‖x‖ → y = x) :
    coords g r s z = x := by
  have hm y hy : ‖x‖ ≤ ‖y‖ := le_of_not_gt fun h => h.ne (congrArg _ (hu y hy h.le))
  have he : Projects g r s z (coords g r s z) ∧
      ∀ y, Projects g r s z y → ‖coords g r s z‖ ≤ ‖y‖ :=
    Classical.epsilon_spec (show ∃ x, Projects g r s z x ∧
      ∀ y, Projects g r s z y → ‖x‖ ≤ ‖y‖ from ⟨x, hx, hm⟩)
  exact hu _ he.1 (he.2 _ hx)

end

omit [ReadingAPI] [InstantAPI] [ComoveAPI] in
lemma ball_test {f : ι → V 3} (hf : Tendsto f L (𝓝 0)) {p : ι × V 3 → Prop}
    (hp : ∀ᶠ z in L ×ˢ 𝓝 0, p z) :
    ∀ᶠ i in L, ∀ y, ‖y‖ ≤ ‖f i‖ → p (i, y) := by
  obtain ⟨a, ha, b, hb, he⟩ := eventually_prod_iff.mp hp
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.mp hb
  filter_upwards [ha, hf.norm.eventually (eventually_lt_nhds (by simpa using hε))]
    with i hi hd y hy
  exact he hi (h (by rw [dist_zero_right]; exact hy.trans_lt hd))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

def address (g : Met) (r : Rates) (s : ℝ → Slot a) (p : ℝ × V 3) : V 4 :=
  tx p.1 (sheet g r s p.1 p.2).1

variable {Pi : ι → E → ℝ} {gi : ι → E → Met} {ri : ι → E → Rates} {si : ι → E → ℝ → Slot a}

/-- Applying the hypotheses produced by the implicit function theorem (in particular,
uniqueness in a fixed ball) to identify coordinates. Used twice, also for the limit.

Type annotations important here for elaboration efficiency. -/
theorem branches {f : ι → E × V 4 → V 3} {w : V 3}
    (hr : ∀ᶠ (z : ι × E) in L ×ˢ 𝓝 x, Ready (Pi z.1 z.2) (gi z.1 z.2) (ri z.1 z.2) (si z.1 z.2))
    (ha : Tendsto (fun (z : ι × (E × ℝ × V 3)) =>
        address (gi z.1 z.2.1) (ri z.1 z.2.1) (si z.1 z.2.1) z.2.2)
      (L ×ˢ 𝓝 (x, t, (0 : V 3))) (𝓝 (tx t w)))
    (hb : ∀ᶠ (z : ι × (E × ℝ × V 3)) in L ×ˢ 𝓝 (x, t, (0 : V 3)),
      Reaches (gi z.1 z.2.1) (ri z.1 z.2.1) (si z.1 z.2.1) z.2.2.1 (plain z.2.2.2))
    (hf : Tendsto (Function.uncurry f) (L ×ˢ 𝓝 (x, tx t w)) (𝓝 0))
    (hd : ∀ᶠ (z : ι × (E × V 4)) in L ×ˢ 𝓝 (x, tx t w), ContDiffAt ℝ 1 (f z.1) z.2)
    (he : ∀ᶠ (z : ι × (E × V 4)) in L ×ˢ 𝓝 (x, tx t w),
      residual (gi z.1 z.2.1) (ri z.1 z.2.1) (si z.1 z.2.1) z.2.2 (f z.1 z.2) = 0)
    (hu : ∀ᶠ (z : ι × ((E × V 4) × V 3)) in L ×ˢ 𝓝 ((x, tx t w), (0 : V 3)),
      residual (gi z.1 z.2.1.1) (ri z.1 z.2.1.1) (si z.1 z.2.1.1) z.2.1.2 z.2.2 = 0 →
        z.2.2 = f z.1 z.2.1) :
    (∀ᶠ (z : ι × (E × V 4)) in L ×ˢ 𝓝 (x, tx t w),
      f z.1 z.2 = coords (gi z.1 z.2.1) (ri z.1 z.2.1) (si z.1 z.2.1) z.2.2) ∧
    (∀ᶠ (z : ι × (E × V 4)) in L ×ˢ 𝓝 (x, tx t w),
      CoordinatesAt (gi z.1 z.2.1) (ri z.1 z.2.1) (si z.1 z.2.1) z.2.2) ∧
    (∀ᶠ (z : ι × (E × ℝ × V 3)) in L ×ˢ 𝓝 (x, t, (0 : V 3)),
      ProjectsHere (gi z.1 z.2.1) (ri z.1 z.2.1) (si z.1 z.2.1) z.2.2.1 z.2.2.2) := by
  let F := L ×ˢ 𝓝 (x, tx t w)
  have j : Tendsto Prod.snd F (𝓝 (x, tx t w)) := tendsto_snd
  have tt : Tendsto (fun z => z.2.2 0) F (𝓝 t) :=
    (continuous_apply 0).continuousAt.tendsto.comp j.snd_nhds
  have rr := (tendsto_fst.prodMk j.fst_nhds).eventually hr
  have rr' := (tendsto_fst.prodMk (j.fst_nhds.prodMk_nhds (tt.prodMk_nhds hf))).eventually hb
  have hp := (rr.and (rr'.and he)).mono fun z hz => (projects_iff hz.1).mpr hz.2
  have hall := ball_test hf (((tendsto_fst.comp tendsto_fst).prodMk
      ((j.comp tendsto_fst).prodMk_nhds tendsto_snd)).eventually hu)
  have eq : ∀ᶠ z in F, f z.1 z.2 = coords (gi z.1 z.2.1) (ri z.1 z.2.1) (si z.1 z.2.1) z.2.2 := by
    filter_upwards [rr, hp, hall] with z hr hx hall
    exact (pick hx fun y hy hy' => hall y hy' ((projects_iff hr).mp hy).2).symm
  refine ⟨eq, ?_, ?_⟩
  · filter_upwards [rr, spread (eq.and hp), hd] with z hr he hd
    have hs := (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually he
    exact geometry hr
      ((cut hd).differentiableAt one_ne_zero |>.congr_of_eventuallyEq
        (hs.mono fun _ h => h.1.symm))
      (hs.mono fun _ h => h.1 ▸ h.2)
  · let G := L ×ˢ 𝓝 (x, t, (0 : V 3))
    have j' : Tendsto Prod.snd G (𝓝 (x, t, 0)) := tendsto_snd
    have tt := j'.fst_nhds.prodMk_nhds ha
    filter_upwards [hb, (tendsto_fst.prodMk tt).eventually eq,
      (tendsto_fst.prodMk (tt.prodMk_nhds j'.snd_nhds.snd_nhds)).eventually hu]
      with ⟨i, y, t, x⟩ hb he hu
    exact ⟨hb, he.symm.trans (hu (by simp only [residual, address, tx_zero, sp_tx,
      sub_self])).symm⟩

namespace Window

variable [CompleteSpace E]
variable {P : E → ℝ} {g : E → Met} {r : E → Rates} {s : E → ℝ → Slot a}
    (h : ZoomPlot k L Pi gi ri si P g r s x)
include h

omit [InstantAPI] [ComoveAPI] [CompleteSpace E] in
lemma center_plot (t u : ℝ) :
    PlotAt (k+1 : ℕ) L gi g (x, tx u (ray (g x) t (center (r x) (s x) t) u).1) := by
  rw [(center_line (base h).toAligned t u).2]
  exact (h.plot u).of_le (Nat.cast_le.mpr (by omega))

lemma centered (hk : 1 ≤ k) (t : ℝ) :
    LabelPlotFacts k L gi ri si g r s x t (center (r x) (s x) t) (plain 0) :=
  labeled h hk (label_center (base h).toAligned t) (fun u _ => center_plot h t u)

omit h [ReadingAPI] [InstantAPI] [ComoveAPI] in
lemma feed_dummy {α : Type} {F : Filter α} :
    Tendsto (fun i => ((), i)) F (⊤ ×ˢ F) := tendsto_top.prodMk tendsto_id

theorem local_branch (hk : 1 ≤ k) (t : ℝ) :
    TendsCAt k L (fun i z => coords (gi i z.1) (ri i z.1) (si i z.1) z.2)
      (fun z => coords (g z.1) (r z.1) (s z.1) z.2) (x, (s x t).pt t) ∧
    (∀ᶠ (z : ι × E × V 4) in L ×ˢ 𝓝 (x, (s x t).pt t),
      CoordinatesAt (gi z.1 z.2.1) (ri z.1 z.2.1) (si z.1 z.2.1) z.2.2) ∧
    (∀ᶠ (z : E × V 4) in 𝓝 (x, (s x t).pt t),
      CoordinatesAt (g z.1) (r z.1) (s z.1) z.2) ∧
    (∀ᶠ (z : ι × E × ℝ × V 3) in L ×ˢ 𝓝 (x, t, 0),
      ProjectsHere (gi z.1 z.2.1) (ri z.1 z.2.1) (si z.1 z.2.1) z.2.2.1 z.2.2.2) ∧
    (∀ᶠ (z : E × ℝ × V 3) in 𝓝 (x, t, 0),
      ProjectsHere (g z.1) (r z.1) (s z.1) z.2.1 z.2.2) := by
  let w := (s x t).X 0
  let y := tx t w
  have hc := centered h hk t
  have i := tendsCAt_id (l := L) (n := k) (x := (x, t, (0 : V 3)))
  have a := i.fst.prodMk (i.snd.fst.prodMk (i.snd.snd.andThen plain_cd.contDiffAt.tendsCAt))
  have sh := a.andThen hc.tends_ofLabel
  have ad := (i.snd.fst.prodMk sh.fst).andThen
    (contDiffAt_fst.tx contDiffAt_snd).tendsCAt
  have adI := ad.tendsto
  have ad0 := ad.contDiffAt.continuousAt.tendsto
  have ew : (ofLabel (g x) (r x) (s x) t (plain 0)).1 = w :=
    congrArg Prod.fst (sheet_center (base h) t)
  rw [ew] at adI ad0
  have j := tendsCAt_id (l := L) (n := k) (x := ((x, y), (0 : V 3)))
  have R : TendsCAt k L
      (fun i z => residual (gi i z.1.1) (ri i z.1.1) (si i z.1.1) z.1.2 z.2)
      (fun z => residual (g z.1.1) (r z.1.1) (s z.1.1) z.1.2 z.2) ((x, y), 0) :=
    ((j.fst.fst.prodMk ((j.fst.snd.apply 0).prodMk j.snd)).andThen sh.fst).sub
      (j.fst.snd.andThen (spCLM 3).contDiff.contDiffAt.tendsCAt)
  have er : residual (g x) (r x) (s x) y 0 = 0 := by
    rw [residual, sheet, show y 0 = t from rfl, ew, show sp y = w from sp_tx .., sub_self]
  have dr : (fderiv ℝ (residual (g x) (r x) (s x) y) 0).IsInvertible := by
    unfold residual
    rw [fderiv_sub_const]
    exact sheet_invertible (base h) t
  obtain ⟨Fi, F, b, z, e, e0, u, u0⟩ := R.exists_implicit (order1 hk) er dr
  obtain ⟨q1, c1, p1⟩ := branches h.eventually_ready adI
    ((tendsto_fst.prodMk a.tendsto).eventually hc.eventually_reaches)
    (z ▸ b.tendsto) (b.eventually_contDiffAt (order1 hk) (by simp)) e u
  have ft := b.contDiffAt.continuousAt.tendsto
  rw [z] at ft
  obtain ⟨q0, c0, p0⟩ := branches (L := (⊤ : Filter Unit))
    (Pi := fun _ => P) (gi := fun _ => g) (ri := fun _ => r) (si := fun _ => s)
    (f := fun _ => F)
    (tendsto_snd.eventually h.ready) (ad0.comp tendsto_snd)
    (tendsto_snd.eventually (a.contDiffAt.continuousAt.eventually hc.reaches))
    (ft.comp tendsto_snd)
    (tendsto_snd.eventually (((b.contDiffAt.of_le (order1 hk)).eventually (by simp))))
    (tendsto_snd.eventually e0) (tendsto_snd.eventually u0)
  exact ⟨b.congr q1 (feed_dummy.eventually q0), c1, feed_dummy.eventually c0,
    p1, feed_dummy.eventually p0⟩

theorem zoomPlot (hk : 1 ≤ k) : ZoomPlotFacts k L gi ri si g r s x where
  labeled hl hp := labeled h hk hl hp
  tail ht _ hl := tail h hk ht hl
  tends_coords t := (local_branch h hk t).1
  coordinatesAt t := (local_branch h hk t).2.2.1
  eventually_coordinatesAt t := (local_branch h hk t).2.1
  projects t := (local_branch h hk t).2.2.2.2
  eventually_projects t := (local_branch h hk t).2.2.2.1

end Window

section
variable {P : ℝ} {g : Met} {r : Rates} {s : ℝ → Slot a}

variable {z : V 4}

lemma cd_coords (h : Ready P g r s) (hk : 1 ≤ k)
    (hg : RayReg P g (seam s) (k + a + 4 : ℕ)) (t : ℝ) :
    ContDiffAt ℝ k (coords g r s) ((s t).pt t) :=
  cut ((Window.zoomPlot (h.toAligned.zoomPlot_const (x := (0 : ℝ))
    (L := (⊤ : Filter ℝ)) hk hg) hk).tends_coords t).contDiffAt

lemma cd_coords_one (h : Ready P g r s) (t : ℝ) :
    ContDiffAt ℝ 1 (coords g r s) ((s t).pt t) := by
  simpa using cd_coords h le_rfl (low h) t

lemma coords_ok (h : Ready P g r s) (t : ℝ) :
    ∀ᶠ z in 𝓝 ((s t).pt t), CoordinatesAt g r s z :=
  (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
    ((Window.zoomPlot (still h (⊤ : Filter ℝ)) le_rfl).coordinatesAt t)

lemma projects (h : Ready P g r s) (t : ℝ) :
    ∀ᶠ z in 𝓝 (t, 0), ProjectsHere g r s z.1 z.2 :=
  (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
    ((Window.zoomPlot (still h (⊤ : Filter ℝ)) le_rfl).projects t)

lemma coords_zero (h : Ready P g r s) (t : ℝ) :
    coords g r s ((s t).pt t) = 0 := by
  have q := (projects h t).self_of_nhds.2
  rw [sheet_center h] at q
  exact q

lemma coords_tend (h : Ready P g r s) (t : ℝ) :
    Tendsto (coords g r s) (𝓝 ((s t).pt t)) (𝓝 0) := by
  rw [← coords_zero h t]; exact (cd_coords_one h t).continuousAt

lemma recover (h : Ready P g r s) {x : V 3}
    (hl : Label g r s t e (plain x)) (hp : ProjectsHere g r s t x) :
    coords g r s (tx t e.1) = x := by
  rw [← unique h hl]; exact hp.2

theorem echo_coords (h : Ready P g r s) (n : ℤ) (t : ℝ) :
    ∀ᶠ z in 𝓝 ((s t).pt t),
      coords g r s (z + tx (n • P) 0) = r.dil (-(n • P)) * coords g r s z := by
  have q := (coords_tend h t).const_mul (r.dil (-(n • P)))
  rw [mul_zero] at q
  have tt : Tendsto (fun z => z 0) (𝓝 ((s t).pt t)) (𝓝 t) :=
    (continuous_apply 0).continuousAt
  filter_upwards [coords_ok h t, ((tt.add_const (n • P)).prodMk_nhds q).eventually
    (projects h _)] with z hc hp
  have e : z + tx (n • P) 0 = tx (z 0 + n • P) (sp z) := by
    conv_lhs => rw [← tx_sp z]
    rw [← tx_add, add_zero]
  rw [e]
  exact recover h (echo_plain h hc.writes n) hp

theorem dil_coords (h : Ready P g r s) {d : Rates} (hd : d.normsOK) (t : ℝ) :
    ∀ᶠ z in 𝓝 ((s t).pt t),
      coords g r (fun u => (s u).dilate d) z = coords g r s z / d.speed := by
  have ha := h.toAligned.facts.dilate hd
  have hr : Ready P g r (fun u => (s u).dilate d) := by
    refine ⟨ha, fun u hu => ?_⟩
    rw [← ha.facts.pt, Slot.pt, Slot.dilate_X, mul_zero, ← Slot.pt, h.toAligned.facts.pt]
    exact h.reg u hu
  have tt : Tendsto (fun z => z 0) (𝓝 ((s t).pt t)) (𝓝 t) :=
    (continuous_apply 0).continuousAt
  have q := (coords_tend h t).mul_const (d.speed⁻¹)
  rw [zero_mul] at q
  simp only [← div_eq_mul_inv] at q
  filter_upwards [coords_ok h t, (tt.prodMk_nhds q).eventually (projects hr t)] with z hc hp
  have hl := rescale_label (dil_label h hc.writes hd) (inv_pos.mpr (hd 0))
  have e : (d.speed 0)⁻¹ • (d.speed * axis) = axis := by
    funext i
    cases i using Fin.cases <;> simp [-Rates.speed_zero, (hd 0).ne']
  change Label _ _ _ _ _ (_, (d.speed 0)⁻¹ • (d.speed * axis)) at hl
  rw [e] at hl
  conv_lhs => rw [← tx_sp z]
  exact recover hr hl hp

lemma sharp_coords (h : Ready P g r s) (hk : 1 ≤ k)
    (hg : RayReg P g (seam s) (k + a + 4 : ℕ)) (t : ℝ) :
    ∃ f, Sharp k a r atBot (fun n : ℤ => n • P) f ∧
      (∀ x, f (r.dil (-t) * x) = inAligned g r s t x) ∧ ContDiffAt ℝ k (inAligned g r s t) 0 := by
  refine ⟨fun x => inAligned g r s t (r.dil t * x), (sharp_surface h hk hg t).inverse hk ?_,
    fun x => congrArg _ (dil_cancel' ..),
    (contDiffAt_const.tx (s t).contDiff_X.contDiffAt).followZ (cd_coords h hk hg t)⟩
  filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (projects h t)]
    with x hx
  rw [surface, dil_cancel', inAligned, (h.good t).ok.X_inv]
  exact hx.2

theorem zoom (h : Ready P g r s) : ZoomFacts P g r s where
  labelFacts := facts h
  hasLabel_iff _ _ := ⟨fun hl => label_approaches h hl.spec, approached_label h⟩
  label_center := label_center h.toAligned
  label_pCol := label_column h
  eventually_projects := projects h
  coordinatesAt := coords_ok h
  cd_coords := cd_coords_one h
  coords_zero := coords_zero h
  pen_center t := by rw [pen, coords_zero h t]; exact congrArg Prod.snd (sheet_center h t)
  echo_coords := echo_coords h
  dilate_coords := dil_coords h
  pd_theta t i := by
    obtain ⟨f, sf, e, c⟩ := sharp_coords h le_rfl (low h) t
    rw [Nat.cast_one] at c
    funext j
    rw [sf.first _ e c (angular_gap h.valid i j)]
    simp only [Rates.dil, Rates.speed_succ]
  pd_v t := by
    obtain ⟨f, sf, e, c⟩ := sharp_coords h le_rfl (low h) t
    rw [Nat.cast_one] at c
    rw [sf.first _ e c (lt_add_of_pos_right _ (gain_pos h.valid)), Pi.single_eq_same]
    rfl
  pure hg t := by
    have ha : 1 ≤ a := le_trans (by decide) h.valid.large
    obtain ⟨f, sf, e, c⟩ := sharp_coords h ha (hg.mono (Nat.cast_le.mpr (by omega))) t
    exact sf.pure_cut _ e c

end

theorem provideZoom : ZoomAPI where
  zoom := zoom
  plot := Window.zoomPlot
  tail_of_bounds := by
    intro _ _ _ _ hk _ _ _ _ _ hl _ _ hb hb' h _ ht
    obtain ⟨_, hc, hc'⟩ := exists_between hb'
    exact (late_of_bounds h hc').tail hk hl hb hc tendsto_const_nhds ht
  scaled_est := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hv ho hg ht hs hr hu
      _ hD _ _ hq hT _ hl
    exact estimate hv ho hg ht hs hr hu hD hq hT hl

end Frame.Zoom
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Frame.Zoom.provideZoom

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
