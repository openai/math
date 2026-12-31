module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.EstimatesAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Outer.Window
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.PolarVec
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormComp
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.JetJNorm
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Caps
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.BnormTools

/-!
# Transfer to classical a priori estimates

Negate the quantitative conclusion and take the resulting sequence
of counterexamples as a single hyper-instance. Use two scales: a
tiny one (`r`) larger than the absolute smallness threshold `δ`, and
a potentially much tinier one to compare the two close solutions.
We first relate the jet norms in the two settings.
Both estimates are at fixed (but arbitrarily high) finite order.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Outer

open scoped Extensions.Matrix

set_option autoImplicit false

open Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

noncomputable section

open SmoothBranching
/-!
# Two descriptions of conormal jets

Equivalence of the `bnorm` jet seminorm with derivatives along all words
of conormal vector fields. To see uniformity without estimating singular
coefficients, work on the domain of the recenter map: the five fields lift
to smooth fields there, and the differential of that map also writes in
terms of the five fields with smooth coefficients.
-/

section
open Kerr.Extensions
open Set
open ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Lift

def liftAt (z : V 4) (q : BCoord) : V 4 :=
  polar (z 0 + q.1) (x z * q.2.1) (dir q.2.2)

def baseAt (z : V 4) : BCoord := (0, 1, ang z)

variable {z : V 4} {q : BCoord}

lemma bnorm_eq (k : ℕ) (f : V 4 → E) (z : V 4) :
    bnorm k f z = jnorm k (f ∘ liftAt z) (baseAt z) := by
  have e : f ∘ recenter z = fun v => (f ∘ liftAt z) (baseAt z + v) := by
    funext v
    simp [recenter, liftAt, baseAt]
  rw [bnorm, e, jnorm_comp_add_left, add_zero]

lemma lift_base (hz : x z < 2) : liftAt z (baseAt z) = z := by
  simp only [liftAt, baseAt, add_zero, mul_one, dir_eq (rad_ang hz), polar_repr]

def bases : Set BCoord := {0} ×ˢ ({1} ×ˢ {v | rad v = 1})

lemma bases_compact : IsCompact bases :=
  isCompact_singleton.prod (isCompact_singleton.prod (isCompact_rad_eq 1))

lemma base_mem (hz : x z < 2) : baseAt z ∈ bases := ⟨rfl, rfl, rad_ang hz⟩

lemma base_ne (hq : q ∈ bases) : q.2.1 ≠ 0 ∧ q.2.2 ≠ 0 :=
  ⟨(show q.2.1 = 1 from hq.2.1).trans_ne one_ne_zero,
    mt rad_eq_zero.mpr ((show rad q.2.2 = 1 from hq.2.2).trans_ne one_ne_zero)⟩

lemma smoothLift (h : q.2.2 ≠ 0) : ContDiffAt ℝ ∞ (liftAt z) q :=
  contDiffAt_polar (contDiffAt_const.add contDiffAt_fst)
    (contDiffAt_const.mul contDiffAt_snd.fst)
    ((contDiffAt_dir h).comp q contDiffAt_snd.snd)

lemma line (v d : E) : HasDerivAt (fun t => v + t • d) d (0 : ℝ) := by
  simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add v)

lemma dlift (h : q.2.2 ≠ 0) (hx : x z * q.2.1 < 2) (d : BCoord) :
    fderiv ℝ (liftAt z) q d =
      dpolar (liftAt z q) d.1 (x z * d.2.1) (fderiv ℝ dir q.2.2 d.2.2) := by
  apply ((smoothLift (z := z) h).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (line q d) (by simp) |>.unique
  have hd := hasDerivAt_polar ((line q.1 d.1).const_add (z 0)) ((line q.2.1 d.2.1).const_mul (x z))
    ((differentiableAt_dir h).hasFDerivAt.comp_hasDerivAt_of_eq 0 (line q.2.2 d.2.2) (by simp))
    (by simpa) (by simpa using rad_dir h)
  simp only [Function.comp_apply, zero_smul, add_zero] at hd
  exact hd

/-! ## The lifted frame -/

def vec : Axis → BCoord → BCoord
  | .time, _ => (1, 0, 0)
  | .radial, q => (0, q.2.1, 0)
  | .ang i, q => (0, 0, Pi.single i 1 ⨯₃ q.2.2)

lemma dlift_vec (h : q.2.2 ≠ 0) (hx : x z * q.2.1 < 2) (a : Axis) :
    fderiv ℝ (liftAt z) q (vec a q) = a.vec (liftAt z q) := by
  rw [dlift h hx, dpolar]
  have ex : x (liftAt z q) = x z * q.2.1 := x_polar _ hx (rad_dir h)
  cases a with
  | time => simp [vec, Axis.vec]
  | radial => simp [vec, Axis.vec, ex]
  | ang i =>
    simp only [vec, Axis.vec, mul_zero, zero_smul, sub_zero]
    rw [ex, liftAt, sp_polar, map_smul, fderiv_dir h, dir, smul_dotProduct, dot_cross_self,
      smul_zero, zero_smul, sub_zero, map_smul]

def crossL : V 3 →L[ℝ] V 3 →L[ℝ] V 3 :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp crossProduct).toContinuousLinearMap

def adj : Axis → BCoord → BCoord →L[ℝ] ℝ
  | .time, _ => fst ℝ _ _
  | .radial, q => q.2.1⁻¹ • (fst ℝ _ _).comp (snd ℝ _ _)
  | .ang i, q =>
    ((rad q.2.2) ^ 2)⁻¹ • (proj i).comp ((crossL q.2.2).comp ((snd ℝ _ _).comp (snd ℝ _ _)))

lemma vec_smooth (a : Axis) : ContDiffAt ℝ ∞ (vec a) q := by
  cases a with
  | time => exact contDiffAt_const
  | radial =>
    exact contDiffAt_const.prodMk (contDiffAt_snd.fst.prodMk contDiffAt_const)
  | ang i =>
    exact contDiffAt_const.prodMk (contDiffAt_const.prodMk
      ((crossL (Pi.single i 1)).contDiff.comp_contDiffAt q contDiffAt_snd.snd))

lemma adj_smooth (a : Axis) (hq : q ∈ bases) : ContDiffAt ℝ ∞ (adj a) q := by
  cases a with
  | time => exact contDiffAt_const
  | radial =>
    exact (contDiffAt_snd.fst.inv (base_ne hq).1).smul contDiffAt_const
  | ang i =>
    exact ((contDiff_sq_rad.comp_contDiffAt q contDiffAt_snd.snd).inv
      (pow_ne_zero _ (rad_pos_iff.mpr (base_ne hq).2).ne')).smul (contDiffAt_const.clm_comp
        ((crossL.contDiff.comp_contDiffAt q contDiffAt_snd.snd).clm_comp contDiffAt_const))

lemma sum_axis (g : Axis → V 4) :
    ∑ a, g a = g .time + (g .radial + ∑ i : Fin 3, g (.ang i)) := by
  have : Finset.univ = insert Axis.time (insert Axis.radial (Finset.univ.image Axis.ang)) := by
    ext a
    cases a <;> simp
  rw [this, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_image]
  exact fun _ _ _ _ => Axis.ang.inj

lemma dlift_sum (h : q.2.2 ≠ 0) (hx : x z * q.2.1 < 2) (h₁ : q.2.1 ≠ 0)
    (d : BCoord) :
    fderiv ℝ (liftAt z) q d = ∑ a, adj a q d • a.vec (liftAt z q) := by
  have ex : x (liftAt z q) = x z * q.2.1 := x_polar _ hx (rad_dir h)
  have en : ang (liftAt z q) = dir q.2.2 := ang_polar _ hx (rad_dir h)
  rw [dlift h hx, dpolar, sum_axis]
  have eq i : adj (.ang i) q d =
      (rad q.2.2)⁻¹ * (ang (liftAt z q) ⨯₃ d.2.2) i := by
    change ((rad q.2.2) ^ 2)⁻¹ * (q.2.2 ⨯₃ d.2.2) i = _
    rw [en, dir, map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, sq, mul_inv, mul_assoc]
  simp_rw [eq, mul_smul, ← Finset.smul_sum]
  rw [vec_decompose_polar (ex.symm ▸ hx), fderiv_dir h, ← en, Axis.vec, Axis.vec, ← tx_smul,
    ← tx_smul, ← tx_smul, ← tx_add, ← tx_add]
  have hm : adj .radial q d * -x (liftAt z q) = -(x z * d.2.1) := by
    change q.2.1⁻¹ * d.2.1 * _ = _
    rw [ex, mul_neg, mul_comm (x z), mul_mul_mul_comm,
      inv_mul_cancel₀ h₁, one_mul, mul_comm d.2.1]
  simp only [mul_one, mul_zero, add_zero, smul_zero, zero_add]
  rw [smul_comm (2 - _), smul_smul (adj _ _ _), hm, neg_smul, mul_smul, neg_add_eq_sub]
  rfl

variable {f : V 4 → E}

lemma comp_smooth (hz : x z < 2) (hf : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (f ∘ liftAt z) (baseAt z) :=
  ContDiffAt.comp _ (by rwa [lift_base hz]) (smoothLift (base_ne (base_mem hz)).2)

/-- Frame and co-frame identities. -/
lemma identities (hz : x z < 2) (hf : ContDiffAt ℝ ∞ f z) :
    ∀ᶠ s in 𝓝 (baseAt z),
      (∀ a, fderiv ℝ (f ∘ liftAt z) s (vec a s) = Z a f (liftAt z s)) ∧
      fderiv ℝ (f ∘ liftAt z) s =
        ∑ a, smulRightL ℝ BCoord E (adj a s) (Z a f (liftAt z s)) := by
  obtain ⟨hne, hne'⟩ := base_ne (base_mem hz)
  have lim : Tendsto (liftAt z) (𝓝 (baseAt z)) (𝓝 z) :=
    by simpa only [ContinuousAt, lift_base hz] using (smoothLift (z := z) hne').continuousAt
  have hx : ∀ᶠ s in 𝓝 (baseAt z), x z * s.2.1 < 2 :=
    (continuousAt_const.mul continuousAt_snd.fst).eventually_lt continuousAt_const
      (by simpa [baseAt])
  filter_upwards [continuousAt_snd.fst.eventually_ne hne, continuousAt_snd.snd.eventually_ne hne',
    hx, lim.eventually ((hf.of_le (show 1 ≤ ∞ by decide)).eventually (by decide))]
    with s h₁ h₂ h₃ h₄
  rw [fderiv_comp s (h₄.differentiableAt one_ne_zero) ((smoothLift h₂).differentiableAt (by decide))]
  constructor
  · intro a
    rw [comp_apply, dlift_vec h₂ h₃]
    rfl
  · apply DFunLike.ext
    intro d
    rw [comp_apply, dlift_sum h₂ h₃ h₁, map_sum]
    simp only [map_smul, sum_apply]
    rfl

/-! ## Conormal bounds -/

lemma fin {k : ℕ} : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

end Lift
open Lift SmoothBranching.Ultra

variable {z : Hy (V 4)} {f : Hy (V 4 → E)} {k : ℕ}

/-- One axis derivative costs one order. -/
lemma bound_Z (hz : ∀ [UIdx], x z < 2) (hf : ∀ [UIdx], ContDiffAt ℝ ∞ f z) (a : Axis) :
    bnorm k (Z a f) z ≲ bnorm (k + 1) f z := by
  obtain ⟨D, _, hd⟩ := jnorm_bound bases_compact (k := k) (fun _ _ => (vec_smooth a).of_le fin)
  refine .of_at (2 ^ k * D) (.of_forall ?_)
  intro i
  have e : Z a f ∘ liftAt z =ᶠ[𝓝 (baseAt z)] fun s =>
      fderiv ℝ (f ∘ liftAt z) s (vec a s) :=
    (identities hz hf).mono fun _ h => (h.1 a).symm
  rw [abs_of_nonneg (bnorm_nonneg ..), abs_of_nonneg (bnorm_nonneg ..),
    bnorm_eq, bnorm_eq, jnorm_congr e, mul_right_comm _ D]
  apply (jnorm_clm_apply ((comp_smooth hz hf).fderiv_right_succ.of_le fin)
    ((vec_smooth a).of_le fin)).trans
  exact mul_le_mul (mul_le_mul_of_nonneg_left jnorm_fderiv_le (by positivity))
    (hd _ (base_mem hz)) (jnorm_nonneg ..) (mul_nonneg (by positivity) (jnorm_nonneg ..))

/-- The converse, summing over the lifted co-frame. -/
lemma bound_step (hz : ∀ [UIdx], x z < 2) (hf : ∀ [UIdx], ContDiffAt ℝ ∞ f z)
    {b : Bool} {r : Hy ℝ} (h : ‖f z‖ ≲{b} r) (hzf : ∀ a, bnorm k (Z a f) z ≲{b} r) :
    bnorm (k + 1) f z ≲{b} r := by
  let L := smulRightL ℝ BCoord E
  let g : Hy (Axis → BCoord → E) := fun a => Z a f ∘ liftAt z
  let j : Hy (Axis → BCoord → BCoord →L[ℝ] E) := fun a s => L (adj a s) (g a s)
  have sa : ∀ [UIdx] a, ContDiffAt ℝ k (adj a) (baseAt z) :=
    fun a => (adj_smooth a (base_mem hz)).of_le fin
  have sg : ∀ [UIdx] a, ContDiffAt ℝ k (g a) (baseAt z) :=
    fun a => (comp_smooth hz (hf.kerrZ hz a)).of_le fin
  have hj (a) : jnorm k (j a) (baseAt z) ≲{b} r := by
    obtain ⟨D, _, hd⟩ := jnorm_bound bases_compact (k := k)
      (fun _ h => (adj_smooth a h).of_le fin)
    refine Rel.pre (.of_at (2 ^ k * D) (.of_forall ?_)) (hzf a)
    intro i
    rw [abs_of_nonneg (jnorm_nonneg ..), abs_of_nonneg (bnorm_nonneg ..), bnorm_eq]
    apply (jnorm_bilinear_of_le_one L norm_smulRightL_le (sa a) (sg a)).trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hd _ (base_mem hz)) (by positivity)) (jnorm_nonneg ..)
  refine Rel.pre (.of_le (.of_forall (bnorm_nonneg ..)) (.of_forall ?_))
    (h.add (Rel.sum (I := Finset.univ) fun a _ => hj a))
  intro i
  have e : fderiv ℝ (f ∘ liftAt z) =ᶠ[𝓝 (baseAt z)] ∑ a, j a := by
    filter_upwards [identities hz hf] with s hs
    rw [Finset.sum_apply]
    exact hs.2
  rw [bnorm_eq, jnorm_succ', Function.comp_apply, lift_base hz, jnorm_congr e]
  refine le_trans (max_le (le_add_of_nonneg_right (jnorm_nonneg ..))
    (le_add_of_nonneg_left (norm_nonneg _))) (add_le_add le_rfl ?_)
  exact jnorm_sum (fun a _ => (L.contDiff.comp_contDiffAt _ (sa a)).clm_apply (sg a))

theorem zcap_iff_bnorm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : Drum} {f : Jet d.zone E} {g : Hy (V 4 → E)}
    (hg : ∀ [UIdx], Zone.Represents f.run g) {z : ∀ [UIdx], d.zone.Loc}
    {b : Bool} {r : Hy ℝ} :
    Jet.ZCap z k b f r ↔ bnorm k g z.val ≲{b} r := by
  have hz : ∀ [UIdx], x z.val < 2 := d.good.x_lt z.property
  induction k generalizing f g with
  | zero =>
    have eq : ∀ [UIdx], g z.val = f z := hg.eq z
    simp only [Jet.ZCap, Jet.cap_zero_iff, bnorm_zero, eq]
  | succ k ih =>
    constructor
    · intro h
      exact bound_step hz (hg.cd z) (Rel.norm_evEq (.of_forall (hg.eq z)) h.val)
        fun a => (ih (hg.kerrZ a)).mp (h.D a)
    · intro h
      exact Jet.Cap.step
        (Rel.norm_evEq (.of_forall (hg.eq z).symm) (Rel.norm_le (.of_forall (norm_le_bnorm ..)) h))
        fun a => (ih (hg.kerrZ a)).mpr (Rel.pre (bound_Z hz (hg.cd z) a) h)

end

/-! # Transfer -/

open SmoothBranching.CEFE SmoothBranching.Ultra

namespace Transfer

/-! ## Reading out the estimates -/

section

private lemma evle {u v : Hy ℝ} (h : u ≺₀ v) : Ev (0 ≤ v → u ≤ v) := by
  filter_upwards [h one_pos] with i h hv
  rw [one_mul, abs_of_nonneg hv, abs_le] at h
  exact h.2

private lemma scale {s r p b : ℝ} (hs : 0 < s)
    (h : r ≤ b * s ^ (-p)) : s ^ p * r ≤ b :=
  (le_div_iff₀' (Real.rpow_pos_of_pos hs p)).mp (by
    rwa [div_eq_mul_inv, ← Real.rpow_neg hs.le])

private lemma le_time {k : ℕ} {f : ℝ → V 4} (z : V 4)
    (hf : ContDiffAt ℝ ∞ (fun y : V 4 => f (y 0)) z) :
    jnorm k f (z 0) ≤ jnorm k (fun y : V 4 => f (y 0)) z := by
  let L : ℝ →L[ℝ] V 4 := .single ℝ (fun _ : Fin 4 => ℝ) 0
  let g := fun y : V 4 => f (y 0)
  have hl : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun x => by simp [L, Pi.norm_single]
  have h₀ : z + L 0 = z := by simp
  have hd : ContDiffAt ℝ k (fun y => g (z + y)) (L 0) :=
    (show ContDiffAt ℝ k g (z + L 0) from
      h₀.symm ▸ hf.of_le (WithTop.coe_le_coe.mpr le_top)).comp _ (contDiffAt_const.add contDiffAt_id)
  have e : (fun s => g (z + L s)) = (fun s => f (z 0 + s)) := by simp [g, L]
  have h := jnorm_comp_clm L hd
  rw [jnorm_comp_add_left, h₀, max_eq_left hl, one_pow, one_mul, e, jnorm_comp_add_left, add_zero] at h
  exact h

variable {d : Drum} {e : Err d} {a : Hy (V 4 → Frm TAlg)} {q : Hy (ℝ → V 4)}

lemma deriv_rep [UIdx] {q : ℝ → V 4}
    (cd : ∀ z : d.zone.Loc, ContDiffAt ℝ ∞ q (z.val 0))
    (eq : ∀ z : d.zone.Loc, q (z.val 0) = e.p z) :
    Zone.Represents (e.p.P 0).run (fun y => deriv q (y 0)) := by
  let L : V 4 →L[ℝ] ℝ := .proj 0
  have h : Zone.Represents e.p.run (q ∘ L) :=
    ⟨fun z => (cd z).comp z.val L.contDiff.contDiffAt, eq⟩
  refine ⟨fun z => ((cd z).derivWithin (show ∞ + 1 ≤ ∞ by decide)).comp z.val L.contDiff.contDiffAt, ?_⟩
  intro z
  rw [← (h.P 0).eq z, pd, (((cd z).differentiableAt (by decide)).hasFDerivAt.comp
    z.val L.hasFDerivAt).fderiv]
  simp [L]

lemma rep_map {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Zone} {f : Jet s E}
    [UIdx] {g : V 4 → E} (L : E →L[ℝ] F) (h : Zone.Represents f.run g) :
    Zone.Represents (f.map L).run (L ∘ g) :=
  ⟨fun z => L.contDiff.comp_contDiffAt _ (h.cd z), fun z => congrArg L (h.eq z)⟩

variable {k K : ℕ} {r : Hy ℝ}
variable (hk : k ≤ K) (hr : ∀ [UIdx], 0 ≤ r)
variable (ha : ∀ [UIdx], Zone.Represents e.a.run a)
variable (cd : ∀ [UIdx] (z : d.zone.Loc), ContDiffAt ℝ ∞ q (z.val 0))
variable (eq : ∀ [UIdx] (z : d.zone.Loc), q (z.val 0) = e.p z)
variable (hp : e.Param r true d.last) (hc : e.Receipt K r)

include hk hr ha eq hp hc

lemma slow_ev (z : ∀ [UIdx], d.zone.Loc) : Ev (slow k a q z.val ≤ r) := by
  obtain ⟨h, h', h''⟩ := hc.point z
  have legsRep : ∀ [UIdx], Zone.Represents e.legs.run (legs ∘ a) := rep_map legsL ha
  filter_upwards [
    evle (hp.val z (.of_forall z.property.1.2)),
    evle ((zcap_iff_bnorm ha).mp (h.mono hk)),
    evle ((zcap_iff_bnorm legsRep).mp ((h.mono hk).map legsL)),
    evle ((zcap_iff_bnorm legsRep.jac).mp (h'.mono hk)),
    evle ((zcap_iff_bnorm legsRep.jac.jac).mp (h''.mono hk))] with i p a l j jj
  have ht : 0 < 1 + z.val 0 := add_pos_of_pos_of_nonneg one_pos z.property.1.1
  have hx := d.good.x_pos z.property
  have ht' := mul_nonneg hr (Real.rpow_nonneg ht.le (-0.01))
  rw [slow, eq z]
  refine max_le (p hr) (scale ht (max_le (a ht') ?_))
  exact max_le (l ht') (max_le (j ht') (scale hx (jj (mul_nonneg ht' (Real.rpow_nonneg hx.le _)))))

include cd

lemma fast_ev : Often fun n B => Ev (0 < B) → ∀ z : ∀ [UIdx], d.zone.Loc,
    Ev (z.val 0 ∈ slab d.top n) → Ev (fast k a q z.val ≤ r * B) := by
  refine (hp.slabs.and hc.slab).mono ?_
  rintro n B ⟨h, h'⟩ pos z hz
  have hd : ∀ [UIdx], Zone.Represents (e.p.P 0).run (fun y => deriv q (y 0)) :=
    deriv_rep cd eq
  filter_upwards [pos,
    evle ((Jet.pcap_iff_jnorm (.of_forall hd)).mp (h z hz k 0)),
    evle ((zcap_iff_bnorm (rep_map legsL ha)).mp ((h' z hz).1.mono hk)),
    evle ((zcap_iff_bnorm (rep_map lamL ha)).mp ((h' z hz).2.mono hk))] with i pos p l m
  have ht := z.property.1.1
  have hs := add_pos_of_pos_of_nonneg one_pos ht
  have hb := mul_nonneg hr pos.le
  have h2 := div_nonneg hb ((2 : Level).weight_pos ht).le
  have h3 := div_nonneg hb ((3 : Level).weight_pos ht).le
  have hl : (1 + z.val 0) ^ (9 / 16 : ℝ) ≤ (2 : Level).weight (z.val 0) :=
    Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right ht) (by norm_num)
  refine (le_div_iff₀' (Real.rpow_pos_of_pos hs _)).mp ?_
  refine le_trans ?_ (div_le_div_of_nonneg_left hb (Real.rpow_pos_of_pos hs _) hl)
  refine max_le ?_ (max_le (l h2) (m h2))
  exact ((le_time z.val (hd.cd z)).trans (p h3)).trans
    (div_le_div_of_nonneg_left hb ((2 : Level).weight_pos ht) ((2 : Level).weight_le ht))

/-- The classical verdict holds eventually, with the scale itself as error bound. -/
lemma ev_estimate : Ev (Estimate d.zone.set k a q r) := by
  let : ∀ [UIdx], Nonempty d.zone.Loc := Set.Nonempty.to_subtype d.zone.nonempty
  have hs : Ev (∀ z : d.zone.Loc, slow k a q z.val ≤ r) :=
    ev_forall'.mpr (slow_ev hk hr ha eq hp hc)
  obtain ⟨B, sum, h⟩ := often_envelope (fast_ev hk hr ha cd eq hp hc)
  have hf : Ev (∀ n, 0 < B n ∧ ∀ z : d.zone.Loc, z.val 0 ∈ slab d.top n →
      fast k a q z.val ≤ r * B n) :=
    ev_forall.mpr fun n => ev_and.mpr ⟨(h n).1, ev_forall'.mpr fun z =>
      ev_imp.mpr ((h n).2 (h n).1 z)⟩
  filter_upwards [hs, hf, sum] with i hs hf sum
  refine ⟨fun z hz => hs ⟨z, hz⟩, (fun n => r * B n), fun n => mul_nonneg hr (hf n).1.le, ?_, ?_⟩
  · intro n
    simp only [mul_pow, ← Finset.mul_sum]
    exact mul_le_of_le_one_right (sq_nonneg _) (sum _)
  · exact fun n z hz ht => (hf n).2 ⟨z, hz⟩ (mem_slab.mpr ⟨ht.1, ht.2, hz.1.2⟩)

end

/-! ## Sending in the data -/

lemma rep_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Zone} {j k : Jet s E} [UIdx] {f g : V 4 → E}
    (h : Zone.Represents j.run f) (i : Zone.Represents k.run g) :
    Zone.Represents (j-k).run (f-g) :=
  ⟨fun z => (h.cd z).sub (i.cd z), fun z => congrArg₂ (· - ·) (h.eq z) (i.eq z)⟩

lemma cap {d : Drum} {z : ∀ [UIdx], d.zone.Loc} {k K : ℕ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {j : Jet d.zone E}
    {f : Hy (V 4 → E)} {b r : Hy ℝ}
    (h : ∀ [UIdx], Zone.Represents j.run f) (hk : k ≤ K) (little : b ≺₀ r)
    (hf : Ev (bnorm K f z.val ≤ b)) :
    Jet.ZCap z k true j r :=
  (zcap_iff_bnorm h).mpr <|
    (Bound.of_le (.of_forall (bnorm_nonneg ..))
      (hf.mono fun h => (bnorm_mono hk).trans h)).trans_little little

lemma input {d : Drum} {e : Err d}
    {a : Hy (V 4 → Frm TAlg)} {w : Hy (V 4 → Two LorAlg)}
    {k K : ℕ} {b r : Hy ℝ}
    (ha : ∀ [UIdx], Zone.Represents e.a.run a) (hw : ∀ [UIdx], Zone.Represents e.w.run w)
    (hk : k ≤ K) (little : b ≺₀ r)
    (seed : Ev (∀ z ∈ d.zone.set, z 0 = 0 → Seed K a w z b)) :
    e.Input k r := fun z hz =>
  have got : Ev (Seed K a w z.val b) := seed.mp (hz.mono fun h g => g _ z.property h)
  ⟨cap ha hk (little.mul_bound (.refl _)) (got.mono fun h => h.a_bound),
   cap hw hk (little.mul_bound (.refl _)) (got.mono fun h => h.w_bound),
   cap (rep_map forgetP ha) hk little (got.mono fun h => h.rest)⟩

/-! ## The hyper-instance -/

def r : Hy ℝ := ((UIdx.index : ℝ) + 100)⁻¹
def δ : Hy ℝ := r * r

lemma pos [UIdx] : 0 < r := by unfold r; positivity

lemma tiny : r ≺₀ 1 := by
  intro s hs
  obtain ⟨n, hn⟩ := exists_nat_gt s⁻¹
  filter_upwards [ev_index n] with i hi
  rw [abs_of_pos pos, abs_one, mul_one, r]
  exact (inv_le_comm₀ (by positivity) hs).mpr <|
    hn.le.trans ((Nat.cast_le.mpr hi).trans (le_add_of_nonneg_right (by norm_num)))

lemma smaller (b : Hy ℝ) : r * b ≺₀ b := by
  simpa only [one_mul] using tiny.mul_bound (.refl b)

lemma down {b : Hy ℝ} (h : ∀ [UIdx], 0 ≤ b) (le : ∀ [UIdx], b ≤ δ) : b ≺₀ 1 :=
  (Bound.of_le (.of_forall h) (.of_forall le)).trans_little ((smaller r).trans tiny)

lemma dpos [UIdx] : 0 < δ := mul_pos pos pos

lemma dsmall [UIdx] : δ ≤ 1 / 1000 := by
  have h : r ≤ (100 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (le_add_of_nonneg_left (Nat.cast_nonneg _))
  exact (mul_self_le_mul_self pos.le h).trans (by norm_num)

variable [Gauge.Ctrl] {N : ℕ}
variable (large : 1200 ≤ N) (s : ∀ [UIdx], Pair (N + 60) δ)

def drum : Drum :=
  ⟨s.tube, s.T, s.time, s.fits.good⟩

lemma εpos [UIdx] : 0 < r⁻¹ * min s.b δ :=
  mul_pos (inv_pos.mpr pos) (lt_min s.hb dpos)

include large

def ctx : Ctx where
  d := drum s
  s := ⟨s.h, s.left.valid⟩
  s' := ⟨s.g, s.right.valid⟩
  ε := r⁻¹ * min s.b δ
  N := N
  inner := s.fits.inner
  wall := down (s.fits.good.b_pos _).le s.fits.outer
  same := s.left.ref.trans s.right.ref.symm
  refTiny := down (norm_nonneg _) (le_trans (congrArg norm s.left.ref).le s.hp)
  pos := εpos s
  tiny := (Bound.of_le (.of_forall (εpos s).le)
      (.of_forall ((inv_mul_le_iff₀ pos).mpr (min_le_right ..)))).trans_little Transfer.tiny
  large := large

lemma ev_bound [Model.Solution] [EstimatesAPI] (k : ℕ) (le : k ≤ N / 3) :
    Ev (s.Bound k r⁻¹) := by
  let c := ctx large s
  have feedback : c.Feedback := ⟨s.left.more, s.right.more⟩
  have little : min s.b δ ≺₀ c.ε :=
    (Bound.of_ev_eq (.of_forall (mul_inv_cancel_left₀ pos.ne' _).symm)).trans_little
      (smaller c.ε)
  obtain ⟨L, η, hη, h⟩ := initial (N + 60)
  have seeds : Ev (∀ z ∈ c.d.zone.set, z 0 = 0 → Initial s L z) := by
    filter_upwards [((smaller r).trans tiny) hη] with i hi
    rw [abs_of_pos (mul_pos pos pos), abs_one, mul_one] at hi
    exact h dpos dsmall hi s
  have ha : ∀ [UIdx], Zone.Represents c.err.a.run (s.h.errA - s.g.errA) :=
    rep_sub c.s.represents_errA c.s'.represents_errA
  have i : c.err.Input c.N c.ε :=
    input (w := s.h.errW - s.g.errW) ha (rep_sub c.s.represents_errW c.s'.represents_errW)
      (Nat.le_add_right ..) ((Bound.const_mul L .rfl).trans_little little)
      (seeds.mono fun h z hz e => (h z hz e).pair)
  have i' : c.s'.err.Input (c.N + 60) r :=
    input c.s'.represents_errA c.s'.represents_errW le_rfl
      ((Bound.const_mul L .rfl).trans_little (smaller r))
      (seeds.mono fun h z hz e => (h z hz e).second)
  obtain ⟨hp, hc⟩ := EstimatesAPI.compare c r pos tiny feedback i i'
  have good := ev_estimate (q := perr s.h - perr s.g) le c.pos.le ha
    (fun z => ((s.left.valid.cd_p z.property).sub contDiffAt_const).sub
      ((s.right.valid.cd_p z.property).sub contDiffAt_const))
    (fun _ => rfl) hp hc
  exact good.mono fun h => h.relax c.pos.le
    (mul_le_mul_of_nonneg_left (min_le_left ..) (inv_pos.mpr pos).le)

end Transfer
open Transfer

public theorem window [Gauge.Ctrl] [Model.Solution] [EstimatesAPI] (k : ℕ) :
    Nonempty (Window k) := by
  by_contra fail
  let N := 1200 + 3 * k
  have bad : ∀ [UIdx], ∃ s : Pair (N + 60) δ, ¬s.Bound k r⁻¹ :=
    not_forall.mp fun h =>
      fail ⟨⟨N + 60, by omega, r⁻¹, inv_pos.mpr pos, δ, dpos, dsmall, h⟩⟩
  let s : ∀ [UIdx], Pair (N + 60) δ := bad.choose
  obtain ⟨i, h⟩ := Filter.Eventually.exists (ev_bound (Nat.le_add_right ..) s k (by omega))
  exact (@bad i).choose_spec h

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Outer
