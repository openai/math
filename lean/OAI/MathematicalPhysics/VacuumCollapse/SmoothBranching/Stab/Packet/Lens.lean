module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Packet.Axis
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.GentleZoom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Slot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Source zoom for packet testing

Apply the gentle-sheet zoom limit to the model collar and gap.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Packet

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Geometry SmoothBranching.Frame _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable {k : ℕ}

def lens (P : ℝ) (r : Rates) (s : Slot k) (n : ℕ) (z : V 3) :=
  s.X (r.dil (-(n*P)) * z)

variable {a : Axis} {r : Rates} {s : ℝ → Slot k}

lemma dil_tends (hr : r.Valid k) : Tendsto r.dil atBot (𝓝 0) :=
  tendsto_pi_nhds.mpr fun i => Real.tendsto_exp_atBot.comp
    (tendsto_id.atBot_mul_const (hr.speed_pos i))

lemma lens_tends {P : ℝ} (hp : 0 < P) (hr : r.Valid k) (s : Slot k) (z) :
    Tendsto (Function.uncurry (lens P r s)) (atTop ×ˢ 𝓝 z) (𝓝 (s.X 0)) := by
  have ht : Tendsto (fun n : ℕ => -(n*P)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hp)
  have hc : ContDiffAt ℝ 1 s.X 0 := Slot.cd_X contDiffAt_const contDiffAt_id
  apply hc.continuousAt.tendsto.comp
  simpa only [zero_mul] using! (((dil_tends hr).comp ht).comp tendsto_fst).mul
    (tendsto_snd (f := (atTop : Filter ℕ)) (g := 𝓝 z))

namespace Axis.Good
variable (ha : a.Good)
include ha

lemma gap_periodic (x : V 3) : Function.Periodic (fun t => a.h.gap (tx t x)) a.P := by
  intro t
  have he := congrArg (fun h : Sheet => h.state (t,angle x)) ha.pole.periodic.sheet
  change a.h.state (t+a.P,angle x) = _ at he
  simp [Sheet.gap, RadGraph.gap, RadGraph.base, Sheet.radGraph, Sheet.r, he]

lemma step_seam [Sheet.RayAPI] (n : ℕ) (x : V 3) :
    a.h.step a.g (-(n*a.P)) x 0 = a.h.step a.g 0 x (n*a.P) := by
  have hp : Function.Periodic (fun u => a.h.step a.g (-(n*a.P)+u) x u) a.P :=
    fun u => by dsimp only; rw [← add_assoc, ha.pole.valid.raw.step_period ha.pole.periodic]
  simpa using (hp.int_mul_eq n).symm

lemma rad_src : rad (a.src 0) = 1 := ha.pole.ns.sourcePole.orbit.rad _

lemma facing_cont :
    Tendsto (fun x => a.h.facing 0 (angle x)) (𝓝 a.source.1)
      (𝓝 (a.h.facing 0 (a.src 0))) := by
  have hk := (contDiffAt_angle (k := 1) (ha.pole.valid.raw.phase_ne 0 (a.src 0))).continuousAt.tendsto
  rw [ha.pole.valid.angle_phase, angle_eq ha.rad_src] at hk
  have hs := (ha.reg 0 ha.rad_src).continuousAt.tendsto.comp
    (tendsto_const_nhds.prodMk_nhds hk)
  have hd := (continuous_fst.dotProduct continuous_snd).continuousAt.tendsto.comp
    (((continuous_snd.continuousAt.tendsto).comp hs).prodMk_nhds hk)
  simpa only [Sheet.facing, angle_angle, angle_eq ha.rad_src] using! hd

omit ha in
private lemma past_eq {E : Type} {f : ℝ → E} (hp : Function.Periodic f a.P)
    (n : ℕ) : f (-(n*a.P)) = f 0 := by
  simpa using hp.int_mul_eq (-(n:ℤ))

lemma scan [Sheet.ZoomGentleAPI] [Sheet.RayAPI]
    (hz : Sheet.Matched a.h a.g a.P a.src a.sink r s) (hk : r.κ = a.κ)
    {u : Tube} (hu : u.Good a) :
    ∃ D, Scan.Good D a u ∧ D.image = lens a.P r (s 0) := by
  have Z := hz.zoom
  let c := a.h.facing 0 (a.src 0) * a.h.gapSlope s 0
  let D : Scan := {
    image := lens a.P r (s 0)
    label := fun y => ⟨_, Z.rad_toA y⟩
    gap := fun z => c * (z 0 - a.h.zFace a.g r s (sp z))
    slope := c }
  have hf (z) : Tendsto (Function.uncurry D.image) (atTop ×ˢ 𝓝 z) (𝓝 a.source.1) := by
    have hsrc : (s 0).X 0 = a.source.1 := congrArg Prod.fst hz.red
    rw [← hsrc]
    exact lens_tends ha.P_pos hz.aligned.valid _ _
  have htime (z : V 3) :
      Tendsto (fun q : ℕ × V 3 => (-(q.1*a.P), q.2))
        (atTop ×ˢ 𝓝 z) (atBot ×ˢ 𝓝 z) :=
    ((tendsto_neg_atTop_atBot.comp ha.time).comp tendsto_fst).prodMk tendsto_snd
  refine ⟨D, ⟨Z.cd_toA.continuous.subtype_mk _,?_,?_,?_,?_,?_,hf,?_,?_⟩, rfl⟩
  · exact fun y he => Z.toA_ne y ((congrArg Subtype.val he).trans ha.coe_S)
  · intro x hx
    have hxz := Z.toA_toY x.2 (fun he => hx.2 (Subtype.ext (he.trans ha.coe_S.symm)))
    refine ⟨_, fun he => hx.1 (Subtype.ext ?_), Subtype.ext hxz⟩
    rw [he, Z.toA_zero] at hxz
    exact hxz.symm.trans ha.coe_N.symm
  · exact continuous_const.mul ((continuous_apply _).sub
      (Z.cd_zFace.continuous.comp continuous_sp))
  · exact mul_ne_zero (hz.facing ..).ne' (Z.slope_pos _).ne'
  · intro z t
    simp [D, sp_shift_long]
    simp [long]
    ring
  · intro z
    apply tendsto_subtype_rng.mpr
    apply ((Z.project z).comp (htime z)).congr
    rintro ⟨n,v⟩
    simp only [Function.comp_apply, past_eq hz.aligned.periodic, ha.step_seam]
    simp [Function.uncurry, Scan.direction, Axis.f, Axis.step, D, lens]
  · intro z
    apply (((ha.facing_cont.comp (hf z)).mul_const (a.h.gapSlope s 0)).mul
      ((Z.gap z).comp (htime z))).congr'
    filter_upwards [(hf z).eventually (hu.germ _ _ ha.rad_src)] with ⟨n,v⟩ h
    simp only [Function.comp_apply, Sheet.scaledGap,
      past_eq hz.aligned.periodic, past_eq Z.slope_per]
    let x := D.image n v
    have hg : a.h.gap (tx (-(n*a.P)) x) = a.h.gap (tx 0 x) :=
      past_eq (ha.gap_periodic x) n
    have hd : r.dil (-(n*a.P)) 0 = (Real.exp (n*(a.κ*a.P)))⁻¹ := by
      change Real.exp (-(n*a.P)*r.κ) = _
      rw [← Real.exp_neg, hk]
      congr 1; ring
    change a.h.facing 0 (angle x) * _ *
        (a.h.gap (tx _ x) / _) = Real.exp _ * u.b 0 x
    change u.b 0 x = _ at h
    rw [hg, hd, h]
    change _ = _ * (a.h.facing 0 (angle x) * a.h.gap (tx 0 x))
    field_simp [(Z.slope_pos 0).ne']

end Axis.Good

/-! ## Isotropic jets through an anisotropic chart -/

abbrev Blows {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (m : ℕ) (l : Filter ι)
    (f : ι → E → F) (g : E → F) :=
  TendsJet m l f (fun _ => 0) g 0

variable {ι : Type} {l : Filter ι}

lemma zoom_affine {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : ι → E} {x₀} (hx : Tendsto x l (𝓝 x₀))
    {δ : ι → ℝ} (hd : Tendsto δ l (𝓝 0)) (m) :
    Blows m l (fun i h => x i + δ i • h) (fun _ => x₀) := by
  simpa using! (TendsJet.const hx).add ((TendsJet.const hd).smul
    (TendsJet.id (n := m) (tendsto_const_nhds (x := (0:E)))))

private lemma zoom_tangent {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : ι → E} {x₀} (hx : Tendsto x l (𝓝 x₀))
    {δ : ι → ℝ} (hd : Tendsto δ l (𝓝 0)) (hn : ∀ i, δ i ≠ 0)
    {f : E → F} (hf : ContDiffAt ℝ ∞ f x₀) (m) :
    Blows m l (fun i h => (δ i)⁻¹ • (f (x i + δ i • h) - f (x i)))
      (fderiv ℝ f x₀) := by
  have hfd := (zoom_affine hx hd m).post (hf.fderiv_right (by rw [← Nat.cast_succ]; exact WithTop.coe_le_coe.mpr le_top))
  refine (TendsJet.succ_of_hasFDerivAt ?_ ?_
    (.of_forall fun _ => (fderiv ℝ f x₀).hasFDerivAt) hfd).of_le (by omega)
  · simp [tendsto_const_nhds]
  have ha := (hf.of_le (show 1 ≤ _ by simp)).eventually (by decide)
  filter_upwards [hx.eventually ha] with i h
  have hc : ContinuousAt (fun v => x i + δ i • v) 0 :=
    continuousAt_const.add (continuousAt_const.smul continuousAt_id)
  simp only [ContinuousAt, smul_zero, add_zero] at hc
  filter_upwards [hc.eventually (h.eventually (by decide))] with v hv
  have e := ((((hv.differentiableAt one_ne_zero).hasFDerivAt.comp v
    (((hasFDerivAt_id v).const_smul (δ i)).const_add (x i))).sub_const
      (f (x i))).const_smul (δ i)⁻¹)
  simpa only [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id,
    inv_smul_smul₀ (hn i)] using! e

/-- The full longitudinal covector at the seam, for a slot path with velocity `d`. -/
def reed (b d : Slot k) : V 4 :=
  tx (-(b.normal 0 ⬝ᵥ d.X 0)) (b.normal 0)

lemma reed_deriv (ho : (s 0).OK) {d} (hd : HasDerivAt s d 0) (h : V 4) :
    sp (fderiv ℝ (unchart s) (tx 0 ((s 0).X 0)) h) 0 = reed (s 0) d ⬝ᵥ h := by
  rw [← jacmat_mulVec]
  have hj := jac_unchart (z := tx 0 0) hd ho
  rw [chart_tx, tx_zero, sp_tx] at hj
  rw [hj]
  let v := ((s 0).Xjet d 0)⁻¹ *ᵥ h
  have eqn : tx (v 0) (v 0 • d.X 0 + (s 0).DX 0 *ᵥ sp v) = h := by
    rw [← Slot.Xjet_mulVec]
    dsimp [v]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (ho.unit_Xjet ..),
      Matrix.one_mulVec]
  have et (p q : ℝ) (x y : V 3) : tx p x ⬝ᵥ tx q y = p*q + x ⬝ᵥ y := by
    rw [dotProduct, Fin.sum_univ_succ]
    simp [dotProduct]
  have en := ho.normal_dot 0 (sp v)
  rw [sp_zero] at en
  change sp v 0 = _
  rw [← eqn, reed, et, dotProduct_add, dotProduct_smul, en]
  simp [mul_comm]

def shrink (r : Rates) (Δ : ℝ) := Real.exp (-Δ*r.κ)

lemma shrink_pos (r : Rates) (Δ) : 0 < shrink r Δ := Real.exp_pos _

lemma shrink_tends (hr : r.Valid k) : Tendsto (shrink r) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_mul_const hr.κ_pos)

lemma ratio_tends (hr : r.Valid k) :
    Tendsto (fun Δ => shrink r Δ • r.dil Δ) atTop (𝓝 long) := by
  have he (i : Fin 3) : (fun Δ => (shrink r Δ • r.dil Δ) i) =
      fun Δ => Real.exp (Δ * (r.speed i - r.κ)) := by
    funext Δ
    change Real.exp _ * Real.exp _ = _
    rw [← Real.exp_add]; congr 1; ring
  apply tendsto_pi_nhds.mpr
  intro i
  rw [he]
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [long]
  · simp [long]
    refine (tendsto_id.atTop_mul_const_of_neg ?_)
    rw [← hr.κ_mul_α]
    apply sub_neg.mpr
    exact mul_lt_of_lt_one_right hr.κ_pos (by
      linarith [hr.α_upper' j, common_small hr.large])

lemma dil_cancel (r : Rates) (Δ) (z : V 3) :
    r.dil Δ * (r.dil (-Δ) * z) = z := by
  rw [← mul_assoc, ← Rates.dil_add, add_neg_cancel, Rates.dil_zero, one_mul]

lemma chart_zoom {Δ : ι → ℝ} (ht : Tendsto Δ l atTop)
    {y : ι → V 3} {z} (hy : Tendsto y l (𝓝 z)) (hr : r.Valid k)
    {x : ι → V 3} (he : ∀ i, x i = (s 0).X (r.dil (-Δ i) * y i))
    (ho : (s 0).OK) (hc : ContDiffAt ℝ ∞ s 0)
    {d} (hd : HasDerivAt s d 0) (m) :
    Blows m l (fun i h => r.dil (Δ i) * sp
      (unchart s (tx 0 (x i) + shrink r (Δ i) • h)))
      (fun h => z + (reed (s 0) d ⬝ᵥ h) • long) := by
  have hx : Tendsto x l (𝓝 ((s 0).X 0)) := by
    rw [funext he]
    have hx : ContDiffAt ℝ 1 (s 0).X 0 :=
      Slot.cd_X contDiffAt_const contDiffAt_id
    apply hx.continuousAt.tendsto.comp
    simpa only [zero_mul] using!
      ((dil_tends hr).comp (tendsto_neg_atTop_atBot.comp ht)).mul hy
  have htx : Tendsto (fun i => tx 0 (x i)) l (𝓝 (tx 0 ((s 0).X 0))) :=
    (continuous_const.tx continuous_id).continuousAt.tendsto.comp hx
  have hv := zoom_tangent htx
    ((shrink_tends hr).comp ht) (fun _ => (shrink_pos ..).ne')
    (cd_unchart hc ho) m
  apply ((TendsJet.const hy).add
    ((TendsJet.const ((ratio_tends hr).comp ht)).mul
      (hv.post contDiff_sp.contDiffAt))).congr
  · refine .of_forall fun i => .of_forall fun h => ?_
    simp only [Function.comp_apply, sp_smul, sp_sub, smul_mul_assoc,
      mul_smul_comm, smul_sub, inv_smul_smul₀ (shrink_pos ..).ne', mul_sub,
      he, unchart_tx, sp_tx, ho.inv_X, dil_cancel]
    abel
  · refine .of_forall fun h => ?_
    dsimp only
    rw [← reed_deriv ho hd]
    ext j
    by_cases e : j = 0 <;> simp [long, e]

/-! ## Principal-part calculus -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The scaling data with limiting longitudinal profile jets `φ`. -/
structure Swell (ι E : Type) where
  l : Filter ι
  δ : ι → ℝ
  wt : ℕ → ι → ℝ
  φ : ℕ → ℝ → E

namespace Swell

structure OK (s : Swell ι E) : Prop where
  small : Tendsto s.δ s.l (𝓝 0)
  shift (n i) : s.wt (n+1) i = s.wt n i * s.δ i
  jet (n t) : HasDerivAt (s.φ n) (s.φ (n+1) t) t

variable {n : ℕ}

def Shows (s : Swell ι E) (x : ι → V n) (ξ : V n) (j : ℕ)
    (f : ι → V n → E) (a : ℝ) : Prop :=
  ∀ m, Blows m s.l (fun i h => s.wt j i • f i (x i + s.δ i • h))
    (fun h => a • s.φ j (ξ ⬝ᵥ h))

namespace Shows

variable {s' : Swell ι E} {j : ℕ} {a₁ a₂ : ℝ}

/-- Read off a profile value. -/
lemma limit {x : ι → V n} {ξ} {f}
    (hf : s'.Shows x ξ j f a₁) :
    Tendsto (fun i => s'.wt j i • f i (x i)) s'.l (𝓝 (a₁ • s'.φ j 0)) := by
  simpa using! (hf 0).tendsto

variable {x : ι → V n} {ξ : V n} {f g : ι → V n → E}

lemma congr (hf : s'.Shows x ξ j f a₁)
    (he : ∀ᶠ i in s'.l, f i =ᶠ[𝓝 (x i)] g i) :
    s'.Shows x ξ j g a₁ := by
  intro m
  apply (hf m).congr _ .rfl
  filter_upwards [he] with i hi
  have h : Tendsto (fun t => x i + s'.δ i • t) (𝓝 0) (𝓝 (x i)) := by
    have hh : Continuous (fun t => x i + s'.δ i • t) := by fun_prop
    simpa using! hh.tendsto 0
  filter_upwards [h.eventually hi] with t ht
  rw [ht]

lemma zero : s'.Shows x ξ j (fun _ _ => 0) 0 := by
  intro m
  simp only [smul_zero, zero_smul]
  exact TendsJet.fixed

lemma plus (hf : s'.Shows x ξ j f a₁) (hg : s'.Shows x ξ j g a₂) :
    s'.Shows x ξ j (fun i t => f i t + g i t) (a₁+a₂) := by
  intro m
  simp only [smul_add, add_smul]
  exact (hf m).add (hg m)

lemma sub (hf : s'.Shows x ξ j f a₁) (hg : s'.Shows x ξ j g a₂) :
    s'.Shows x ξ j (fun i t => f i t - g i t) (a₁-a₂) := by
  intro m
  simp only [smul_sub, sub_smul]
  exact (hf m).sub (hg m)

lemma sum {K : Type} {u : Finset K} {f : K → ι → V n → E} {a : K → ℝ}
    (h : ∀ d ∈ u, s'.Shows x ξ j (f d) (a d)) :
    s'.Shows x ξ j (fun i t => ∑ d ∈ u, f d i t) (∑ d ∈ u, a d) := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact zero
  | @insert d u hd ih =>
    simp only [Finset.sum_insert hd]
    exact plus (h d (by simp)) (ih (fun e he => h _ (Finset.mem_insert_of_mem he)))

lemma lower (hf : s'.Shows x ξ j f a₁) (hs : s'.OK) :
    s'.Shows x ξ (j+1) f 0 := by
  intro m
  simp only [hs.shift, mul_smul, zero_smul]
  apply ((TendsJet.const hs.small).smul (hf m)).congr
    (.of_forall fun _ => .of_forall fun _ => smul_comm ..)
    (.of_forall fun _ => zero_smul ..)

lemma step (hf : s'.Shows x ξ j f a₁) (hs : s'.OK) (d : Fin n) :
    s'.Shows x ξ (j+1) (fun i => pd d (f i)) (ξ d * a₁) := by
  intro m
  apply (((hf (m+1)).fderiv_right (m := m) le_rfl).clm_apply
    (TendsJet.fixed (c := Pi.single d 1))).congr
  · refine .of_forall fun i => .of_forall fun h => ?_
    change pd d ((s'.wt j i) • (fun t => f i (x i + s'.δ i • t))) h = _
    rw [pd_const_smul, pd, fderiv_comp_smul (f := fun t => f i (x i + t)),
      fderiv_comp_add_left]
    simp [pd, hs.shift, mul_smul]
  · refine .of_forall fun h => ?_
    let L : V n →L[ℝ] ℝ := LinearMap.toContinuousLinearMap {
      toFun := (ξ ⬝ᵥ ·)
      map_add' := dotProduct_add ξ
      map_smul' := fun _ _ => dotProduct_smul .. }
    have hd := (((hs.jet j (L h)).hasFDerivAt.comp h L.hasFDerivAt).const_smul a₁).fderiv
    change fderiv ℝ (a₁ • (s'.φ j ∘ L)) h (Pi.single d 1) = _
    have e : L (Pi.single d 1) = ξ d := by change ξ ⬝ᵥ _ = _; simp
    rw [hd]
    simp [e, mul_smul]
    exact smul_comm ..

lemma spine (hf : s'.Shows x ξ j f a₁) (hs : s'.OK) (ds : List (Fin n)) :
    ∃ a, s'.Shows x ξ (j+ds.length) (fun i => pds ds (f i)) a := by
  induction ds with
  | nil => exact ⟨a₁, hf⟩
  | cons d ds ih =>
    obtain ⟨a,g⟩ := ih
    exact ⟨_, g.step hs d⟩

lemma slice {x : ι → V 3} {ξ : V 4} {f}
    (hf : s'.Shows (fun i => tx 0 (x i)) ξ j f a₁) :
    s'.Shows x (sp ξ) j (fun i h => f i (tx 0 h)) a₁ := by
  intro m
  have hc : Blows m s'.l (fun _ h => tx 0 h) (fun h : V 3 => tx 0 h) :=
    (contDiffAt_const.tx contDiffAt_id).tendsJet tendsto_const_nhds
  have e : (0 : V 4) = tx 0 (0 : V 3) := by simp
  apply (hc.andThen ((hf m).congr_point (.of_forall fun _ => e) e)).congr
  · refine .of_forall fun i => .of_forall fun h => ?_
    simp [← tx_add, ← tx_smul]
  · have eqn (h) : ξ ⬝ᵥ tx 0 h = sp ξ ⬝ᵥ h := by
      rw [dotProduct, Fin.sum_univ_succ]
      simp [dotProduct, sp]
    exact .of_forall fun _ => by simp [eqn]

end Shows
end Swell

def pound : ℕ → (V 3 → E) → V 3 → E
  | 0, f => f
  | n+1, f => fun x => pound n f x - ∑ d, pd d (pd d (pound n f)) x

lemma Swell.Shows.pound {s : Swell ι E} {x : ι → V 3} {ξ j f a}
    (hf : s.Shows x ξ j f a) (hs : s.OK) (n) :
    s.Shows x ξ (j+n*2) (fun i => pound n (f i)) ((-(ξ ⬝ᵥ ξ)) ^ n * a) := by
  induction n with
  | zero => simpa [Packet.pound] using hf
  | succ n ih =>
    have e : (-(ξ ⬝ᵥ ξ)) ^ (n+1) * a =
        0 - ∑ d, ξ d * (ξ d * ((-(ξ ⬝ᵥ ξ)) ^ n * a)) := by
      rw [pow_succ', mul_assoc, neg_mul, dotProduct, Finset.sum_mul]
      simp [mul_assoc]
    rw [e, Nat.succ_mul, ← add_assoc]
    exact ((ih.lower hs).lower hs).sub (.sum fun d _ => (ih.step hs d).step hs d)

/-! ## Seam sparks -/

open MeasureTheory Micro

structure Scope where
  k : ℕ
  s : Slot k
  d : Slot k
  r : Rates
  P : ℝ
  S : ℕ

namespace Scope

variable (u : Scope)

structure OK : Prop where
  frame : u.s.OK
  rates : u.r.Valid u.k
  pos : 0 < u.P
  inside : u.s.X 0 ∈ interior cell
  enough : (u.S : ℝ) - 1 < u.r.m
  odd : Odd u.S

def Δ (n : ℕ) : ℝ := n*u.P

def wt (j n : ℕ) := Real.exp (u.Δ n * ((u.r.m-j)*u.r.κ))

def ξ := reed u.s u.d
def tip := u.s.X 0
def image := lens u.P u.r u.s
def pre (n : ℕ) (x) := u.r.dil (u.Δ n) * u.s.inv x

def rate := u.r.κ + u.r.b 0 + u.r.b 1 + (u.r.m-u.S)*u.r.κ

def shrinkStep := Real.exp (-u.P*u.rate)
def jac := u.s.c * u.s.A.det

lemma wt_pos (j n) : 0 < u.wt j n := Real.exp_pos _

lemma step_pos : 0 < u.shrinkStep := Real.exp_pos _

lemma diff (n) : Differentiable ℝ (u.image n) :=
  u.s.diff_X.comp ((differentiable_const _).mul differentiable_id)

namespace OK

variable {u} (h : u.OK)
include h

lemma top : Tendsto u.Δ atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_mul_const h.pos

lemma jac_pos : 0 < u.jac := mul_pos h.frame.c_pos h.frame.positive.det

lemma tends (z) : Tendsto (Function.uncurry u.image)
    (atTop ×ˢ 𝓝 z) (𝓝 u.tip) :=
  lens_tends h.pos h.rates _ _

lemma pre_image (n z) : u.pre n (u.image n z) = z := by
  rw [pre, image, lens, h.frame.inv_X]
  exact dil_cancel ..

lemma image_pre (n x) : u.image n (u.pre n x) = x := by
  rw [image, lens, pre]
  have hd := dil_cancel u.r (-(u.Δ n)) (u.s.inv x)
  rw [neg_neg] at hd
  exact (congrArg u.s.X hd).trans (h.frame.X_inv x)

lemma injective (n) : Function.Injective (u.image n) :=
  Function.LeftInverse.injective (h.pre_image n)

lemma compact {K} (hK : IsCompact K) :
    ∀ᶠ n in atTop, u.image n '' K ⊆ cell := by
  have a : ∀ᶠ n in atTop, ∀ z ∈ K, u.image n z ∈ cell :=
    hK.eventually_all fun z _ => (h.tends z).eventually
      (mem_interior_iff_mem_nhds.mp h.inside)
  exact a.mono fun _ b => image_subset_iff.mpr b

omit h in lemma det (n z) : (fderiv ℝ (u.image n) z).det =
    u.jac * (u.shrinkStep ^ n * u.wt u.S n) := by
  let v := u.r.dil (-u.Δ n)
  let L : V 3 →L[ℝ] V 3 := ContinuousLinearMap.mul ℝ _ v
  change (fderiv ℝ (u.s.X ∘ L) z).det = _
  rw [((u.s.diff_X _).hasFDerivAt.comp z L.hasFDerivAt).fderiv]
  let B := fderiv ℝ u.s.X (L z)
  have hj : LinearMap.toMatrix' B.toLinearMap = u.s.DX (L z) := by
    ext j k; rw [LinearMap.toMatrix'_apply]; rfl
  have hL : LinearMap.toMatrix' L.toLinearMap = Matrix.diagonal v := by
    ext j k
    rw [LinearMap.toMatrix'_apply]
    change v j * (Pi.single k 1 : V 3) j = _
    by_cases e : j=k <;> simp [e]
  change LinearMap.det (B.toLinearMap.comp L.toLinearMap) = _
  rw [LinearMap.det_comp, ← LinearMap.det_toMatrix', ← LinearMap.det_toMatrix',
    hj, hL, Slot.det_DX, Matrix.det_diagonal]
  congr 1
  rw [shrinkStep, wt, ← Real.exp_nat_mul, Fin.prod_univ_succ, Fin.prod_univ_two]
  simp only [v, Rates.dil, Rates.speed_zero, Rates.speed_succ, ← Real.exp_add, rate, Δ]
  congr 1; ring

lemma image_integral {n} {K} (hK : IsCompact K)
    (hs : u.image n '' K ⊆ cell)
    {g : V 3 → E} (hg : ∀ x ∈ cell \ (u.image n '' K), g x = 0) :
    (∫ x in cell, g x) =
      ∫ z in K, (u.jac * (u.shrinkStep ^ n * u.wt u.S n)) • g (u.image n z) := by
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero cell_compact.measurableSet hs hg,
    integral_image_eq_integral_abs_det_fderiv_smul _ hK.measurableSet
      (fun z _ => (u.diff n z).hasFDerivAt.hasFDerivWithinAt)
      (h.injective n).injOn]
  simp only [det, abs_of_pos (mul_pos h.jac_pos
    (mul_pos (pow_pos u.step_pos n) (u.wt_pos ..)))]

end OK
end Scope

/-- Smooth torus test. -/
structure Paper (f : V 3 → E) : Prop where
  per : TPer f
  cd : ContDiff ℝ ∞ f

lemma per_pd {f : V 3 → E} (h : TPer f) (i : Fin 3) : TPer (pd i f) := by
  intro x k
  unfold pd
  rw [← fderiv_comp_add_right, show (fun y => f (y+grid k)) = f from funext fun y => h y k]

namespace Paper

variable {f g : V 3 → E}

lemma sub (hf : Paper f) (hg : Paper g) : Paper (fun x => f x - g x) :=
  ⟨fun x k => by rw [hf.per, hg.per], hf.cd.sub hg.cd⟩

lemma sum {I : Type} {t : Finset I} {f : I → V 3 → E}
    (h : ∀ i ∈ t, Paper (f i)) : Paper (fun x => ∑ i ∈ t, f i x) :=
  ⟨fun x k => Finset.sum_congr rfl fun i hi => (h i hi).per x k,
   ContDiff.sum (fun i hi => (h i hi).cd)⟩

lemma step (hf : Paper f) (i) : Paper (pd i f) :=
  ⟨per_pd hf.per i, (hf.cd.fderiv_right (by simp)).clm_apply contDiff_const⟩

lemma spine (hf : Paper f) (l : List (Fin 3)) : Paper (pds l f) := by
  induction l with
  | nil => exact hf
  | cons i _ ih => exact ih.step i

lemma pound (hf : Paper f) (n) : Paper (pound n f) := by
  induction n with
  | zero => exact hf
  | succ _ ih => exact ih.sub (.sum fun i _ => (ih.step i).step i)

end Paper

lemma pound_zero {f : V 3 → E} {x} (he : f =ᶠ[𝓝 x] 0) (n) :
    pound n f =ᶠ[𝓝 x] 0 := by
  induction n with
  | zero => exact he
  | succ n ih =>
    have h : ∀ᶠ y in 𝓝 x, ∀ i, pd i (pd i (pound n f)) y = 0 :=
      eventually_all.mpr fun i => (ih.pds [i,i]).trans (.of_forall fun _ => pds_zero)
    filter_upwards [ih, h] with y hy hi
    simp [pound, hy, hi]

structure Spark (E : Type) where
  x : ℕ → V 3 → E
  y : ℕ → V 3 → E
  K : Set (V 3)
  lead : ℕ → V 3 → E

namespace Spark

variable (p : Spark E) (u : Scope) (l : Filter ℕ)

/-- The differentiated probe used in the physical flux. -/
def run (r : ℕ) (v : V 3 → V 3) (n : ℕ) (x : V 3) : E :=
  pound r (p.y n) x - ∑ i, v x i • pd i (pound r (p.x n)) x

def swell (z : V 3) : Swell (ℕ × V 3) E where
  l := l ×ˢ 𝓝 z
  δ := fun i => shrink u.r (u.Δ i.1)
  wt := fun j i => u.wt j i.1
  φ := fun j t => p.lead j (z + t • long)

structure Sent : Prop where
  compact : IsCompact p.K
  pos (n) : Paper (p.x n)
  vel (n) : Paper (p.y n)
  vanishes (n x) : x ∈ cell → u.pre n x ∉ p.K →
    p.x n =ᶠ[𝓝 x] 0 ∧ p.y n =ᶠ[𝓝 x] 0
  jet (j z) (t : ℝ) : HasDerivAt (fun t => p.lead j (z + t • long))
                   (p.lead (j+1) (z + t • long)) t
  limit_pos (z) : (p.swell u l z).Shows (Function.uncurry u.image) (sp u.ξ) 0
    (fun i => p.x i.1) 1
  limit_vel (z) : (p.swell u l z).Shows (Function.uncurry u.image) (sp u.ξ) 1
    (fun i => p.y i.1) (u.ξ 0)

namespace Sent

variable {p u l} (h : Sent p u l)
include h

lemma per_run {v : V 3 → V 3} (hv : TPer v) (r n) : TPer (p.run r v n) := by
  intro x k
  rw [run, run, hv, ((h.vel n).pound _).per]
  simp_rw [(((h.pos n).pound _).step _).per x k]

lemma cd_run {v : V 3 → V 3} {m : ℕ}
    (hv : ContDiff ℝ (m:ℕ∞ω) v) (r n) : ContDiff ℝ (m:ℕ∞ω) (p.run r v n) := by
  have hm : (m:ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  exact (((h.vel n).pound _).cd.of_le hm).sub (ContDiff.sum
    fun i _ => (contDiff_pi.mp hv i).smul ((((h.pos n).pound _).step i).cd.of_le hm))

lemma vanishes_run {n x} (hx : x ∈ cell) (ha : u.pre n x ∉ p.K) (r v) :
    p.run r v n =ᶠ[𝓝 x] 0 := by
  obtain ⟨a,b⟩ := h.vanishes n x hx ha
  have c : ∀ᶠ y in 𝓝 x, ∀ i, pd i (pound r (p.x n)) y = 0 :=
    eventually_all.mpr fun i =>
      ((pound_zero a r).pds [i]).trans (.of_forall fun _ => pds_zero)
  filter_upwards [pound_zero b r, c] with y hy hi
  simp [run, hy, hi]

variable (hu : u.OK) (hl : l ≤ atTop)
include hu hl

lemma ok (z) : (p.swell u l z).OK where
  small := ((shrink_tends hu.rates).comp hu.top).comp (tendsto_fst.mono_right hl)
  shift j i := by
    simp only [swell, Scope.wt, shrink, ← Real.exp_add]
    congr 1; push_cast; ring
  jet := fun j t => h.jet ..

/-- Principal coefficient in the limiting flux. -/
def factor (u : Scope) (k : V 3) (r : ℕ) :=
  (-(sp u.ξ ⬝ᵥ sp u.ξ)) ^ r * (u.ξ 0 - k ⬝ᵥ sp u.ξ)

lemma limit_run {r} (hr : r*2+1 = u.S)
    {v : V 3 → V 3} (hv : ContinuousAt v u.tip) (z) :
    Tendsto (fun i : ℕ × V 3 => u.wt u.S i.1 • p.run r v i.1 (u.image i.1 i.2))
      (l ×ˢ 𝓝 z) (𝓝 (factor u (v u.tip) r • p.lead u.S z)) := by
  let b := (-(sp u.ξ ⬝ᵥ sp u.ξ)) ^ r
  have hs := h.ok hu hl z
  have ay := (h.limit_vel z).pound hs r
  have ax i := ((h.limit_pos z).pound hs r).step hs i
  rw [add_comm, hr] at ay
  simp only [zero_add, hr, mul_one] at ax
  have vz i := (continuous_apply i).continuousAt.tendsto.comp (hv.tendsto.comp
    ((hu.tends z).mono_left (Filter.prod_mono hl le_rfl)))
  have eqn : factor u (v u.tip) r =
      b * u.ξ 0 - ∑ i, v u.tip i * (sp u.ξ i * b) := by
    change b * (_ - _) = _
    rw [mul_sub, dotProduct, mul_comm b (∑ i, _), Finset.sum_mul]
    simp only [mul_assoc]
  rw [eqn, sub_smul, Finset.sum_smul]
  simp only [run, smul_sub, Finset.smul_sum]
  apply Tendsto.sub
  · simpa only [swell, zero_smul, add_zero] using! ay.limit
  refine tendsto_finsetSum _ fun i _ => ?_
  rw [mul_smul]
  have q := (vz i).smul (ax i).limit
  simp only [swell, zero_smul, add_zero] at q
  exact q.congr fun _ => smul_comm ..

private lemma tiny {f : ℕ → V 3 → E} (hp : ∀ n, Paper (f n))
    (hv : ∀ n x, x ∈ cell → u.pre n x ∉ p.K → f n =ᶠ[𝓝 x] 0)
    {j a} (hf : ∀ z, (p.swell u l z).Shows (Function.uncurry u.image)
      (sp u.ξ) j (fun i => f i.1) a)
    (ds : List (Fin 3)) (hj : j+ds.length < u.S) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in l, ∀ x, ‖pds ds (f n) x‖ ≤ ε := by
  have ew : Tendsto (u.wt (j+ds.length)) atTop atTop := by
    refine Real.tendsto_exp_atTop.comp (hu.top.atTop_mul_const (mul_pos ?_ hu.rates.κ_pos))
    have : ((j+ds.length : ℕ) : ℝ) + 1 ≤ u.S := by exact_mod_cast hj
    linarith [hu.enough]
  have lim (z) : Tendsto (fun i : ℕ × V 3 => pds ds (f i.1) (u.image i.1 i.2))
      (l ×ˢ 𝓝 z) (𝓝 0) := by
    obtain ⟨_,e⟩ := (hf z).spine (h.ok hu hl _) ds
    have q := ((tendsto_inv_atTop_zero.comp ew).comp (tendsto_fst.mono_right hl)).smul e.limit
    rw [zero_smul] at q
    exact q.congr fun _ => inv_smul_smul₀ (u.wt_pos ..).ne' _
  have hc : ∀ᶠ n in l, ∀ z ∈ p.K, ‖pds ds (f n) (u.image n z)‖ ≤ ε :=
    h.compact.eventually_all fun z _ =>
      (lim z).norm.eventually (ge_mem_nhds (by simpa))
  filter_upwards [hc] with n hn x
  obtain ⟨y,hy,k,rfl⟩ := cell_repr x
  rw [((hp n).spine ds).per]
  by_cases hK : u.pre n y ∈ p.K
  · simpa only [hu.image_pre] using hn _ hK
  · rw [((hv n y hy hK).pds ds).eq_of_nhds, pds_zero, norm_zero]
    exact he.le

lemma tiny_x (ds : List (Fin 3)) (hj : ds.length < u.S) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in l, ∀ x, ‖pds ds (p.x n) x‖ ≤ ε :=
  h.tiny hu hl h.pos (fun n x hx hk => (h.vanishes n x hx hk).1)
    h.limit_pos ds (by simpa) he

lemma tiny_y (ds : List (Fin 3)) (hj : ds.length + 1 < u.S) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in l, ∀ x, ‖pds ds (p.y n) x‖ ≤ ε :=
  h.tiny hu hl h.vel (fun n x hx hk => (h.vanishes n x hx hk).2)
    h.limit_vel ds (by omega) he

end Sent
end Spark

/-! ## Physical flux limit -/

private lemma pass_integral {K : Set (V 3)} (hK : IsCompact K)
    {G : ι → V 3 → ℂ} {g : V 3 → ℂ} (hg : ContinuousOn g K)
    (hG : ∀ᶠ i in l, ContinuousOn (G i) K)
    (lim : ∀ z ∈ K, Tendsto (Function.uncurry G) (l ×ˢ 𝓝 z) (𝓝 (g z))) :
    Tendsto (fun i => ∫ z in K, G i z) l (𝓝 (∫ z in K, g z)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let c := ε / (volume.real K + 1)
  have hc : 0 < c := by unfold c; positivity
  have unif : ∀ᶠ i in l, ∀ z ∈ K, ‖G i z - g z‖ ≤ c := by
    refine hK.eventually_forall_within fun z hz => ?_
    have t := (lim z hz).mono_left (Filter.prod_mono le_rfl (nhdsWithin_le_nhds (s := K)))
    exact (t.sub ((hg z hz).tendsto.comp tendsto_snd)).norm.eventually
      (ge_mem_nhds (by simp [hc]))
  filter_upwards [unif,hG] with i hi hGi
  rw [dist_eq_norm, ← integral_sub (hGi.integrableOn_compact hK)
    (hg.integrableOn_compact hK)]
  apply lt_of_le_of_lt (norm_setIntegral_le_of_norm_le_const
    (hK.measure_lt_top) hi)
  calc
    _ < c * (volume.real K + 1) := by linarith
    _ = ε := div_mul_cancel₀ _ (by positivity)

omit [NormedSpace ℝ E] in
private lemma outside {f : V 3 → E} {b : V 3 → ℝ}
    (hf : TPer f) (hb : TPer b)
    (h : ∀ x ∈ cell, b x = 0 → f =ᶠ[𝓝 x] 0) :
    ∀ x ∈ tsupport f, b x ≠ 0 := by
  intro x hx hx0
  obtain ⟨y,hy,k,rfl⟩ := cell_repr x
  rw [hb] at hx0
  refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hx
  have t : Tendsto (fun z => z - grid k) (𝓝 (y + grid k)) (𝓝 y) :=
    by simpa using (continuous_id.tendsto (y+grid k)).sub_const (grid k)
  filter_upwards [t.eventually (h _ hy hx0)] with z hz
  simpa using (hf _ k).trans hz

/-- Test the singular model after applying the amplitude factor `a`, against
the differentiated seam spark. If the result tends to zero, any limiting
profile passes the corresponding test against the leading term. -/
theorem Spark.Sent.dark {I : Type} [Fintype I] [DecidableEq I]
    {p : Spark (I → ℂ)} {u l} [NeBot l] (h : p.Sent u l)
    (hu : u.OK) (hl : l ≤ atTop)
    {r} (hr : r*2+1 = u.S)
    {v : V 3 → V 3} (hv : ContDiff ℝ 10 v) (hvp : TPer v)
    (hf : factor u (v u.tip) r ≠ 0)
    {s : Singular I} (hs : s.Good) {w} (hw : s.Representative w)
    {a : V 3 → ℂ} (ha : ContDiff ℝ 10 a) (hap : TPer a) (han : a u.tip ≠ 0)
    {g : V 3 → I → ℂ} (hg : ContinuousOn g p.K)
    (ht : ∀ z ∈ p.K, Tendsto (fun i : ℕ × V 3 =>
      u.shrinkStep ^ i.1 • w s.P (u.image i.1 i.2))
        (l ×ˢ 𝓝 z) (𝓝 (g z)))
    (ho : ∀ᶠ n in l, ∀ z ∈ p.K, s.b s.P (u.image n z) ≠ 0)
    (hc : Continuous (p.lead u.S))
    (hlim : Tendsto (fun n => pair (multiply a (s.y s.P)) (vanalyze (p.run r v n)))
      l (𝓝 0)) :
    (∫ z in p.K, star (g z) ⬝ᵥ p.lead u.S z) = 0 := by
  let F := factor u (v u.tip) r
  let q z := u.jac • (star (a u.tip • g z) ⬝ᵥ (F • p.lead u.S z))
  suffices t : Tendsto (fun n => pair (multiply a (s.y s.P)) (vanalyze (p.run r v n)))
      l (𝓝 (∫ z in p.K, q z)) by
    have he := tendsto_nhds_unique t hlim
    simp only [q, dotProduct_smul, star_smul, smul_dotProduct,
      integral_smul] at he
    exact (smul_eq_zero.mp ((smul_eq_zero.mp
      ((smul_eq_zero.mp he).resolve_left hu.jac_pos.ne')).resolve_left hf)).resolve_left
        (star_ne_zero.mpr han)
  let G n z :=
    let x := u.image n z
    u.jac • (star (a x • u.shrinkStep ^ n • w s.P x) ⬝ᵥ
      (u.wt u.S n • p.run r v n x))
  have hdot : Continuous (fun v : (I → ℂ) × (I → ℂ) => u.jac • (star v.1 ⬝ᵥ v.2)) :=
    by fun_prop
  have hq : ContinuousOn q p.K := by
    have hh := hdot.comp_continuousOn (((continuousOn_const (c := a u.tip)).smul hg).prodMk
      ((continuousOn_const (c := F)).smul hc.continuousOn))
    exact hh
  have cp := h.cd_run (m := 10) hv r
  have cg : ∀ᶠ n in l, ContinuousOn (G n) p.K := by
    filter_upwards [ho] with n hn
    have hx := (u.diff n).continuous
    have hh := hdot.comp_continuousOn (((ha.continuous.comp hx).continuousOn.smul
      ((continuousOn_const (c := u.shrinkStep ^ n)).smul (hw.cont.comp hx.continuousOn (fun _ hx => hn _ hx)))).prodMk
        ((continuousOn_const (c := u.wt u.S n)).smul (((cp n).continuous.comp hx).continuousOn)))
    exact hh
  have lg (z) (hz : z ∈ p.K) :
      Tendsto (Function.uncurry G) (l ×ˢ 𝓝 z) (𝓝 (q z)) := by
    have hh := hdot.continuousAt.tendsto.comp
      ((((ha.continuous.tendsto _).comp
        ((hu.tends z).mono_left (Filter.prod_mono hl le_rfl))).smul (ht z hz)).prodMk_nhds
          (h.limit_run hu hl hr hv.continuous.continuousAt z))
    exact hh
  apply (pass_integral h.compact hq cg lg).congr'
  filter_upwards [ho, hl (hu.compact h.compact)] with n hn he
  have per := h.per_run hvp r n
  have nz : ∀ x ∈ tsupport (p.run r v n), s.b s.P x ≠ 0 := by
    apply outside per (hs.reg_b.per _)
    intro x hx hx0
    exact h.vanishes_run hx (fun hm => hn _ hm (by simpa [hu.image_pre])) _ _
  rw [hw.test hap ha per (cp n) nz, hu.image_integral h.compact he]
  · refine setIntegral_congr_fun h.compact.measurableSet fun z _ => ?_
    simp only [G, dotProduct_smul, star_smul, star_trivial, smul_dotProduct, mul_smul]
    rw [smul_comm (star _), smul_comm (u.wt ..) (u.shrinkStep ^ _)]
  · intro x hx
    rw [(h.vanishes_run hx.1 (fun hm => hx.2 ⟨_, hm, hu.image_pre n x⟩) r v).eq_of_nhds]
    simp

/-- A family of sent sparks rich enough to test longitudinal moments. -/
def Fleet (u : Scope) (l : Filter ℕ) (pool : Set (Spark E)) (K : Set E) : Prop :=
  ∃ N : ℕ, ∀ v ∈ K, ∀ f : V 3 → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    (∀ z ∈ tsupport f, sp z ≠ 0) →
    ∃ p ∈ pool, p.Sent u l ∧ p.K = tsupport f ∧
      ∀ z, p.lead u.S z = (derive long)^[N] f z • v

private lemma moment_prop {f} (hf : ContDiff ℝ ∞ f) (N : ℕ) :
    ContDiff ℝ ∞ ((derive long)^[N] f) ∧ tsupport ((derive long)^[N] f) ⊆ tsupport f := by
  induction N with
  | zero => exact ⟨hf, Subset.refl _⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨(ih.1.fderiv_right (by simp)).clm_apply contDiff_const,
      (tsupport_fderiv_apply_subset _ _).trans ih.2⟩

structure Lamp (u : Scope) (a : V 3 → ℂ) (v : V 3 → V 3) : Prop where
  cd_v : ContDiff ℝ 10 v
  cd_a : ContDiff ℝ 10 a
  per_v : TPer v
  per_a : TPer a
  lit : a u.tip ≠ 0
  match_vel : u.ξ 0 - v u.tip ⬝ᵥ sp u.ξ ≠ 0

variable {I : Type} [Fintype I] [DecidableEq I]

def Visible (F : FlagCocycle I Ang) (x : Ang) (K : Set (I → ℂ)) : Prop :=
  ∀ v, F.p x 0 *ᵥ v = 0 → (∀ u ∈ K, star v ⬝ᵥ u = 0) →
    F.p x 1 *ᵥ v = 0

/-- Spark-test criterion. Assumes flux vanishes after passing to the
differentiated-seam pairing with the model output. -/
theorem Fleet.visible [TraceAPI] [Sheet.PoleAPI] [Sheet.RayAPI]
    {u} {l : Ultrafilter ℕ} {pool : Set (Spark (I → ℂ))} {K}
    (hf : Fleet u l pool K) (hu : u.OK) (hl : (l : Filter ℕ) ≤ atTop)
    {c : Axis} {t F} {s : Singular I} (hm : Model c t F s)
    {D} (hd : Scan.Good D c t) (he : D.image = u.image)
    (hr : ∀ x, x ≠ c.S → F.Sharp u.shrinkStep c.N x)
    (det : Visible F c.N K)
    {a v} (ha : Lamp u a v)
    (ht : ∀ p ∈ pool, p.Sent u l →
      Tendsto (fun n => pair (multiply a (s.y s.P)) (vanalyze (p.run (u.S/2) v n)))
        (l : Filter ℕ) (𝓝 0)) :
    Fits (vsob (29/100)) (s.y s.P) := by
  obtain ⟨w, hw⟩ := TraceAPI.representative hm.good
  obtain ⟨N, hf⟩ := hf
  refine hm.visible hd hr hl hw K det N ?_
  intro g hg lim x hx f hc hk hs
  obtain ⟨p,hp,h,hK,m⟩ := hf x hx f hc hk (fun _ hz => (hs hz).1)
  rw [← hK] at hs
  have hS : u.S/2*2+1 = u.S := by obtain ⟨_,e⟩ := hu.odd; omega
  have hb : sp u.ξ ≠ 0 := by
    rw [Scope.ξ, reed, sp_tx]
    exact hu.frame.normal_ne _
  have ho : ∀ᶠ n in atTop, ∀ z ∈ p.K, s.b s.P (u.image n z) ≠ 0 := by
    rw [hm.good.seam_b, hm.b, ← he]
    exact h.compact.eventually_all fun _ hz => hd.off (hs hz)
  rw [he] at lim
  have hzero := h.dark hu hl hS ha.cd_v ha.per_v
    (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr (mt dotProduct_self_eq_zero.mp hb)))
      ha.match_vel)
    hm.good hw ha.cd_a ha.per_a ha.lit
    (hg.mono hs) (fun z hz => lim _ (hs hz)) (hl ho)
    (by rw [funext m]; exact (moment_prop hc N).1.continuous.smul continuous_const)
    (ht p hp h)
  simp only [m, dotProduct_smul] at hzero
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero] at hzero
  · exact hzero
  · intro z hz
    rw [hK] at hz
    rw [image_eq_zero_of_notMem_tsupport (fun h => hz ((moment_prop hc N).2 h)), zero_smul]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Packet
