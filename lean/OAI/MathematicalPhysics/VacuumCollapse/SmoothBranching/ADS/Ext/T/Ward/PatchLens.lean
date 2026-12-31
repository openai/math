module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ward.PatchWard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Atlas.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Screw.BridgeTimeLaws
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair

/-!
# A change of coordinates on the tube

Coordinate transformations for private restoration (ADS `tprivate`).
Computational Cartesian coordinates are used for the effective equations,
whereas the raw vacuum solver is in the physical Atlas chart. Our `cart`
changes coordinates from the latter to the former. Allow a general
invertible change of fiber frame; a convenient way to specify the
particular change we need is by a screw.

* `Frame` and the Cartesian coordinate change. We derive the geometry in
  a general frame from that in the standard one.
* `spin`: realizing the coordinate change for a screw.
* `weatherMetric`: adding spectator phases by pulling back along fibers.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ward

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

open ZoomCalc Ell Rotate
open scoped Matrix

section

variable [Request] [Design] [Block]

/-- Change of basis of unit price in both directions. -/
structure Frame {n : ℕ} (A : KMat n n) : Prop where
  price : Price 0 A
  det : ExactPrice 0 A.det

namespace Frame

variable {n : ℕ} {A B : KMat n n}

theorem unit (ha : Frame A) : IsUnit A.det := isUnit_iff_ne_zero.mpr ha.det.ne_zero

theorem mul (ha : Frame A) (hb : Frame B) : Frame (A * B) where
  price := by simpa using ha.price.matMul hb.price
  det := by rw [Matrix.det_mul]; simpa using ha.det.mul hb.det

theorem transpose (ha : Frame A) : Frame Aᵀ where
  price := ha.price.transposeZ
  det := by rw [Matrix.det_transpose]; exact ha.det

theorem inv (ha : Frame A) : Frame A⁻¹ where
  price := by simpa using ha.price.matrix_invZ ha.det.low
  det := by rw [Matrix.det_nonsing_inv]; simpa using ha.det.inv

theorem right (ha : Frame A) (v : KV n) : A *ᵥ (A⁻¹ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ha.unit, Matrix.one_mulVec]

theorem left (ha : Frame A) (v : KV n) : A⁻¹ *ᵥ (A *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ha.unit, Matrix.one_mulVec]

theorem mv (ha : Frame A) {v : KV n} {p : ℝ} (hv : Price p v) : Price p (A *ᵥ v) := by
  simpa using ha.price.mulVec hv

theorem mv_high (ha : Frame A) {v : KV n} {p : ℝ} (hv : High p v) : High p (A *ᵥ v) :=
  let ⟨q,hq,vq⟩ := hv; ⟨q,hq,ha.mv vq⟩

theorem mem (ha : Frame A) {v w : KV n} {p : ℝ} (hv : v ∈ disc p w) :
    A *ᵥ v ∈ disc p (A *ᵥ w) := by
  show High p _
  rw [← Matrix.mulVec_sub]
  exact ha.mv_high hv

theorem inj (ha : Frame A) : Function.Injective A.mulVec :=
  Function.LeftInverse.injective ha.left

theorem bij (ha : Frame A) (p : ℝ) (v : KV n) :
    Set.BijOn A.mulVec (disc p v) (disc p (A *ᵥ v)) :=
  ⟨fun _ => ha.mem, ha.inj.injOn, fun y hy =>
    ⟨_, (ha.left v) ▸ ha.inv.mem hy, ha.right y⟩⟩

theorem one : Frame (1 : KMat n n) where
  price := Price.one
  det := by rw [Matrix.det_one]; exact .one

theorem atlas : Frame Atlas.frame := ⟨Atlas.frame_limited.price, Atlas.frame_det_exact⟩

end Frame

theorem det_diag2 (A B : KMat 2 2) : (diag2 A B).det = A.det * B.det := by
  let e : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv
  have h : diag2 A B = Matrix.reindex e e (Matrix.fromBlocks A 0 0 B) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [h, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]

theorem price_stack {v w : KV 2} {p} (hv : Price p v) (hw : Price p w) : Price p (stack2 v w) := by
  intro i
  fin_cases i
  · exact hv.apply 0
  · exact hv.apply 1
  · exact hw.apply 0
  · exact hw.apply 1

theorem high_top {v : KV 4} {p} (h : High p v) : High p (top2 v) := by
  refine high_pi_iff.mpr (fun i => ?_)
  fin_cases i
  · exact h.apply 0
  · exact h.apply 1

theorem high_bot {v : KV 4} {p} (h : High p v) : High p (bot2 v) := by
  refine high_pi_iff.mpr (fun i => ?_)
  fin_cases i
  · exact h.apply 2
  · exact h.apply 3

theorem Frame.diag {A B : KMat 2 2} (ha : Frame A) (hb : Frame B) : Frame (diag2 A B) where
  price := by
    intro i
    fin_cases i
    · exact price_stack (ha.price 0) .zero
    · exact price_stack (ha.price 1) .zero
    · exact price_stack .zero (hb.price 0)
    · exact price_stack .zero (hb.price 1)
  det := by rw [det_diag2]; simpa using ha.det.mul hb.det

/-! ## The change of coordinates -/

variable {A : KMat 2 2} {p : KV 4}

/-- Step along the fiber by a computational increment. -/
@[expose] def step (A : KMat 2 2) (t z : K) : KV 4 := stack2 (A⁻¹ *ᵥ vec2 t z) 0

private def trans (A : KMat 2 2) : KMat 4 4 := diag2 (Atlas.frame⁻¹ * A) 1

private theorem transition (ha : Frame A) : Frame (trans A) :=
  (Frame.atlas.inv.mul ha).diag .one

private theorem bottom (A : KMat 2 2) (p : KV 4) : bot2 (trans A *ᵥ p) = bot2 p := by
  rw [trans, diag2_mulVec, bot2_stack2, Matrix.one_mulVec]

private theorem trans_dom (A : KMat 2 2) :
    trans A *ᵥ p ∈ Atlas.domain ↔ p ∈ Atlas.domain := by
  show Shadows _ _ ↔ _
  rw [bottom]
  rfl

private theorem polar_eq (A : KMat 2 2) (p : KV 4) :
    polar A p = Atlas.polar (trans A *ᵥ p) := by
  rw [polar, Atlas.polar, bottom, trans, diag2_mulVec, top2_stack2,
    ← Matrix.mulVec_mulVec, Frame.atlas.right]

private theorem cart_eq (A : KMat 2 2) :
    cart A = Atlas.chart ∘ (trans A).mulVec :=
  funext fun p => congrArg _ (polar_eq _ p)

private theorem jac_eq (A : KMat 2 2) :
    jac A = fun p => Atlas.chartJac (trans A *ᵥ p) * trans A := by
  funext p
  rw [jac, Atlas.chartJac, polar_eq, Atlas.polarJac, bottom, mul_assoc]
  rw [trans, diag2_mul, mul_one, ← mul_assoc Atlas.frame,
    Matrix.mul_nonsing_inv _ Frame.atlas.unit, one_mul]

private theorem step_eq (ha : Frame A) (t z : K) :
    trans A *ᵥ step A t z = Atlas.step t z := by
  rw [trans, step, Atlas.step, diag2_mulVec, top2_stack2, bot2_stack2,
    Matrix.one_mulVec, ← Matrix.mulVec_mulVec, ha.right]

section

variable [Atlas.Geometry]

open Atlas.Geometry

theorem cart_maps (A : KMat 2 2) : Set.MapsTo (cart A) Atlas.domain Mer.tube := by
  rw [cart_eq]
  exact fun _ hp => chart_maps ((trans_dom A).mpr hp)

theorem project_cart (A : KMat 2 2) (hp : p ∈ Atlas.domain) :
    Mer.project (cart A p) = bot2 p := by
  rw [cart_eq, Function.comp_apply, project_chart ((trans_dom A).mpr hp), bottom]

theorem polar_maps (A : KMat 2 2) (hp : p ∈ Atlas.domain) : polar A p ∈ AxK.polarDom := by
  rw [polar_eq]
  exact polarDomain_subset (Atlas.polar_maps ((trans_dom A).mpr hp))

theorem jac_same (hp : p ∈ Atlas.domain) {p'} (hp' : p' ∈ Atlas.domain)
    (e : cart A p = cart A p') :
    jac A p = jac A p' := by
  simp only [jac_eq]
  rw [← jacAt_chart ((trans_dom A).mpr hp), ← jacAt_chart ((trans_dom A).mpr hp')]
  simp only [cart_eq, Function.comp_apply] at e
  rw [e]

theorem cart_lifts (A : KMat 2 2) : LiftsOn (cart A) Atlas.domain := by
  rw [cart_eq]
  exact chart_lifts.comp ((LiftsOn.const _).mulVec .id) (fun _ => (trans_dom A).mpr)

theorem jac_lifts (A : KMat 2 2) : LiftsOn (jac A) Atlas.domain := by
  rw [jac_eq]
  exact (chartJac_lifts.comp ((LiftsOn.const _).mulVec .id)
    (fun _ => (trans_dom A).mpr)).matMul (.const _)

theorem cart_hasDifZ (A : KMat 2 2) (hp : p ∈ Atlas.domain) (v) :
    HasDifZ (cart A) p v (jac A p *ᵥ v) := by
  simpa only [cart_eq, jac_eq, ← Matrix.mulVec_mulVec, HasDifZ, Function.comp_apply,
    Matrix.mulVec_add, Matrix.mulVec_smul]
    using chart_hasDifZ ((trans_dom A).mpr hp) (trans A *ᵥ v)

namespace Frame

variable (ha : Frame A)
include ha

theorem cart_surj : Set.SurjOn (cart A) Atlas.domain Mer.tube := by
  rw [cart_eq]
  intro X hX
  obtain ⟨p,hp,rfl⟩ := chart_surj hX
  refine ⟨(trans A)⁻¹ *ᵥ p, (trans_dom A).mp ?_, ?_⟩
  · rwa [(transition ha).right]
  · rw [Function.comp_apply, (transition ha).right]

theorem cart_disc {w : ℝ} (hw : 0 ≤ w) (hp : p ∈ Atlas.domain) :
    Set.BijOn (cart A) (disc w p) (disc w (cart A p)) := by
  rw [cart_eq]
  exact (chart_disc hw ((trans_dom A).mpr hp)).comp ((transition ha).bij _ _)

theorem cart_hol (hp : p ∈ Atlas.domain) : Hol (cart A) (disc 0 p) := by
  rw [cart_eq]
  exact (chart_hol ((trans_dom A).mpr hp)).comp ((Hol.const _).mulVecZ .id)
    (fun _ => (transition ha).mem)

theorem jac_frame (hp : p ∈ Atlas.domain) : Frame (jac A p) := by
  rw [jac_eq]
  have hd := (trans_dom A).mpr hp
  exact mul ⟨(chartJac_limited hd).price, chartJac_det_exact hd⟩ (transition ha)

theorem jac_hol (hp : p ∈ Atlas.domain) : Hol (jac A) (disc 0 p) := by
  rw [jac_eq]
  exact ((chartJac_hol ((trans_dom A).mpr hp)).comp ((Hol.const _).mulVecZ .id)
    (fun _ => (transition ha).mem)).matMulZ (.const _)

theorem cart_add (p : KV 4) (t z : K) :
    cart A (p + step A t z) = AxK.rot z (AxK.shiftT t (cart A p)) := by
  simp only [cart_eq, Function.comp_apply, Matrix.mulVec_add, step_eq ha, chart_step]

theorem jac_add (p : KV 4) (t z : K) :
    jac A (p + step A t z) = AxK.rotM z * jac A p := by
  simp only [jac_eq, Matrix.mulVec_add, step_eq ha, chartJac_step, mul_assoc]

theorem cart_eq_cart (hp : p ∈ Atlas.domain) {p'} (hp' : p' ∈ Atlas.domain) :
    cart A p' = cart A p ↔ ∃ k : K, IntK k ∧ p' = p + step A 0 (2 * K.pi * k) := by
  rw [cart_eq, Function.comp_apply, Function.comp_apply,
    chart_eq ((trans_dom A).mpr hp) ((trans_dom A).mpr hp')]
  simp only [← step_eq ha, ← Matrix.mulVec_add, (transition ha).inj.eq_iff]

end Frame
end

theorem jac_sign [AxK.Theory] [Atlas.Geometry] (hp : p ∈ Atlas.domain) (ha : 0 < A.det) :
    (jac A p).det < 0 := by
  rw [jac, Matrix.det_mul, AxK.det_polarJac, det_diag2]
  have h := polar_maps A hp
  refine mul_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (pow_pos h.1 _) (AxK.cos_pos h)))
    (mul_pos ha ?_)
  rw [Atlas.merJac, Matrix.det_diagonal, Fin.prod_univ_two]
  have hp' : Shadows (bot2 p 0) 0 := (show Shadows _ _ from hp).apply 0
  exact mul_pos ((Atlas.scaleR_sh hp').pos (by positivity)) (inv_pos.mpr Atlas.rad_pos)

/-! ## Descent -/

@[expose] def back (A : KMat 2 2) (z : K) (X : KV 4) : KV 4 :=
  stack2 (A⁻¹ *ᵥ vec2 (X 0) (AxK.longitude z X)) (Mer.project X)

open AxK hiding polar
open Atlas.Geometry

theorem hol_vec2 {α : Type} [Arcs α] {U : Set α} {f g : α → K}
    (hf : Hol f U) (hg : Hol g U) : Hol (fun x => vec2 (f x) (g x)) U := by
  refine hol_pi_iff.mpr (fun i => ?_)
  fin_cases i
  · exact hf
  · exact hg

theorem lifts_vec2 {α R : Type} [Reps α R] {U : Set α} {f g : α → K}
    (hf : LiftsOn f U) (hg : LiftsOn g U) :
    LiftsOn (fun x => vec2 (f x) (g x)) U := by
  refine .pi (fun i => ?_)
  fin_cases i
  · exact hf
  · exact hg

section

variable [Atlas.Geometry] [AxK.Theory]

theorem back_lifts (A : KMat 2 2) (z : K) :
    LiftsOn (back A z) (Mer.tube ∩ polarTarget z) :=
  lifts_stack2 ((LiftsOn.const _).mulVec (lifts_vec2 (LiftsOn.id.apply 0)
    (model_longitude.lifts.comp ((LiftsOn.const z).pair .id) (fun _ hx => hx.2))))
    (project_lifts.mono Set.inter_subset_left)

omit [AxK.Theory] in
theorem back_dom (A : KMat 2 2) (z : K) {X} (h : X ∈ Mer.tube) :
    back A z X ∈ Atlas.domain := by
  show Shadows _ _
  rw [back, bot2_stack2]
  exact project_maps h

theorem back_hol (A : KMat 2 2) (hp : p ∈ Atlas.domain) :
    Hol (back A (polar A p 1)) (disc 0 (cart A p)) := by
  refine hol_stack2 ((Hol.const _).mulVecZ (hol_vec2 (Hol.id.apply 0) (hol_longitude ?_)))
    (project_hol (cart_maps A hp))
  rw [cart, ← polar_shiftZ]
  change Low 0 (polar A p 2 * ((polar A p 3).cos * (polar A p 1 + -polar A p 1).cos))
  rw [add_neg_cancel, K.cos_zero, mul_one]
  have a : Shadows (polar A p 2) 3 := (Atlas.mer_sh hp).apply 0
  have b : Shadows (polar A p 3) 0 := (Atlas.mer_sh hp).apply 1
  exact (a.mul b.cos).low (by norm_num)

namespace Frame

variable (ha : Frame A)
include ha

theorem cart_back {z : K} {X} (h : X ∈ Mer.tube) (ht : X ∈ polarTarget z) :
    cart A (back A z X) = X := by
  obtain ⟨p,hp,rfl⟩ := ha.cart_surj h
  rw [back, project_cart A hp, cart, polar, top2_stack2, bot2_stack2, ha.right]
  refine Eq.trans ?_ (polar_polarInv ht)
  refine congrArg _ ?_
  rw [polarInv, cart, srad_polar (polar_maps A hp), latitude_polar (polar_maps A hp)]
  rfl

theorem back_cart (hp : p ∈ Atlas.domain) {q} (hq : q ∈ disc 0 p) :
    back A (polar A p 1) (cart A q) = q := by
  have hd := domain_open hp hq
  have patch : polar A q ∈ polarPatch (polar A p 1) := by
    refine ⟨polar_maps A hd, ?_⟩
    have ha' : High 0 (A *ᵥ top2 q - A *ᵥ top2 p) :=
      ha.mem (by
        show High 0 (top2 q - top2 p)
        rw [show top2 q - top2 p = top2 (q-p) from ext2 rfl rfl]
        exact high_top hq)
    exact (ha'.apply 1).shadows.abs.lt (.div .pi_const (.ofNat _) (by norm_num))
      (by rw [abs_zero]; positivity)
  rw [back, project_cart A hd, cart, polar_zero, longitude_polar patch]
  change stack2 (_ *ᵥ vec2 ((A *ᵥ top2 q) 0) ((A *ᵥ top2 q) 1)) _ = _
  rw [vec2_eta, ha.left, stack2_eta]

theorem back_disc (hp : p ∈ Atlas.domain) {w : ℝ} (hw : 0 ≤ w) {X} (h : X ∈ disc w (cart A p)) :
    back A (polar A p 1) X ∈ disc w p ∧ cart A (back A (polar A p 1) X) = X := by
  obtain ⟨q,hq,rfl⟩ := (ha.cart_disc hw hp).surjOn h
  rw [ha.back_cart hp (High.mono hq hw)]
  exact ⟨hq,rfl⟩

variable {U V : Type}

/-- Descend width, with parameters. -/
theorem hol_of_cart [Sub U] [Prices U] [Arcs U] [Arcs V]
    (hp : p ∈ Atlas.domain) {w : ℝ} (hw : 0 ≤ w) {u : U}
    {f : U × KV 4 → V}
    (hf : Hol (fun s => f (s.1, cart A s.2)) (disc w (u,p))) :
    Hol f (disc w (u, cart A p)) := by
  refine (hf.comp (Hol.id.fst.pair ((back_hol A hp).comp Hol.id.snd ?_)) ?_).congr ?_
  · exact fun _ h => High.mono (High.snd h) hw
  · exact fun _ h => High.pair (High.fst h) (ha.back_disc hp hw (High.snd h)).1
  · intro s hs; beta_reduce; rw [(ha.back_disc hp hw (High.snd hs)).2]

/-- Descend lifting, via a finite cover by angular charts. -/
theorem lifts_of_cart {R S : Type} [Reps U R] [Reps V S]
    {f : U × KV 4 → V}
    (hf : LiftsOn (fun s => f (s.1, cart A s.2)) (Set.univ ×ˢ Atlas.domain)) :
    LiftsOn f (Set.univ ×ˢ Mer.tube) := by
  let D : Set K := {0, K.pi/2, K.pi, -(K.pi/2)}
  have : Nonempty D := ⟨0,Set.mem_insert ..⟩
  have : D.Finite := by simp [D]
  have := this.fintype
  refine .glue (fun z : D => fun s => s.2 ∈ polarTarget z) (fun z => ?_) ?_ (fun z => ?_)
  · exact .lt (.const _) ((model_rot.lifts.comp ((LiftsOn.const _).pair LiftsOn.id.snd)
      (fun _ _ => trivial)).apply 1)
  · intro s hs
    have h : 0 < cylrad s.2 := by
      obtain ⟨p,hp,eq⟩ := ha.cart_surj hs.2
      rw [← eq]
      exact cylrad_polar_pos (polar_maps A hp)
    obtain ⟨z,hz,t⟩ := exists_target h
    exact ⟨⟨z,hz⟩, t⟩
  · refine (hf.comp (LiftsOn.id.fst.pair ((back_lifts A z).comp LiftsOn.id.snd
      (fun _ h => ⟨h.1.2,h.2⟩))) (fun _ h => ⟨trivial,back_dom A z h.1.2⟩)).congr ?_
    intro s hs; beta_reduce
    rw [ha.cart_back hs.1.2 hs.2]

end Frame
end

section

variable [Atlas.Geometry] [AxK.Theory]

variable {y : KV 2}

private def offset (y : KV 2) (X : KV 4) : K × K :=
  let a := Atlas.chart (stack2 0 y)
  (srad X - srad a, X 3 - a 3)

private theorem narrow {q : ℝ} (hq : 0 < q) (hy : Shadows y 0) {X} (hx : X ∈ Mer.tube)
    (h : Price q (Mer.project X - y)) :
    Price (q/2) (offset y X) := by
  obtain ⟨p,hp,rfl⟩ := chart_surj hx
  rw [project_chart hp] at h
  have ha (z) : stack2 z y ∈ Atlas.domain := by show Shadows _ _; rwa [bot2_stack2]
  have k : p ∈ disc (q/2) (stack2 (top2 p) y) := by
    refine ⟨q,half_lt_self hq,?_⟩
    rw [show p - stack2 (top2 p) y = stack2 0 (bot2 p - y) from
      ext4 (sub_self _) (sub_self _) rfl rfl]
    exact price_stack .zero h
  have e := High.price ((chart_disc (by positivity) (ha _)).mapsTo k)
  have es (z) : srad (Atlas.chart (stack2 z y)) = Atlas.mer y 0 := by
    rw [Atlas.chart, srad_polar (polarDomain_subset (Atlas.polar_maps (ha z)))]
    rw [Atlas.polar, bot2_stack2]; rfl
  have ez (z) : Atlas.chart (stack2 z y) 3 = Atlas.mer y 0 * (Atlas.mer y 1).sin := by
    rw [Atlas.chart, Atlas.polar, bot2_stack2]
    rfl
  simpa only [offset, es, Pi.sub_apply, ez] using (price_srad_sub e).pair (e.apply 3)

/-- Extend lifting off the tube if the support is small enough.
Fractionally relax the support price to create room for detectable
gluing. -/
theorem lifts_of_narrow {U V R S : Type} [Reps U R] [Reps V S] [Zero V]
    {f : U × KV 4 → V}
    (hf : LiftsOn f (Set.univ ×ˢ Mer.tube)) {q : ℝ} (hq : 0 < q)
    (hy : Shadows y 0)
    (h : ∀ s, f s ≠ 0 → s.2 ∈ Mer.tube ∧ Price q (Mer.project s.2 - y)) :
    Lifts f := by
  have l : Lifts (fun s : U × KV 4 => offset y s.2) :=
    ((model_srad.lifts.comp LiftsOn.id.snd (fun _ _ => trivial)).sub (.const _)).pair
      ((LiftsOn.id.snd.apply 3).sub (.const _))
  refine .glue₂ (.high l 0) (.not_price l (q/2)) (fun _ _ => or_iff_not_imp_left.mpr
    (fun hn hp => hn ⟨_,half_pos hq,hp⟩)) (hf.mono ?_) ((LiftsOn.const 0).congr ?_)
  · intro s hs
    have ha : Atlas.chart (stack2 0 y) ∈ Mer.tube :=
      chart_maps (by show Shadows _ _; rwa [bot2_stack2])
    have k : High 0 (offset y s.2) := hs.2
    exact ⟨trivial, by simpa [offset] using k.fst.shadows.add ha.1, by
      simpa [offset] using k.snd.shadows.add ha.2⟩
  · intro s hs
    by_contra ne
    have hn := h s (Ne.symm ne)
    exact hs.2 (narrow hq hy hn.1 hn.2)

end

/-! ## Screw -/

@[expose] def dial (d : Screw K) : KMat 2 2 :=
  Matrix.of (vec2 (vec2 d.a 0) (vec2 d.b 1))

@[expose] def spin (d : Screw K) : KMat 2 2 :=
  dial d.unwind * Atlas.frame

section

variable {d : Screw K}

theorem dial_det (d : Screw K) : (dial d).det = d.a := by
  simp [Matrix.det_fin_two, dial]

theorem spin_det (d : Screw K) : (spin d).det = d.a⁻¹ * Atlas.frame.det := by
  rw [spin, Matrix.det_mul, dial_det, Screw.unwind_a]

theorem spin_pos (ha : 0 < d.a) : 0 < (spin d).det := by
  rw [spin_det]
  exact mul_pos (inv_pos.mpr ha) Atlas.frame_det_pos

theorem frame_dial (h : d.Mild) : Frame (dial d) where
  price := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact h.a.price
    · exact Price.zero
    · exact h.b
    · exact Price.one
  det := by rw [dial_det]; exact h.a

variable (d)

theorem dial_mv (v : KV 2) :
    dial d *ᵥ v = vec2 (d.a * v 0) (v 1 + d.b * v 0) := by
  apply ext2 <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, dial, add_comm]

theorem polar_spin (p : KV 4) :
    polar (spin d) p = d.unwind.polarMap (Atlas.polar p) := by
  rw [polar, spin, ← Matrix.mulVec_mulVec, dial_mv]
  rfl

theorem dial_jet : d.polarJet = diag2 (dial d) 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

variable [Screw.Theory]

theorem frame_spin {d : Screw K} (h : d.Mild) : Frame (spin d) :=
  (frame_dial (Screw.Theory.unwind_mild h)).mul .atlas

theorem cart_spin (p : KV 4) :
    cart (spin d) p = d.unwind.map (Atlas.chart p) := by
  rw [cart, polar_spin, Atlas.chart, Screw.Theory.zoom.map_polar]

theorem jac_spin (p : KV 4) :
    jac (spin d) p = d.unwind.jet (Atlas.chart p) * Atlas.chartJac p := by
  conv_rhs =>
    rw [Atlas.chart, Atlas.chartJac, ← mul_assoc, Screw.Theory.zoom.jet_polar, mul_assoc,
      dial_jet, Atlas.polarJac, diag2_mul, one_mul]
  rw [jac, polar_spin]
  rfl

theorem pull_spin (G : KV 4 → KMat 4 4) (p : KV 4) :
    (jac (spin d) p)ᵀ * G (cart (spin d) p) * jac (spin d) p =
      (Atlas.chartJac p)ᵀ * d.unwind.pull G (Atlas.chart p) * Atlas.chartJac p := by
  simp only [jac_spin, cart_spin, Screw.pull, Matrix.transpose_mul, mul_assoc]

end

end

/-! ## Weather -/

open AxK hiding polar

variable [Zoom]

/-- Discrete symmetries we will maintain. -/
@[expose] def Wraps (mz t z : K) : Prop :=
  IntK (t / (2 * K.pi)) ∧ IntK (mz * z / (2 * K.pi))

@[expose] def Lattice (mz : K) (i : Iso) : Prop :=
  ∃ t z, i = .az t z ∧ Wraps mz t z

@[expose] def Runs (mz : K) (G : KV 4 → KMat 4 4) : Prop :=
  ∀ i, Lattice mz i → ∀ x, G (i.pos x) = i.m * G x * i.mᵀ

@[expose] def motion (R : KMat 2 2) (φ : KV 2) : Iso :=
  .az ((R *ᵥ φ) 0) ((R *ᵥ φ) 1)

/-- Given a metric and a choice of translations to implement phase changes,
weather the metric. -/
@[expose] def weatherMetric (R : KMat 2 2) (G : KV 4 → KMat 4 4)
    (φ : KV 2) (x : KV 4) : KMat 4 4 :=
  let i := motion R φ
  i.mᵀ * G (i.pos x) * i.m

variable {mz : K} {i : Iso} {G : KV 4 → KMat 4 4}

theorem az_m (t z : K) : (Iso.az t z).m = rotM z := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem az_pos (t z : K) (x : KV 4) : (Iso.az t z).pos x = rot z (shiftT t x) := by
  rw [Iso.pos_az]
  apply ext4 <;> rfl

theorem motion_zero (R : KMat 2 2) : motion R 0 = .ident := by simp [motion]

theorem weather_zero (R : KMat 2 2) (G : KV 4 → KMat 4 4) :
    weatherMetric R G 0 = G := by funext x; simp [weatherMetric, motion_zero]

theorem Lattice.comm (hi : Lattice mz i) (R : KMat 2 2) (φ : KV 2) :
    i.trans (motion R φ) = (motion R φ).trans i := by
  obtain ⟨t,z,rfl,_⟩ := hi
  rw [motion, ← Iso.az_add, ← Iso.az_add, add_comm t, add_comm z]

theorem Lattice.symm (hi : Lattice mz i) : Lattice mz i.symm := by
  obtain ⟨t,z,rfl,h₁,h₂⟩ := hi
  exact ⟨_,_,Iso.symm_az .., by simpa [neg_div] using h₁.neg, by simpa [neg_div] using h₂.neg⟩

theorem Wraps.time {t : K} (h : IntK (t / (2 * K.pi))) : Wraps mz t 0 :=
  ⟨h, by simp⟩

theorem Wraps.angle {z : K} (h : IntK (mz * z / (2 * K.pi))) : Wraps mz 0 z :=
  ⟨by simp, h⟩

theorem Wraps.lattice {t z : K} (h : Wraps mz t z) : Lattice mz (.az t z) := ⟨_,_,rfl,h⟩

/-- Fundamental angle is high and nonzero when the multiplicity is large. -/
@[expose] def twist (mz : K) : K := (2 * K.pi) / mz

theorem twist_ne (hm : mz ≠ 0) : twist mz ≠ 0 :=
  div_ne_zero (mul_ne_zero (by norm_num) K.pi_pos.ne') hm

theorem twist_high (h : High 0 mz⁻¹) : High 0 (twist mz) := by
  simpa only [twist, div_eq_mul_inv, add_zero] using
    ((Price.ofNat 2).mul Shadows.pi_const.price).mul_high h

theorem wraps_twist (hm : mz ≠ 0) : Wraps mz 0 (twist mz) := by
  refine .angle ?_
  rw [twist, mul_div_cancel₀ _ hm,
    div_self (mul_ne_zero (by norm_num) K.pi_pos.ne')]
  exact .one

namespace Runs

theorem mk
    (ht : ∀ t, IntK (t / (2 * K.pi)) → ∀ x, G (shiftT t x) = G x)
    (hz : ∀ z, IntK (mz * z / (2 * K.pi)) → ∀ x,
      G (rot z x) = rotM z * G x * (rotM z)ᵀ) :
    Runs mz G := by
  rintro _ ⟨t,z,rfl,it,iz⟩ x
  rw [az_pos, hz z iz, ht t it, az_m]

theorem add {H : KV 4 → KMat 4 4} (hg : Runs mz G) (hh : Runs mz H) :
    Runs mz (fun x => G x + H x) := by
  intro i hi x
  beta_reduce
  rw [hg i hi, hh i hi, mul_add, add_mul]

theorem weather (h : Runs mz G) (R : KMat 2 2) (φ : KV 2) :
    Runs mz (weatherMetric R G φ) := by
  intro i hi x
  let j := motion R φ
  have e : j.m * i.mᵀ = i.mᵀ * j.m := congrArg Iso.m (hi.symm.comm R φ)
  have e' := congrArg Matrix.transpose e
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose] at e'
  change j.mᵀ * G (j.pos (i.pos x)) * j.m =
    i.m * (j.mᵀ * G (j.pos x) * j.m) * i.mᵀ
  rw [← Iso.pos_trans, show i.trans j = j.trans i from hi.comm .., Iso.pos_trans,
    h i hi, ← mul_assoc, ← mul_assoc, ← e']
  simp only [mul_assoc, e]

theorem time [AxK.Theory] (h : Runs mz G)
    {t : K} (ht : IntK (t / (2 * K.pi))) (x : KV 4) :
    G (shiftT t x) = G x := by
  simpa only [az_pos, az_m, rot_zero, rotM_zero, Matrix.transpose_one, mul_one, one_mul]
    using h _ ((Wraps.time ht).lattice) x

theorem axial [AxK.Theory] (h : Runs mz G)
    {z : K} (hz : IntK (mz * z / (2 * K.pi))) (x : KV 4) :
    G (rot z x) = rotM z * G x * (rotM z)ᵀ := by
  simpa only [az_pos, az_m, shiftT_zero] using h _ ((Wraps.angle hz).lattice) x

end Runs

theorem weather_symm (h : ∀ x, (G x).IsSymm) (R : KMat 2 2) (φ x) :
    (weatherMetric R G φ x).IsSymm := by
  simp only [Matrix.IsSymm, weatherMetric, Matrix.transpose_mul, Matrix.transpose_transpose,
    (h _).eq, mul_assoc]

variable {R : KMat 2 2} {w : ℝ} {p q : KV 2 × KV 4}

private theorem delta_motion (hr : Price 0 R) (hq : q ∈ disc w p) :
    High w (R *ᵥ q.1 - R *ᵥ p.1) := by
  rw [← Matrix.mulVec_sub]
  obtain ⟨r,h,h'⟩ := High.fst hq
  exact ⟨r,h, by simpa using hr.mulVec h'⟩

variable [AxK.Theory]

theorem motion_srad (R : KMat 2 2) (φ x) : srad ((motion R φ).pos x) = srad x := by
  rw [motion, az_pos, srad_rot, srad_shiftT]

theorem motion_hol (hr : Price 0 R) (p : KV 2 × KV 4) :
    Hol (fun q => (motion R q.1).pos q.2) (disc 0 p) := by
  simp only [motion, az_pos]
  have a := (Hol.const R).mulVecZ (Hol.id (U := disc 0 p)).fst
  exact (hol_rot _).comp ((a.apply 1).pair
    (hol_shiftT.comp ((a.apply 0).pair Hol.id.snd) (fun _ _ => trivial)))
      (fun _ h => ⟨(delta_motion hr h).apply 1, trivial⟩)

theorem motion_m_hol (hr : Price 0 R) (p : KV 2 × KV 4) :
    Hol (fun q => (motion R q.1).m) (disc 0 p) := by
  simp only [motion, az_m]
  exact (hol_rotM _).comp (((Hol.const R).mulVecZ Hol.id.fst).apply 1)
    (fun _ h => (delta_motion hr h).apply 1)

private theorem srad_of_disc (hp : Price 0 (srad p.2)) (hq : q ∈ disc 0 p) :
    Price 0 (srad q.2) := by
  simpa using (price_srad_sub (High.snd hq).price).add hp

private theorem motion_price (hr : Price 0 R) (hp : Price 0 (srad p.2)) (hq : q ∈ disc 0 p) :
    Price 0 ((motion R q.1).pos q.2 - (motion R p.1).pos p.2) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [motion, az_pos]
    change Price 0 (q.2 0 + (R *ᵥ q.1) 0 - (p.2 0 + (R *ᵥ p.1) 0))
    rw [add_sub_add_comm]
    exact ((High.snd hq).price.apply 0).add ((delta_motion hr hq).price.apply 0)
  · have a (x : KV 2 × KV 4) (h : Price 0 (srad x.2)) :
        Price 0 (ksp ((motion R x.1).pos x.2)) := price_srad_iff.mp (by rwa [motion_srad])
    exact ((a _ (srad_of_disc hp hq)).apply j).sub ((a _ hp).apply j)

theorem motion_lifts (R : KMat 2 2) :
    Lifts (fun q : KV 2 × KV 4 => (motion R q.1).pos q.2) := by
  simp only [motion, az_pos]
  have a : Lifts (fun q : KV 2 × KV 4 => R *ᵥ q.1) :=
    (LiftsOn.const _).mulVec LiftsOn.id.fst
  exact model_rot.lifts.comp ((a.apply 1).pair
    (model_shiftT.lifts.comp ((a.apply 0).pair LiftsOn.id.snd) (fun _ _ => trivial)))
    (fun _ _ => trivial)

theorem motion_m_lifts (R : KMat 2 2) : Lifts (fun φ => (motion R φ).m) := by
  simp only [motion, az_m]
  exact model_rotM.lifts.comp (((LiftsOn.const _).mulVec .id).apply 1) (fun _ _ => trivial)

variable [ArcTheory]

theorem motion_disc (hr : Price 0 R) (hp : Price 0 (srad p.2))
    (hw : 0 ≤ w) (hq : q ∈ disc w p) :
    (motion R q.1).pos q.2 ∈ disc w ((motion R p.1).pos p.2) := by
  show High w _
  simpa only [zero_add, sub_zero, sub_sub_sub_cancel_right] using
    ((motion_hol hr p).sub (.const _)).high_sub_disc (fun _ => motion_price hr hp)
      (High.mono hq hw) mem_disc_self hq

/-- Note that joint width at very large radius points is not automatic;
we use constancy there. -/
theorem uniform_weather (hr : Price 0 R) (hw : 0 ≤ w)
    (hg : UniformZ w G) {C : KMat 4 4} (h : ∀ x, ¬ Price 0 (srad x) → G x = C) :
    UniformZ w (Function.uncurry (weatherMetric R G)) where
  lifts := by
    have m : Lifts (fun p : KV 2 × KV 4 => (motion R p.1).m) :=
      (motion_m_lifts R).comp LiftsOn.id.fst (fun _ _ => trivial)
    have mt : Lifts (fun p : KV 2 × KV 4 => (motion R p.1).mᵀ) :=
      m.linear (Matrix.transposeLinearEquiv _ _ K K).toLinearMap
    exact (mt.matMul (hg.lifts.comp (motion_lifts _) (fun _ _ => trivial))).matMul m
  hol p := by
    have d : disc w p ⊆ disc 0 p := fun _ h => High.mono h hw
    have m := (motion_m_hol hr p).mono d
    have z : Hol (fun q => G ((motion R q.1).pos q.2)) (disc w p) := by
      by_cases hp : Price 0 (srad p.2)
      · exact (hg.hol _).comp ((motion_hol hr p).mono d) (fun _ => motion_disc hr hp hw)
      · refine (Hol.const C).congr (fun q hq => (h _ ?_).symm)
        rw [motion_srad]
        exact fun hy => hp (srad_of_disc hy (by rw [disc_eq (d hq)]; exact mem_disc_self))
    exact (m.transposeZ.matMulZ z).matMulZ m

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ward
