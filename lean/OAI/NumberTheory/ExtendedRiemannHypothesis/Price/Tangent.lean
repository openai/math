module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Defs
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Convex
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Movement
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Scale
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sum

/-!
# Cold price on residue tensors

See the paper at `r:residue`. Put integral tensors over an auxiliary ring R mapping to
the priced field. We take the positional tangent price at total collapse,
including on tensors reducing to zero: there the limit exists and equals bottom.
The folding rule then forces this limit to descend to residue tensors. Indeed,
adding the difference of two lifts can only decrease this limit (pass to the
limit in the soft fold bound). The price rules hold on residue tensors by
taking appropriate lifts.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor Filter Topology
open scoped Classical

variable {R K F : Type} [CommRing R] [Field K] [Field F]

structure Residue (R K F : Type) [CommRing R] [Field K] [Field F] where
  v : AbsoluteValue K ℝ
  p : PlanePrice v
  i : R →+* K
  j : R →+* F
  surj : Function.Surjective j
  integral (r : R) : v (i r) ≤ 1
  vanish (r : R) : v (i r) < 1 ↔ j r = 0

namespace Residue

variable (D : Residue R K F)
  {X Y : Type} [Finite X] [Finite Y] (L : Layout Plane X) (T : X → R)

/-! ## Rate, monotonicity, and tangent limit -/

lemma unit {r : R} (hr : D.j r ≠ 0) : D.v (D.i r) = 1 :=
  le_antisymm (D.integral r) (not_lt.mp ((D.vanish r).not.mpr hr))

/-- Bill per unit scale. -/
def rate (a : ℝ) :=
  scaleBot a⁻¹ (D.p.val (L.map (a • ·)) (D.i ∘ T))

lemma collapse : D.p.val (L.map (0 : Plane → Plane)) (D.i ∘ T) ≤ 0 := by
  change D.p.val (L.map (fun _ => 0)) _ ≤ _
  rw [L.map_const]
  exact D.p.val_pure_le_zero (Layout.at_atom _ _).pure (fun _ => D.integral _)

/-- Convexity makes the rate monotone since the collapsed bill is nonpositive. -/
lemma rate_mono : MonotoneOn (D.rate L T) (Set.Ioi 0) := by
  intro a ha b hb hab
  by_cases hT : D.i ∘ T = 0
  · simp [rate, hT]
  change 0 < a at ha
  change 0 < b at hb
  have h₁ : 0 ≤ 1 - a / b := sub_nonneg.mpr ((div_le_one hb).mpr hab)
  have h₂ := (D.p.convexOn_real L (D.i ∘ T)).2 (Set.mem_univ (0 : Plane → Plane))
    (Set.mem_univ (b • ·)) h₁ (div_nonneg ha.le hb.le) (sub_add_cancel ..)
  dsimp only at h₂
  rw [smul_zero, zero_add,
    show (a / b) • (b • ·) = (a • · : Plane → Plane) from funext fun _ => by
      rw [Pi.smul_apply, smul_smul, div_mul_cancel₀ a hb.ne'],
    smul_eq_mul, smul_eq_mul] at h₂
  have hc := D.collapse L T
  rw [D.p.val_eq_real _ hT, ← WithBot.coe_zero, WithBot.coe_le_coe] at hc
  rw [rate, rate, D.p.val_eq_real _ hT, D.p.val_eq_real _ hT,
      scaleBot_coe, scaleBot_coe, WithBot.coe_le_coe, inv_mul_le_iff₀ ha]
  exact h₂.trans ((add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos h₁ hc)).trans_eq
    (by rw [div_eq_mul_inv, mul_assoc]))

def tangent : WithBot ℝ :=
  sInf (D.rate L T '' Set.Ioi 0)

lemma tangent_le_rate {a : ℝ} (ha : 0 < a) : D.tangent L T ≤ D.rate L T a :=
  csInf_le ⟨⊥, fun _ _ => bot_le⟩ ⟨a,ha,rfl⟩

lemma tangent_le : D.tangent L T ≤ D.p.val L (D.i ∘ T) := by
  simpa only [rate, show ((1 : ℝ) • ·) = id (α := Plane) by ext; simp,
    Layout.map_id, inv_one, scaleBot_one] using D.tangent_le_rate L T zero_lt_one

lemma tendsto : Tendsto (D.rate L T) (𝓝[>] 0) (𝓝 (D.tangent L T)) := by
  apply tendsto_order.mpr
  constructor
  · exact fun r hr => eventually_mem_nhdsWithin.mono fun _ ha =>
      hr.trans_le (D.tangent_le_rate L T ha)
  · intro r hr
    unfold tangent at hr
    obtain ⟨_,⟨b,hb,rfl⟩,h⟩ :=
      (csInf_lt_iff ⟨⊥, fun _ _ => bot_le⟩ (Set.nonempty_Ioi.image _)).mp hr
    filter_upwards [Ioc_mem_nhdsGT (show 0 < b from hb)] with a ha
    exact (D.rate_mono L T ha.1 hb ha.2).trans_lt h

lemma tangent_nonneg (hT : D.j ∘ T ≠ 0) : 0 ≤ D.tangent L T := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hT
  apply ge_of_tendsto (D.tendsto L T)
  filter_upwards [self_mem_nhdsWithin] with a ha
  have h := D.p.entry_le_val (L.map (a • ·)) (D.i ∘ T) x
  rw [Function.comp_apply, D.unit hx, logBot_one] at h
  exact (scaleBot_zero _).symm.trans_le (scaleBot_mono (inv_pos.mpr ha).le h)

lemma tangent_eq_bot : D.tangent L T = ⊥ ↔ D.j ∘ T = 0 := by
  constructor
  · exact fun h => by_contradiction fun hT =>
      (WithBot.bot_lt_coe 0).not_ge ((D.tangent_nonneg L T hT).trans_eq h)
  intro hT
  cases he : D.tangent L T with
  | bot => rfl
  | coe r =>
    have hi : D.i ∘ T ≠ 0 := fun h => (WithBot.bot_lt_coe r).not_ge
      (he.symm.trans_le ((D.tangent_le L T).trans_eq (D.p.val_eq_bot.mpr h)))
    -- A finite lower bound on the rates rules out a negative collapsed price.
    let g (a : ℝ) := D.p.real (L.map (a • ·)) (D.i ∘ T)
    have hg : Continuous g := (D.p.continuous_real_map L _).comp (by fun_prop)
    have hl : 0 ≤ g 0 := by
      have hl : Tendsto (fun a => a * r) (𝓝[>] 0) (𝓝 0) := by
        simpa using (tendsto_nhdsWithin_of_tendsto_nhds
          (s := Set.Ioi 0) (continuous_id.tendsto (0 : ℝ))).mul_const r
      refine le_of_tendsto_of_tendsto hl ((hg.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with a ha
      have := D.tangent_le_rate L T ha
      rwa [he, rate, D.p.val_eq_real _ hi, scaleBot_coe, WithBot.coe_le_coe,
        le_inv_mul_iff₀ ha] at this
    have : Nonempty X := ⟨(Function.ne_iff.mp hi).choose⟩
    obtain ⟨x,hx⟩ := Finite.exists_max (D.v ∘ D.i ∘ T)
    have hc := WithBot.coe_le_coe.mpr hl
    simp only [g, zero_smul, Layout.map_const] at hc
    rw [← D.p.val_eq_real _ hi, D.p.val_atom _ _ x hx, WithBot.coe_zero, ← logBot_one,
        logBot_le_logBot zero_le_one (D.v.nonneg _)] at hc
    exact False.elim (((D.vanish _).mpr (congrFun hT x)).not_ge hc)

/-! ## Limit respects folding, hence factors through the residue map -/

variable {I : Type} [Fintype I]

lemma tangent_sum {s : Finset Plane} (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (T : I → X → R) :
    let rhs := soft (Flat.width s) (fun i => D.tangent L (T i))
    D.tangent L (∑ i, T i) ≤ rhs ∧
    (IsBlock s L (fun i => D.i ∘ T i) → D.tangent L (∑ i, T i) = rhs) := by
  have step : ∀ a : ℝ, 0 < a →
      let rhs := soft (Flat.width s) (fun i => D.rate L (T i) a)
      D.rate L (∑ i, T i) a ≤ rhs ∧
      (IsBlock s L (fun i => D.i ∘ T i) → D.rate L (∑ i, T i) a = rhs) := by
    intro a ha
    have haL : (L.map (a • ·)).supp ⊆ (s.image (a • ·) : Finset Plane) := by
      simpa using Set.image_mono (f := (a • ·)) hL
    have hi : (D.i ∘ ∑ i, T i) = ∑ i, D.i ∘ T i := by ext; simp
    dsimp only [rate]
    have haW : Flat.width s = a⁻¹ * Flat.width (s.image (a • ·)) := by
      rw [Flat.width_image_smul s ha.le, inv_mul_cancel_left₀ ha.ne']
    rw [haW, ← scaleBot_soft (inv_pos.mpr ha), hi]
    constructor
    · exact scaleBot_mono (inv_pos.mpr ha).le (D.p.val_sum_le_soft (hs.image _) haL _)
    · intro h
      apply congrArg
      refine D.p.direct (hs.image _) haL ?_
      intro z hz i j x y he
      obtain ⟨z,hz',rfl⟩ := Finset.mem_image.mp hz
      exact h z hz' i j x y (he z rfl)
  intro rhs
  have hr : Tendsto (fun a => soft (Flat.width s) (fun i => D.rate L (T i) a))
      (𝓝[>] 0) (𝓝 rhs) :=
    ((continuous_soft (D.p.width_nonneg s hs)).tendsto _).comp
      (tendsto_pi_nhds.mpr (fun i => D.tendsto L (T i)))
  constructor
  · refine le_of_tendsto_of_tendsto (D.tendsto L _) hr ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact (step a ha).1
  · intro h
    refine tendsto_nhds_unique_of_eventuallyEq (D.tendsto L _) hr ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact (step a ha).2 h

private lemma soft_pair_bot (w : ℝ) (f : Fin 2 → WithBot ℝ) (hf : f 1 = ⊥) :
    soft w f = f 0 := by
  by_cases hw : w = 0
  · rw [hw, soft_zero, show Finset.univ = ({0,1} : Finset (Fin 2)) by decide]
    simp [hf]
  apply scaleBot_injective (inv_ne_zero hw)
  apply expBot_injective
  simp [expBot_soft hw, Fin.sum_univ_two, hf]

variable {T} in
lemma tangent_congr {T' : X → R} (h : D.j ∘ T = D.j ∘ T') :
    D.tangent L T = D.tangent L T' := by
  have step {T T' : X → R} (h : D.j ∘ T = D.j ∘ T') : D.tangent L T ≤ D.tangent L T' := by
    have hs := Finset.insert_nonempty 0 L.finite_supp.toFinset
    have hbot : D.tangent L (T - T') = ⊥ := (D.tangent_eq_bot ..).mpr (by
      funext x
      rw [Function.comp_apply, Pi.sub_apply, map_sub]
      exact sub_eq_zero.mpr (congrFun h x))
    have hl := (D.tangent_sum L hs (by simp) ![T', T - T']).1
    rw [Fin.sum_univ_two, soft_pair_bot _ _ hbot] at hl
    simpa using hl
  exact le_antisymm (step h) (step h.symm)

lemma tangent_scale {a : ℝ} (ha : 0 < a) :
    D.tangent (L.map (a • ·)) T = scaleBot a (D.tangent L T) := by
  have hm : Tendsto (fun b => b * a) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (s := Set.Ioi 0) (continuous_id.tendsto (0 : ℝ))).mul_const a
    · filter_upwards [self_mem_nhdsWithin] with b hb
      exact mul_pos hb ha
  apply tendsto_nhds_unique_of_eventuallyEq (D.tendsto _ _)
    (((continuous_scaleBot ha).tendsto _).comp ((D.tendsto L T).comp hm))
  refine Eventually.of_forall fun b => ?_
  simp only [Function.comp_apply, rate, scaleBot_scaleBot, mul_inv_rev,
    mul_inv_cancel_left₀ ha.ne', ← Layout.map_comp, Function.comp_def, smul_smul]

/-! ## Cold price rules -/

def lift (x : F) := if x = 0 then 0 else (D.surj x).choose

@[simp] lemma j_lift (x : F) : D.j (D.lift x) = x := by
  unfold lift
  split
  · simp_all
  · exact (D.surj x).choose_spec

omit [Finite X] in
lemma lift_pure {f : X → F} (hf : L.Pure f) :
    ∃ g : X → R, L.Pure g ∧ D.j ∘ g = f := by
  obtain ⟨s,c,h,hat,hf⟩ := hf
  refine ⟨fun x => D.lift c * ∏ i ∈ s, D.lift (h i x),
    ⟨s, D.lift c, (fun i x => D.lift (h i x)), (fun i => (hat i).then_apply _), (fun _ => rfl)⟩,
    by ext; simp [hf]⟩

def val (f : X → F) := D.tangent L (D.lift ∘ f)

lemma val_of_lift {f : X → F} (h : D.j ∘ T = f) : D.val L f = D.tangent L T :=
  D.tangent_congr L (by ext; simp [← h])

lemma val_eq_bot {f : X → F} : D.val L f = ⊥ ↔ f = 0 := by
  simp [val, tangent_eq_bot, Function.comp_def]

lemma val_zero : D.val L 0 = ⊥ := D.val_eq_bot L |>.mpr rfl

lemma val_tmul (M : Layout Plane Y) (U V) :
    D.val (L.prod M) (tmul U V) = D.val L U + D.val M V := by
  rw [D.val_of_lift _ (tmul (D.lift ∘ U) (D.lift ∘ V)) (by ext; simp), val, val]
  apply tendsto_nhds_unique_of_eventuallyEq (D.tendsto _ _) ((D.tendsto L _).add (D.tendsto M _))
  refine Eventually.of_forall fun a => ?_
  have hi (T : X → R) (S : Y → R) : D.i ∘ tmul T S = tmul (D.i ∘ T) (D.i ∘ S) := by
    ext; simp
  simp only [rate, Layout.map_prod, hi, D.p.val_tmul, scaleBot_add]

lemma val_smul (c : F) (U) :
    D.val L (c • U) = logBot (trivAV F c) + D.val L U := by
  obtain rfl|hc := eq_or_ne c 0
  · simp [val_zero]
  rw [D.val_of_lift _ (D.lift c • (D.lift ∘ U)) (by ext; simp), trivAV_eq_one hc,
    logBot_one, zero_add, val]
  apply tendsto_nhds_unique_of_eventuallyEq (D.tendsto _ _) (D.tendsto _ _)
  refine Eventually.of_forall fun a => ?_
  have hi : D.i ∘ (D.lift c • (D.lift ∘ U)) = D.i (D.lift c) • (D.i ∘ (D.lift ∘ U)) := by
    ext; simp
  rw [rate, rate, hi, D.p.val_smul, D.unit (by simpa), logBot_one, zero_add]

lemma val_mono {X : Type} [Fintype X] {L : Layout Plane X} {M : Layout Plane Y} {U V}
    {f : X × Y → F} (hf : (L.prod M).Pure f)
    (h : ∀ y, V y = ∑ x, U x * f (x,y)) :
    D.val M V ≤ D.val L U := by
  obtain ⟨g,hg,rfl⟩ := D.lift_pure _ hf
  rw [D.val_of_lift _ (fun y => ∑ x, D.lift (U x) * g (x,y)) (by ext; simp [h]), val]
  apply le_of_tendsto_of_tendsto (D.tendsto _ _) (D.tendsto _ _)
  filter_upwards [self_mem_nhdsWithin] with a ha
  rw [rate, rate]
  have hp := (hg.map (a • ·)).hom D.i
  rw [Layout.map_prod] at hp
  exact scaleBot_mono (inv_pos.mpr ha).le (D.p.mono_kernel hp (fun _ => D.integral _) (by simp))

lemma val_direct {s : Finset Plane} {U : I → X → F}
    (hs : s.Nonempty) (hL : L.supp ⊆ s) (hU : IsBlock s L U) :
    D.val L (∑ i, U i) = soft (Flat.width s) (fun i => D.val L (U i)) := by
  rw [D.val_of_lift _ (∑ i, D.lift ∘ U i) (by ext; simp)]
  refine (D.tangent_sum L hs hL _).2 ?_
  intro z hz i j x y he hx hy
  refine hU z hz i j x y he (fun h => hx ?_) (fun h => hy ?_) <;> simp [h, lift]

def coldPrice : ColdPrice F where
  val L T := D.val L T
  ultra := trivAV_ultra F
  val_eq_bot := D.val_eq_bot _
  val_tmul L M T U := D.val_tmul L M T U
  val_smul L c T := D.val_smul L c T
  mono_kernel hf _ h := D.val_mono hf h
  width_nonneg := D.p.width_nonneg
  width_singleton := D.p.width_singleton
  direct hs hL hU := D.val_direct _ hs hL hU
  hom _ _ _ ha := D.tangent_scale _ _ ha

end Residue

/-- A cold price on the residue field, dominated on integral tensors by a given
thermal price on the valued field. More generally one may work with any ring
of integral elements giving a surjective residue map. -/
public theorem exists_residue {v : AbsoluteValue K ℝ} (p : PlanePrice v)
    (i : R →+* K) (j : R →+* F) (hj : Function.Surjective j)
    (hi : ∀ r, v (i r) ≤ 1) (h : ∀ r, v (i r) < 1 ↔ j r = 0) :
    ∃ J : ColdPrice F, ∀ {X : Type} [Finite X] (L : Layout Plane X) (T : X → R),
      J.val L (j ∘ T) ≤ p.val L (i ∘ T) := by
  let D : Residue R K F := ⟨v,p,i,j,hj,hi,h⟩
  exact ⟨D.coldPrice, fun L T => (D.val_of_lift L T rfl).trans_le (D.tangent_le L T)⟩

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
