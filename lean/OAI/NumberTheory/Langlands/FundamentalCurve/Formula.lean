module

public import OAI.NumberTheory.Langlands.FundamentalCurve.OrdersCurve
public import OAI.NumberTheory.Langlands.FundamentalCurve.PatternLaws

/-!
# The diagonal pullback formula

Extract a linear map from graph profiles to unary profiles, using the restrictions
of continuous nonnegative patterns and the contact integral.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ground

open _root_.MeasureTheory TimeGroup HeckeLFunctions
open scoped CompactlySupported ENNReal

variable {G : Ground} {x y : G.Z} {U : Set G.Z}

def traceFn (x y : G.Z) (p : CcOn U) (χ : G.Pt) : ℝ :=
  scale x * ∫ d, p.val (x * d / y) ∂G.contact χ


variable [G.Places] [G.IntersectionRules] (hx : x / y ∉ U)
include hx

omit [G.Places] [G.IntersectionRules] in
private lemma nonincidence (s : CompactsOn U) (p : CcOn U) :
    x / y ∉ (Pattern.bulge s.val p.val).carrier :=
  fun h => hx (Set.union_subset s.2 p.2 h)

open Filter in
private lemma trace_pos {p : CcOn U} (hp : 0 ≤ p) (s : CompactsOn U) :
    (∀ χ, Integrable (fun d => p.val (x * d / y)) (G.contact χ)) ∧
    ∃ c, G.Restriction x y (.bulge s.val p.val) c ∧
      Continuous c.height ∧ traceFn x y p = c.height := by
  have hx' := nonincidence hx s p
  obtain ⟨c, hc⟩ := IntersectionRules.restrict hx'
  have he χ := hc.height χ
  simp only [D, Pattern.bulge_of_nonneg _ (show 0 ≤ p.val from hp)] at he
  have hm χ : AEStronglyMeasurable (fun d => p.val (x * d / y)) (G.contact χ) :=
    (p.val.continuous.comp (by fun_prop)).aestronglyMeasurable
  have hn χ : 0 ≤ᵐ[G.contact χ] (fun d => p.val (x * d / y)) :=
    Eventually.of_forall fun _ => hp _
  constructor
  · intro χ
    refine ⟨hm χ, (hasFiniteIntegral_iff_ofReal (hn χ)).mpr (lt_top_iff_ne_top.mpr ?_)⟩
    intro heq
    specialize he χ
    rw [heq, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (scale_pos x)).ne'] at he
    exact ENNReal.ofReal_ne_top he
  · refine ⟨c, hc, IntersectionRules.continuous hx' hc (Pattern.continuous_bulge ..), ?_⟩

    funext χ
    rw [traceFn, integral_eq_lintegral_of_nonneg_ae (hn χ) (hm χ)]
    simpa only [ENNReal.toReal_ofReal (scale_pos x).le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (c.nonneg _)] using congrArg ENNReal.toReal (he χ).symm

variable [T2Space G.Pt]

private lemma trace_good (p : CcOn U) :
    (∀ χ, Integrable (fun d => p.val (x * d / y)) (G.contact χ)) ∧
      Continuous (traceFn x y p) ∧ HasCompactSupport (traceFn x y p) := by
  obtain ⟨a, b, ha, hb, rfl⟩ : ∃ a b, 0 ≤ a ∧ 0 ≤ b ∧ p = a - b :=
    ⟨_, _, posPart_nonneg p, negPart_nonneg p, (posPart_sub_negPart p).symm⟩
  obtain ⟨ia, ca, -, ca', ea⟩ := trace_pos hx ha ⊥
  obtain ⟨ib, cb, -, cb', eb⟩ := trace_pos hx hb ⊥
  have he : traceFn x y (a - b) = ca.height - cb.height := by
    rw [← ea, ← eb]
    funext χ
    rw [Pi.sub_apply, traceFn, traceFn, traceFn, ← mul_sub, ← integral_sub (ia χ) (ib χ)]
    rfl
  have hc (c : Pattern G.Pt) : HasCompactSupport c.height :=
    .of_support_subset_isCompact c.isCompact c.support_subset
  rw [he]
  exact ⟨fun χ => (ia χ).sub (ib χ), ca'.sub cb', (hc ca).sub (hc cb)⟩

/-- Pull a graph profile across transverse incidence with a pair of labels. -/
lemma diagonal :
    ∃ φ : CcOn U →ₗ[ℝ] CcOn (Set.univ : Set G.Pt), Monotone φ ∧
    (∀ p, ⇑(φ p).val = traceFn x y p) ∧
    ∀ s, ∃ t, ∀ p, 0 ≤ p → ccSupportOn p ≤ s →
      ccSupportOn (φ p) ≤ t ∧
      G.Restriction x y (.bulge s.val p.val) (.bulge t.val (φ p).val) := by
  have hi (p : CcOn U) := (trace_good hx p).1
  let φ : CcOn U →ₗ[ℝ] CcOn (Set.univ : Set G.Pt) := {
    toFun p := ccFull G.Pt ⟨⟨_, (trace_good hx p).2.1⟩, (trace_good hx p).2.2⟩
    map_add' p q := by
      ext χ
      change traceFn _ _ (p + q) χ = traceFn _ _ p χ + traceFn _ _ q χ
      rw [traceFn, traceFn, traceFn, ← mul_add, ← integral_add (hi p χ) (hi q χ)]
      rfl
    map_smul' r p := by
      ext χ
      change traceFn _ _ (r • p) χ = r * traceFn _ _ p χ
      rw [traceFn, traceFn, mul_left_comm r, ← integral_const_mul r]
      rfl
  }
  refine ⟨φ, ?_, fun _ => rfl, ?_⟩

  · intro p q hp χ
    exact mul_le_mul_of_nonneg_left (integral_mono (hi p χ) (hi q χ) (fun _ => hp _))
      (scale_pos x).le
  · intro s
    have hx' : x / y ∉ (Pattern.baseOn s.val).carrier := fun h => hx (s.2 h)
    obtain ⟨c, hc⟩ := IntersectionRules.restrict hx'
    refine ⟨⟨c.foot, Set.subset_univ _⟩, ?_⟩
    intro p hp hs
    obtain ⟨-, d, hd, -, he⟩ := trace_pos hx hp s
    change ⇑(φ p).val = d.height at he
    have hc' : d.carrier = c.carrier := by
      rw [hc.carrier, hd.carrier, (Pattern.profile_bulge (f := p.val) hs).carrier]
      rfl
    have hs' : tsupport (φ p).val ⊆ c.carrier := by
      rw [he, ← hc']
      exact d.tsupport_subset
    have he' : Pattern.bulge c.foot (φ p).val = d := by
      refine Pattern.ext' ?_ (fun χ => ?_)
      · rw [Pattern.carrier_bulge, hc']
        exact Set.union_eq_self_of_subset_right hs'
      · rw [Pattern.bulge_apply, he, max_eq_left (d.nonneg _)]
    exact ⟨hs', he'.symm ▸ hd⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Ground

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.Twist

open HeckeLFunctions

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Composition of twists. -/
def thenTwist (t : Twist X Y) (u : Twist Y Z) : Twist X Z where
  base := t.base.trans u.base
  factor x := t.factor x * u.factor (t.base x)
  pos _ := mul_pos (t.pos _) (u.pos _)
  continuous := t.continuous.mul (u.continuous.comp t.base.continuous)

lemma twist_then (t : Twist X Y) (u : Twist Y Z) (b : Pattern Z) :
    b.twist (thenTwist t u) = (b.twist u).twist t :=
  Pattern.ext' rfl (fun _ => mul_assoc ..)

variable (d : Twist X Y) {U : Set Y} {V : Set X}

/-- Pull a profile across a change of coordinates. -/
lemma exists_map (h : d.base ⁻¹' U ⊆ V) :
    ∃ φ : CcOn U →ₗ[ℝ] CcOn V, Monotone φ ∧
      (∀ p x, (φ p).val x = d.factor x * p.val (d.base x)) ∧
      ∀ s, ∃ t, ∀ p, 0 ≤ p → ccSupportOn p ≤ s →
        ccSupportOn (φ p) ≤ t ∧
        (Pattern.bulge s.val p.val).twist d = Pattern.bulge t.val (φ p).val := by
  let f (p : CcOn U) x := d.factor x * p.val (d.base x)

  have hs (p : CcOn U) : tsupport (f p) = d.base ⁻¹' tsupport p.val := by
    rw [tsupport, tsupport, d.base.preimage_closure]
    congr 1
    ext
    simp [f, (d.pos _).ne']
  have hc (p : CcOn U) : Continuous (f p) :=
    d.continuous.mul (p.val.continuous.comp d.base.continuous)
  have hk (p : CcOn U) : HasCompactSupport (f p) := by
    change IsCompact (tsupport _)
    rw [hs]
    exact d.base.isCompact_preimage.mpr p.val.hasCompactSupport
  have hv (p : CcOn U) : tsupport (f p) ⊆ V := by
    rw [hs]
    exact (Set.preimage_mono (ccon_tsupport p)).trans h
  let φ : CcOn U →ₗ[ℝ] CcOn V := {
    toFun p := ⟨⟨⟨f p, hc p⟩, hk p⟩, hv p⟩
    map_add' p q := by ext; exact mul_add ..
    map_smul' r p := by ext; exact mul_left_comm ..
  }
  have hm : Monotone φ := fun _ _ he x =>
    mul_le_mul_of_nonneg_left (he _) (d.pos x).le
  refine ⟨φ, hm, fun _ _ => rfl, fun s => ?_⟩
  refine ⟨⟨⟨_, d.base.isCompact_preimage.mpr s.val.isCompact⟩,
    (Set.preimage_mono s.2).trans h⟩, fun p hp hs' => ?_⟩
  constructor
  · change tsupport (f p) ⊆ _
    rw [hs]
    exact Set.preimage_mono hs'
  · refine Pattern.ext' ?_ (fun x => ?_)

    · rw [carrier_twist, carrier_bulge, carrier_bulge, Set.preimage_union, ← hs]
      rfl
    · have hp' : 0 ≤ φ p := (map_zero φ).symm.trans_le (hm hp)
      rw [twist_apply, bulge_of_nonneg _ (show 0 ≤ p.val from hp),
        bulge_of_nonneg _ (show 0 ≤ (φ p).val from hp')]
      rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.Twist
