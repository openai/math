module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Authentic
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Draw

/-!
# Support facts for the experiment API

Camera existence, no integrability caveat to the law, and all
readings from mixed calculations still obtained if using just one
representative per low cut.
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct

open NumberTheory.Langlands

open Filter _root_.MeasureTheory FundamentalCurve
open scoped _root_.Topology

theorem Camera.exists_eq (s₀ : ℝ) : ∃ c : Camera, c.s = s₀ := by
  refine ⟨{
    s := s₀
    U := UFrame.omega
    V := UFrame.omega
    W := UFrame.omega
    center := UFrame.omega_le_atTop
    band := fun j =>
      { lo := s₀
        hi := s₀ + aperture j
        lt := lt_add_of_pos_right _ (aperture_pos _)
        offsets := Set.Icc s₀ (s₀ + aperture j)
        sub := Set.Subset.rfl
        full := Set.Ioo_subset_Icc_self }
    lo := tendsto_const_nhds
    hi := ?_
    thin := UFrame.omega_le_atTop }, rfl⟩
  have t : Tendsto aperture atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num) (by norm_num)
  simpa only [add_zero] using (t.const_add s₀).mono_left UFrame.omega_le_atTop

theorem Traces.integrable {B : Base} {c : Camera}
    {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    {law : Measure Ω} [IsProbabilityMeasure law]
    (t : Traces B c law) {f : Ω → ℝ} {a} (h : t.reads f a) :
    Integrable f law ∧ ∀ i, Integrable (a i) (c.draw B i) := by
  obtain ⟨K, hk, hm⟩ := t.compact h
  obtain ⟨b, hb⟩ := hk.exists_bound_of_continuousOn (f := id) continuousOn_id
  exact ⟨(t.continuous h).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
    fun i => Integrable.of_bound (t.measurable h i) b (.of_forall fun x => hb _ (hm i x))⟩

namespace MixedTerm

variable {B : Base} [B.R.NeutralTensor] {U : UFrame ℕ} {N : Negative B U}

/-- Replace the low representative at every leaf with a given choice. -/
def rewriteLow (b : ∀ {X}, N.L.pred X → ℕ → B.R.wires.pred X)
    (hb : ∀ {X} (y : N.L.pred X), N.Rep y (b y)) : {X : B.R.N} → MixedTerm N X → MixedTerm N X
  | _, .atom (.high x) => .atom (.high x)
  | _, .atom (.low y _ _) => .atom (.low y (b y) (hb y))
  | _, .top => .top
  | _, .bot => .bot
  | _, .meet x y => .meet (rewriteLow b hb x) (rewriteLow b hb y)
  | _, .join x y => .join (rewriteLow b hb x) (rewriteLow b hb y)
  | _, .map f x => .map f (rewriteLow b hb x)
  | _, .pre f y => .pre f (rewriteLow b hb y)
  | _, .cyl Y x => .cyl Y (rewriteLow b hb x)

theorem rewriteLow_eval
    (b : ∀ {X}, N.L.pred X → ℕ → B.R.wires.pred X) (hb : ∀ {X} (y : N.L.pred X), N.Rep y (b y))
    {X} (t : MixedTerm N X)
    {J} (l : B.R.wires.Emb J) (r : N.L.Emb J) :
    (rewriteLow b hb t).eval l r = t.eval l r := by
  unfold eval
  induction t with
  | atom a => cases a <;> simp only [rewriteLow, run, MixedAtom.eval]
  | _ => simp only [rewriteLow, run, *]

end MixedTerm

end OAI.ArithmeticGeometry.Langlands.Viaduct
