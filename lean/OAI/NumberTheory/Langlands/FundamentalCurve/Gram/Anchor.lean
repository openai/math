module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Gram.Rotate
public import OAI.NumberTheory.Langlands.FundamentalCurve.Gram.Prune
import OAI.NumberTheory.Langlands.FundamentalCurve.Gram.Input.Rank

/-!
# Choosing a compact positive family of stamped bases and an anchor
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Gram

open Filter Set MeasureTheory

variable {A Z : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [One Z]

/-- Anchor depends only on the stamp (important since we don't assume
functoriality for the pull maps). -/
structure Anchor (q : Z → A) (d : ℕ) [NeZero d] (D : Data A) where
  laws : Laws q d D
  box : Set (Block d)
  compact : IsCompact box
  basis : ∀ v ∈ box, LinearIndependent ℝ v
  pos : 0 < D.law _ ((D.receipt (fun _ => q 1)) ⁻¹' (stamp '' box))
  sec : Table (Fin d) → Block d
  meas : Measurable sec
  mem : ∀ t, sec t ∈ box
  spec : ∀ t ∈ stamp '' box, stamp (sec t) = t

variable {q : Z → A} {d : ℕ} [NeZero d] {D : Data A}

theorem Input.anchor (sel : Selector) {a β : ℝ} {g T : Labels D}
    (h : Input q a β d D g T) :
    Nonempty (Anchor q d D) := by
  let S := {v : Block d | LinearIndependent ℝ v}
  have ho : IsOpen S := isOpen_setOfPred_linearIndependent
  have hc : IsSigmaCompact S := by
    let := ho.locallyCompactSpace
    exact isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  obtain ⟨B, hc, he⟩ := hc
  obtain ⟨n, hn⟩ : ∃ n, ∃ᶠ w in ae (D.law (Fin d)),
      D.receipt (fun _ => q 1) w ∈ stamp '' B n := by
    by_contra hh
    simp only [not_exists, not_frequently] at hh
    obtain ⟨w, ⟨v, hv, hi⟩, hw⟩ := (h.attained.and_eventually (ae_all_iff.mpr hh)).exists
    obtain ⟨n, hm⟩ := mem_iUnion.mp (show v ∈ ⋃ n, B n by rw [he]; exact hi)
    exact hw n ⟨v, hm, hv⟩
  obtain ⟨_, v, hv, _⟩ := hn.exists
  obtain ⟨s, hs, hm, he'⟩ := sel (hc n) ⟨v, hv⟩ continuous_stamp
  exact ⟨⟨h.toLaws, B n, hc n, fun _ hv => show _ ∈ S by rw [← he]; exact mem_iUnion.mpr ⟨_, hv⟩,
    pos_iff_ne_zero.mpr (frequently_ae_iff.mp hn), s, hs, hm, he'⟩⟩

namespace Anchor

variable (c : Anchor q d D)

def good : Set (D.W (Fin d)) :=
  D.receipt (fun _ => q 1) ⁻¹' (stamp '' c.box)

def ok : Set (D.W (Pair d)) :=
  D.pull .inl ⁻¹' c.good ∩ D.pull .inr ⁻¹' c.good

def center : D.W (Fin d) → Block d :=
  c.sec ∘ D.receipt (fun _ => q 1)

theorem compact_image : IsCompact (stamp '' c.box) :=
  c.compact.image continuous_stamp

theorem meas_good : MeasurableSet c.good :=
  c.compact_image.measurableSet.preimage (c.laws.meas_receipt (Test.const _ _ _))

theorem meas_ok : MeasurableSet c.ok :=
  (c.meas_good.preimage (c.laws.mp _).measurable).inter
    (c.meas_good.preimage (c.laws.mp _).measurable)

theorem meas_center : Measurable c.center :=
  c.meas.comp (c.laws.meas_receipt (Test.const _ _ _))

theorem center_basis (w) : LinearIndependent ℝ (c.center w) :=
  c.basis _ (c.mem _)

theorem center_stamp {w} (hw : w ∈ c.good) :
    stamp (c.center w) = D.receipt (fun _ => q 1) w :=
  c.spec _ hw

theorem pos_ok : 0 < D.law (Pair d) c.ok := by
  let e : Fin d ↪ Pair d := .inl
  let f : Fin d ↪ Pair d := .inr
  have hd : Disjoint (range e) (range f) := by
    rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, h⟩
    cases h
  let := c.laws.prob (Fin d)
  change 0 < D.law (Pair d)
    ((fun w => (D.pull e w, D.pull f w)) ⁻¹' (c.good ×ˢ c.good))
  rw [← Measure.map_apply ((c.laws.mp e).measurable.prodMk (c.laws.mp f).measurable)
    (c.meas_good.prod c.meas_good), c.laws.pair e f hd, Measure.prod_prod]
  exact pos_iff_ne_zero.mpr (mul_ne_zero c.pos.ne' c.pos.ne')

def Cert (v : Block d) : Prop := stamp v ∈ stamp '' c.box

theorem cert_iff {v : Block d} {w : D.W (Fin d)} (hv : stamp v = D.receipt (fun _ => q 1) w) :
    c.Cert v ↔ w ∈ c.good := by
  rw [Cert, hv]; rfl

theorem cert_basis {v} (h : c.Cert v) : LinearIndependent ℝ v := by
  obtain ⟨w, hw, e⟩ := h
  exact (independent_stamp e).mp (c.basis w hw)

/-- Rotation to anchor coordinates. -/
def gauge (v : Block d) : OrthoGroup d :=
  Classical.epsilon fun g => g ∘ v = c.sec (stamp v)

theorem gauge_center {v : Block d} {w : D.W (Fin d)}
    (hv : stamp v = D.receipt (fun _ => q 1) w) (hw : w ∈ c.good) :
    c.gauge v ∘ v = c.center w := by
  have e : stamp v = stamp (c.sec (stamp v)) := by
    rw [hv]; exact (c.center_stamp hw).symm
  calc
    _ = c.sec (stamp v) :=
      Classical.epsilon_spec (rotate e (c.basis _ (c.mem _)))
    _ = c.center w := by rw [hv]; rfl

/-! Joint probes and partner-normalized models -/

omit [One Z] in
def Ad (q : Z → A) (a : A) : Prop :=
  ∃ (r : ℝ) (z : Z), a = r • q z

omit [One Z] in
theorem ad (q : Z → A) (z : Z) : Ad q (q z) :=
  ⟨1, z, (one_smul _ _).symm⟩

def joint {E : Type} (a b : E) : Pair d → E :=
  Sum.elim (fun _ => a) (fun _ => b)

omit [NeZero d] in
theorem test {a} (ha : Ad q a) : Test q (joint (d := d) a (q 1)) :=
  Test.elim (fun _ => ha) (Test.const _ _ _)

/-- Cloud for first block, measured in partner coordinates. -/
def Model (w : D.W (Pair d)) (a : A) (x : Block d) : Prop :=
  stamp (Sum.elim x (c.center (D.pull .inr w))) =
    D.receipt (joint a (q 1)) w

theorem model_exists {a} (ha : Ad q a) :
    ∀ᵐ w ∂(D.law (Pair d)), w ∈ c.ok → ∃ x, c.Model w a x := by
  filter_upwards [c.laws.exists_cloud (test ha), c.laws.restrict .inr (test ha)]
    with w ⟨v, hv⟩ hr
  intro hw
  let g := c.gauge (v ∘ Sum.inr)
  use (g ∘ v) ∘ Sum.inl
  have he : g ∘ (v ∘ Sum.inr) = c.center (D.pull .inr w) := c.gauge_center (hr v hv) hw.2
  unfold Model
  have : Sum.elim ((g ∘ v) ∘ Sum.inl) (g ∘ (v ∘ Sum.inr)) = g ∘ v := by
    funext i; cases i <;> rfl
  rw [← he, this, stamp_rot, hv]

theorem model_stamp {a} (ha : Ad q a) :
    ∀ᵐ w ∂(D.law (Pair d)), ∀ x, c.Model w a x →
      stamp x = D.receipt (fun _ => a) (D.pull .inl w) := by
  filter_upwards [c.laws.restrict .inl (test ha)] with w h
  intro x hx
  let v := Sum.elim x (c.center (D.pull .inr w))
  have e := h v hx
  rw [show v ∘ (Function.Embedding.inl : Fin d ↪ Pair d) = x from rfl] at e
  exact e

theorem model_common (z) :
    ∀ᵐ w ∂(D.law (Pair d)), w ∈ c.ok → ∀ x, c.Model w (q z) x →
      stamp x = stamp (c.center (D.pull .inl w)) := by
  filter_upwards [c.model_stamp (ad q z),
    (c.laws.mp .inl).quasiMeasurePreserving.ae (c.laws.receipt_common z)] with _ h h'
  intro hw x hx
  rw [c.center_stamp hw.1, h x hx]
  exact h'

/-- Measurable orientation sending mark basis into partner coordinates. -/
theorem orientation (sel : Selector) (z) :
    ∃ g : D.W (Pair d) → OrthoGroup d, Measurable (proj ∘ g) ∧
      ∀ᵐ w ∂(D.law (Pair d)), w ∈ c.ok →
        c.Model w (q z) (g w ∘ c.center (D.pull .inl w)) := by
  obtain ⟨g, gm, hg⟩ := orient sel c.compact ⟨_, c.mem 0⟩
    (c.meas_center.comp (c.laws.mp .inl).measurable)
    (c.meas_center.comp (c.laws.mp .inr).measurable)
    (c.laws.meas_receipt (test (ad q z)))
  refine ⟨g, gm, ?_⟩
  filter_upwards [c.model_exists (ad q z), c.model_common z] with w hex he
  intro hw
  apply hg w (c.mem _) (c.mem _)
  obtain ⟨x, hx⟩ := hex hw
  have he := he hw x hx
  have hi := (independent_stamp he).mpr (c.center_basis _)
  obtain ⟨r, rfl⟩ := rotate he.symm hi
  exact ⟨r, hx⟩

/-- A label is thin if it is measurable with relatively compact range. -/
def Thin {W E : Type} [MeasurableSpace W] [TopologicalSpace E] [MeasurableSpace E]
    (X : W → E) : Prop :=
  Measurable X ∧ ∃ K, IsCompact K ∧ ∀ w, X w ∈ K

section

variable {W E : Type} [MeasurableSpace W]
  [TopologicalSpace E] [MeasurableSpace E]

theorem Thin.map [OpensMeasurableSpace E]
    {F : Type} [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F]
    {X : W → E} (h : Thin X) {f : E → F} (hf : Continuous f) :
    Thin (f ∘ X) := by
  obtain ⟨hm, K, hc, he⟩ := h
  exact ⟨hf.measurable.comp hm, _, hc.image hf, fun w => mem_image_of_mem _ (he w)⟩

theorem Thin.pi {I : Type}
    {X : I → W → E} (h : ∀ i, Thin (X i)) :
    Thin (fun w i => X i w) := by
  choose K hc he using fun i => (h i).2
  exact ⟨Measurable.of_eval (fun i => (h i).1), _,
    isCompact_univ_pi hc, fun w i _ => he i w⟩

end

theorem sample (sel : Selector) (z) :
    ∃ X : D.W (Pair d) → Block d, Thin X ∧
      ∀ᵐ w ∂(D.law (Pair d)), w ∈ c.ok → c.Model w (q z) (X w) := by
  obtain ⟨g, gm, hg⟩ := c.orientation sel z
  have ht : Thin (fun w => (proj (g w), c.center (D.pull .inl w))) :=
    ⟨gm.prodMk (c.meas_center.comp (c.laws.mp .inl).measurable), _,
      compact_proj.prod c.compact, fun w => ⟨mem_range_self _, c.mem _⟩⟩
  have hc : Continuous (fun x : (V d →L[ℝ] V d) × Block d => fun i => x.1 (x.2 i)) := by
    fun_prop
  exact ⟨_, ht.map hc, hg⟩

end Anchor

end OAI.NumberTheory.Langlands.FundamentalCurve.Gram
