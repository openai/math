module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Theater.TabTensor
import OAI.NumberTheory.Langlands.JensenMarks
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.Combinatorics.Langlands.GapSup

/-!
# Operating at a fixed set of traps

Before introducing the free auxiliary row, use positive surrogates
with the exact ambient row. They can be combined by pointwise LMS
operations.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

namespace Theater

open Combinatorics.Langlands Geometry.Langlands

open BLine Jensen MeasureTheory Set Filter

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {C : Ac.{0}} [Tensor C] [Rows C] {S : LMS C}
  {A B : Row C} {T : Theater K S}

section

variable {x y : S A} {z : S B} {c d : ℝ}

lemma Between.weaken (h : Between x c) (k : c ≤ d) : Between x d :=
  ⟨(shift_mono_right _ (neg_le_neg k)).trans h.1, h.2.trans (shift_mono_right _ k)⟩

lemma Between.act (h : Between x c) (i : A.Iso B) : Between (S.act i x) c := by
  simpa only [Between, S.act_shift, S.act_zero] using And.intro (S.act_mono i h.1) (S.act_mono i h.2)

lemma Between.sup (h : Between x c) (k : Between y d) : Between (x ⊔ y) (max c d) := by
  have h := h.weaken (le_max_left c d)
  exact ⟨h.1.trans le_sup_left, sup_le h.2 (k.weaken (le_max_right c d)).2⟩

lemma Between.mul (h : Between x c) (k : Between z d) : Between (S.mul x z) (c + d) := by
  simpa only [Between, S.shift_mul_shift, S.mul_zero_zero, neg_add] using
    And.intro (S.mul_mono h.1 k.1) (S.mul_mono h.2 k.2)

lemma Between.pad (h : Between x c) (D : Row C) : Between (S.mul x (0 : S D)) c := by
  simpa only [add_zero] using h.mul (z := (0 : S D)) (d := 0) (by simp [Between])

lemma Between.slide (h : Between x c) {s} (k : |s| ≤ d) :
    Between (shift x s) (c + d) := by
  have h' := And.intro (shift_mono_left s h.1) (shift_mono_left s h.2)
  simp only [shift_shift] at h'
  rw [abs_le] at k
  exact ⟨(shift_mono_right _ (show -(c + d) ≤ -c + s by linarith)).trans h'.1,
    h'.2.trans (shift_mono_right _ (by linarith))⟩

end

/-- Positive surrogate at a fixed set of traps `H`, center `x`, region `V`.
Error `ε` relative to family `u` and cash `c`. Bound `d`. -/
@[expose] def Token (T : Theater K S) (V : Set (BLine K)) (H : Set K) (x : K)
    (μ : Measure ℝ) (r e : S A) (u : K → S A) (c ε d : ℝ) : Prop :=
  ∃ f : K → S A, SignedOn S V (T.gens V) .pos f ∧
    (∀ z, pt z ∈ V → Between (f z) d) ∧
    (∀ z ∈ H, gap (f z) (u z) ≤ ε) ∧
    tab μ r e (f x) ≤ c + ε

variable {V V' : Set (BLine K)} {H : Set K} {x : K} {μ : Measure ℝ} {r e : S A} {u : K → S A}
  {c c' ε δ d d' : ℝ}

lemma Token.cut (h : T.Token V H x μ r e u c ε d) (tv : T.Valid) (s : V' ⊆ V) :
    T.Token V' H x μ r e u c ε d := by
  obtain ⟨_, p, b, t, k⟩ := h
  exact ⟨_, (p.mono s).of_le (tv.anti s), fun z hz => b z (s hz), t, k⟩

lemma Token.act (h : T.Token V H x μ r e u c ε d) (i : A.Iso B) :
    T.Token V H x μ (S.act i r) (S.act i e) (fun z => S.act i (u z)) c ε d := by
  obtain ⟨_, p, b, t, k⟩ := h
  exact ⟨_, p.act i, fun z hz => (b z hz).act i,
    fun z hz => (S.gap_act ..).trans_le (t z hz), (tab_act ..).trans_le k⟩

lemma Token.pad (h : T.Token V H x μ r e u c ε d) (D : Row C) :
    T.Token V H x μ (S.mul r (0 : S D)) (S.mul e 0) (fun z => S.mul (u z) 0) c ε d := by
  obtain ⟨_, p, b, t, k⟩ := h
  exact ⟨_, p.mul (.const 0), fun z hz => (b z hz).pad D,
    fun z hz => (S.gap_mul_left ..).trans_le (t z hz), (tab_pad ..).trans_le k⟩

lemma Token.slide [IsAlgClosed K] (h : T.Token V H x μ r e u c ε d) {a : K → ℝ}
    (ha : HarmOn V a) (b : ∀ z, pt z ∈ V → |a z| ≤ d') :
    T.Token V H x μ (shift r (a x)) (shift e (a x)) (fun z => shift (u z) (a z)) c ε (d + d') := by
  obtain ⟨_, p, bt, t, k⟩ := h
  exact ⟨_, p.shift ha, fun z hz => (bt z hz).slide (b z hz),
    fun z hz => (gap_shift_shift ..).trans_le (t z hz), (tab_shift ..).trans_le k⟩

section
variable [IsFiniteMeasure μ]

lemma Token.raise (h : T.Token V H x μ r e u c ε d) {s} (hs : r ≤ s) :
    T.Token V H x μ s e u c ε d := by
  obtain ⟨_, p, b, t, k⟩ := h
  exact ⟨_, p, b, t, (tab_reference μ hs ..).trans k⟩

lemma Token.sup (h : T.Token V H x μ r e u c ε d) {v f}
    (j : T.Token V H x μ r f v c' δ d') :
    T.Token V H x μ r (e ⊔ f) (fun z => u z ⊔ v z) (c + c') (ε + δ) (max d d') := by
  obtain ⟨_, p, b, t, k⟩ := h
  obtain ⟨_, p', b', t', k'⟩ := j
  exact ⟨_, p.sup p', fun z hz => (b z hz).sup (b' z hz),
    fun z hz => (gap_sup₂ ..).trans (add_le_add (t z hz) (t' z hz)),
    ((tab_sup ..).trans (add_le_add k k')).trans_eq (add_add_add_comm ..)⟩

lemma Token.tensor {s f : S B} {v}
    (h : T.Token V H x (μ ∗ displacement s f) r e u c ε d)
    (j : T.Token V H x (μ ∗ displacement r e) s f v c' δ d') (conv : S.Convolution) :
    T.Token V H x μ (S.mul r s) (S.mul e f) (fun z => S.mul (u z) (v z))
      (c + c') (ε + δ) (d + d') := by
  obtain ⟨_, p, b, t, k⟩ := h
  obtain ⟨g, p', b', t', k'⟩ := j
  refine ⟨_, p.mul p', fun z hz => (b z hz).mul (b' z hz), fun z hz => ?_,
    ((tab_tensor conv ..).trans (add_le_add k k')).trans_eq (add_add_add_comm ..)⟩
  refine (gap_triangle _ (S.mul (u z) (g z)) _).trans ?_
  rw [S.gap_mul_left, S.gap_mul_right]
  exact add_le_add (t z hz) (t' z hz)

end


/-- With auxiliary row `J`. -/
@[expose] def Badge (T : Theater K S) (V : Set (BLine K)) (H : Set K) (x : K)
    (μ : Measure ℝ) (r e : S A) (u : K → S A) (c ε d : ℝ) (J : Row C) : Prop :=
  T.Token V H x μ (S.mul r (0 : S J)) (S.mul e 0) (fun z => S.mul (u z) 0) c ε d

variable {I J : Row C}

lemma Badge.act (h : T.Badge V H x μ r e u c ε d I) (i : A.Iso B) (k : I.Iso J) :
    T.Badge V H x μ (S.act i r) (S.act i e) (fun z => S.act i (u z)) c ε d J := by
  simpa only [Badge, S.act_mul, S.act_zero] using Token.act h (i.mul k)

lemma Badge.expand (h : T.Badge V H x μ r e u c ε d I) (D : Row C) :
    T.Badge V H x μ r e u c ε d (I * D) := by
  simpa only [Badge, S.act_mulAssoc, S.mul_zero_zero] using
    (Token.pad h D).act (.mulAssoc ..)

lemma Badge.prepend (h : T.Badge V H x μ r e u c ε d I) (D : Row C) :
    T.Badge V H x μ r e u c ε d (D * I) := by
  simpa only [S.act_refl] using (h.expand D).act (.refl A) (.mulComm ..)

private lemma transpose (S : LMS C) (A I B J : Row C) :
    ∃ i : Row.Iso (A * I * (B * J)) (A * B * (I * J)),
      ∀ (r : S A) (s : S B), S.act i (S.mul (S.mul r 0) (S.mul s 0)) = S.mul (S.mul r s) 0 := by
  let k := (Row.Iso.mulComm I (B * J)).trans ((Row.Iso.mulAssoc B J I).trans
    ((Row.Iso.refl B).mul (.mulComm ..)))
  let m := (Row.Iso.mulAssoc A I (B * J)).trans ((Row.Iso.refl A).mul k)
  refine ⟨m.trans (Row.Iso.mulAssoc A B (I * J)).symm, fun r s => ?_⟩
  simp only [m, k, S.act_trans, S.act_mulAssoc, S.act_mul, S.act_refl,
    S.act_mulComm, S.mul_zero_zero, S.act_zero]
  rw [← S.act_mulAssoc, S.act_symm_act]

lemma displacement_pad (conv : S.Convolution) (r e : S A) (y : S B) :
    displacement (S.mul r y) (S.mul e y) = displacement r e := by
  rw [conv, displacement_self, S.mass, ENNReal.ofReal_one, one_smul, Measure.conv_dirac_zero]

variable [IsFiniteMeasure μ]

lemma Badge.sup (h : T.Badge V H x μ r e u c ε d I) {v f}
    (j : T.Badge V H x μ r f v c' δ d' J) :
    T.Badge V H x μ r (e ⊔ f) (fun z => u z ⊔ v z) (c + c') (ε + δ) (max d d') (I * J) := by
  simp only [Badge, S.mul_sup_left]
  exact Token.sup (h.expand J) (j.prepend I)

lemma Badge.tensor {s f : S B} {v}
    (h : T.Badge V H x (μ ∗ displacement s f) r e u c ε d I)
    (j : T.Badge V H x (μ ∗ displacement r e) s f v c' δ d' J) (conv : S.Convolution) :
    T.Badge V H x μ (S.mul r s) (S.mul e f) (fun z => S.mul (u z) (v z))
      (c + c') (ε + δ) (d + d') (I * J) := by
  rw [← displacement_pad conv s f (0 : S J)] at h
  rw [← displacement_pad conv r e (0 : S I)] at j
  obtain ⟨i, hi⟩ := transpose S A I B J
  simpa only [Badge, hi] using (Token.tensor h j conv).act i

end Theater

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
