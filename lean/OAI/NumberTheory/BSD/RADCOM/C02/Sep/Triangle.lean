module

public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Stack

/-!
# Exact triangle inequality for fully tagged concatenations

`gain x y` is ordinary volume increase on adding y as a tagged
branch to x (both center and transverse alphabets tagged).
Despite a strictly positive cost of duplicating a branch,
triangle inequality is exact. Proof: two equal row blocks,
charged by the direct sum formula at both ends. A row shear,
a letter fold, a column subtraction, then taking a face moves
from one direct sum to the other.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.HeckeWeil T
open scoped Classical

variable {A B E F G H : Type}
variable {x : QBox A E} {y : QBox A F} {z : QBox A G}

namespace QBox

def putL (E F : Type) : (E → ℚ) →ₗ[ℚ] (E ⊕ F → ℚ) where
  toFun v := Sum.elim v 0
  map_add' := by intros; ext (_|_) <;> simp
  map_smul' := by intros; ext (_|_) <;> simp

def putR (E F : Type) : (F → ℚ) →ₗ[ℚ] (E ⊕ F → ℚ) where
  toFun v := Sum.elim 0 v
  map_add' := by intros; ext (_|_) <;> simp
  map_smul' := by intros; ext (_|_) <;> simp

/-- Tagged switch. -/
@[instance_reducible] def tag (x : QBox A E) (y : QBox A F) :
    QBox A (E ⊕ F) :=
  (x.pass (putL E F)).concat (y.pass (putR E F))

lemma Has.like {u v s} (h : x.Has u s) (e : ∀ a i, v a i = u a i) : x.Has v s := by
  rw [funext (fun a => funext (e a))]; exact h

lemma concat_mono {x' y y' : QBox A E} (hx : x ≤ x') (hy : y ≤ y') :
    x.concat y ≤ x'.concat y' :=
  concat_le (hx.trans (le_concat_left ..)) (hy.trans (le_concat_right ..))

lemma tag_mono {x' : QBox A E} {y' : QBox A F} (hx : x ≤ x') (hy : y ≤ y') :
    x.tag y ≤ x'.tag y' :=
  concat_mono (pass_mono hx _) (pass_mono hy _)

lemma Full.tag [Finite A] (hx : x.Full) (y : QBox A F) : (x.tag y).Full := by
  let := Fintype.ofFinite A
  exact full_iff.mpr fun b hb => full_iff.mp hx b fun c i => hb (.inl c) (.inl i)

lemma Iso.tag {z : QBox B G} {w : QBox B H} {e i j}
    (hx : x.Iso z e i) (hy : y.Iso w e j) :
    (x.tag y).Iso (z.tag w) e (i.sumCongr j) := by
  obtain ⟨p,hps,hpc⟩ := hx
  obtain ⟨q,hqs,hqc⟩ := hy
  refine ⟨p.sumCongr q, Sum.rec hps hqs, ?_⟩
  rintro (c|c) a (k|k)
  · exact hpc c a k
  · rfl
  · rfl
  · exact hqc c a k

lemma iso_prod_flip (x : QBox A E) (w : QBox B G) :
    (x.prod w).Iso (w.prod x) (.prodComm ..) (.prodComm ..) :=
  ⟨.prodComm .., fun _ => add_comm .., fun _ _ _ => mul_comm ..⟩

lemma iso_tag_flip (x : QBox A E) (y : QBox A F) :
    (x.tag y).Iso (y.tag x) (.refl _) (.sumComm ..) :=
  ⟨.sumComm .., by rintro (_|_) <;> rfl, by rintro (_|_) _ (_|_) <;> rfl⟩

lemma iso_tag_prod (x : QBox A E) (y : QBox A F) (w : QBox B G) :
    ((x.tag y).prod w).Iso ((x.prod w).tag (y.prod w)) (.refl _) (.sumProdDistrib ..) := by
  refine ⟨.sumProdDistrib .., by rintro ⟨(_|_),_⟩ <;> rfl, ?_⟩
  rintro ⟨(_|_),_⟩ _ ⟨(_|_),_⟩ <;> first | rfl | exact zero_mul _

lemma iso_tag_shift (x : QBox A E) (y : QBox A F) (s : ℝ) :
    ((x.tag y).shift s).Iso ((x.shift s).tag (y.shift s)) (.refl _) (.refl _) :=
  ⟨.refl _, by rintro (_|_) <;> rfl, fun _ _ _ => rfl⟩

lemma iso_tag_mix (x : QBox A E) (y : QBox A F)
    (g : (A → ℚ) ≃ₗ[ℚ] (B → ℚ)) :
    ((x.tag y).mix g).Iso ((x.mix g).tag (y.mix g)) (.refl _) (.refl _) := by
  refine ⟨.refl _, fun _ => rfl, ?_⟩
  rintro (_|_) _ (_|_) <;> first | rfl | exact congrFun (map_zero g) _

lemma Has.sub {u v r} (hu : x.Has u r) (hv : x.Has v r) : x.Has (u - v) r := by
  obtain ⟨b,hb,h⟩ := hu
  obtain ⟨c,hc,h'⟩ := hv
  refine ⟨fun i => b i - c i, fun i hi => ?_, by simp [h,h',sub_mul, Finset.sum_sub_distrib]⟩
  by_cases he : b i = 0
  · apply hc; simpa [he] using hi
  · exact hb _ he

namespace Surgery

/-- Two direct sums. -/
private abbrev source (x : QBox A E) (y : QBox A F) (z : QBox A G) :=
  (x.tag y).plus (y.tag z)
private abbrev target (x : QBox A E) (y : QBox A F) (z : QBox A G) :=
  (x.tag z).plus y

/-- Before taking face, z still speaks to second row block. -/
private abbrev stage (x : QBox A E) (y : QBox A F) (z : QBox A G) :=
  let t := target x y z
  { t with col := fun c a =>
      t.col c (Sum.elim (Sum.elim (fun _ => a)
        (fun _ => Sum.inl (Sum.elim id id a))) (fun _ => a) c) }

private lemma stage_full [Finite A] (hx : x.Full) (hy : y.Full) :
    (stage x y z).Full := by
  let := Fintype.ofFinite A
  refine full_iff.mpr ?_
  rintro b hb (a|a)
  · refine full_iff.mp hx (b ∘ Sum.inl) (fun c i => ?_) a
    simpa [stage, target, plus] using! hb (.inl (.inl c)) (.inl (.inl i))
  · refine full_iff.mp hy (b ∘ Sum.inr) (fun c i => ?_) a
    simpa [stage, target, plus] using hb (.inr c) (.inr i)

private def shear (A : Type) : (A ⊕ A → ℚ) ≃ₗ[ℚ] (A ⊕ A → ℚ) where
  toFun v := Sum.elim (fun a => v (.inl a) + v (.inr a)) (fun a => v (.inr a))
  invFun v := Sum.elim (fun a => v (.inl a) - v (.inr a)) (fun a => v (.inr a))
  map_add' := by intros; ext (_|_) <;> simp; abel
  map_smul' := by intros; ext (_|_) <;> simp [mul_add]
  left_inv v := by ext (_|_) <;> simp
  right_inv v := by ext (_|_) <;> simp

private def fold (E F G : Type) :
    ((E ⊕ F) ⊕ (F ⊕ G) → ℚ) →ₗ[ℚ] ((E ⊕ G) ⊕ F → ℚ) where
  toFun v := Sum.elim
    (Sum.elim (fun i => v (.inl (.inl i))) (fun i => v (.inr (.inr i))))
    (fun i => v (.inl (.inr i)) + v (.inr (.inl i)))
  map_add' := by intros; ext ((_ | _)|_) <;> simp; abel
  map_smul' := by intros; ext ((_ | _)|_) <;> simp [mul_add]

private lemma obtain_stage :
    stage x y z ≤ ((source x y z).mix (shear A)).pass (fold E F G) := by
  let w := ((source x y z).mix (shear A)).pass (fold E F G)
  apply le_of_columns
  rintro ((c|c)|c)
  case' inl.inl => refine (w.column (.inl (.inl c))).like ?_
  case' inl.inr => refine (w.column (.inr (.inr c))).like ?_
  case' inr => refine ((w.column (.inr (.inl c))).sub (w.column (.inl (.inr c)))).like ?_
  all_goals
    rintro (_|_) ((_ | _)|_) <;>
      dsimp [w, source, stage, target, plus, tag, concat, pass, mix, fold, shear, putL, putR] <;>
      simp

private lemma w_triangle (f : Sep.Fare) [Law.VolRules] [Price.ScoreRules]
    [Finite A] [Nonempty A] [Finite E] [Finite F] [Finite G]
    (hx : x.Full) (hy : y.Full) : f.w (target x y z) ≤ f.w (source x y z) := by
  have hs : (source x y z).Full := (hx.tag y).plus (hy.tag z)
  rw [← f.w_mix hs (shear A)]
  refine le_trans ?_ (f.w_pass (stage_full hx hy) _ obtain_stage)
  refine f.w_face (stage_full hx hy) (Sum.elim (fun _ => 1) (fun _ => 0))
    (Sum.elim (fun _ => 1) (fun _ => 0)) ?_ ?_ ((hx.tag z).plus hy)
  · rintro (_|_) (_|_) i <;> simp [plus]
  · rintro ((_ | _)|_) (_|_) i <;> simp [plus]

end Surgery
end QBox

namespace Sep.Fare
open QBox
variable (f : Fare) [Finite A] [Finite E] [Finite F] [Finite G]

/-- Gain upon concatenation, fully tagged. -/
def gain (x : QBox A E) (y : QBox A F) : ℝ :=
  f.w (x.tag y) - f.w x

lemma gain_triangle [Price.ScoreRules] [WidthRules] [VolAPI] [Nonempty A]
    (hx : x.Full) (hy : y.Full) (z : QBox A G) :
    f.gain x z ≤ f.gain x y + f.gain y z := by
  have h := Surgery.w_triangle (z := z) f hx hy
  unfold Surgery.target Surgery.source at h
  rw [w_plus _ (hx.tag _) hy, w_plus _ (hx.tag _) (hy.tag _)] at h
  unfold gain
  linarith

variable [Law.VolRules] [Finite B] [Finite H]

lemma gain_iso {z : QBox B G} {w : QBox B H} {e i j}
    (hx : x.Iso z e i) (hy : y.Iso w e j) :
    f.gain x y = f.gain z w := by
  rw [gain, gain, f.w_iso (hx.tag hy), f.w_iso hx]

lemma gain_perm (x : QBox A E) (y : QBox A F) (e : A ≃ B) :
    f.gain (x.perm e) (y.perm e) = f.gain x y :=
  (f.gain_iso (x.iso_perm _) (y.iso_perm _)).symm

lemma w_tag_flip (x : QBox A E) (y : QBox A F) : f.w (x.tag y) = f.w (y.tag x) :=
  f.w_iso (x.iso_tag_flip _)

variable [Nonempty A]

lemma gain_prod [Nonempty B] {w : QBox B G} (hx : x.Full) (y : QBox A F) (hw : w.Full) :
    f.gain (x.prod w) (y.prod w) = f.gain x y := by
  rw [gain, gain, ← f.w_iso (x.iso_tag_prod ..), w_prod _ (hx.tag _) hw, w_prod _ hx hw]
  ring

lemma gain_shift (hx : x.Full) (y : QBox A F) (s : ℝ) :
    f.gain (x.shift s) (y.shift s) = f.gain x y := by
  rw [gain, gain, ← f.w_iso (x.iso_tag_shift ..), w_shift _ (hx.tag _), w_shift _ hx]
  ring

lemma gain_mix (hx : x.Full) (y : QBox A F) (g : (A → ℚ) ≃ₗ[ℚ] (A → ℚ)) :
    f.gain (x.mix g) (y.mix g) = f.gain x y := by
  rw [gain, gain, ← f.w_iso (x.iso_tag_mix ..), w_mix _ (hx.tag _), w_mix _ hx]

variable [Price.ScoreRules]

lemma gain_nonneg (hx : x.Full) (y : QBox A F) : 0 ≤ f.gain x y := by
  rw [gain, sub_nonneg]
  exact f.w_pass hx (.funLeft ℚ ℚ Sum.inl) (le_of_columns fun c =>
    ((x.tag y).pass _).column (.inl c))

lemma w_from_tag {w : QBox A G} (hw : w.Full)
    (p : (E → ℚ) →ₗ[ℚ] (G → ℚ)) (q : (F → ℚ) →ₗ[ℚ] (G → ℚ))
    (h : w ≤ (x.pass p).concat (y.pass q)) :
    f.w w ≤ f.w (x.tag y) := by
  let r : (E ⊕ F → ℚ) →ₗ[ℚ] (G → ℚ) :=
    p.comp (.funLeft ℚ ℚ Sum.inl) + q.comp (.funLeft ℚ ℚ Sum.inr)
  refine f.w_pass hw r (h.trans (le_of_columns fun c => ?_))
  refine (((x.tag y).pass r).column c).like ?_
  intro a i
  rcases c with c|c
  · change p (x.col c a) i = p (x.col c a) i + q 0 i
    simp
  · change q (y.col c a) i = p 0 i + q (y.col c a) i
    simp

lemma w_concat (hx : x.Full) (y : QBox A E) :
    f.w (x.concat y) ≤ f.w (x.tag y) :=
  f.w_from_tag (hx.concat y) .id .id le_rfl

lemma w_tag_pass {w : QBox A H} (hz : z.Full)
    (p : (E → ℚ) →ₗ[ℚ] (G → ℚ)) (q : (F → ℚ) →ₗ[ℚ] (H → ℚ))
    (hz' : z ≤ x.pass p) (hw' : w ≤ y.pass q) :
    f.w (z.tag w) ≤ f.w (x.tag y) :=
  f.w_from_tag (hz.tag w) ((putL G H).comp p) ((putR G H).comp q)
    (tag_mono hz' hw')

end Sep.Fare
end OAI.NumberTheory.BSD.RADCOM
