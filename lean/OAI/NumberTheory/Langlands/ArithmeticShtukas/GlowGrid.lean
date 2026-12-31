module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

/-!
Brightness of a family presenting a common score. Uniform approximation
by finite staircase lamps.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

variable {Z X : Type*} [Lattice X] [Ranked X] [BT X]

def shade (o x : X) (l a : ℝ) := (shift o l ⊔ x) ⊓ shift o a

/-- Hypotheses on the family of scores and strips. -/
structure GlowGrid (o : X) (P : (Z → X) → Prop) (q : Z → X) (u : ℝ → ℝ)
    (g : ℝ → ℝ → ℝ → Z → X) : Prop extends Tint o P where
  tail (t z z') (ht : 0 ≤ t) : tail₂ o (q z) t = tail₂ o (q z') t
  nonneg (t) : 0 ≤ u t
  anti : Antitone u
  has (l a i : ℝ) : l ≤ a → P (g l a i)
  stripRk (z) {l a : ℝ} (h : l ≤ a) (i) : rk (g l a i z) = rk (BT.shift o l) + (a-l) * u i
  below (z) {l a} (h : l ≤ a) : g l a a z ≤ shade o (q z) l a
  above (z) {l a} (h : l ≤ a) : shade o (q z) l a ≤ g l a l z
  clip (z) {l a b} (h : l ≤ a) (k : a ≤ b) (i) :
    g l b i z ⊓ BT.shift o a = g l a i z
  reverse (z) {l a} (h : l ≤ a) : Antitone (fun i => g l a i z)

namespace GlowGrid

variable {o : X} {P : (Z → X) → Prop} {q : Z → X} {u : ℝ → ℝ} {g : ℝ → ℝ → ℝ → Z → X} (h : GlowGrid o P q u g) {l a b δ : ℝ}

private lemma shade_rk (o x : X) (hla : l ≤ a) :
    rk (shade o x l a) = rk (shift o l) + gap x (shift o l) - gap x (shift o a) := by
  have k := rk_sup_add_rk_inf (shift o l ⊔ x) (shift o a)
  rw [sup_right_comm, sup_eq_right.mpr (shift_mono le_rfl hla)] at k
  rw [shade, gap_eq, gap_eq, sup_comm x, sup_comm x]
  linarith

include h

private lemma rk_shade_le (z : Z) (hla : l ≤ a) (hab : a ≤ b) :
    rk (shade o (q z) l b) ≤ rk (shade o (q z) l a) + (b-a)*u a := by
  have k := rk_mono (h.above z hab)
  rw [h.stripRk z hab, shade_rk _ _ hab] at k
  rw [shade_rk _ _ (hla.trans hab), shade_rk _ _ hla]
  linarith

private def Ready (_h : GlowGrid o P q u g) (l δ a : ℝ) : Prop :=
  ∃ f, P f ∧ (∀ z z', rk (f z) = rk (f z')) ∧
    ∀ z, (shift o l ≤ f z ∧ g l a a z ≤ f z ∧ f z ≤ shade o (q z) l a) ∧
      rk (shade o (q z) l a) ≤ rk (f z) + δ*(u l-u a)

private lemma next (hla : l ≤ a) (hab : a ≤ b) (k : b-a ≤ δ)
    (r : h.Ready l δ a) : h.Ready l δ b := by
  obtain ⟨f,p,e,fq⟩ := r
  have hlb := hla.trans hab
  have cost (z) : rk (f z ⊔ g l b b z) = rk (f z) + (b-a)*u b := by
    have lo : g l a b z ≤ f z := (h.reverse z hla hab).trans (fq z).1.2.1
    have hi := (fq z).1.2.2.trans inf_le_right
    have meet : f z ⊓ g l b b z = g l a b z := by
      rw [← h.clip z hla hab] at lo ⊢
      exact le_antisymm (le_inf inf_le_right (inf_le_left.trans hi)) (le_inf lo inf_le_left)
    have := rk_sup_add_rk_inf (f z) (g l b b z)
    rw [meet,h.stripRk z hla,h.stripRk z hlb] at this
    linarith
  have price z w : rk (f z ⊔ g l b b z) = rk (f w ⊔ g l b b w) := by rw [cost,cost,e z w]
  refine ⟨_,h.join p (h.has _ _ _ hlb) price,price,fun z => ⟨⟨(fq z).1.1.trans le_sup_left,
    le_sup_right,sup_le ((fq z).1.2.2.trans
      (inf_le_inf le_rfl (shift_mono le_rfl hab))) (h.below z hlb)⟩,?_⟩⟩
  simp only [cost]
  linarith [h.rk_shade_le z hla hab,(fq z).2,
    mul_le_mul_of_nonneg_right k (sub_nonneg.mpr (h.anti hab))]

private lemma ready (hb : l ≤ b) (hd : 0 < δ) : h.Ready l δ b := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-l)/δ)
  replace hn := ((div_lt_iff₀ hd).mp hn).le
  induction n generalizing b with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,sub_nonpos] at hn
    obtain rfl := le_antisymm hb hn
    refine ⟨_,h.toTint.shift h.base l,fun _ _ => rfl,fun z => ?_⟩
    have := h.below z (l := l) le_rfl
    simpa [shade] using this
  | succ n ih =>
    simp only [Nat.cast_succ,add_mul,one_mul] at hn
    let a := max l (b-δ)
    have hla : l ≤ a := le_max_left ..
    exact h.next hla (max_le hb (sub_le_self _ hd.le))
      (by linarith [show b-δ ≤ a from le_max_right ..])
      (ih hla (sub_le_iff_le_add.mpr (max_le
        (le_add_of_nonneg_left (by positivity)) (by linarith))))

open Filter

lemma shines : Shines P q := by
  intro ε he
  rcases isEmpty_or_nonempty Z with hem|ne
  · exact ⟨_,h.base,fun z => isEmptyElim z⟩
  obtain ⟨z⟩ := ne
  obtain ⟨t,ht,small⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((tendsto_tail₂ o (q z)).eventually (gt_mem_nhds (half_pos he)))).exists
  have hlt : -t ≤ t := by linarith
  let C := 2*(t+t)*(u (-t)-u t)
  have hC : 0 ≤ C := mul_nonneg (by positivity) (sub_nonneg.mpr (h.anti hlt))
  let δ := (ε/2)^2 / (1+C)
  have hd : 0 < δ := by unfold δ; positivity
  have hdc : δ*C ≤ (ε/2)^2 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hd.le).trans
      (div_mul_cancel₀ _ (by positivity : (1+C) ≠ 0)).le
  obtain ⟨f,p,_,fq⟩ := h.ready hlt hd
  refine ⟨_,p,fun w => ?_⟩
  let x := shade o (q w) (-t) t
  refine (d₂_triangle _ x _).trans ((add_le_add ?_ ?_).trans (add_halves ε).le)
  · obtain ⟨⟨hx,_,hle⟩,hr⟩ := fq w
    change f w ≤ x at hle
    have lo : f w ≤ shift x (t+t) :=
      hle.trans ((shift_zero x).symm.le.trans (shift_mono le_rfl (by positivity)))
    have hi : x ≤ shift (f w) (t+t) := by
      refine le_trans ?_ (shift_mono hx le_rfl)
      rw [shift_shift, show -t + (t+t) = t by ring]
      exact inf_le_right
    apply le_of_sq_le_sq _ (half_pos he).le
    refine (d₂_sq_le_tail₂ (f w) x (add_nonneg ht.le ht.le)).trans (le_trans ?_ hdc)
    rw [tail₂_eq_zero.mpr ⟨lo,hi⟩, rdist, gap_eq, gap_eq,
      sup_eq_left.mpr hle,sup_eq_right.mpr hle]
    simp only [zero_pow (by decide : 2 ≠ 0), sub_self, zero_add]
    rw [show δ*C = 2*(t+t)*(δ*(u (-t)-u t)) by unfold C; ring]
    exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr hr) (by positivity)
  · have : x = chop o (q w) t := by
      unfold x shade chop
      rw [sup_inf_assoc_of_le _ (shift_mono le_rfl hlt), sup_comm]
    rw [this,d₂_chop_self _ _ ht.le,h.tail t w z ht.le]
    exact small.le

end GlowGrid
end OAI.NumberTheory.Langlands.ArithmeticShtukas
