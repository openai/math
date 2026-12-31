module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.Estimates

/-!
# Rank identification

In tests of high slope, a single-place pin cut vanishing on slightly
shorter reductions is unique among clear cuts of its rank. Even *leaky*
candidates (and limits) are identified.

Use first at finite places. Use again at archimedean places after
alignment.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID

open ArithmeticIntersections Filter _root_.NumberField

variable {B : Base} {T : B.R.Bundle} {F : GField}
variable {w d : ℝ} {χ : Pin → T.Cut} {anchor : T.Cut → ℝ → Prop} {f : Filter (Lens T)}

def Bright (f : Filter (Lens T)) : Prop :=
  ∀ᶠ l in f, ∀ X ≤ l.K, T.d X ≤ ((-l.S.rank * rk X : ℝ) : EReal)

lemma mark_width (v : InfinitePlace F) (s δ : ℝ) :
    Pin.width (markHot v s δ) = Place.weight (.infinite v)*s+δ := by
  simp [markHot,Pin.width_stud,mul_comm]

structure Ghost (f : Filter (Lens T)) (w : ℝ) (F : GField) (v : Place F)
    (d : ℝ) (Y : T.Cut) : Prop where
  clear : T.Clear Y
  rank : rk Y = max (w - v.weight*d) 0
  van (s : ℝ) : 0 < s → s < d → ∀ᶠ l in f, l.beam (B.place F v) s Y = ⊥

variable [B.Regular] [f.NeBot] {Y : T.Cut} {v : Place F}

private lemma Ghost.conclude
    (h : Ghost f w F v d Y) (t : Tests w χ anchor 1 f) (bright : Bright f) (hd : 0 < d)
    (test : v.weight*d < w → ∀ s : ℝ, 0 < s → s < d →
      ∃ p, dot F v s ≤ p ∧ Pin.width p = v.weight*d ∧
        Dim f (B.place F v) s (χ p)) :
    χ (dot F v d) = Y := by
  have rank := t.wick.rank (dot F v d) (dot_nn hd.le)
  rw [dot_width] at rank
  symm
  refine eq_of_le_of_rk_ge ?_ (rank.trans h.rank.symm).le
  rcases le_or_gt w (v.weight*d) with ge|lt
  · have z : rk Y ≤ rk (⊥ : T.Cut) := by rw [Sb.rk_bot,h.rank]; exact max_le (by linarith) le_rfl
    rw [←eq_of_le_of_rk_ge bot_le z]; exact bot_le
  apply gap_nonpos.mp
  by_contra! bad
  let g := gap Y (χ (dot F v d))
  have pos : 0 < g := bad
  obtain ⟨s,hs,sd⟩ := exists_between
    (show max 0 (d-g/10/v.weight) < d from max_lt hd
      (sub_lt_self _ (div_pos (by positivity) v.weight_pos)))
  rw [max_lt_iff] at hs
  have loss : v.weight*d - v.weight*s < g/10 := by
    have c := (lt_div_iff₀ v.weight_pos).mp (show d-s < g/10/v.weight by linarith)
    linarith
  obtain ⟨p,le,pw,dim⟩ := test lt s hs.1 sd
  have nn : 0 ≤ dot F v s := dot_nn hs.1.le
  have pp := nn.trans le
  have ns : dot F v s ≤ dot F v d :=
    smul_le_smul_of_nonneg_right sd.le (Pin.stud_nonneg _ _)
  have half : 0 < g/10 := by positivity
  have short : gap Y (χ p) < g/2 := by
    obtain ⟨l,a,b,c,cheap,full,sl,van⟩ := ((dim _ half).and
      (t.positive.and ((t.small _ half).and
      ((t.cheap (w+g/10) (by linarith)).and
      ((t.gap pp (pw.trans_lt lt)).and (bright.and (h.van s hs.1 sd))))))).exists
    have cost := l.rank_sup_bound _ hs.1.le sl (t.wick.clean _ pp) h.clear full van
    rw [Base.Regular.weight] at cost
    have low : rk (χ p ⊔ Y) - l.S.rank ≤ w + g/10 - v.weight*s + g/10 := by
      apply le_of_mul_le_mul_left _ b
      linarith
    rw [gap_eq,sup_comm,t.wick.rank _ pp,pw,max_eq_left (by linarith)]
    linarith
  have a := (gap_anti_right (t.wick.anti nn le) Y).trans_lt short
  have b : gap (χ (dot F v s)) (χ (dot F v d)) < g/10 := by
    rw [gap_eq,sup_eq_left.mpr (t.wick.anti nn ns),rank,t.wick.rank _ nn,dot_width]
    have sl := mul_lt_mul_of_pos_left sd v.weight_pos
    rw [max_eq_left (by linarith),max_eq_left (by linarith)]
    linarith
  exact not_lt_of_ge (gap_triangle ..) ((add_lt_add a b).trans
    (show _ < g by linarith))

lemma Ghost.finite {v : FinPlace F} (h : Ghost f w F v.toPlace d Y)
    (t : Tests w χ anchor 1 f) (cold : Cold χ 1 f F 1) (bright : Bright f) (hd : 0 < d) :
    χ (dot F v.toPlace d) = Y := by
  apply h.conclude t bright hd
  intro _ s hs sd
  refine ⟨dot F v.toPlace d, smul_le_smul_of_nonneg_right sd.le (Pin.stud_nonneg _ _),
    dot_width .., fun e he => ?_⟩
  filter_upwards [cold v d s hs (by simpa), t.positive] with l z b
  rw [one_smul] at z
  rw [z,Arith.rk_sb_bot]
  exact (mul_pos he b).le

lemma Ghost.infinite {v : InfinitePlace F} (h : Ghost f w F (.infinite v) d Y)
    (t : Tests w χ anchor 1 f) (cold : Cold χ 1 f F 1) (bright : Bright f) (hd : 0 < d)
    (est : Estimates B) :
    χ (dot F (.infinite v) d) = Y := by
  apply h.conclude t bright hd
  intro lt s hs sd
  let δ := Place.weight (.infinite v)*(d-s)
  have pos := mul_pos (Place.weight_pos _) (sub_pos.mpr sd) (a := Place.weight (.infinite v))
  refine ⟨markHot v s δ, le_add_of_nonneg_right (smul_nonneg pos.le Pin.H_nonneg),
    by rw [mark_width]; unfold δ; ring, ?_⟩
  simpa only [one_smul, one_mul] using est t cold v s δ hs pos (by unfold δ; linarith)

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID
