module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.IndexRelay
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Album
import OAI.NumberTheory.Langlands.CopiesBill
import OAI.NumberTheory.Langlands.SeriesHeight
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reed.RealizationBasic

/-!
# Width bootstrap

At a level, one resonant pair, after fullness, supports all active
subfield-slot tests: pull the pairing along the amplification. Its
second slots at the level field also work for subfields (pulled-back
profiles), preserving the multiplier. Prices and spectrum follow.

Together with the affine upgrade this proves the width theorem.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

open First Mixed

-- compose & resonance pull proof adapted from
-- Toric.Deck.Scene
private noncomputable def compose {L N O : Type}
    [CompleteLattice L] [Ranked L] [CutOK L]
    [CompleteLattice N] [Ranked N] [CutOK N]
    [CompleteLattice O] [Ranked O] [CutOK O]
    (f : RankHom L N) (hf : 0 < f.scale)
    (D : ScorePair N O) : ScorePair L O where
  ratio := D.ratio * f.scale
  pos := mul_pos D.pos hf
  rel x y := D.rel (f.mapScore x) y
  const a := by rw [f.mapScore_constant]; exact D.const a
  shift_rel h t := by rw [f.mapScore_addConst]; exact h.shift t
  scale_rel h t := by rw [f.mapScore_scale]; exact h.scale t
  sup_rel h h' := by rw [f.mapScore_sup]; exact h.sup h'
  rank_gt h t := by rw [(h.gt t).rk,f.gt_mapScore,f.rk_apply,mul_assoc]
  bounded_left h := by
    obtain ⟨a,b,h₁,h₂⟩ := h.bounded.1
    exact ⟨a,b, (f.mapScore_le_mapScore_iff _ _ hf).mp (by rwa [f.mapScore_constant]),
      (f.mapScore_le_mapScore_iff _ _ hf).mp (by rwa [f.mapScore_constant])⟩

variable {o : OrdFrame} {T : PlaceTower}
  {n : ℕ} {F : GField} {m : o.Axes} {W : o.Width} {M : Machine o T}

section
variable {R : Arith}

private lemma full_down [LengthComplete R.G] {r w : ℝ} {K : GField} {x : Hub R}
    (h : (x.reed K).Full r w) (hc : x.Covers K) (hi : F ≤ K) :
    (x.reed F).Full r w := by
  have er (f) : rk (x.slot F f) = r * min w f.mass := by
    rw [← hc hi, ← refineSlot_mass hi f]
    exact h.slot_rank _
  have es (f g) : x.slot F (f ⊔ g) = x.slot F f ⊔ x.slot F g := by
    rw [← hc hi, ← hc hi f, ← hc hi g]
    exact h.slot_sup (refineSlot hi f) (refineSlot hi g)
  refine ⟨⟨⟨h.w_pos,h.rk_pos, fun _ _ => es _ _, ?_⟩, h.rank_top,
    h.index_rank,h.index_sup⟩,er,es⟩
  intro f _
  change rk (x.slot F f) = _
  rw [er, h.rank_top, ← mul_assoc, mul_div_cancel_right₀ _ h.w_pos.ne', mul_comm]

variable [R.Coherent] [R.Complete]
  {A : Palette R (T.K n)} {x : Hub R} {P : ScorePair (M.Slab (T.K n) m W) x.X.Cut}

/-- Restrict a relay to any subfield, preserving the multiplier. -/
lemma Relay.down (h : Relay (x.reed (T.K n)) P A)
    (hc : x.Covers (T.K n)) (hi : F ≤ T.K n) :
    ∃ D : ScorePair (M.Slab F m W) x.X.Cut,
      D.ratio * m.r F = P.ratio * m.r (T.K n) ∧ Relay (x.reed F) D A := by
  obtain ⟨album⟩ := h.medium.amp hi
  let rep := album.copy m W
  let f := (rep.map (M.ar n).gen).up
  have hf : 0 < f.scale := album.scale_pos
  let D := compose f hf P
  have ratio : D.ratio = P.ratio * f.scale := rfl
  have card : D.ratio * m.r F = P.ratio * m.r (T.K n) := by
    rw [ratio,mul_assoc,mul_comm f.scale,Series.scale,OrdFrame.Axes.r,OrdFrame.Axes.r,
      mul_assoc,← Nat.cast_mul,album.card]
  have amp {u v} (h : D.cut u v) : P.cut (f u) v := by
    obtain ⟨_,_,r,rfl,rfl⟩ := h
    exact ⟨_,_,r,RankHom.gt_mapScore ..,rfl⟩
  refine ⟨D,card,h.medium,h.mp,h.wp,h.neutral,⟨?_,?_⟩,card.symm ▸ full_down h.full hc hi,
    album.sync hc h.sync (fun _ _ => id)⟩
  · intro u v huv
    obtain ⟨hne,q⟩ := h.resonant.costs (amp huv)
    have eq : (M.ar n).d _ (f u) = (f.scale : EReal) * (M.ar n).d _ u := by
      rw [rep.d_up (M.ar n), Series.scale,EReal.nsmul_eq_mul]
      norm_cast
    rw [eq] at hne q
    rw [ratio,q,EReal.coe_mul,mul_assoc]
    exact ⟨fun z => hne (by rw [z,EReal.mul_bot_of_pos (EReal.coe_pos.mpr hf)]),rfl⟩
  · intro v s y u z hs nn r
    have map := f.mapScore_mono nn
    rw [RankHom.mapScore_zero] at map
    rw [h.resonant.bills v hs map (amp r),rep.bill_up (M.ar n) v hs.bounded.1,
      ratio,Series.scale,mul_assoc]

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

open Price Mixed Arith

variable {o : OrdFrame} {T : PlaceTower}
  {F : GField} {m : o.Axes} {W : o.Width} {M : Machine o T} {B : Base} [B.R.Full]

lemma Machine.Supplied.relay (hs : M.Supplied B) (h : M.Medium) (F : GField)
    (hm : 0 < m.ρ) (hw : 0 < W.w) :
    ∃ (n : ℕ) (Y : B.R.Bundle) (E : Reed F Y.Cut)
      (D : ScorePair (M.Slab F m W) Y.Cut),
      F ≤ T.K n ∧ Relay E D (B.pal (T.K n)) := by
  obtain ⟨n,hi⟩ := T.cofinal F
  obtain ⟨Y,E,P,h⟩ := (hs n m W hm hw).relay h hm hw
  rw [← Hub.reed_ofReed Y E] at h
  obtain ⟨D,_,hd⟩ := h.down (Hub.covers_ofReed Y E) hi
  exact ⟨n, _, _, D, hi, hd⟩

variable [B.Regular] [FirstTests] [PricingTheory] [Win.RoomAPI] [HaveCanSpec]
  [HaveTiltTrick] [HaveGroupingKit]

lemma Machine.Supplied.spectrum (hs : M.Supplied B) (h : M.Full) (F : GField) :
    IsSpectrum (ramPrimes F) (frobLaw F) := by
  have hw : 0 < (o.width 1).w := by rw [OrdFrame.width_w zero_le_one]; exact one_pos
  obtain ⟨_,_,_,_,hi,r⟩ := hs.relay h.toMedium F (m := o.stdAxes) one_pos hw
  have : B.R.Ambient := ambient
  exact (r.active h hi).spectrum (standardGood _) r.full.toValid.r_pos hw

variable [ArchPriceTheory]

lemma Machine.Supplied.invoiced (hs : M.Supplied B) (h : M.Full) : M.Invoiced where
  spectrum := hs.spectrum h
  arch F := ArchPriceTheory.formula _ (hs.spectrum h F)
  height F m W f hf hw := by
    rcases m.nonneg.eq_or_lt with hz | hm
    · exact h.toSlots.height_zero hf hz.symm
    obtain ⟨_,_,_,_,hi,r⟩ := hs.relay h.toMedium F hm (f.mass_nonneg.trans_lt hw)
    exact r.height_eq h hi _ hf hw
  full _ _ _ _ := h.toSlots.full_height

theorem width_theory_of [ScoutTheory] : WidthTheory where
  upgrade h hp hs :=
    let hf := hs.upgrade h hp
    ⟨hf, hs.invoiced hf⟩
  works {_ T _ B} _ _ {n _ _ x P} hf hm hw hn hr hc he hs := by
    have r : Relay (x.reed (T.K n)) P (B.pal (T.K n)) :=
      ⟨hf.toMedium,hm,hw,hn,hr,he,hs⟩
    apply r.works hc hf
    intro F hi
    obtain ⟨_,eq,r'⟩ := r.down hc hi
    rw [← eq]
    exact r'.active hf hi

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
