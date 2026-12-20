module
public import OAI.NumberTheory.EllipticRank.Ambient.Marina.Sounding
public import OAI.NumberTheory.RankCircuits.Flow.Rank

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Casting

open OAI.NumberTheory.RankCircuits

open NumberField WPrism DeskTheory DeskTheory.Proof Wind ANG
open Flow (Test Deck)

namespace Scenery
variable {z : Scenery} {T I : Type}

variable {s : z.Stops T} {w : ℝ} {c d : z.StageDoor}
  {x : c.Ω → T → z.Tape I} {y : d.Ω → T → z.Tape I}

lemma scanTime_nonneg (z : Scenery) : 0 ≤ z.scanTime :=
  mul_nonneg (mul_nonneg (by norm_num) z.depth_fit.1) (by positivity)

lemma taper_nonneg (s : z.Stops T) (I : Type) : 0 ≤ z.taper s I :=
  mul_nonneg (finsum_nonneg (fun _ => MeasureTheory.measureReal_nonneg)) (by positivity)

variable [Fintype T] [Finite I] [Laws z.theater.P]

open Real

/-- Entropy of independent sum still controlled, using Hue capacity. -/
lemma overlap (hw : 0 ≤ w)
    (hx : z.Focus s w c x) (hy : z.Focus s w d y) :
    (Deck.mk c 0 x + Deck.mk d 0 y).ent ≤ (w+3)*z.taper s I := by
  rw [Deck.add_mk,Deck.ent_mk]
  let f (j : T) (a : (c.prod d).Ω) := x a.1 j + y a.2 j
  refine (subadd ..).trans ?_
  rw [mul_comm, taper,stopMass,finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype,
    mul_assoc, Finset.sum_mul]
  refine Finset.sum_le_sum (fun j _ => ?_)
  change (c.prod d).ent (f j) ≤ _
  have glow : Hue z.chart (rigSt (c.prod d)) (s j) (f j) :=
    (hue_prod ..).mpr <|
      ((hue_fst _ _ _ (fun a => x a j)).mpr (hx.paint j)).add
        ((hue_snd _ _ _ (fun a => y a j)).mpr (hy.paint j))
  rw [Kit.ent_eq]
  refine glow.capacity.trans (mul_le_mul_of_nonneg_left ?_ MeasureTheory.measureReal_nonneg)
  rw [show w + 3 = (w+1)+2 by ring]
  refine Square.Tin.log_card_le (by positivity) Subtype.val_injective ?_
  rintro ⟨_,a,rfl⟩ i
  change |((x a.1 j i + y a.2 j i : ℤ) : ℝ)| ≤ _
  rw [Int.cast_add,exp_add]
  apply (abs_add_le ..).trans
  exact (add_le_add (hx.box a.1 j i) (hy.box a.2 j i)).trans
    (by nlinarith [exp_pos w,add_one_le_exp 1])

variable {p : Nat.Primes} (A : z.Port p) (X : A.Land I) (v : FinEmb z.K p)

lemma klaxon_rank :
    (Deck.mk c 0 x).rank (some ⟨p,v⟩) (z.klaxon A X v z.scanTime id) =
      z.alarmFee A X v c x := by
  rw [Deck.rank_mk,klaxon_pull]
  rfl

/-- Compare scanner prices for two focused signals,
paying a capacity deficit of the reference. -/
lemma compare_fee (hw : 0 ≤ w)
    (hx : z.Focus s w c x) (hy : z.Focus s w d y) :
    z.alarmFee A X v c x ≤ z.alarmFee A X v d y +
      z.scanTime * ((w+3)*z.taper s I - d.ent y) := by
  rw [← klaxon_rank,← klaxon_rank]
  have fx : (Deck.mk c 0 x).FullAt 0 := ⟨c,x,hx.inj,rfl⟩
  have fy : (Deck.mk d 0 y).FullAt 0 := ⟨d,y,hy.inj,rfl⟩
  refine (Deck.dpi' (F:=z.theater.P.flow) (t:=z.klaxon A X v z.scanTime id)
    (some ⟨p,v⟩) fy fx.startsGE
    (z.klaxon_additive (T := T) A X v z.scanTime (AddMonoidHom.id _))
    z.scanTime_nonneg (by rw [zero_add]; exact z.klaxon_bounded (T := T) A X v _ id)).trans ?_
  rw [Deck.ent_mk]
  exact add_le_add le_rfl <| mul_le_mul_of_nonneg_left
    (sub_le_sub (overlap hw hy hx) le_rfl) z.scanTime_nonneg

end Scenery

end OAI.NumberTheory.EllipticRank.Casting
