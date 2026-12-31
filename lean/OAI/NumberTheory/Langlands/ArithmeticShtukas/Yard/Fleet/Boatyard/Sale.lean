module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Fleet.Boatyard.Hatch
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bidder
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Loss
public import OAI.NumberTheory.Langlands.LengthRanked

/-!
# Local sale

Bidding for synchronized payments after a through-arrow
comparison. Pay only the directed gap of the high cuts.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Fleet.Boatyard
open LatticeModifications Coat PIT
open scoped Ac

variable {B : Bench} {p : Lamp B} {X Y Z : B.N} {r : B.S.Region}

def Cheap (p : Lamp B) (u : Coin B Y) (c : ℝ) : Prop :=
  ∃ (X E : B.N) (t : Mor X (Y ⊗ₒ E)),
    TurnedVia u t ∧ p.unit * p.cost.deficit t ≤ c

lemma Cheap.mono {u : Coin B Y} {c d : ℝ} (h : Cheap p u c) (le : c ≤ d) :
    Cheap p u d := by
  obtain ⟨_,_,_,t,f⟩ := h
  exact ⟨_,_,_,t,f.trans le⟩

private lemma loose (p : Lamp B) {T : p.C} (U V : Sb T) :
    p.gap U V ≤ p.factor * gap U V := by
  rw [p.gap_def, Lamp.ν, U.gap_eq_rk, Length.rk, Mor.range_seq, U.range_incl]
  exact mul_le_mul_of_nonneg_left ((len p.C).epic_le (Sb.proj_epic _)) p.pos.le

/-- `bid_lead`, noting a sharper loss. -/
private lemma bid_tight (a : Furnished p) (hr : B.S.Bank r)
    {f : B.Arr X Y} {d : B.Arr Z Y}
    (hf : B.s.Supports r f) (hd : B.s.Supports r d) :
    ∃ (u : Coin B X) (t : Coin B Z),
      B.s.Supports r u ∧ B.s.Supports r t ∧
      p.eye.map (u ≫ₐ f) = p.eye.map (t ≫ₐ d) ∧
      Cheap p u (p.gap (p.eye.map f).range (p.eye.map d).range) := by
  have k : Drawer r (p.eye.map d).range := ⟨_,_,hd,rfl⟩
  obtain ⟨w,h,l,g⟩ := bid a hr free_top le_top (k.pull hr a.rich hf)
  obtain ⟨-,ht,-,s⟩ := h
  rw [← Mor.push_le_iff, ← Mor.range_seq, ← p.eye.map_seq] at g
  obtain ⟨t,v,e⟩ := Drawer.factor hr a.rich (s.seq hf) hd g
  rw [← p.eye.map_seq] at e
  refine ⟨_,t,s,v,e.symm,_,_,_,ht,?_⟩
  rw [← p.gap_gc, Mor.push_top] at l
  rw [← a.toGood.ν_deficit, ← l, ← w.coker_top a.toGood]
  exact le_rfl

variable {R : Graded B.N Grade} (c : Coat R)

abbrev viewHigh (p : Lamp B) {g} (n : B.Arr (Deck c g) Y) :=
  (p.eye.map n).push (c.plate p.eye (tUnit _) g).q.hi

structure Sold (p : Lamp B) (r : B.S.Region)
    {g h} (n : B.Arr (Deck c g) Y) (d : B.Arr (Deck c h) Y)
    (u : Pay c g) (v : Pay c h) : Prop where
  buy : B.s.Supports r u.coin
  sell : B.s.Supports r v.coin
  note : B.s.Supports r u.note
  synch : p.eye.map (u.note ≫ₐ n) = p.eye.map (v.note ≫ₐ d)
  cheap : Cheap p u.coin (p.factor * gap (viewHigh c p n) (viewHigh c p d))

lemma sale (a : Furnished p) (hr : B.S.Bank r)
    {g h} {n : B.Arr (Deck c g) Y} {d : B.Arr (Deck c h) Y}
    (hn : B.s.Supports r n) (hd : B.s.Supports r d) :
    ∃ u v, Sold c p r n d u v := by
  have he := B.s.supports_passive r (enter c g)
  have hh := B.s.supports_passive r (upper c h)
  obtain ⟨u,t,s,v,e,h⟩ := bid_tight a hr (he.seq hn) (hh.seq hd)
  refine ⟨board c _ u, issue c _ t, s, v.seq (B.s.supports_passive ..), s.seq he, ?_, h.mono ?_⟩
  · simp only [board, issue, Mor.seq_assoc]
    exact e
  · rw [p.eye.map_seq, p.eye.map_seq, Mor.range_seq, Mor.range_seq, upper_range]
    exact (p.gap_mono (Mor.push_mono _ (enter_range ..)) _).trans (loose ..)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Fleet.Boatyard
