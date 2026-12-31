module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Motion
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.PaySlot
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SharpBudget
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.EmitterBasic

/-! Forward and inverse radial motion on the slots. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith Toric Shutter
open scoped Ac

variable {B : Base} {L : ℝ} {G : Type} {Y : Yard B L} [Full B.R]
variable [Fintype G] {s : Shirt Y G} {ι : Type} [Fintype ι]

namespace Shirt

/-- A radial family transporting packets, with budget. -/
structure Pump (s : Shirt Y G) {w u}
    (f : (I : Box L) → Mor (Y.bolt.S I w).gen (Y.bolt.S I u).gen)
    (D : Box L → B.R.Twist) : Prop where
  pkt (I i P x) : (f I).push (Y.pkt 1 I w i P x) = Y.pkt 1 I u i P x
  good I : (f I).Sends (s.active I w) (s.active I u)
  nat {I K} : K ≤ I → Y.bolt.resG I K w ≫ₐ f I = f K ≫ₐ Y.bolt.resG I K u
  bud I : (Y.bolt.S I w).Budget (Y.bolt.S I u) (f I) (D I)
  mono : Monotone D

variable (d : s.Valid) (p : Nat.Primes) {w u : ℝ}

abbrev erase (s : Shirt Y G) (p I u w) :=
  pinch (s.active I w) (s.active I u) (Y.bolt.radSG p I u w)

include d

lemma Valid.down (l : u ≤ w) :
    s.Pump (fun I => Y.bolt.radSG p I u w)
      (fun I => (B.prime p).twist (-I.lowerDepth p (w-u))) where
  pkt _ _ _ _ := Y.laws.rad _ _ _ _ _ _ l
  good _ := d.radial _ _ l
  nat k := (Y.valid 1).res_radSG p k l

  bud I := ((B.prime p).vanishesTo_iff_budget _ _ _ (quiet ..)).mp
    ((Y.valid 1).lower p I l)
  mono _ _ k := (B.prime p).twist_mono (neg_le_neg (lower_depth p k _))

abbrev undo (Y : Yard B L) (p I) {u w : ℝ} (l : u ≤ w) :=
  ((Y.valid 1).radSG_iso p I l).iso.inv

lemma Valid.up [ETape.DepthAPI] (l : u ≤ w) :
    s.Pump (fun I => undo Y p I l)
      (fun I => (B.prime p).twist (I.upperDepth p (w-u))) where
  pkt I i P x := by
    let r := ((Y.valid 1).radSG_iso p I l).iso
    rw [←(d.down p l).pkt, ←Mor.seq_push]
    change (r.hom ≫ₐ r.inv).push _ = _
    simp
  good I := by
    let r := ((Y.valid 1).radSG_iso p I l).iso
    have k : r.hom.push (s.active I w) = s.active I u := by
      apply eq_of_le_of_rk_ge (Mor.sends_iff_push.mp (d.radial p I l))
      have e : rk (r.hom.push (s.active I w)) = rk (s.active I w) :=
        (len _).sb_push_monic r.hom_isIso.monic _
      exact (d.rank _ _).le.trans (((d.rank _ _).symm.trans e.symm).le)
    change r.inv.Sends _ _
    rw [Mor.sends_iff_push,←k,←Mor.seq_push]
    simp
  nat {I K} k := by
    let r := ((Y.valid 1).radSG_iso p I l).iso
    let t := ((Y.valid 1).radSG_iso p K l).iso
    change _ ≫ₐ r.inv = t.inv ≫ₐ _
    apply r.hom_isIso.monic.cancel.mp

    have h : Y.bolt.resG I K w ≫ₐ r.hom = t.hom ≫ₐ _ := (d.down p l).nat k
    rw [Mor.seq_assoc,r.inv_hom,Mor.seq_assoc,h, ←Mor.seq_assoc,t.inv_hom]
    simp
  bud I := ((B.prime p).capturesLoss_iff_budget _ _ _ _ (muffled _ _ (sub_nonneg.mpr l))).mp
    ((Y.valid 1).depthLaws.capture p I l)
  mono _ _ k := (B.prime p).twist_mono (upper_depth p k (sub_nonneg.mpr l))


variable {f : (I : Box L) → Mor (Y.bolt.S I w).gen (Y.bolt.S I u).gen} {D}

lemma Pump.plain (m : s.Pump f D) (I) :
    (d.clean I w).Budget (d.clean I u)
      (pinch (s.active I w) (s.active I u) (f I)) (D I) := by
  apply (budget_sub (d.rational I u) ..).mpr
  rw [pinch_incl (m.good I)]
  have a : (d.clean I w).Integral _ (s.active I w).incl :=
    ⟨_,(d.rational I w).subbundle_map⟩
  simpa using! a.budget.seq (m.bud I)

variable {b : Bobbin s ι}

lemma Pump.woven (h : b.Good) (m : s.Pump f D) (I) :
    (b.fabric d I w).Budget (b.fabric d I u)
      (pinch (s.active I w) (s.active I u) (f I)) (D I) := by
  refine h.test d (fun U j T t => h.make d ?_)
  obtain ⟨K,l,g,E,r,e,c,o⟩ := t
  refine ⟨K,l,g ≫ₐ f K,E,?_,?_,?_,?_⟩
  · rw [Mor.range_seq]
    exact ((f K).push_mono r).trans (Mor.sends_iff_push.mp (m.good K))
  · rw [Mor.seq_assoc,pinch_incl (m.good I), ←Mor.seq_assoc,e,Mor.seq_assoc,m.nat l,Mor.seq_assoc]

  · rw [Mor.range_seq]
    rcases c with z|⟨k,i,e,a⟩
    · exact .inl z
    refine .inr ⟨_,_,e,fun n => ((f K).push_mono (a n)).trans ?_⟩
    unfold side
    split <;> exact (m.pkt ..).le
  · exact (o.seq (m.bud K)).mono
      (by rw [add_right_comm]; exact add_le_add (add_le_add le_rfl (m.mono l)) le_rfl)


variable [ETape.DepthAPI]

abbrev grow (s : Shirt Y G) (p I) {u w : ℝ} (l : u ≤ w) :=
  pinch (s.active I u) (s.active I w) (undo Y p I l)

lemma Valid.erase_grow (I) (l : u ≤ w) :
    s.erase p I u w ≫ₐ s.grow p I l = aid _ :=
  pinch_inv ((d.down p l).good I) ((d.up p l).good I)
    (((Y.valid 1).radSG_iso p I l).iso.hom_inv)

lemma Valid.grow_erase (I) (l : u ≤ w) :
    s.grow p I l ≫ₐ s.erase p I u w = aid _ :=
  pinch_inv ((d.up p l).good I) ((d.down p l).good I)
    (((Y.valid 1).radSG_iso p I l).iso.inv_hom)

lemma Valid.damped_clean (I) (l : u ≤ w) :
    Damped (d.clean I w) (d.clean I u) (s.erase p I u w)
      p (I.lowerDepth p (w-u)) (I.upperDepth p (w-u)) where
  down := (d.down p l).plain d I
  up := ⟨_,d.erase_grow p I l,d.grow_erase p I l,(d.up p l).plain d I⟩

lemma Valid.damped (I) (h : b.Good) (l : u ≤ w) :
    Damped (b.fabric d I w) (b.fabric d I u) (s.erase p I u w)
      p (I.lowerDepth p (w-u)) (I.upperDepth p (w-u)) where
  down := (d.down p l).woven d h I
  up := ⟨_,d.erase_grow p I l,d.grow_erase p I l,(d.up p l).woven d h I⟩

abbrev inc (s : Shirt Y G) (I K w) :=
  pinch (s.active K w) (s.active I w) (Y.bolt.resG I K w)


omit [ETape.DepthAPI]
variable {I K : Box L}

lemma Valid.inc_clean (w) (k : K ≤ I) :
    (d.clean K w).Integral (d.clean I w) (s.inc I K w) := by
  apply ((d.rational I w).integral_subbundle_iff ..).mpr
  rw [inc,pinch_incl (d.res _ k)]
  exact ⟨(Y.bolt.S K w |>.sat (s.active K w)).incl ≫ₐ Y.bolt.res I K w, by
    rw [Bundle.map_seq _ (Y.bolt.S K w)]
    erw [(d.rational K w).subbundle_map]⟩

lemma Valid.inc (w) (h : b.Good) (k : K ≤ I) :
    (b.fabric d K w).Integral (b.fabric d I w) (s.inc I K w) := by
  rw [←Bundle.budget_zero]
  refine h.test d (fun U j T t => h.make d ?_)
  obtain ⟨J,l,g,E,r,e,c,a⟩ := t
  rw [add_zero]
  refine ⟨J,l.trans k,g,E,r,?_,c,a⟩
  rw [Mor.seq_assoc, Shirt.inc,pinch_incl (d.res _ k),←Mor.seq_assoc,e,Mor.seq_assoc,
    ETape.resG, ETape.resG,←Bundle.map_seq,(Y.valid 1).res_res _ k l]

lemma Valid.grow_inc [inst : ETape.DepthAPI] (k : K ≤ I) (l : u ≤ w) :
    s.inc I K u ≫ₐ s.grow p I l = s.grow p K l ≫ₐ s.inc I K w := by
  apply (s.active I w).incl_monic.cancel.mp
  unfold Shirt.inc grow
  rw [Mor.seq_assoc,pinch_incl ((d.up p l).good I),Mor.seq_assoc,pinch_incl (d.res _ k),
    ←Mor.seq_assoc,pinch_incl (d.res _ k),Mor.seq_assoc,(d.up p l).nat k,
    ←Mor.seq_assoc,←pinch_incl ((d.up p l).good K),Mor.seq_assoc]

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Shirt
