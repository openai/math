module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend.Gear
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.ETransportAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.PlaceAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Dilation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend.Gear.GearBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend.WarpBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend.Tape
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-!
# Two gears: map and amplify
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend
open Arith
open scoped Ac

variable {R S : Arith} {P : PrimePlaces R} {Q : PrimePlaces S} {L : ℝ}

variable {t : ETape P L}

private lemma single_sharp (ht : t.Laws) : SharpUniform (fun _ : Unit => t) := by
  intro p B u w hw ε hε
  obtain ⟨a,b,h,hb⟩ := (ht.sharp p B hw).approx ε hε
  exact ⟨a,b,h,fun _ => hb⟩

namespace Gear

lemma Rigid.laws {G : Gear P Q} (h : G.Rigid) {s : ETape Q L}
    (e : G.loom.Route (fun _ => t) s) (hp : 0 < G.mass) (ht : t.Laws) : s.Laws := by
  have hm : 0 < s.mult := by
    rw [show s.mult = _ from e.mult]
    exact mul_pos hp (mul_pos ht.mult_pos G.lens.bpos)
  obtain ⟨c,hc⟩ := ht.price
  exact e.laws_of_sat h.exact.laws (fun _ => ht) G.sat hm (single_sharp ht) ⟨c,fun _ => hc⟩

lemma reduced_refl (G : Gear P Q) (p a b) (X) :
    G.reduced p a b (IsoA.refl _) = (G.red p a b).app X :=
  IsoA.ext (by
    change _ ≫ₐ (Q.reduce p a b).map (aid _) = _
    rw [AF.map_aid, Mor.seq_aid])

section Map

variable {m : Map R S} (h : ∀ p, m.place (P.place p) = Q.place p)

@[implicit_reducible] def map : Gear P Q where
  toAddMap := m.toAddMap
  lens := .id
  red p := m.reduceAI (h p)
  mass := 1
  nonneg := zero_le_one

lemma map_slides : (map h).Slides :=
  fun p _ _ _ _ _ _ _ _ => m.carries_slide (h p) ..

lemma map_rigid (hm : m.Strong) : (map h).Rigid where
  deg X := (mul_one _).trans ((m.deg_eq X).trans (one_mul _).symm)
  rank X := (m.rank_eq X).trans (one_mul _).symm
  neutral A ha := by
    refine ⟨(m.deg_eq _).trans ha.deg, ?_⟩
    have e : (⨆ Y, (m.bundle A).d Y) = ⨆ X, A.d X := by
      simpa [Bundle.tiltSup] using hm A [] 0
    intro Y
    exact le_trans (le_iSup (m.bundle A).d Y) (e.le.trans (iSup_le ha.nonpos))

def mapRoute (t : ETape P L) : (map h).loom.Route (fun _ => t) (t.map m Q) where
  mult := show t.mult = 1 * (t.mult * 1) by simp
  slot _ _ := IsoA.refl _
  tape _ := IsoA.refl _
  ev := by intros; apply Gear.send_eq; exact AF.carries_map ..
  res := by intros; apply Gear.send_eq; exact AF.carries_map ..
  radT := by intros; apply Gear.send_eq; exact AF.carries_map ..
  radS := by intros; apply Gear.send_eq; exact AF.carries_map ..
  cross := by
    intros
    apply Gear.loc_eq
    rw [reduced_refl, reduced_refl]
    exact AF.carries ..

end Map

section Amp

variable (P) (A : R.Bundle)

@[implicit_reducible] def amp : Gear P P where
  toAddMap := A.tensorLeft
  lens := .id
  red _ _ _ := ⟨fun _ => (tAssoc ..).symm, by intro _ _ f; exact tAssoc_inv_nat _ f _⟩
  mass := A.rank
  nonneg := R.rank_nonneg _

lemma amp_slides : (amp P A).Slides := by
  intro p a b c d X _ _ _
  have h := tAssoc_inv_nat (aid A.obj) (aid X) ((P.place p).windowSlide a b c d)
  rw [tMap_aid] at h
  exact h

lemma amp_rigid [NeutralTensor R] (hn : A.Neutral) (hp : 0 < A.rank) :
    (amp P A).Rigid where
  deg X := (mul_one _).trans ((A.dilates_tensorLeft hn hp).deg X)
  rank X := (A.dilates_tensorLeft hn hp).rank X
  neutral _ hb := (hn.tensor hb).of_iso (.refl _)

variable {P}

def ampRoute (t : ETape P L) : (amp P A).loom.Route (fun _ => t) (t.amplify A) where
  mult := show A.rank * t.mult = A.rank * (t.mult * 1) by simp
  slot _ _ := IsoA.refl _
  tape _ := IsoA.refl _
  ev := by intros; apply Gear.send_eq; exact AF.carries_map ..
  res := by intros; apply Gear.send_eq; exact AF.carries_map ..
  radT := by intros; apply Gear.send_eq; exact AF.carries_map ..
  radS := by intros; apply Gear.send_eq; exact AF.carries_map ..
  cross := by
    intros
    apply Gear.loc_eq
    rw [reduced_refl, reduced_refl]
    exact AF.carries ..

end Amp

end Gear

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend
