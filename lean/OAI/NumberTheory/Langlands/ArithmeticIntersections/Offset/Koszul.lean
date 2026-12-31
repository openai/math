module

import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
import OAI.NumberTheory.Langlands.Length.LengthBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SharpDefs
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Offset.SaturationCriterion
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Sharp

/-!
# Two-coprime-place offset square
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Offset

open scoped Ac
open Arith

variable {R : Arith}

open Place

/-- Form the pushout of two isogenies sharp at coprime places. -/
theorem koszul {X Y Z : R.C} [IsBundle X] [IsBundle Y] [IsBundle Z]
    {p q : R.Place} (cp : p.Coprime q)
    {f : Mor X Y} {g : Mor X Z} (hf : p.Sharp f) (hg : q.Sharp g) :
    ∃ (V : R.C) (a : Mor Y V) (b : Mor Z V), IsBundle V ∧
      R.deg V = R.deg Y + R.deg Z - R.deg X ∧
      f ≫ₐ a = g ≫ₐ b ∧ (R.η.map a).IsIso ∧ (R.η.map b).IsIso ∧
      ∀ {T} (r : Mor Y T) (s : Mor Z T), f ≫ₐ r = g ≫ₐ s →
        ∃ d : Mor V T, a ≫ₐ d = r ∧ b ≫ₐ d = s := by
  let k := bip.lift f (-g)
  have k1 : k ≫ₐ bip.fst = f := bip.lift_fst ..
  have k2 : k ≫ₐ (-bip.snd) = g := by simp [k]
  have hk : k.SatMono := by
    have h1 := hf.generic.monic
    rw [← k1, AF.map_seq] at h1
    refine satMono_criterion h1.of_seq fun i j e hi _ => ?_
    rw [← k1, ← e, Mor.seq_assoc] at hf
    rw [← k2, ← e, Mor.seq_assoc] at hg
    have e1 := hf.generic
    have e2 := hg.generic
    rw [AF.map_seq] at e1 e2
    exact (hf.factors hi (e1.of_seq_right hi)).1.isIso (hg.factors hi (e2.of_seq_right hi)).1 cp
  let t := k.range.proj
  let a := bip.inl ≫ₐ t
  let b := bip.inr ≫ₐ t
  have hs : ShortExactA k t := {
    monic := hk.monic
    epic := k.range.proj_epic
    exact := k.exact_range
  }
  have hab : f ≫ₐ a = g ≫ₐ b := by
    have hh : k ≫ₐ bip.desc a b = 0 := by
      unfold a b
      rw [bip.desc_eta]
      exact hs.exact.seq_eq_zero
    unfold k at hh
    rw [bip.lift_desc, Mor.neg_seq, ← sub_eq_add_neg, sub_eq_zero] at hh
    exact hh
  have am : a.Monic := by
    apply a.exact_ker.monic_iff.mpr
    obtain ⟨i, hi⟩ := hk.monic.exists_lift (a.ker.incl ≫ₐ bip.inl) (by
      refine le_trans ?_ hs.exact.range.ge
      rw [Mor.range_le_ker_iff, Mor.seq_assoc]
      exact a.exact_ker.seq_eq_zero)
    have iz : i = 0 := (seq_isogeny hg.generic).monic.cancel.mp (by
      rw [← k2, ← Mor.seq_assoc, hi]
      simp)
    rw [iz, Mor.zero_seq] at hi
    rw [← Mor.seq_aid a.ker.incl, ← bip.inl_fst (Y := Z),
      ← Mor.seq_assoc, ← hi, Mor.zero_seq]
  have ai : (R.η.map a).IsIso := by
    have h := (len_faithful R.G).monic_iff.mp (R.exact.map_monic am)
    refine (len_faithful R.G).isIso_iff.mpr ⟨h, h.trans ?_⟩
    change R.rk Y = R.rk k.range.quot
    have h := R.rk_exact hs
    rw [R.rk_bip, ← rk_isogeny hg.generic] at h
    linarith
  have bi : (R.η.map b).IsIso := by
    have h := hf.generic.seq ai
    rw [← AF.map_seq, hab, AF.map_seq] at h
    exact h.of_seq_right hg.generic
  refine ⟨_, a, b, hk.bundle, ?_, hab, ai, bi, ?_⟩
  · rw [← R.deg_bip, R.deg_exact hs, add_sub_cancel_left]
  · intro T r s eq
    obtain ⟨d, hd⟩ := hs.epic.exists_desc (bip.desc r s) (by
      rw [← hs.exact.range, Mor.range_le_ker_iff]
      unfold k
      rw [bip.lift_desc, Mor.neg_seq, eq, add_neg_cancel])
    exact ⟨d, by simp [a, hd], by simp [b, hd]⟩

/-- A square of isogenies sharp at two coprime places is a pushout square.
Here we give descent; uniqueness into bundles is easier (already along one edge). -/
theorem koszul_desc {X Y Z V T : R.C}
    [IsBundle X] [IsBundle Y] [IsBundle Z] [IsBundle V]
    {p q : R.Place} (cp : p.Coprime q)
    {f : Mor X Y} {g : Mor X Z} (hf : p.Sharp f) (hg : q.Sharp g)
    {a : Mor Y V} {b : Mor Z V} (ha : q.Sharp a) (hb : p.Sharp b)
    (hab : f ≫ₐ a = g ≫ₐ b)
    {r : Mor Y T} {s : Mor Z T} (eq : f ≫ₐ r = g ≫ₐ s) :
    ∃ d : Mor V T, a ≫ₐ d = r ∧ b ≫ₐ d = s := by
  obtain ⟨W, a', b', _, _, _, ia, ib, hw⟩ := koszul cp hf hg
  obtain ⟨i, rfl, rfl⟩ := hw a b hab
  obtain ⟨j, rfl, rfl⟩ := hw r s eq
  have hi := ha.generic
  rw [AF.map_seq] at hi
  have ii := hi.of_seq_right ia
  obtain ⟨k, hk, _⟩ := (hb.factors ib ii).2.isIso (ha.factors ia ii).2 cp
  exact ⟨k ≫ₐ j, by rw [Mor.seq_assoc, ← Mor.seq_assoc i, hk, Mor.aid_seq],
    by rw [Mor.seq_assoc, ← Mor.seq_assoc i, hk, Mor.aid_seq]⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Offset
