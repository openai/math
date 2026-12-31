module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Laws
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Dilation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
import OAI.NumberTheory.Langlands.ATBasic
import Mathlib.Tactic.MkIffOfInductiveProp

/-!
# Change of tape: comparing reductions and transporting axioms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap

open Arith
open scoped Ac

variable {R S : Arith}

/-- Comparison on reductions over a pair of places. -/
structure Reduct (m : AddMap R S) (v : R.Place) (w : S.Place) where
  iso : ∀ a b, AI ((v.reduce a b).seq m.c) (m.c.seq (w.reduce a b))

namespace Reduct

variable {m : AddMap R S} {v : R.Place} {w : S.Place} (e : Reduct m v w)
  {X Y : R.C} {X' Y' : S.C}
  {i : IsoA (m.c X) X'} {j : IsoA (m.c Y) Y'}
  {f : Mor X Y} {f' : Mor X' Y'}

/-- Extend an integral comparison to the window. -/
def cmp (a b : ℝ) (i : IsoA (m.c X) X') :
    IsoA (m.c (v.reduce a b X)) (w.reduce a b X') :=
  ((e.iso a b).app X).trans ((w.reduce a b).iso i)

lemma cmp_refl (a b : ℝ) (X : R.C) :
    e.cmp a b (.refl (m.c X)) = (e.iso a b).app X :=
  IsoA.ext <| by
    change _ ≫ₐ (w.reduce a b).map (aid _) = _
    rw [AF.map_aid, Mor.seq_aid]


private lemma via {C D E F : Ac} {u : AF C D} {v : AF E F} {g : AF C E} {k : AF D F}
    (e : AI (u.seq k) (g.seq v))
    {X Y : C} {X' Y' : E} {i : IsoA (g X) X'} {j : IsoA (g Y) Y'}
    {f : Mor X Y} {f' : Mor X' Y'}
    (hf : g.Carries i j f f') :
    k.Carries ((e.app X).trans (v.iso i)) ((e.app Y).trans (v.iso j))
      (u.map f) (v.map f') := by
  change (u.seq k).map f ≫ₐ (e.app Y).hom ≫ₐ v.map j.hom =
    ((e.app X).hom ≫ₐ v.map i.hom) ≫ₐ _
  rw [← Mor.seq_assoc, e.natural]
  change (_ ≫ₐ v.map (g.map f)) ≫ₐ _ = _
  rw [Mor.seq_assoc, Mor.seq_assoc, ← v.map_seq, hf.comm, v.map_seq]

lemma carries (a b : ℝ) (hf : m.c.Carries i j f f') :
    m.c.Carries (e.cmp a b i) (e.cmp a b j)
      ((v.reduce a b).map f) ((w.reduce a b).map f') :=
  via (e.iso a b) hf

variable {r : ℝ} (h : m.Dilates r)
include h

lemma generic_isIso_iff (hf : m.c.Carries i j f f') :
    (S.η.map f').IsIso ↔ (R.η.map f).IsIso :=
  (via m.fiber.symm hf).isIso_iff h.faithfulG

include e

lemma kerDeg (hf : m.c.Carries i j f f') (a b : ℝ) :
    w.kerDeg a b f' = r * v.kerDeg a b f := by
  unfold Place.kerDeg
  rw [← (e.carries a b hf).subVia_ker m.exactC, h.deg_sub]

lemma sharp_iff (hf : m.c.Carries i j f f') : w.Sharp f' ↔ v.Sharp f := by
  have hx := (S.deg_iso i).symm.trans (h.deg X)
  have hy := (S.deg_iso j).symm.trans (h.deg Y)
  constructor
  · intro hw
    refine ⟨(generic_isIso_iff h hf).mp hw.generic, fun ε hε => ?_⟩
    obtain ⟨a, b, hab, ht⟩ := hw.approx (r * ε) (mul_pos h.pos hε)
    refine ⟨a, b, hab, ?_⟩
    rwa [hx, hy, ← mul_sub, e.kerDeg h hf, ← mul_add, mul_lt_mul_iff_right₀ h.pos] at ht
  · intro hv
    refine ⟨(generic_isIso_iff h hf).mpr hv.generic, fun ε hε => ?_⟩
    obtain ⟨a, b, hab, ht⟩ := hv.approx (ε / r) (div_pos hε h.pos)
    refine ⟨a, b, hab, ?_⟩
    rwa [hx, hy, ← mul_sub, e.kerDeg h hf, ← mul_div_cancel₀ ε h.pos.ne',
      ← mul_add, mul_lt_mul_iff_right₀ h.pos]

lemma vanishesTo_iff (hf : m.c.Carries i j f f') (d : ℝ) :
    w.VanishesTo f' d ↔ v.VanishesTo f d :=
  forall_congr' fun a => forall_congr' fun b => forall_congr' fun _ => forall_congr' fun _ =>
    (e.carries a b hf).eq_zero_iff h.faithfulC

end Reduct

end OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap

/-!
## Change of tape along additive functors
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap

open Arith
open scoped Ac

variable {R S : Arith} {P : PrimePlaces R} {Q : PrimePlaces S} {L : ℝ}

/-- Data linking tapes along exact functors with positive multiplicity scaling. -/
structure Change (m : AddMap R S) (r : ℝ) (t : Tape P L) (u : Tape Q L) where
  scales : m.Dilates r
  uses : u.uses = t.uses
  mult : u.mult = r * t.mult
  i w : IsoA (m.c (t.T w).obj) (u.T w).obj
  j B w : IsoA (m.c (t.S B w).obj) (u.S B w).obj
  ev {B w} : m.c.Carries (i w) (j B w) (t.ev B w) (u.ev B w)
  res {B C w} : m.c.Carries (j B w) (j C w) (t.res B C w) (u.res B C w)
  radT {p v w} : m.c.Carries (i v) (i w) (t.radT p v w) (u.radT p v w)
  radS {p B v w} : m.c.Carries (j B v) (j B w) (t.radS p B v w) (u.radS p B v w)
  red {p} : p ∈ t.uses → Reduct m (P.place p) (Q.place p)
  cross {p} (hp : p ∈ t.uses) {k B C w a b} :
    Cross p k B C a b →
    m.c.Carries ((red hp).cmp a b (j B w)) ((red hp).cmp a b (j C w))
      (t.cross p B C w a b) (u.cross p B C w a b)

namespace Change

variable {m : AddMap R S} {r : ℝ} {t : Tape P L} {u : Tape Q L}
  (x : Change m r t u)

abbrev slot (B : Box L) (w : ℝ) : (t.S B w).Cut → (u.S B w).Cut :=
  m.subCmp _ _ (x.j B w)

abbrev src (w : ℝ) : (t.T w).Cut → (u.T w).Cut :=
  m.subCmp _ _ (x.i w)

lemma evG {B w} :
    m.g.Carries (m.cmp _ _ (x.i w)) (m.cmp _ _ (x.j B w))
      (t.evG B w) (u.evG B w) :=
  (m.carries_iff ..).mp x.ev

end Change

end OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap

/-!
## Transporting the tape axioms
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.Change

open Arith
open scoped Ac

variable {R S : Arith} {P : PrimePlaces R} {Q : PrimePlaces S} {L : ℝ}


variable {m : AddMap R S} {r : ℝ} {t : Tape P L} {u : Tape Q L}
  (x : Change m r t u)

mk_iff_of_inductive_prop OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeSource.Valid OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.Change.source_iff
mk_iff_of_inductive_prop OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Laws OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.Change.tape_iff

include x

private lemma valid_iff
    (neutral : ∀ A : R.Bundle, A.Neutral → (m.bundle A).Neutral) :
    u.toTapeSource.Valid ↔ t.toTapeSource.Valid := by
  rw [source_iff, source_iff]
  refine and_congr ?_ (and_congr ?_ ?_)
  · rw [x.mult, mul_pos_iff_of_pos_left x.scales.pos]
  · exact forall_congr' fun w => forall_congr' fun _ =>
      ⟨x.scales.of_neutral _ _ (x.i w), fun h => (neutral _ h).of_iso (x.i w).symm⟩
  · refine forall_congr' fun w => forall_congr' fun _ => ?_
    rw [x.scales.cmp_rank (t.T w) (u.T w) (x.i w), x.mult, mul_assoc]
    exact mul_right_inj' x.scales.pos.ne'

private lemma period {p} (hp : p ∈ t.uses) (a b w : ℝ) {α : Type*}
    (s : Finset α) (f : α → Box L) :
    s.inf (fun i => ((Q.reduce p a b).map (u.ev (f i) w)).ker) = ⊥ ↔
    s.inf (fun i => ((P.reduce p a b).map (t.ev (f i) w)).ker) = ⊥ := by
  rw [← (x.scales.faithfulC.subVia_injective ((x.red hp).cmp a b (x.i w))).eq_iff,
    m.c.subVia_bot, m.exactC.subVia_finset_inf]
  suffices s.inf (fun i => ((Q.reduce p a b).map (u.ev (f i) w)).ker) =
      s.inf (m.c.subVia ((x.red hp).cmp a b (x.i w)) ∘ _) by rw [this]
  exact Finset.inf_congr rfl (fun i _ =>
    (((x.red hp).carries a b (x.ev (B := f i) (w := w))).subVia_ker m.exactC).symm)

lemma laws_iff (neutral : ∀ A : R.Bundle, A.Neutral → (m.bundle A).Neutral) :
    u.Laws ↔ t.Laws := by
  have hf := x.scales.faithfulC
  rw [tape_iff, tape_iff, x.uses]
  repeat' first
    | apply and_congr
    | with_reducible apply forall_congr'; intro _
    | apply exists_congr; intro
  · exact x.valid_iff neutral
  · rfl
  · rfl
  · rfl
  · rename_i B w
    rw [x.scales.cmp_rank (t.S B w) (u.S B w) (x.j B w), x.mult, mul_assoc]
    exact mul_right_inj' x.scales.pos.ne'
  · exact x.res.eq_iff (m.c.carries_aid _) hf
  · exact (x.res.seq x.res).eq_iff x.res hf
  · exact (x.ev.seq x.res).eq_iff x.ev hf
  · exact x.radT.eq_iff (m.c.carries_aid _) hf
  · exact (x.radT.seq x.radT).eq_iff x.radT hf
  · exact (x.radT.seq x.radT).eq_iff (x.radT.seq x.radT) hf
  · exact x.radS.eq_iff (m.c.carries_aid _) hf
  · exact (x.radS.seq x.radS).eq_iff x.radS hf
  · exact (x.radS.seq x.radS).eq_iff (x.radS.seq x.radS) hf
  · exact (x.radS.seq x.res).eq_iff (x.res.seq x.radS) hf
  · exact (x.radT.seq x.ev).eq_iff (x.ev.seq x.radS) hf
  · exact (x.radT.bip_desc x.radT).isIso_iff hf
  · rename_i hp _
    exact (x.red hp).sharp_iff x.scales x.radS
  · rename_i hp _
    exact (x.red hp).vanishesTo_iff x.scales x.radS _
  · rename_i B w
    rw [x.scales.cmp_deg (t.S B w) (u.S B w) (x.j B w), x.mult, mul_assoc r, mul_assoc r]
    exact mul_le_mul_iff_right₀ x.scales.pos
  · rename_i p s _ _ h hh w a b hp _ _ _ _
    exact x.period hp a b w s (fun i => ⟨i,h,hh⟩)
  · rename_i hp hc _
    exact (((x.red hp).carries _ _ x.ev).seq (x.cross hp hc)).eq_iff
      ((x.red hp).carries _ _ x.ev) hf
  · rename_i hp _ hc _
    exact (((x.red hp).carries _ _ x.radS).seq (x.cross hp hc)).eq_iff
      ((x.cross hp hc).seq ((x.red hp).carries _ _ x.radS)) hf

end OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.Change
