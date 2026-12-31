module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Laws
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Map
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.Cases
import OAI.NumberTheory.Langlands.AFExact

/-! Amplification on the emitter side. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape
open Arith TapeMap
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ}

/-- Rank-one neutral spectator. -/
structure Amp (R : Arith) where
  A : R.Bundle
  neutral : A.Neutral
  one : A.rank = 1

namespace Amp
variable (a : Amp R)

abbrev m := a.A.tensorLeft
abbrev b := a.A.tensor
abbrev reduct (v) := Reduct.amplify a.A v

lemma dil : a.m.Dilates 1 := by
  rw [←a.one]
  exact a.A.dilates_tensorLeft a.neutral (by rw [a.one]; norm_num)

variable {X Y Z W : R.C}

lemma rank (D : R.Bundle) : (a.b D).rank = D.rank := by
  simpa using a.dil.cmp_rank D (a.b D) (.refl _)

lemma deg (D : R.Bundle) : (a.b D).deg = D.deg := by
  simpa using a.dil.cmp_deg D (a.b D) (.refl _)

lemma sat {f : Mor X Y} (h : f.SatMono) : (a.m.c.map f).SatMono := by
  obtain ⟨j,_⟩ := a.m.exactC.carries_proj ((a.m.c.carries_map f).subVia_range a.m.exactC)
  have := h.bundle
  have : IsBundle (a.m.c f.range.quot) := a.m.isBundle
  exact ⟨a.m.exactC.map_monic h.monic,IsBundle.of_iso j.symm⟩

lemma lift {f : Mor X Y} {g : Mor X Z} (h : (bip.lift f g).IsIso) :
    (bip.lift (a.m.c.map f) (a.m.c.map g)).IsIso := by
  rw [←a.m.c.bipIso_lift]
  exact (a.m.c.map_isIso h).seq (IsoA.hom_isIso _)

lemma comp {f : Mor X Y} {g : Mor Y Z} {h} (p : f ≫ₐ g = h) :
    a.m.c.map f ≫ₐ a.m.c.map g = a.m.c.map h := by rw [←AF.map_seq,p]

lemma square {f : Mor X Y} {g : Mor Y Z} {f' : Mor X W} {g'} (p : f ≫ₐ g = f' ≫ₐ g') :
    a.m.c.map f ≫ₐ a.m.c.map g = a.m.c.map f' ≫ₐ a.m.c.map g' :=
  (a.comp p).trans (AF.map_seq ..)

lemma id {f : Mor X X} (h : f = aid _) : a.m.c.map f = aid _ := by rw [h,AF.map_aid]

lemma _root_.OAI.NumberTheory.Langlands.AF.Exact.sum_via {C D : Ac} [Abel C] [Abel D] {F : AF C D}
    (h : F.Exact) {X : C} {Y : D} (j : IsoA (F X) Y)
    {ι : Type*} (s : Finset ι) (f : ι → Sb X) :
    F.subVia j (s.sup f) = s.sup fun i => F.subVia j (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact F.subVia_bot j
  | insert _ _ _ ih => rw [Finset.sup_insert, Finset.sup_insert, h.subVia_sup, ih]

def j (v x y) (X : R.C) := (a.reduct v).cmp x y (.refl (a.m.c X))

lemma j_map (v x y) (f : Mor X Y) :
    a.m.c.Carries (a.j v x y X) (a.j v x y Y) ((v.reduce x y).map f)
      ((v.reduce x y).map (a.m.c.map f)) :=
  (a.reduct v).carries x y (a.m.c.carries_map f)

variable (t : ETape P L)

@[implicit_reducible] def boost : ETape P L where
  mult := t.mult
  T w := a.b (t.T w)
  S I w := a.b (t.S I w)
  ev I w := a.m.c.map (t.ev I w)
  res I K w := a.m.c.map (t.res I K w)
  radT p u w := a.m.c.map (t.radT p u w)
  radS p I u w := a.m.c.map (t.radS p I u w)
  cross p I K w x y := (a.j (P.place p) x y _).inv ≫ₐ a.m.c.map (t.cross p I K w x y) ≫ₐ
    (a.j _ x y _).hom

lemma cross (p I K w x y) :
    a.m.c.Carries (a.j (P.place p) x y _) (a.j (P.place p) x y _)
      (t.cross p I K w x y) ((a.boost t).cross p I K w x y) :=
  a.m.c.carries ..

variable {t}

lemma laws [NeutralTensor R] (h : t.Laws) : (a.boost t).Laws where
  mult_pos := h.mult_pos
  rank w := (a.rank _).trans (h.rank w)
  neutral w := a.neutral.tensor (h.neutral w)
  pos := h.pos
  short := h.short
  rankS _ _ := (a.rank _).trans (h.rankS ..)
  res_self _ _ := a.id (h.res_self ..)
  res_res _ j k := a.comp (h.res_res _ j k)
  res_ev j k := a.comp (h.res_ev j k)
  radT_self _ _ j := a.id (h.radT_self _ j)
  radS_self _ _ _ := a.id (h.radS_self ..)
  radT_trans _ _ _ _ j k l := a.comp (h.radT_trans _ j k l)
  radS_trans _ _ _ _ _ j k := a.comp (h.radS_trans _ _ j k)
  radT_comm _ _ _ _ _ _ j k l r := a.square (h.radT_comm _ _ j k l r)
  radS_comm _ _ _ _ _ _ _ j k l := a.square (h.radS_comm _ _ _ j k l)
  res_radS _ _ _ _ _ j k := a.square (h.res_radS _ j k)
  ev_radT _ _ _ _ j k := a.square (h.ev_radT _ _ j k)
  twoPrime j k l r := a.lift (h.twoPrime j k l r)
  sharp _ _ _ _ j := ((a.reduct _).sharp_iff a.dil (a.m.c.carries_map _)).mpr (h.sharp _ _ j)
  lower _ _ _ _ j :=
    ((a.reduct _).vanishesTo_iff a.dil (a.m.c.carries_map _) _).mpr (h.lower _ _ j)
  price := by
    obtain ⟨C,c⟩ := h.price
    exact ⟨C,fun I w => (congrArg Neg.neg (a.deg (t.S I w))).trans_le (c I w)⟩
  period {p s _ _ _} hh {_ x y} j k l r := by
    have eq := congrArg (a.m.c.subVia (a.j (P.place p) x y _)) (h.period hh j k l r)
    rw [a.m.exactC.sum_via, AF.subVia_top] at eq
    refine Eq.trans (Finset.sup_congr rfl (fun I _ => ?_)) eq
    exact ((a.j_map ..).subVia_range a.m.exactC).symm
  cross_ev j k :=
    ((a.cross ..).seq (a.j_map ..)).of_eq (a.j_map ..) (h.cross_ev j k)
  cross_radS q _ _ _ _ _ _ _ j k :=
    ((a.cross ..).seq (a.j_map ..)).of_eq ((a.j_map ..).seq (a.cross ..)) (h.cross_radS q j k)
  res_sat w i := a.sat (h.res_sat w i)
  ev_sat i := a.sat (h.ev_sat i)

variable {s : ETape P L} {f : Map t s}

@[implicit_reducible] def link (f : Map t s) : Map (a.boost t) (a.boost s) where
  T w := a.m.c.map (f.T w)
  S I w := a.m.c.map (f.S I w)

lemma valid (h : f.Valid) : (a.link f).Valid where
  radT p _ _ j k := a.square (h.radT p j k)
  radS p I _ _ j := a.square (h.radS p I j)
  ev I _ j := a.square (h.ev I j)
  res w i := a.square (h.res w i)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Amp
