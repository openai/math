module

public import OAI.NumberTheory.Langlands.AddEnv.API
public import OAI.NumberTheory.Langlands.AR.Maps
public import OAI.NumberTheory.Langlands.AR.Opposite
import OAI.NumberTheory.Langlands.Serre.AbelBasic

/-!
# Strict arrows in the additive bundle interpretation
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
open scoped Ac
variable {I : Type} {n : I → ℝ} {R : AR n}

public lemma AR.Strict.op {X Y : R.C} {f : Mor X Y} (h : R.Strict f) :
    R.op.Strict f.op := by
  rw [Strict, op_d, op_d, ← R.op.coe_deg, R.op_deg, Sb.unop_range, Sb.unop_ker]
  change R.d X (R.gen.map f).ker + ↑(-R.deg X) + (R.d Y (R.gen.map f).range + _) = _
  rw [← add_assoc, add_comm _ (R.d Y _), ← add_assoc, h, ← R.coe_deg,
    ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, zero_add]

namespace AddEnv

section
variable {G : Ac.{0}} [Abel G] {W : World G} (w : W.Basic)
include w

private lemma peak {X : W.C} {S T : Sb X} (h : S ≤ T) (s : W.η.sub S = W.η.sub T)
    (k : W.degree S.obj = W.degree T.obj) : S = T := by
  let f := Sb.ofLE h
  have i : f ≫ₐ T.incl = S.incl := Sb.ofLE_incl h
  have he : (W.η.map f).Epic := by
    rw [Mor.epic_iff_range]
    apply (w.exact.map_monic T.incl_monic).push_injective
    rw [Mor.push_top, ← Mor.range_seq, ← AF.map_seq, i]
    exact s
  have hz : IsZeroA f.range.quot := by
    by_contra hn
    have pos := w.positive _ ((Serre.map_epic w.exact f).mp he) hn
    have se : ShortExactA f f.range.proj := {
      monic := Sb.ofLE_monic h
      exact := f.exact_range
      epic := f.range.proj_epic
    }
    linarith [w.degree_exact se]
  have epi := f.exact_range.epic_iff.mpr (hz.eq_to _)
  rw [← S.range_incl, ← T.range_incl, ← i, epi.range_seq]

end

namespace Ledger.Real

variable {L : Ledger R} (h : L.Real) {X Y Z : R.C}

private lemma coord (f : Mor X Y) :
    R.gen.map f ≫ₐ (L.fiber.app Y).inv =
      (L.fiber.app X).inv ≫ₐ L.W.η.map (L.row.map f) :=
  L.fiber.inv.natural f

include h

private lemma rangeSub (f : Mor X Y) :
    L.W.η.sub (L.row.map f).range = L.own (R.gen.map f).range := by
  rw [h.coherent.exact.sub_range, own, ← Mor.range_seq, coord,
    (L.fiber.app X).inv_epic.range_seq]

private lemma kerSub (f : Mor X Y) :
    L.W.η.sub (L.row.map f).ker = L.own (R.gen.map f).ker := by
  have e := congrArg Mor.ker (coord (L := L) f)
  rw [(L.fiber.app Y).inv_monic.ker_seq, Mor.ker_seq] at e
  rw [own, e, (L.fiber.app X).inv_epic.push_pull, h.coherent.exact.sub_ker]

private lemma roof {U : Sb (R.gen X)} {S : Sb (L.row X)}
    (hs : L.W.η.sub S = L.own U) :
    ↑(L.W.degree S.obj) ≤ R.d X U := by
  rw [h.cut]
  exact le_iSup₂_of_le S hs le_rfl

private lemma peaked {U : Sb (R.gen X)} {S : Sb (L.row X)}
    (hs : L.W.η.sub S = L.own U) (he : ↑(L.W.degree S.obj) = R.d X U) :
    L.W.Saturation (L.own U) S := by
  rw [h.cut] at he
  obtain ⟨T,t,k⟩ := h.coherent.saturation _ (h.bundle _) (L.own U)
    (by rw [← he]; exact EReal.coe_ne_bot _)
  rw [peak h.coherent.toBasic (t.2 S hs) (hs.trans t.1.symm)
    (EReal.coe_eq_coe_iff.mp (he.trans k))]
  exact t

section
variable {f : Mor X Y}

public theorem sharp (s : R.Strict f) :
    L.W.Saturation (L.own (R.gen.map f).range) (L.row.map f).range ∧
    L.W.Saturation (L.own (R.gen.map f).ker) (L.row.map f).ker := by
  have a := h.rangeSub f
  have b := h.kerSub f
  have t := h.coherent.degree_exact (L.row.map f).short_factor
  have e := s.trans ((h.total _).trans (congrArg Real.toEReal t))
  rw [add_comm (L.W.degree _), EReal.coe_add] at e
  have ea := h.roof a
  have eb := h.roof b
  refine ⟨h.peaked a (ea.antisymm ?_), h.peaked b (eb.antisymm ?_)⟩
  · exact (EReal.addLECancellable_coe _).add_le_add_iff_right.mp
      ((add_le_add le_rfl eb).trans e.le)
  · exact (EReal.addLECancellable_coe _).add_le_add_iff_left.mp
      ((add_le_add ea le_rfl).trans e.le)

public theorem monic (m : (R.gen.map f).Monic) : (L.row.map f).Monic := by
  have hn : (L.W.η.map (L.row.map f)).Monic := by
    rw [Mor.monic_iff_ker, ← h.coherent.exact.sub_ker, h.kerSub, m.ker, own, Mor.push_bot]
  rw [Mor.monic_iff_ker]
  exact h.bundle X _ ((Serre.map_monic h.coherent.exact _).mp hn)

public theorem epic (s : R.Strict f) (e : (R.gen.map f).Epic) : (L.row.map f).Epic := by
  rw [Mor.epic_iff_range]
  refine top_unique ((h.sharp s).1.2 ⊤ ?_)
  rw [e.range, own, Mor.push_top, (L.fiber.app Y).inv_epic.range, AF.sub_top]

public theorem exact {g : Mor Y Z} (s : R.Strict f) (t : R.Strict g)
    (e : ExactA (R.gen.map f) (R.gen.map g)) :
    ExactA (L.row.map f) (L.row.map g) := by
  have a := (h.sharp s).1
  have b := (h.sharp t).2
  rw [e.range] at a
  exact ExactA.iff_range.mpr ((b.2 _ a.1).antisymm (a.2 _ b.1))

end

public theorem agree {f g : Mor X Y} (e : R.gen.map f = R.gen.map g) :
    L.row.map f = L.row.map g := by
  have he : L.W.η.map (L.row.map f) = L.W.η.map (L.row.map g) := by
    apply (L.fiber.app X).inv_epic.cancel.mp
    rw [← coord, ← coord, e]
  rw [← sub_eq_zero, ← AF.map_sub] at he
  let k := L.row.map f - L.row.map g
  have r := h.bundle Y _ ((Serre.map_eq_zero h.coherent.exact k).mp he)
  rw [← sub_eq_zero]
  have hz := (Serre.map_eq_zero (AF.Exact.id _) k)
  rw [r] at hz
  apply hz.mpr
  change IsZeroA (⊥ : Sb (L.row Y)).obj
  rw [← Mor.range_zero (L.row Y) (L.row Y)]
  exact (Serre.map_eq_zero (AF.Exact.id _) (0 : Mor (L.row Y) (L.row Y))).mp rfl

end Ledger.Real
end AddEnv
end OAI.NumberTheory.Langlands
