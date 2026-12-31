module

public import OAI.NumberTheory.Langlands.ArithSSQ
import OAI.NumberTheory.Langlands.ShortPull

/-! # Slicing strict subquotients -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SSQ

open scoped Ac

variable {R : Arith} {X Y : R.Bundle} (q : SSQ X Y)

def den : R.Bundle := .of q.p.ker.obj

def k : Mor q.den.obj q.M.obj := q.p.ker.incl

lemma short : ShortExactA q.k q.p :=
  ⟨q.p.ker.incl_monic,q.p.exact_ker,q.epic⟩

def denIso {D : R.C} {j : Mor D q.M.obj} (h : ShortExactA j q.p) :
    IsoA q.den.obj D :=
  q.short.monic.iso h.monic (q.short.exact.range.trans h.exact.range.symm)

lemma lo_eq {D : R.C} {j : Mor D q.M.obj} (h : ShortExactA j q.p) :
    q.obj.lo = (j ≫ₐ q.i).range := by
  rw [q.obj_lo, Mor.range_seq, h.exact.range]

def hiIso : IsoA q.rat_hi.subbundle.obj q.M.obj :=
  (X.sat q.gen.hi).incl_monic.iso q.sat.monic (by rw [Sb.range_incl, q.sat_hi, q.obj_hi])

def loIso : IsoA q.rat_lo.subbundle.obj q.den.obj :=
  (X.sat q.gen.lo).incl_monic.iso (q.short.monic.seq q.sat.monic)
    (by rw [Sb.range_incl, q.sat_lo, q.lo_eq q.short])

lemma slice (Z : R.Bundle) {a : Mor Z.obj Y.obj} (ha : a.SatMono) :
    ∃ s : SSQ X Z, Nonempty (IsoA s.den.obj q.den.obj) ∧
      ∀ u, s.gen.pull u = q.gen.pull ((Z.map Y a).push u) := by
  obtain ⟨W,j,g,m,h⟩ := q.short.exists_pull a
  have hm : m.SatMono := by
    have := ha.bundle
    exact (h.short ⟨ha.monic,a.exact_range,a.range.proj_epic⟩).satMono
  have := IsBundle.of_monic hm.monic
  let s : SSQ X Z := ⟨.of W,m ≫ₐ q.i,g,hm.seq q.sat,h.top.epic⟩
  refine ⟨s,⟨s.denIso h.top⟩,fun u => ?_⟩
  have hsq : s.obj.Square q.obj (aid _) a :=
    Sq.square_span m (Mor.seq_aid _) h.right
  have he : s.obj.lo = q.obj.lo := by
    rw [s.lo_eq h.top, q.lo_eq q.short, ← h.left, Mor.seq_assoc]
  have hl : s.gen.lo = q.gen.lo := by
    rw [← s.sat_lo, ← q.sat_lo] at he
    simpa only [s.rat_lo.fiber_sat, q.rat_lo.fiber_sat] using congrArg X.fiber he
  rw [hsq.gen.pull_push, X.map_aid, Mor.aid_push, ← hl, sup_eq_left.mpr (s.gen.lo_le_pull _)]

private def hiIso' {u} (hu : X.Rational u) (h : q.gen.hi = u) :
    IsoA hu.subbundle.obj q.M.obj := by
  subst u
  exact q.hiIso

lemma short_pull {u} (hu : Y.Rational u) :
    ∃ (f : Mor q.den.obj (q.rat_pull.mpr hu).subbundle.obj)
      (g : Mor (q.rat_pull.mpr hu).subbundle.obj hu.subbundle.obj), ShortExactA f g := by
  obtain ⟨s,⟨a⟩,h⟩ := q.slice hu.subbundle hu.satMono_incl
  let b := s.hiIso' (q.rat_pull.mpr hu) (by
    rw [← Sq.pull_top, h, hu.subbundle_map, Mor.push_top, Sb.range_incl])
  refine ⟨a.inv ≫ₐ s.k ≫ₐ b.inv, b.hom ≫ₐ s.p, ?_⟩
  exact s.short.of_iso a b.symm (.refl _) (by simp) (by simp)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SSQ
