module

public import OAI.NumberTheory.Langlands.PointInterval
import OAI.NumberTheory.Langlands.AbelOp
import OAI.NumberTheory.Langlands.ShortExactA.Three
import OAI.NumberTheory.Langlands.OpExact
import OAI.NumberTheory.Langlands.SatArrow

/-!
# Extending a short exact sequence through P1 coherent presentations

On the wires, one needs short exactness and a pull condition on saturated subobjects
just on the first arrow. The pull condition gives exactness at the middle upon
restriction to saturated subobjects; Euler additivity then gives epimorphicity there too.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith
open scoped Ac


variable {R S : Arith}

theorem complete_short {X Y Z : S.C} {f : Mor X Y} {g : Mor Y Z}
    (r : S.rk Y = S.rk X + S.rk Z) (d : S.deg Y = S.deg X + S.deg Z)
    (h : f.Monic) (k : ExactA f g) : ShortExactA f g := by
  have k' : ShortExactA f g.factor :=
    ⟨h, ExactA.iff_range.mpr (k.range.trans g.ker_factor.symm), g.factor_epic⟩
  have : IsTorsion g.range.quot :=
    S.rk_eq_zero.mp (by linarith [S.rk_exact k', S.rk_exact g.range.short])
  have hz : IsZeroA g.range.quot :=
    S.deg_eq_zero.mp (by linarith [S.deg_exact k', S.deg_exact g.range.short])
  exact ⟨h,k,g.exact_range.epic_iff.mpr (hz.eq_to ..)⟩


variable {F G H : AF R.C S.C} (hf : F.Exact) (hg : G.Exact) (hh : H.Exact)
    {u : AT F G} {v : AT G H}
include hf hg hh

theorem short_sub {X Y : R.C} (i : Mor X Y) (hi : i.Monic)
    (r : S.rk (G X) = S.rk (F X) + S.rk (H X))
    (d : S.deg (G X) = S.deg (F X) + S.deg (H X))
    (h : ShortExactA (u.app Y) (v.app Y))
    (p : (u.app Y).pull (G.sub i.range) = F.sub i.range) :
    ShortExactA (u.app X) (v.app X) := by
  rw [hf.sub_range, hg.sub_range] at p
  apply complete_short r d
  · apply Mor.Monic.of_seq (g := G.map i)
    rw [← u.natural]
    exact (hf.map_monic hi).seq h.monic
  · rw [ExactA.iff_range]
    apply (hg.map_monic hi).push_injective
    rw [← Mor.range_seq, ← u.natural, Mor.range_seq, ← p, Mor.push_pull,
      ← (hh.map_monic hi).ker_seq, ← v.natural, Mor.ker_seq,
      Mor.push_pull, h.exact.range, inf_comm]

open ShortExactA in
theorem short_quot {X Y : R.C} (p : Mor X Y) (hp : p.Epic)
    (hx : ShortExactA (u.app X) (v.app X))
    (hk : ShortExactA (u.app p.ker.obj) (v.app p.ker.obj)) :
    ShortExactA (u.app Y) (v.app Y) := by
  have k : ShortExactA p.ker.incl p := ⟨p.ker.incl_monic,p.exact_ker,hp⟩
  exact op_iff.mp (three_by_three_top (op_iff.mpr (hh k)) (op_iff.mpr (hg k)) (op_iff.mpr (hf k))
    (op_iff.mpr hx) (op_iff.mpr hk)
    (congrArg Mor.op (v.natural p)) (congrArg Mor.op (u.natural p))
    (congrArg Mor.op (v.natural p.ker.incl)) (congrArg Mor.op (u.natural p.ker.incl)))


theorem extend_short [IntervalAPI] {C : Ac} {M : AF C R.B}
    (g : M.FormGenerates false)
    (r : ∀ X, S.rk (G X) = S.rk (F X) + S.rk (H X))
    (d : ∀ X, S.deg (G X) = S.deg (F X) + S.deg (H X))
    (h : ∀ A, ShortExactA (u.app (M.bundle A).obj) (v.app (M.bundle A).obj))
    (pull : ∀ A (U : Sb (M.bundle A).obj), IsBundle U.quot →
      (u.app _).pull (G.sub U) = F.sub U)
    (X) : ShortExactA (u.app X) (v.app X) := by
  have sub {Y A} {i : Mor Y (M.bundle A).obj} (hi : i.SatMono) :
      ShortExactA (u.app Y) (v.app Y) :=
    short_sub hf hg hh i hi.monic (r _) (d _) (h A) (pull A _ hi.bundle)
  have bun (B : R.C) [IsBundle B] : ShortExactA (u.app B) (v.app B) := by
    obtain ⟨_,_,_,_,_,i,_,q,hi,hq⟩ := g.interval_bundle B
    refine short_quot hf hg hh q hq (sub hi.satMono) ?_
    have k : ShortExactA q.ker.incl q := ⟨q.ker.incl_monic,q.exact_ker,hq⟩
    exact sub (k.satMono.seq hi.satMono)
  obtain ⟨Y,p,b,hp⟩ := R.cover' X
  have : IsBundle Y := ⟨b⟩
  exact short_quot hf hg hh p hp (bun Y) (bun _)

end OAI.NumberTheory.Langlands.FundamentalCurve
