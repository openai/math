module

public import OAI.NumberTheory.Langlands.BiAF.BiExact
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Helpers for subobjects along biexact functors
-/

public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C D E C' D' : Ac} [Abel C] [Abel D] [Abel E] [Abel C'] [Abel D']

/-- Compatibility via a span of isomorphisms. -/
theorem IsoA.push_conj {X Y W : C} {p : Sb X} {q : Sb Y} (a : IsoA X W) (b : IsoA Y W)
    (h : a.hom.push p = b.hom.push q) :
    (a.trans b.symm).hom.push p = q := by
  change (a.hom ≫ₐ b.inv).push _ = _
  rw [Mor.seq_push, h, ← Mor.seq_push]
  simp

namespace BiAF

variable {F : BiAF C D E}

lemma Exact.push_sub_right (e : F.Exact) {X X' : C} {Y Y' : D}
    (f : Mor X X') (g : Mor Y Y') (hg : g.Epic) (p : Sb X) :
    (F.map f g).push ((F.right Y).sub p) = (F.right Y').sub (f.push p) := by
  rw [← F.right_left_map, Mor.seq_push, ← (e.right Y).sub_push]
  exact e.flip.push_left_of_epic hg _

lemma Exact.push_sub_left (e : F.Exact) {X X' : C} {Y Y' : D}
    (f : Mor X X') (g : Mor Y Y') (hf : f.Epic) (p : Sb Y) :
    (F.map f g).push ((F.left X).sub p) = (F.left X').sub (g.push p) :=
  e.flip.push_sub_right g f hf p

variable {G : AF C' C} {H : AF D' D}

omit [Abel D] [Abel D'] in
lemma pre_right_sub (F : BiAF C D E) (g : G.Exact) (H : AF D' D)
    (Y) {X} (p : Sb X) :
    ((F.pre G H).right Y).sub p = (F.right (H Y)).sub (G.sub p) := by
  rw [← g.seq_sub]
  change (F.map (G.map p.incl) (H.map (aid Y))).range = _
  rw [H.map_aid]
  rfl

omit [Abel C] [Abel C'] in
lemma pre_left_sub (F : BiAF C D E) (G : AF C' C) (h : H.Exact)
    (X) {Y} (p : Sb Y) :
    ((F.pre G H).left X).sub p = (F.left (G X)).sub (H.sub p) :=
  F.flip.pre_right_sub h G X p

end BiAF
end OAI.NumberTheory.Langlands
