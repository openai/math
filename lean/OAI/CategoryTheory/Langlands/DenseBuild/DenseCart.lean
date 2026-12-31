module

public import OAI.NumberTheory.Langlands.AF.SubquotDense
public import OAI.NumberTheory.Langlands.AFBasic

/-!
# Strict inclusions and quotients of exact functors
-/

public section

namespace OAI.CategoryTheory.Langlands.DenseBuild

open NumberTheory.Langlands

open scoped Ac

universe u
variable {C D E : Ac.{u}} [Abel D] [Abel E] {F : AF C D} {G H L : AF D E}

/-- Properties of a subfunctor sufficient to propagate identities between
subfunctors from a dense family. -/
structure Strict (G : AF D E) (s : ∀ X, Sb (G X)) : Prop where
  nat {X Y} (f : Mor X Y) : (G.map f).push (s X) ≤ s Y
  pull {X Y} {f : Mor X Y} (hf : f.Monic) : s X = (G.map f).pull (s Y)
  push {X Y} {f : Mor X Y} (hf : f.Epic) : s Y = (G.map f).push (s X)

lemma Strict.eq (d : F.SubquotDense) {s t} (hs : Strict G s) (ht : Strict G t)
    (e : ∀ X, s (F X) = t (F X)) (Y) : s Y = t Y := by
  obtain ⟨X, Z, i, q, hi, hq⟩ := d Y
  rw [hs.push hq, hs.pull hi, ht.push hq, ht.pull hi, e]

variable {a : AT G H}

@[expose] def Cart (a : AT G H) : Prop :=
  ∀ {X} (p : Sb X), G.sub p = (a.app X).pull (H.sub p)

@[expose] def Cocart (a : AT G H) : Prop :=
  ∀ {X} (p : Sb X), H.sub p = (a.app X).push (G.sub p)

lemma Cart.dense (d : F.SubquotDense) (g : G.Exact) (h : H.Exact) (a : AT G H)
    (e : ∀ {X} (p : Sb (F X)), G.sub p = (a.app (F X)).pull (H.sub p)) :
    Cart a := by
  intro Y p
  obtain ⟨X, Z, i, q, hi, hq⟩ := d Y
  apply (g.map_epic hq).pull_injective
  rw [← g.sub_pull, ← Mor.seq_pull, a.natural, Mor.seq_pull, ← h.sub_pull,
    ← hi.pull_push (q.pull p), g.sub_pull, h.sub_pull, e, ← Mor.seq_pull, a.natural,
    Mor.seq_pull]

lemma Cocart.dense (d : F.SubquotDense) (g : G.Exact) (h : H.Exact) (a : AT G H)
    (e : ∀ {X} (p : Sb (F X)), H.sub p = (a.app (F X)).push (G.sub p)) :
    Cocart a := by
  intro Y p
  obtain ⟨X, Z, i, q, hi, hq⟩ := d Y
  have e' (s : Sb Z) : H.sub s = (a.app Z).push (G.sub s) := by
    apply (h.map_monic hi).push_injective
    rw [← Mor.seq_push, ← a.natural, Mor.seq_push, ← g.sub_push, ← h.sub_push, e]
  rw [← hq.push_pull p, h.sub_push, e', ← Mor.seq_push, ← a.natural, Mor.seq_push, g.sub_push]

lemma Cart.monic (e : Cart a) (X) : (a.app X).Monic := by
  rw [Mor.monic_iff_ker]
  simpa using (e (⊥ : Sb X)).symm

lemma Cocart.epic (e : Cocart a) (X) : (a.app X).Epic := by
  rw [Mor.epic_iff_range]
  simpa using (e (⊤ : Sb X)).symm

lemma Cart.strict (e : Cart a) (g : G.Exact) (h : H.Exact) :
    Strict H (fun X => (a.app X).range) := by
  have u {X Y} (f : Mor X Y) :
      (H.map f).push (a.app X).range = (H.map f).range ⊓ (a.app Y).range := by
    rw [← Mor.range_seq, ← a.natural, Mor.range_seq, ← g.sub_range, e, h.sub_range,
      Mor.push_pull]
  exact {
    nat f := by rw [u]; exact inf_le_right
    pull hf := by
      apply (h.map_monic hf).push_injective
      rw [u, Mor.push_pull, inf_comm]
    push hf := by rw [u, (h.map_epic hf).range, top_inf_eq]
  }

lemma Cocart.strict (e : Cocart a) (g : G.Exact) (h : H.Exact) :
    Strict G (fun X => (a.app X).ker) := by
  have u {X Y} (f : Mor X Y) :
      (G.map f).pull (a.app Y).ker = (G.map f).ker ⊔ (a.app X).ker := by
    rw [← Mor.ker_seq, a.natural, Mor.ker_seq, ← h.sub_ker, e, g.sub_ker,
      Mor.pull_push]
  exact {
    nat f := by rw [Mor.push_le_iff, u]; exact le_sup_right
    pull hf := by rw [u, (g.map_monic hf).ker, bot_sup_eq]
    push hf := by
      apply (g.map_epic hf).pull_injective
      rw [u, Mor.pull_push, sup_comm]
  }

lemma dense_short (d : F.SubquotDense) (g : G.Exact) (h : H.Exact) (l : L.Exact)
    (a : AT G H) (b : AT H L) (c : Cart a) (k : Cocart b)
    (e : ∀ X, ExactA (a.app (F X)) (b.app (F X))) (Y) :
    ShortExactA (a.app Y) (b.app Y) :=
  ⟨c.monic Y, ExactA.iff_range.mpr
    (Strict.eq d (c.strict g h) (k.strict h l) (fun X => (e X).range) Y),
    k.epic Y⟩

lemma pull_of_iso {X Y X' Y' : E} (i : IsoA X X') (j : IsoA Y Y') {f : Mor X Y}
    {f' : Mor X' Y'} (sq : f ≫ₐ j.hom = i.hom ≫ₐ f')
    {s t} (e : i.hom.push s = f'.pull (j.hom.push t)) : s = f.pull t := by
  rw [← i.hom_monic.pull_push s, e, ← Mor.seq_pull, ← sq, Mor.seq_pull,
    j.hom_monic.pull_push]

lemma push_of_iso {X Y X' Y' : E} (i : IsoA X X') (j : IsoA Y Y') {f : Mor X Y}
    {f' : Mor X' Y'} (sq : f ≫ₐ j.hom = i.hom ≫ₐ f')
    {s t} (e : j.hom.push t = f'.push (i.hom.push s)) : t = f.push s := by
  apply j.hom_monic.push_injective
  rw [← Mor.seq_push, sq, Mor.seq_push, e]

end OAI.CategoryTheory.Langlands.DenseBuild
