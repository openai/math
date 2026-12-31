module

public import OAI.NumberTheory.Langlands.AG.GD.Pair
public import OAI.NumberTheory.Langlands.AG.Fluid.Mark
import OAI.NumberTheory.Langlands.AG.Locally
import OAI.NumberTheory.Langlands.AG.Separated

/-!
# Triangles

Given a boundary, construct a scheme classifying triangles. First take
a pushout apex over two sides; then use pair space for third. This scheme
needn't be affine; it's qcqs in the GoodNet case.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Fluid Fluid.Cover Space

namespace GD

open Langlands

variable {k : Type} [CommRing k] {X Y : Space k} {G : GD X} {H : GD Y}
  {A B C D : CommAlgCat.{0} k} {x : X A} {y : X B} {z : X C}

abbrev flatMark (G : GD X) : Mark G.token where
  obj A := {x : X A // Flat (ofPoint x)}
  app i := i.val

def select (G : GD X) : G.flatMark.Selector :=
  fun e => Flat (ofPoint (Pair.assign e.l e.r))

private lemma apex (f : G.token.hom x y) (g : G.token.hom x z)
    (hy : Flat (ofPoint y)) (hg : FF ⌊g⌋ₐ) :
    ∃ (P : _) (u : X P) (l : G.token.hom y u) (r : G.token.hom z u),
      Flat (ofPoint u) ∧ f ≫ₐ l = g ≫ₐ r ∧
        ∀ {D : _} {w : X D} (a : G.token.hom y w) (b : G.token.hom z w),
          f ≫ₐ a = g ≫ₐ b → ∃ c, l ≫ₐ c = a ∧ r ≫ₐ c = b := by
  have s := IsPushout.of_hasPushout ⌊f⌋ₐ ⌊g⌋ₐ
  let l := G.jump (x := y) (pushout.inl ⌊f⌋ₐ ⌊g⌋ₐ) rfl
  obtain ⟨r, br, eq⟩ := (all_cart g).lift _ (f ≫ₐ l) s.w.symm
  refine ⟨_, _, l, r, Pair.flat_map hy (s.flip.ring_flat hg), eq.symm, ?_⟩

  intro D w a b h
  have m : ⌊f⌋ₐ ≫ ⌊a⌋ₐ = ⌊g⌋ₐ ≫ ⌊b⌋ₐ := congrArg G.token.base h
  obtain ⟨c, bc, e⟩ := (all_cart l).lift _ a (pushout.inl_desc _ _ m)
  refine ⟨c, e, (all_cart g).ext (by erw [base_comp, br, bc]; exact pushout.inr_desc ..) ?_⟩
  erw [← Fluid.assoc, eq, Fluid.assoc, e, h]

variable {i : G.flatMark.obj A} {j : G.flatMark.obj B} {m : G.flatMark.obj C}
  (e : Mark.Edge i j) (d : Mark.Edge j m) (t : Mark.Edge i m)

lemma selected_legs (g : G.CanNet) (h : G.select e) : FF ⌊e.l⌋ₐ ∧ FF ⌊e.r⌋ₐ :=
  Pair.flat_legs g i.property j.property h

/-- Classifier: projects to rings of three edges; triangles realize its
flat points; receives arbitrary triangles with correct ring maps. -/
structure Surface where
  space : Space k
  scheme : IsScheme space
  qcqs : G.GoodNet → QcqsScheme space
  L : space ⟶ Spec e.S
  M : space ⟶ Spec d.S
  R : space ⟶ Spec t.S
  realize {D : _} (p : space D) (hp : Flat (ofPoint p)) :
    ∃ (y : X D)
      (a : G.token.hom e.w.val y) (b : G.token.hom d.w.val y) (c : G.token.hom t.w.val y),
      Flat (ofPoint y) ∧ L.app p = ⌊a⌋ₐ ∧ M.app p = ⌊b⌋ₐ ∧ R.app p = ⌊c⌋ₐ ∧
        e.l ≫ₐ a = t.l ≫ₐ c ∧ e.r ≫ₐ a = d.l ≫ₐ b ∧ d.r ≫ₐ b = t.r ≫ₐ c
  classify {D : _} {y : X D}
    (a : G.token.hom e.w.val y) (b : G.token.hom d.w.val y) (c : G.token.hom t.w.val y)
    (hl : e.l ≫ₐ a = t.l ≫ₐ c) (hm : e.r ≫ₐ a = d.l ≫ₐ b) (hr : d.r ≫ₐ b = t.r ≫ₐ c) :
    ∃ p : space D, L.app p = ⌊a⌋ₐ ∧ M.app p = ⌊b⌋ₐ ∧ R.app p = ⌊c⌋ₐ

lemma exists_surface (g : G.CanNet) (hd : G.select d) (ht : G.select t) :
    Nonempty (Surface e d t) := by
  obtain ⟨P, u, l, r, fu, eq, joint⟩ := apex e.r d.l e.w.property (selected_legs _ g hd).1
  let h : G.pairSpace i.val m.val P := Pair.assign (e.l ≫ₐ l) (d.r ≫ₐ r)
  let W := pb (ofPoint h) (ofPoint (Pair.assign t.l t.r))
  let f : W ⟶ Spec P := pb.fst _ _
  let f' : W ⟶ Spec t.S := pb.snd _ _
  have hf : Flat f := Locally.pb_fst ht _
  refine ⟨⟨W, hf.representable.scheme, ?_, f ≫ Spec.map ⌊l⌋ₐ, f ≫ Spec.map ⌊r⌋ₐ, f', ?_, ?_⟩⟩
  · intro g'
    have := Pair.qcqs (x := i.val) g' m.property
    unfold W; infer_instance
  · intro D p hp
    let s := G.jump (x := u) (f.app p) rfl
    obtain ⟨c, bc, ec, rc⟩ := Pair.lift t.l t.r _ _ (f'.app p)
      (p.property.symm.trans (Pair.post (e.l ≫ₐ l) (d.r ≫ₐ r) s))
    refine ⟨_, l ≫ₐ s, r ≫ₐ s, c, Pair.flat_map fu (Pair.flat_eval hp hf),
      rfl, rfl, bc.symm, ?_, ?_, ?_⟩
    · erw [ec, Fluid.assoc]
    · erw [← Fluid.assoc, eq, Fluid.assoc]
    · erw [rc, Fluid.assoc]
  · intro D y a b c hl hm hr
    obtain ⟨s, rfl, rfl⟩ := joint _ _ hm
    refine ⟨⟨(⌊s⌋ₐ, ⌊c⌋ₐ), ?_⟩, rfl, rfl, rfl⟩
    refine (Pair.post (e.l ≫ₐ l) (d.r ≫ₐ r) s).trans (Eq.trans ?_ (Pair.post t.l t.r c).symm)
    erw [Fluid.assoc, hl, Fluid.assoc, hr]

end GD
end OAI.NumberTheory.Langlands.AG
