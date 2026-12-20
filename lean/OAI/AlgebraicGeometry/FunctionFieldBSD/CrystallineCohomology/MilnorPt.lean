module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.Milnor
public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.HomOver
/-!
# Closed gluing for affine test points of a group
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function


namespace OAI.NumberTheory.Transcendence.AGp

open Scheme.Milnor RingHom

variable {K R A B : Type} [CommRing K] [CommRing R] [CommRing A] [CommRing B]
  {G : AGp (Sp K)} {f : R →+* A} {g : R →+* B}
  {r : K →+* R} {a : K →+* A} {b : K →+* B}

lemma at_ext_closed (hf : Surjective f) (hg : Surjective g)
    (h : ker f ⊓ ker g = ⊥) (e : f.comp r = a) (e' : g.comp r = b)
    {x y : G.atPt r}
    (ha : G.mapPt f e x = G.mapPt f e y)
    (hb : G.mapPt g e' x = G.mapPt g e' y) : x = y :=
  pt.ext (Scheme.Milnor.ext hf hg h (congrArg pt.val ha) (congrArg pt.val hb))

lemma glue_closed (hf : Surjective f) (hg : Surjective g)
    (h : ker f ⊓ ker g = ⊥) (e : f.comp r = a) (e' : g.comp r = b)
    (x : G.atPt a) (y : G.atPt b)
    (agree : ∀ {C : Type} [CommRing C] {c : K →+* C} (i : A →+* C) (j : B →+* C),
      i.comp f = j.comp g → ∀ (hi : i.comp a = c) (hj : j.comp b = c),
        G.mapPt i hi x = G.mapPt j hj y) :
    ∃ z : G.atPt r, G.mapPt f e z = x ∧ G.mapPt g e' z = y := by
  subst a b
  obtain ⟨z,hx,hy⟩ := glue hf hg h (x := x.val) (y := y.val) (by
    intro C _ i j hij
    exact congrArg pt.val (agree i j hij rfl (by rw [← RingHom.comp_assoc,← RingHom.comp_assoc,hij])))
  refine ⟨⟨z,Scheme.Milnor.ext hf hg h ?_ ?_⟩,pt.ext hx,pt.ext hy⟩
  · rw [← Scheme.pt.pt_map,hx,x.property,Sp.pt_map]
  · rw [← Scheme.pt.pt_map,hy,y.property,Sp.pt_map]

lemma exists_joint_quotient (hf : Surjective f) (hg : Surjective g) :
    ∃ (P : Type) (_ : CommRing P) (q : R →+* P) (u : P →+* A) (v : P →+* B),
      Surjective q ∧ u.comp q = f ∧ v.comp q = g ∧
      Surjective u ∧ Surjective v ∧ ker u ⊓ ker v = ⊥ := by
  let F := f.prod g
  exact ⟨F.range, _, F.rangeRestrict, (RingHom.fst ..).comp F.range.subtype,
    (RingHom.snd ..).comp F.range.subtype, F.rangeRestrict_surjective,rfl,rfl,
    Surjective.of_comp (g := F.rangeRestrict) hf,
    Surjective.of_comp (g := F.rangeRestrict) hg, bot_unique fun _ hx =>
      Ideal.mem_bot.mpr (Subtype.ext (Prod.ext (mem_ker.mp hx.1) (mem_ker.mp hx.2)))⟩

end OAI.NumberTheory.Transcendence.AGp
