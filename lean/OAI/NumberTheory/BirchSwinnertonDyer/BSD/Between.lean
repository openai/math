module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Valid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TunnelUnit

/-!
# Functoriality in morphisms of raw frames

A morphism follows a tunnel of exact functors preserving enough (co)limits.
To prove coherence (including across 2-cells) we test triangles over
the corresponding composition 2-cell.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category
open BSD.SharedCat

namespace BSD.SharedCat
section
variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
    {F : A ⥤ B} {G : B ⥤ C} {H : A ⥤ C}
    {x x' : A} {y y' : B} {z z' : C}

/-- Compatibility over a natural transformation. -/
def Arc (η : F ⋙ G ⟶ H) (f : F.obj x ⟶ y) (g : G.obj y ⟶ z) (h : H.obj x ⟶ z) : Prop :=
  G.map f ≫ g = η.app x ≫ h

namespace Arc
variable {η : F ⋙ G ⟶ H} {f : F.obj x ⟶ y} {g : G.obj y ⟶ z} {h : H.obj x ⟶ z}
  {f' : F.obj x' ⟶ y'} {g' : G.obj y' ⟶ z'} {h' : H.obj x' ⟶ z'}
  {a : x ⟶ x'} {b : y ⟶ y'} {c : z ⟶ z'}
  (fw : F.map a ≫ f' = f ≫ b)
  (gw : G.map b ≫ g' = g ≫ c)
  (hw : H.map a ≫ h' = h ≫ c)

@[reassoc] lemma w (p : Arc η f g h) : G.map f ≫ g = η.app x ≫ h := p


include fw gw hw

lemma pre (p : Arc η f g h) :
    G.map (F.map a) ≫ G.map f' ≫ g' =
      G.map (F.map a) ≫ η.app x' ≫ h' := by
  conv_lhs => rw [← G.map_comp_assoc, fw, G.map_comp_assoc, gw, p.w_assoc, ← hw]
  exact (η.naturality_assoc a h').symm

lemma post (p : Arc η f' g' h') :
    (G.map f ≫ g) ≫ c = (η.app x ≫ h) ≫ c := by
  rw [assoc, ← gw, ← G.map_comp_assoc, ← fw, G.map_comp_assoc, p.w, assoc, ← hw]
  exact η.naturality_assoc a h'
end Arc

namespace SqIso
variable {A' B' C' : Type*} [Category* A'] [Category* B'] [Category* C']
  {i : A ⥤ A'} {j : B ⥤ B'} {k : C ⥤ C'}
  {F' : A' ⥤ B'} {G' : B' ⥤ C'} {H' : A' ⥤ C'}
  (α : SqIso i j F F')
  (β : SqIso j k G G')
  (γ : SqIso i k H H')

def up (f : F.obj x ⟶ y) :
    F'.obj (i.obj x) ⟶ j.obj y :=
  (α.app x).hom ≫ j.map f

instance (f : F.obj x ⟶ y) [IsIso f] : IsIso (α.up f) := by
  unfold up; infer_instance

@[reassoc] lemma up_square {f : F.obj x ⟶ y} {f' : F.obj x' ⟶ y'}
    {a : x ⟶ x'} {b : y ⟶ y'} (w : F.map a ≫ f' = f ≫ b) :
    F'.map (i.map a) ≫ α.up f' = α.up f ≫ j.map b := by
  unfold up
  rw [α.naturality_assoc, ← j.map_comp, w, j.map_comp, assoc]

lemma id_up (a : x ⟶ x') :
    (SqIso.id i).up (x := x) a = i.map a :=
  id_comp _

lemma h_up {A'' B'' : Type*} [Category* A''] [Category* B'']
    {i' : A' ⥤ A''} {j' : B' ⥤ B''} {F'' : A'' ⥤ B''}
    (α' : SqIso i' j' F' F'') (f : F.obj x ⟶ y) :
    (α.h α').up f = α'.up (α.up f) := by
  change ((α'.app _).hom ≫ j'.map (α.app x).hom) ≫ j'.map (j.map f) =
    (α'.app _).hom ≫ j'.map ((α.app x).hom ≫ j.map f)
  rw [j'.map_comp, assoc]

lemma v_up (f : F.obj x ⟶ y) (g : G.obj y ⟶ z) :
    (α.v β).up (x := x) (G.map f ≫ g) = G'.map (α.up f) ≫ β.up g := by
  change (G'.map (α.app x).hom ≫ (β.app _).hom) ≫ k.map (G.map f ≫ g) =
    G'.map ((α.app x).hom ≫ j.map f) ≫ (β.app y).hom ≫ k.map g
  rw [G'.map_comp_assoc, β.naturality_assoc, k.map_comp, assoc]


lemma up_arc {η : F ⋙ G ⟶ H} {η' : F' ⋙ G' ⟶ H'}
    (e : (α.v β).Compatible γ η η')
    {f : F.obj x ⟶ y} {g : G.obj y ⟶ z} {h : H.obj x ⟶ z}
    (a : Arc η f g h) :
    Arc η' (α.up f) (β.up g) (γ.up h) := by
  unfold Arc
  rw [← v_up,a.w]
  unfold up
  rw [e.w_assoc,k.map_comp]

end SqIso
end

namespace Tunnel
universe v
variable {C D E : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    {T : Tunnel C D} {U : Tunnel D E} {V : Tunnel C E}

attribute [local instance_reducible] Tunnel.id Tunnel.comp


lemma arc_basePro (η : T.comp U ⟶ V)
    {x y z} {f : T.base.obj x ⟶ y} {g : U.base.obj y ⟶ z} {h : V.base.obj x ⟶ z}
    (a : Arc η.base f g h) :
    Arc η.pro (T.basePro.up f) (U.basePro.up g) (V.basePro.up h) := by
  refine SqIso.up_arc _ _ _ ?_ a
  have := η.basePro
  rwa [comp_basePro] at this

lemma id_up_basePro {x y : C} (f : x ⟶ y) :
    (id C).basePro.up (x := x) f = Pro.const.map f := by
  rw [id_basePro]
  exact SqIso.id_up _

lemma arc_proIP (η : T.comp U ⟶ V)
    {x y z} {f : T.pro.obj x ⟶ y} {g : U.pro.obj y ⟶ z} {h : V.pro.obj x ⟶ z}
    (a : Arc η.pro f g h) :
    Arc η.ip (T.proIP.up f) (U.proIP.up g) (V.proIP.up h) := by
  refine SqIso.up_arc _ _ _ ?_ a
  have := η.proIP
  rwa [comp_proIP] at this

lemma id_up_proIP {x y : Pro C} (f : x ⟶ y) :
    (id C).proIP.up (x := x) f = Ind.yoneda.map f := by
  rw [id_proIP]
  exact SqIso.id_up _

lemma arc_ipPIP (η : T.comp U ⟶ V)
    {x y z} {f : T.ip.obj x ⟶ y} {g : U.ip.obj y ⟶ z} {h : V.ip.obj x ⟶ z}
    (a : Arc η.ip f g h) :
    Arc η.pip (T.ipPIP.up f) (U.ipPIP.up g) (V.ipPIP.up h) := by
  refine SqIso.up_arc _ _ _ ?_ a
  have := η.ipPIP
  rwa [comp_ipPIP] at this

lemma id_up_ipPIP {x y : IP C} (f : x ⟶ y) :
    (id C).ipPIP.up (x := x) f = Pro.const.map f := by
  rw [id_ipPIP]
  exact SqIso.id_up _

lemma arc_baseIP (η : T.comp U ⟶ V)
    {x y z} {f : T.base.obj x ⟶ y} {g : U.base.obj y ⟶ z} {h : V.base.obj x ⟶ z}
    (a : Arc η.base f g h) :
    Arc η.ip (T.baseIP.up f) (U.baseIP.up g) (V.baseIP.up h) := by
  refine SqIso.up_arc _ _ _ ?_ a
  have := η.baseIP
  rwa [comp_baseIP] at this

lemma id_up_baseIP {x y : C} (f : x ⟶ y) :
    (id C).baseIP.up (x := x) f = IP.const.map f := by
  rw [id_baseIP]
  exact SqIso.id_up _

lemma arc_basePIP (η : T.comp U ⟶ V)
    {x y z} {f : T.base.obj x ⟶ y} {g : U.base.obj y ⟶ z} {h : V.base.obj x ⟶ z}
    (a : Arc η.base f g h) :
    Arc η.pip (T.basePIP.up f) (U.basePIP.up g) (V.basePIP.up h) := by
  refine SqIso.up_arc _ _ _ ?_ a
  have := η.basePIP
  rwa [comp_basePIP] at this

lemma id_up_basePIP {x y : C} (f : x ⟶ y) :
    (id C).basePIP.up (x := x) f = PIP.const.map f := by
  rw [id_basePIP]
  exact SqIso.id_up _


lemma up_baseIP {x y} (f : T.base.obj x ⟶ y) :
    T.baseIP.up f = T.proIP.up (T.basePro.up f) :=
  SqIso.h_up ..

lemma up_basePIP {x y} (f : T.base.obj x ⟶ y) :
    T.basePIP.up f = T.ipPIP.up (T.baseIP.up f) :=
  SqIso.h_up ..

end Tunnel
end BSD.SharedCat
namespace BSD.P4.Rect

universe v
variable {p : Cfg}
    {C D E : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [Abelian C] [Abelian D] [Abelian E]
    {X : Raw p C} {Y : Raw p D} {Z : Raw p E}
    {x : Valid X} {y : Valid Y} {z : Valid Z}

structure Between (x : Valid X) (y : Valid Y) where
  t : Tunnel C D
  link : X.post t.base ⟶ Y

namespace Between
variable (a : Between x y)

/-- Base component. -/
abbrev here (i) : a.t.base.obj (X.obj i) ⟶ Y.obj i := a.link.app i

/-- Frames over this face have invertible components. -/
def IsoOn (f : Finset ℝ) : Prop :=
  ∀ i, i.face = f → IsIso (a.here i)

@[reassoc] lemma here_square {i j} (e : i ⟶ j) :
    a.t.base.map (X.map e) ≫ a.here j =
      a.here i ≫ Y.map e :=
  a.link.naturality e

/-- A triangle of comparisons. -/
structure Tri (a : Between x y) (b : Between y z) (c : Between x z) where
  η : a.t.comp b.t ⟶ c.t
  here (i) : Arc η.base (a.here i) (b.here i) (c.here i)


variable {a} {b : Between y z} {c : Between x z}


abbrev herePro (a : Between x y) (i) :
    a.t.pro.obj (Pro.const.obj (X.obj i)) ⟶ Pro.const.obj (Y.obj i) :=
  a.t.basePro.up (a.here i)

@[reassoc] lemma herePro_square (a : Between x y) {i j} (e : i ⟶ j) :
    a.t.pro.map (Pro.const.map (X.map e)) ≫ a.herePro j =
      a.herePro i ≫ Pro.const.map (Y.map e) :=
  a.t.basePro.up_square (a.here_square e)

lemma Tri.herePro (h : Tri a b c) (i) :
    Arc h.η.pro (a.herePro i) (b.herePro i) (c.herePro i) :=
  Tunnel.arc_basePro _ (h.here i)

lemma IsoOn.herePro {f} (h : a.IsoOn f) (i) (e : i.face = f) :
    IsIso (a.herePro i) := by
  have := h i e
  unfold Between.herePro
  infer_instance


abbrev hereIP (a : Between x y) (i) :
    a.t.ip.obj (IP.const.obj (X.obj i)) ⟶ IP.const.obj (Y.obj i) :=
  a.t.baseIP.up (a.here i)

@[reassoc] lemma hereIP_square (a : Between x y) {i j} (e : i ⟶ j) :
    a.t.ip.map (IP.const.map (X.map e)) ≫ a.hereIP j =
      a.hereIP i ≫ IP.const.map (Y.map e) :=
  a.t.baseIP.up_square (a.here_square e)

lemma Tri.hereIP (h : Tri a b c) (i) :
    Arc h.η.ip (a.hereIP i) (b.hereIP i) (c.hereIP i) :=
  Tunnel.arc_baseIP _ (h.here i)

lemma IsoOn.hereIP {f} (h : a.IsoOn f) (i) (e : i.face = f) :
    IsIso (a.hereIP i) := by
  have := h i e
  unfold Between.hereIP
  infer_instance


abbrev herePIP (a : Between x y) (i) :
    a.t.pip.obj (PIP.const.obj (X.obj i)) ⟶ PIP.const.obj (Y.obj i) :=
  a.t.basePIP.up (a.here i)

@[reassoc] lemma herePIP_square (a : Between x y) {i j} (e : i ⟶ j) :
    a.t.pip.map (PIP.const.map (X.map e)) ≫ a.herePIP j =
      a.herePIP i ≫ PIP.const.map (Y.map e) :=
  a.t.basePIP.up_square (a.here_square e)

lemma Tri.herePIP (h : Tri a b c) (i) :
    Arc h.η.pip (a.herePIP i) (b.herePIP i) (c.herePIP i) :=
  Tunnel.arc_basePIP _ (h.here i)

lemma IsoOn.herePIP {f} (h : a.IsoOn f) (i) (e : i.face = f) :
    IsIso (a.herePIP i) := by
  have := h i e
  unfold Between.herePIP
  infer_instance

end Between

variable {Y Z : Raw p C} {y : Valid Y} {z : Valid Z}

namespace Valid

@[instance_reducible]
def hom (x : Valid X) (y : Valid Y) (f : X ⟶ Y) : Between x y :=
  ⟨Tunnel.id C,f⟩


lemma hom_herePro (x : Valid X) (y : Valid Y) (f : X ⟶ Y) (i) :
    (x.hom y f).herePro i = Pro.const.map (f.app i) :=
  Tunnel.id_up_basePro (f.app i)

lemma hom_hereIP (x : Valid X) (y : Valid Y) (f : X ⟶ Y) (i) :
    (x.hom y f).hereIP i = IP.const.map (f.app i) :=
  Tunnel.id_up_baseIP (f.app i)

lemma hom_herePIP (x : Valid X) (y : Valid Y) (f : X ⟶ Y) (i) :
    (x.hom y f).herePIP i = PIP.const.map (f.app i) :=
  Tunnel.id_up_basePIP (f.app i)

end Valid

structure RawSeq (x : Valid X) (y : Valid Y) (z : Valid Z) where
  f : X ⟶ Y
  g : Y ⟶ Z
  exact (i) : IsSES (f.app i) (g.app i)

namespace RawSeq
variable (w : RawSeq x y z)
abbrev a := x.hom y w.f
abbrev b := y.hom z w.g

end RawSeq
end BSD.P4.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
