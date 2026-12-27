module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.SensorNear
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Reflection
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Virtual


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.Log

namespace Cursor
open Category

variable {A B C D : Type*} [Category* A] [Category* B] [Preadditive B]
    [Category* C] [Category* D] [Preadditive D]
    {F : A ⥤ B} {G : C ⥤ D}

def op (S : Cursor F) : Cursor F.op where
  tick {X Y} f := (S.tick (X := Y.unop) (Y := X.unop) f.unop).op
  tick_map f := congrArg Quiver.Hom.op (S.tick_map f.unop)
  tick_comp {X Y Z} f g := congrArg Quiver.Hom.op (S.tick_comp
    (X := Z.unop) (Y := Y.unop) (Z := X.unop) g.unop f.unop)
  tick_add {X Y} f g := congrArg Quiver.Hom.op (S.tick_add
    (X := Y.unop) (Y := X.unop) f.unop g.unop)

lemma Solves.op {S : Cursor F} (h : S.Solves) : S.op.Solves where
  affine {X Y} c a b := by
    obtain ⟨g,hg⟩ := h.affine (X := Y.unop) (Y := X.unop) c.unop b.unop a.unop
    rw [← assoc] at hg
    exact ⟨g.op,congrArg Quiver.Hom.op hg⟩
  descend {X Y} q hq := by
    obtain ⟨f,hf⟩ := h.descend (X := Y.unop) (Y := X.unop) q.unop
      (congrArg Quiver.Hom.unop hq)
    exact ⟨f.op,congrArg Quiver.Hom.op hf⟩

/-- Faithful comparison from repeated models to repeated sensors,
commuting with repetition itself and with tick. -/
structure Comparison (S : Cursor F) (T : Cursor G) (L : A ⥤ C) where
  read {X Y : A} : (F.obj X ⟶ F.obj Y) → (G.obj (L.obj X) ⟶ G.obj (L.obj Y))
  faithful {X Y : A} : Function.Injective (read (X := X) (Y := Y))
  read_comp {X Y Z : A} (f : F.obj X ⟶ F.obj Y) (g : F.obj Y ⟶ F.obj Z) :
    read (f ≫ g) = read f ≫ read g
  read_map {X Y : A} (f : X ⟶ Y) : read (F.map f) = G.map (L.map f)
  read_tick {X Y : A} (f : F.obj X ⟶ F.obj Y) : read (S.tick f) = T.tick (read f)

namespace Comparison

variable {S : Cursor F} {T : Cursor G} {L : A ⥤ C} (M : Comparison S T L)

def op : Comparison S.op T.op L.op where
  read {X Y} f := (M.read (X := Y.unop) (Y := X.unop) f.unop).op
  faithful {X Y} _ _ h := congrArg Quiver.Hom.op (M.faithful
    (X := Y.unop) (Y := X.unop) (congrArg Quiver.Hom.unop h))
  read_comp {X Y Z} f g := congrArg Quiver.Hom.op (M.read_comp
    (X := Z.unop) (Y := Y.unop) (Z := X.unop) g.unop f.unop)
  read_map f := congrArg Quiver.Hom.op (M.read_map f.unop)
  read_tick {X Y} f := congrArg Quiver.Hom.op (M.read_tick (X := Y.unop) (Y := X.unop) f.unop)

variable (h : S.Solves) {X Y : A} {W : C}
include h

lemma descend [G.Faithful] (f : L.obj X ⟶ L.obj Y) (q : F.obj X ⟶ F.obj Y)
    (hq : M.read q = G.map f) :
    ∃ g : X ⟶ Y, L.map g = f := by
  obtain ⟨g,hg⟩ := h.descend q (M.faithful (by rw [M.read_tick,hq,T.tick_map]))
  exact ⟨g,G.map_injective (by rw [← M.read_map,hg,hq])⟩

lemma projector [F.Faithful] (i : W ⟶ L.obj X) (p : G.obj (L.obj X) ⟶ G.obj W)
    (hp : G.map i ≫ p = 𝟙 _) (q : F.obj X ⟶ F.obj X)
    (hq : M.read q = p ≫ G.map i) :
    ∃ (d : X ⟶ X), d ≫ d = d ∧
      ∃ r : G.obj (L.obj X) ⟶ G.obj W, G.map i ≫ r = 𝟙 _ ∧
        r ≫ G.map i = G.map (L.map d) := by
  have hp' : G.map i ≫ T.tick p = 𝟙 _ :=
    by simpa only [T.tick_comp,T.tick_map,T.tick_id] using congrArg T.tick hp
  have hq' : M.read (S.tick q) = T.tick p ≫ G.map i :=
    by rw [M.read_tick,hq,T.tick_comp,T.tick_map]
  obtain ⟨t,ht,hqt,htq⟩ := h.stable_image q
    (M.faithful (by rw [M.read_comp,hq,assoc,← assoc (G.map i),hp,id_comp]))
    (M.faithful (by rw [M.read_comp,hq,hq',assoc,← assoc (G.map i),hp',id_comp]))
    (M.faithful (by rw [M.read_comp,hq,hq',assoc,← assoc (G.map i),hp,id_comp]))

  obtain ⟨d,hd⟩ := h.descend t ht
  have hitt : G.map i ≫ M.read t = G.map i := by
    have hi : G.map i ≫ M.read q = G.map i := by rw [hq,← assoc,hp,id_comp]
    rw [← hi,assoc,← M.read_comp,hqt]
  refine ⟨d,F.map_injective ?_,M.read t ≫ p, by rw [← assoc,hitt,hp],?_⟩
  · rw [F.map_comp,hd]
    conv_lhs => lhs; rw [← htq]
    rw [assoc,hqt,htq]
  · rw [assoc,← hq,← M.read_comp,htq,← hd,M.read_map]

variable [F.Faithful] [G.Faithful] [IsIdempotentComplete A] [Balanced C]

lemma descend_mono (i : W ⟶ L.obj X) (p : G.obj (L.obj X) ⟶ G.obj W)
    (hp : G.map i ≫ p = 𝟙 _) (q : F.obj X ⟶ F.obj X)
    (hq : M.read q = p ≫ G.map i) :
    ∃ (Z : A) (e : L.obj Z ≅ W) (g : Z ⟶ X),
      IsSplitMono g ∧ L.map g = e.hom ≫ i := by
  obtain ⟨d,hd,r,hr₁,hr₂⟩ := M.projector h i p hp q hq
  obtain ⟨Z,g,a,hga,rfl⟩ := IsIdempotentComplete.idempotents_split X d hd
  rw [L.map_comp,G.map_comp] at hr₂
  let u := i ≫ L.map a
  have hui : u ≫ L.map g = i := G.map_injective (by
    rw [G.map_comp,show u = i ≫ L.map a from rfl,G.map_comp,assoc,
      ← hr₂,← assoc,hr₁,id_comp])
  have hga' : G.map (L.map g) ≫ G.map (L.map a) = 𝟙 _ := by
    rw [← G.map_comp, ← L.map_comp,hga,L.map_id,G.map_id]
  have : IsIso (G.map u) := by
    refine ⟨G.map (L.map g) ≫ r,?_,?_⟩
    · rw [← assoc,← G.map_comp,hui,hr₁]
    · unfold u
      rw [G.map_comp,assoc,← assoc r,hr₂,assoc,hga',comp_id,hga']

  have : IsIso u := (isIso_iff_mono_and_epi u).mpr
    ⟨G.mono_of_mono_map inferInstance,G.epi_of_epi_map inferInstance⟩
  refine ⟨Z,(asIso u).symm,g,.mk' ⟨a,hga⟩,?_⟩
  change _ = inv u ≫ i
  rw [← hui,IsIso.inv_hom_id_assoc]

lemma descend_epi (p : L.obj X ⟶ W) (i : G.obj W ⟶ G.obj (L.obj X))
    (hi : i ≫ G.map p = 𝟙 _) (q : F.obj X ⟶ F.obj X)
    (hq : M.read q = G.map p ≫ i) :
    ∃ (Z : A) (e : L.obj Z ≅ W) (g : X ⟶ Z),
      IsSplitEpi g ∧ L.map g = p ≫ e.inv := by
  obtain ⟨Z,e,g,hg,he⟩ := M.op.descend_mono (X := Opposite.op X)
    h.op p.op i.op (congrArg Quiver.Hom.op hi) q.op (congrArg Quiver.Hom.op hq)
  refine ⟨Z.unop,e.unop.symm,g.unop,.mk' ⟨(retraction g).unop,?_⟩,
    congrArg Quiver.Hom.unop he⟩
  exact congrArg Quiver.Hom.unop (IsSplitMono.id g)

end Comparison
end Cursor

namespace SensorSystem.Measures

variable {D : Type*} {C : D → Type*} [∀ d, Category* (C d)] [∀ d, Abelian (C d)]
    {R : Type*} [Ring R] {I : Type} {L : Plot R} {r : Rank R} {b : Budget I}
    {S : I → Subring R}
    {F : SensorSystem R C}
    (h : F.Measures r)
    (hf : F.Faithful)
    (hc : Complete L r)
    (hs : ∀ i, r.Closed (S i))
    {X Y : VP L b S} {W : SensorPi C I}

def cursor (E : SizeSystem C) (b : Budget I) : Cursor (E.echo b) where
  tick f := (E.pull Budget.tick b.error_tick).map f
  tick_map f := E.pull_map Budget.tick b.error_tick ((SensorPi.pull Prod.fst).map f)
  tick_comp f g := (E.pull Budget.tick b.error_tick).map_comp f g
  tick_add _ _ := (E.pull Budget.tick b.error_tick).map_add

include h in
def compare (b : Budget I) (S : I → Subring R) (L : Plot R) :
    Cursor.Comparison (r.cursor (L := L) (S := S) b) (cursor F.toSizeSystem b) F.sense where
  read f := (h.realize b.error).map f
  faithful he := (h.realize b.error).map_injective he
  read_comp f g := (h.realize b.error).map_comp f g
  read_map f := h.square_map f
  read_tick f := h.realize_pull b.error Budget.tick b.tick_le (fun _ => le_rfl) b.error_tick f

include h hf hc hs

/-- An arrow lifting near, between ordinary models, lifts ordinarily.
(The lift is unique by sense_faithful; and its echo is q by square_map
and faithfulness of realize.) -/
public theorem descend (f : F.sense.obj X ⟶ F.sense.obj Y)
    (q : (r.echo b).obj X ⟶ (r.echo b).obj Y)
    (hq : (h.realize b.error).map q = (F.echo b).map f) :
    ∃ g : X ⟶ Y, F.sense.map g = f := by
  have := F.echo_faithful b hf
  exact (h.compare b S L).descend (hc.solves hs b) f q hq

/-- Descent of a summand via a mono. It suffices to exhibit the splitting
after repeating down to the quotient; only a projector need lift there.

In particular if W has a model near, and echoed i lifts to a split mono
from that model, we obtain an ordinary model of W. On echoing, this model
is equivalent to the given one (use the two splittings). -/
public theorem descend_mono (i : W ⟶ F.sense.obj X)
    (p : (F.echo b).obj (F.sense.obj X) ⟶ (F.echo b).obj W)
    (hp : (F.echo b).map i ≫ p = 𝟙 _)
    (q : (r.echo b).obj X ⟶ (r.echo b).obj X)
    (hq : (h.realize b.error).map q = p ≫ (F.echo b).map i) :
    ∃ (Z : VP L b S) (e : F.sense.obj Z ≅ W) (g : Z ⟶ X),
      IsSplitMono g ∧ F.sense.map g = e.hom ≫ i := by
  have := F.echo_faithful b hf
  exact (h.compare b S L).descend_mono (hc.solves hs b) i p hp q hq

/-- Descent of a summand via an epi. -/
public theorem descend_epi (p : F.sense.obj X ⟶ W)
    (i : (F.echo b).obj W ⟶ (F.echo b).obj (F.sense.obj X))
    (hi : i ≫ (F.echo b).map p = 𝟙 _)
    (q : (r.echo b).obj X ⟶ (r.echo b).obj X)
    (hq : (h.realize b.error).map q = (F.echo b).map p ≫ i) :
    ∃ (Z : VP L b S) (e : F.sense.obj Z ≅ W) (g : X ⟶ Z),
      IsSplitEpi g ∧ F.sense.map g = p ≫ e.inv := by
  have := F.echo_faithful b hf
  exact (h.compare b S L).descend_epi (hc.solves hs b) p i hi q hq

end SensorSystem.Measures
end BSD.Log

end OAI.NumberTheory.BirchSwinnertonDyer
