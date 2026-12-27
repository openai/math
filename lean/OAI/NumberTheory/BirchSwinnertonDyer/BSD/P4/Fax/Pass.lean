module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SkipRep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Receiver

/-!
# Passing presentations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
open _root_.CategoryTheory CategoryTheory P2 Skip Log

universe h
variable {P Q R : Type*} [Category.{h} P] [Category.{h} Q] [Category.{h} R]
  [Preadditive P] [Preadditive Q] [Preadditive R]
  {X X' : Obj P} {Y Y' : Obj Q} {Z : Obj R} {x x' : P} {y y' : Q} {z : R}
  {F : P ⥤ Q} {G : Q ⥤ R} {H : P ⥤ R} [F.Additive] [G.Additive] [H.Additive]

structure Pass (r : RepBy X x) (s : RepBy Y y)
    (u : Skip X Y) (F : P ⥤ Q) [F.Additive] (f : F.obj x ⟶ y) : Prop where
  thru : u ≫ₛ s.skip = r.skip ≫ₛ repSkip F f

namespace Pass

lemma next (r : RepBy X x) (F : P ⥤ Q) [F.Additive] (e : (Obj.change F).obj X ≅ Y) :
    Pass r ((r.change F).pre e.symm) (Skip.mk (Obj.change F) e.hom) F (𝟙 _) :=
  ⟨r.push_skip F e⟩


variable {r : RepBy X x} {r' : RepBy X' x'} {s : RepBy Y y} {s' : RepBy Y' y'}
  {t : RepBy Z z} {u : Skip X Y} {v : Skip Y Z} {w : Skip X Z} {u' : Skip X' Y'}
  {f : F.obj x ⟶ y} {f' : F.obj x' ⟶ y'} {g : G.obj y ⟶ z}

lemma seq (l : Pass r s u F f) (k : Pass s t v G g) :
    Pass r t (u ≫ₛ v) (F ⋙ G) (G.map f ≫ g) :=
  ⟨by rw [Skip.assoc,k.thru,reassoc l.thru,repSkip_seq]⟩

lemma send (l : Pass r s u F f) (k : Pass r' s' u' F f') {a : X ⟶ X'} {b : Y ⟶ Y'}
    (e : here a ≫ₛ u' = u ≫ₛ here b) :
    F.map (r.send r' a) ≫ f' = f ≫ s.send s' b := by
  rw [← repSkip_square]
  refine r.tight.cancel rfl ?_
  rw [← reassoc (r.rel_send r' a).skip, ← k.thru, reassoc e, (s.rel_send s' b).skip, reassoc l.thru]


lemma change (l : Pass r s u F f) {K : P ⥤ Q} [K.Additive] (e : K = F) :
    Pass r s u K ((eqToHom e).app x ≫ f) := by
  subst K; simpa

lemma drop (l : Pass r s u F f) (ut : u.Tight)
    (k : Pass r t (u ≫ₛ v) (F ⋙ G) (G.map f ≫ g))
    (b : v.base = Obj.change G) :
    Pass s t v G g := by
  refine ⟨ut.cancel ?_ ?_⟩
  · change v.base ⋙ 𝟭 _ = 𝟭 _ ⋙ Obj.change G
    rw [b,Functor.comp_id,Functor.id_comp]
  rw [reassoc l.thru,repSkip_seq,← Skip.assoc,k.thru]

variable {a : RepBy Y (F.obj x)} {b : RepBy Z (H.obj x)}

lemma seq_id {c : RepBy Z ((F ⋙ G).obj x)}
    (l : Pass r a u F (𝟙 _)) (k : Pass a c v G (𝟙 _)) :
    Pass r c (u ≫ₛ v) (F ⋙ G) (𝟙 _) := by
  have z := l.seq k; erw [G.map_id, Category.id_comp] at z; exact z

lemma drop_id (l : Pass r a u F (𝟙 _)) (ut : u.Tight)
    (k : Pass r b w H (𝟙 _)) (base : v.base = Obj.change G)
    (e : F ⋙ G = H) (edge : u ≫ₛ v = w) :
    Pass a b v G ((eqToHom e).app x) :=
  l.drop ut (by erw [edge,G.map_id,Category.id_comp]; simpa using k.change e) base

end Pass


section

variable {R : Realization} [R.World] {α I : Type} {b : Budget α} {B : α → AxBlock ℝ I}
  {U : Seen R b B} (u : Boxed U) (t : Sonde R b B)

def pulse : Skip u.rep (U t) :=
  Skip.mk (Obj.change t.change) (((Pi.eval _ t).mapIso u.iso).hom)

lemma pulse_tight : (pulse u t).Tight :=
  inferInstanceAs (IsIso (((Pi.eval _ t).mapIso u.iso).hom))

variable {u}

lemma Addr.pass (r : Addr u) :
    Pass r.rep (r.pt t) (pulse u t) t.change (𝟙 _) :=
  Pass.next _ _ ((Pi.eval _ t).mapIso u.iso)
end

section
/-- Two addresses with literally continued coordinates compatible
with the section map. Using an arbitrary equality of coordinates
rather than a definitional one helps with performance for square pasting. -/
def Path (r : RepBy X x) (s : RepBy Y y) (u : Skip X Y)
    (F : P ⥤ Q) [F.Additive] :=
  ∃ e, Pass r s u F (eqToHom e)

namespace Path

variable {r : RepBy X x} {r' : RepBy X' x'} {s : RepBy Y y} {s' : RepBy Y' y'}
  {t : RepBy Z z} {u : Skip X Y} {v : Skip Y Z} {w : Skip X Z} {u' : Skip X' Y'}

lemma seq (l : Path r s u F) (k : Path s t v G) : Path r t (u ≫ₛ v) (F ⋙ G) := by
  obtain ⟨rfl,l⟩ := l
  obtain ⟨rfl,k⟩ := k
  exact ⟨rfl,l.seq_id k⟩


lemma drop (l : Path r s u F) (ut : u.Tight) (k : Path r t w H)
    (e : u ≫ₛ v = w) (h : F ⋙ G = H) (base : v.base = Obj.change G) : Path s t v G := by
  subst H
  obtain ⟨rfl,l⟩ := l
  obtain ⟨rfl,k⟩ := k
  exact ⟨rfl,l.drop_id ut k base rfl e⟩

lemma sends (l : Path r s u F) (k : Path r' s' u' F) {R : Type*} [Category* R]
    (K : Q ⥤ R) {a : X ⟶ X'} {b : Y ⟶ Y'} (e : here a ≫ₛ u' = u ≫ₛ here b) :
    HEq (K.map (F.map (r.send r' a))) (K.map (s.send s' b)) := by
  obtain ⟨rfl,l⟩ := l
  obtain ⟨rfl,k⟩ := k
  have t := l.send k e
  rw [eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id] at t
  rw [t]

end Path
end

lemma Addr.path {R : Realization} [R.World] {α I : Type} {b : Budget α} {B : α → AxBlock ℝ I}
    {U : Seen R b B} {u : Boxed U} (r : Addr u) (t : Sonde R b B) :
    Path r.rep (r.pt t) (pulse u t) t.change := ⟨rfl,r.pass t⟩


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
