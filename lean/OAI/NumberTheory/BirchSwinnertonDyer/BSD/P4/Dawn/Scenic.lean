module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Show
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dawn.Coin

/-!
# Physical staging

Intermediate layer for arithmetic applications. We have a show on
decks, and an explicit rendering of each slot, edge operation and
positive-single face arrow. We call this rendering the scenery; to
render means to have the identifications between the decks and
their scenery.

We have products on scenery, and conditions on these products:
increases, slot projections, wires, associative coherence.
From this we get precisely a clear exposure on the show, in a way
also respecting the products with a slot on either side.

This layer helps isolate the arithmetic arguments (which have more
expensive imports and concrete objects); there we can minimize
working explicitly with deck constructions such as slots.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Category Limits BSD.SharedCat BSD.P4.Snake BSD.P4.Maneuver

set_option maxHeartbeats 20000
namespace BSD.P4.Dawn

variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
    {X X' Y Y' Z Z' : A}

def ProjectsTo (i : X ≅ X') (j : Y ≅ Y')
    (f : X ⟶ Y) (g : X' ⟶ Y') : Prop :=
  f ≫ j.hom = i.hom ≫ g

namespace ProjectsTo

variable {i : X ≅ X'} {j : Y ≅ Y'} {k : Z ≅ Z'}
    {f : X ⟶ Y} {f' : X' ⟶ Y'} {g : Y ⟶ Z} {g' : Y' ⟶ Z'}

@[reassoc]
lemma hom (h : ProjectsTo i j f f') :
    f ≫ j.hom = i.hom ≫ f' := h

@[reassoc]
lemma inv (h : ProjectsTo i j f f') :
    i.inv ≫ f = f' ≫ j.inv := by
  rw [← cancel_mono j.hom, assoc,h.hom,Iso.inv_hom_id_assoc,assoc,Iso.inv_hom_id,comp_id]

lemma from_iso (r : X' ≅ Y') :
    ProjectsTo i j (i ≪≫ r ≪≫ j.symm).hom r.hom := by
  simp [ProjectsTo]

lemma identity (i : X ≅ X') : ProjectsTo i i (𝟙 _) (𝟙 _) := by simp [ProjectsTo]

lemma comp (h : ProjectsTo i j f f') (l : ProjectsTo j k g g') :
    ProjectsTo i k (f ≫ g) (f' ≫ g') := by
  rw [ProjectsTo,assoc,l.hom,h.hom_assoc]

lemma same {u u'} (h : ProjectsTo i j f f') (l : ProjectsTo i j u u') (e : f'=u') : f=u := by
  rw [← cancel_mono j.hom, h.hom,l.hom,e]

lemma epi [Epi f] (h : ProjectsTo i j f f') (k' : ProjectsTo i k (f ≫ g) (f' ≫ g')) :
    ProjectsTo j k g g' := by
  rw [ProjectsTo,← cancel_epi f,h.hom_assoc,← assoc,k'.hom]

variable [Preadditive A] [Preadditive B] [Preadditive C]
    (μ : BiAdd A B C) {U U' V V' : B} {u : U ≅ U'} {v : V ≅ V'}
    {a : U ⟶ V} {a' : U' ⟶ V'}

lemma bi (h : ProjectsTo i j f f') (b : ProjectsTo u v a a') :
    ProjectsTo (μ.iso i u) (μ.iso j v) (μ.map f a) (μ.map f' a') := by
  change _ ≫ μ.map j.hom v.hom = μ.map i.hom u.hom ≫ _
  rw [BiAdd.comp_map,h.hom,b.hom,BiAdd.map_comp]

end ProjectsTo
end BSD.P4.Dawn

namespace BSD.P4.Dawn

/-- A product identification in the target category. -/
@[reducible]
def Mix {A B C : Type*} [Category* A] [Category* B] [Category* C]
    [Preadditive A] [Preadditive B] [Preadditive C]
    (μ : BiAdd A B C) (X : A) (Y : B) (Z : C) :=
  μ.obj X Y ≅ Z

namespace Mix
variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
    [Preadditive A] [Preadditive B] [Preadditive C]
    {μ : BiAdd A B C} {X X' : A} {Y Y' : B} {Z Z' : C}

def Natural (i : Mix μ X Y Z) (j : Mix μ X' Y' Z')
    (x : X ⟶ X') (y : Y ⟶ Y') (z : Z ⟶ Z') : Prop :=
  μ.map x y ≫ j.hom = i.hom ≫ z

@[reducible] def Matches (i : Mix μ X Y Z) (j : Mix μ X' Y' Z')
    (x : X ≅ X') (y : Y ≅ Y') (z : Z ≅ Z') :=
  ProjectsTo (μ.iso x y) z i.hom j.hom

def via (j : Mix μ X' Y' Z')
    (x : X ≅ X') (y : Y ≅ Y') (z : Z ≅ Z') : Mix μ X Y Z :=
  μ.iso x y ≪≫ j ≪≫ z.symm

lemma via_matches (j : Mix μ X' Y' Z')
    (x : X ≅ X') (y : Y ≅ Y') (z : Z ≅ Z') :
    (j.via x y z).Matches j x y z :=
  ProjectsTo.from_iso _

abbrev flip (j : Mix μ X Y Z) : Mix μ.flip Y X Z := j

section
variable {U U' : A} {V V' : B} {W W' : C}
    {i : Mix μ X Y Z} {j : Mix μ X' Y' Z'}
    {k : Mix μ U V W} {l : Mix μ U' V' W'}
    {x : X ≅ X'} {y : Y ≅ Y'} {z : Z ≅ Z'}
    {u : U ≅ U'} {v : V ≅ V'} {w : W ≅ W'}
    {f : X ⟶ U} {g : Y ⟶ V} {h : Z ⟶ W}
    {f' : X' ⟶ U'} {g' : Y' ⟶ V'} {h' : Z' ⟶ W'}

lemma Natural.travel
    (n : j.Natural l f' g' h')
    (a : i.Matches j x y z) (b : k.Matches l u v w)
    (p : ProjectsTo x u f f') (q : ProjectsTo y v g g')
    (r : ProjectsTo z w h h') : i.Natural k f g h :=
  ((p.bi μ q).comp b).same (a.comp r) n

lemma epi_matches [Epi h]
    (a : i.Matches j x y z)
    (p : ProjectsTo x u f f') (q : ProjectsTo y v g g')
    (r : ProjectsTo z w h h')
    (m : i.Natural k f g h) (n : j.Natural l f' g' h') :
    k.Matches l u v w := by
  have : Epi (μ.map f g) := by
    rw [(Iso.eq_comp_inv _).mpr m]
    infer_instance
  refine (p.bi μ q).epi ?_
  rw [m,n]
  exact a.comp r

end
end Mix

attribute [local instance] Abelian.hasFiniteBiproducts

section
variable {A B C D E J : Type*}
    [Category* A] [Abelian A]
    [Category* B] [Abelian B]
    [Category* C] [Abelian C]
    [Category* D] [Abelian D] [HasCoproducts.{0} D]
    [Category* E] [Abelian E] [HasCoproducts.{0} E]
    [Category* J] [Abelian J] [HasCoproducts.{0} J]
    {F : BiAdd A B D} {G : BiAdd B C E} {H : BiAdd D C J} {K : BiAdd A E J}
    {X : CochainComplex A ℤ} {Y : CochainComplex B ℤ} {Z : CochainComplex C ℤ}
    {U : CochainComplex D ℤ} {V : CochainComplex E ℤ} {W : CochainComplex J ℤ}

/-- Triple coherence of physical box products. -/
structure Four (σ : F.Assoc G H K)
    (i : Mix F.boxAll X Y U)
    (j : Mix G.boxAll Y Z V)
    (l : Mix H.boxAll U Z W)
    (r : Mix K.boxAll X V W) : Prop where
  eq [CochainLower X] [CochainLower Y] [CochainLower Z] :
    H.boxAll.map i.hom (𝟙 _) ≫ l.hom =
      (σ.box X Y Z).hom ≫ K.boxAll.map (𝟙 _) j.hom ≫ r.hom

end

lemma Four.reflect {h : Hall Form} (p : h.Patch)
    {X : h.B.View} {Y : h.A.View} {Z : h.C.View}
    {D : h.D.View} {E : h.E.View} {J : h.J.View}
    [CochainLower X] [CochainLower Y] [CochainLower Z]
    {i : Mix h.ba.F.boxAll X Y D} {j : Mix h.ac.F.boxAll Y Z E}
    {l : Mix h.up.F.boxAll D Z J} {r : Mix h.dn.F.boxAll X E J}
    (s : Four h.rot i j l r)
    {x : p.B ≅ X} {y : p.A ≅ Y} {z : p.C ≅ Z}
    {d : p.D ≅ D} {e : p.E ≅ E} {g : p.J ≅ J}
    (m : Mix.Matches p.ba i x y d)
    (n : Mix.Matches p.ac j y z e)
    (u : Mix.Matches p.up l d z g)
    (v : Mix.Matches p.dn r x e g) : p.Coherent := by
  let q : h.Patch := ⟨X,Y,Z,D,E,J,i,j,l,r⟩
  have c : q.Coherent := s.eq
  apply p.clean.mp
  rw [← cancel_mono g.hom, p.commutes q x.hom y.hom z.hom d.hom e.hom g.hom
    m.hom.symm n.hom.symm u.hom.symm v.hom.symm, q.clean.mpr c,
    comp_id, id_comp]

variable {T : Theme} {s K : Finset ℝ} {A : Room}

abbrev tip (u : K ⊆ T.posLists) (v : K ⊆ s) (i : Faces K) : State T s :=
  .pos ⟨u (apex_in i), v (apex_in i)⟩

variable (T s) in
/-- A physical rendering of one deck. -/
structure Scape (V : Type*) [Category* V] where
  base : State T s → Form → V
  slot : State T s → List (Edge ℝ) → Form → V
  inc (σ) {d d'} : (d ⟶ d') → (base σ d ⟶ base σ d')
  proj (σ F d) : base σ d ⟶ slot σ F d
  wire {e σ τ} : Run e σ τ → ∀ d, slot σ [e] d ⟶ slot τ [e] d
  face {K : Finset ℝ} (u : K ⊆ T.posLists) (v : K ⊆ s) (d)
    {i j} : (i ⟶ j) → (slot (tip u v i) (rays i) d ⟶ slot (tip u v j) (rays j) d)

variable {V : Type*} [Category* V]
structure Scape.Cast (r : Scape T s V) {C : Type*} [Category* C] [Abelian C]
    (D : Deck T s C) (O : C ⥤ V) where
  see (σ d) : O.obj ((D.v σ).obj.obj d) ≅ r.base σ d
  view (σ F d) : O.obj (((D.v σ).slot F).obj d) ≅ r.slot σ F d

  inc (σ) {d d'} (f : d ⟶ d') :
    ProjectsTo (see σ d) (see σ d')
      (O.map ((D.v σ).obj.map f)) (r.inc σ f)
  proj (σ F d) :
    ProjectsTo (see σ d) (view σ F d)
      (O.map (((D.v σ).π F).app d)) (r.proj σ F d)
  wire {e σ τ} (l : Run e σ τ) (d) :
    ProjectsTo (view σ [e] d) (view τ [e] d)
      (O.map (((D.play l).ar [e] .refl).app d)) (r.wire l d)
  face {K : Finset ℝ} (u : K ⊆ T.posLists) (v : K ⊆ s) (d) {i j} (f : i ⟶ j) :
    ProjectsTo (view (tip u v i) (rays i) d) (view (tip u v j) (rays j) d)
      (O.map (((D.pos u v).faces.map f).app d)) (r.face u v d f)

variable (T s A) in
structure Scenery extends Scape T s A.View where
  mild (σ d) : A.Mild (base σ d)

abbrev Scenery.Render (r : Scenery T s A) (D : Deck T s A.Ch) :=
  r.Cast D A.see

abbrev Scenery.scene (r : Scenery T s A)
    (u : K ⊆ T.posLists) (v : K ⊆ s) (d : Form) (i : Faces K) :=
  r.slot (tip u v i) (rays i) d

lemma mild_via {X Y : A.View} (e : X ≅ Y) (h : A.Mild X) : A.Mild Y :=
  A.mild_middle (.cokernel e.hom) h (A.mild_zero (isZero_cokernel_of_epi _))

namespace Scenery.Render
variable {r : Scenery T s A} {D : Deck T s A.Ch} (a : r.Render D)
include a

lemma calm (σ) : A.temp.Calm (D.v σ).obj :=
  fun d => mild_via (a.see σ d).symm (r.mild ..)

lemma mild_slot (σ) {F} (h : Forest F) (d) : A.Mild (r.slot σ F d) :=
  mild_via (a.view σ F d) (A.slot_calm _ (a.calm _) h d)

end Scenery.Render

structure Bright (s : Finset ℝ) (F : List (Edge ℝ)) : Prop where
  live : ∀ e ∈ F, Live s e
  forest : Forest F

namespace Bright

lemma one {e} (h : Live s e) : Bright s [e] := ⟨by simpa, by simp [Forest]⟩

lemma rays (i : Faces s) : Bright s (rays i) := by
  refine ⟨?_,forest_rays _⟩
  rintro ⟨x,y⟩ h
  obtain ⟨h,rfl⟩ := mem_rays.mp h
  exact ⟨fringe_in _ h,apex_in i,(mem_fringe.mp h).2⟩

lemma active {F} (h : Bright s F) {a : Forker Form} (r : a.ActiveOn T.scene s) :
    a.ActiveSlot T.scene F := by
  rintro ⟨x,y⟩ t
  obtain ⟨hx,hy,l⟩ := h.live _ t
  exact r hx hy l

end Bright

@[reducible] def Pit.mix (o : Pit) (p : Duet) := (o.pair p).F.boxAll

/-- Physical staging of the product identifications,
including those with slots on either side. -/
structure Scenic (T : Theme) (o : Pit) where
  part (v : Voice) : Scenery T (v.axes T) (o.room v)
  base {p : Duet} {i j k} (z : p.Join i j k)
    {t a b c} (h : (Fork T p).Spot t a b c) :
    Mix (o.mix p) ((part _).base i a) ((part _).base j b) ((part _).base k c)
  slot {p : Duet} {i j k} (z : p.Join i j k)
    {t a b c} (h : (Fork T p).Spot t a b c)
    {F} (l : Bright (p.left.axes T) F) :
    Mix (o.mix p) ((part _).slot i F a) ((part _).base j b) ((part _).slot k F c)
  slot' {p : Duet} {i j k} (z : p.Join i j k)
    {t a b c} (h : (Fork T p).Spot t a b c)
    {F} (l : Bright (p.right.axes T) F) :
    Mix (o.mix p) ((part _).base i a) ((part _).slot j F b) ((part _).slot k F c)

namespace Scenic

variable {o : Pit} (S : Scenic T o)

structure Clear : Prop where
  inc {p : Duet} {i j k} (z : p.Join i j k)
    {t a b c} (h : (Fork T p).Spot t a b c)
    {t' a' b' c'} (g : (Fork T p).Spot t' a' b' c')
    (x : a ⟶ a') (y : b ⟶ b') (w : c ⟶ c') :
    (S.base z h).Natural (S.base z g)
      ((S.part _).inc i x) ((S.part _).inc j y) ((S.part _).inc k w)
  proj {p : Duet} {i j k} (z : p.Join i j k)
    {t a b c} (h : (Fork T p).Spot t a b c) {F} (l : Bright (p.left.axes T) F) :
    (S.base z h).Natural (S.slot z h l)
      ((S.part _).proj i F a) (𝟙 _) ((S.part _).proj k F c)
  proj' {p : Duet} {i j k} (z : p.Join i j k)
    {t a b c} (h : (Fork T p).Spot t a b c) {F} (l : Bright (p.right.axes T) F) :
    (S.base z h).Natural (S.slot' z h l)
      (𝟙 _) ((S.part _).proj j F b) ((S.part _).proj k F c)
  wire {p : Duet} {i j k i' k' e} (z : p.Join i j k) (z' : p.Join i' j k')
    (r : Run e i i') (s : Run e k k') {t a b c} (h : (Fork T p).Spot t a b c) :
    (S.slot z h (.one r.live)).Natural (S.slot z' h (.one r.live))
      ((S.part _).wire r a) (𝟙 _) ((S.part _).wire s c)
  wire' {p : Duet} {i j k j' k' e} (z : p.Join i j k) (z' : p.Join i j' k')
    (r : Run e j j') (s : Run e k k') {t a b c} (h : (Fork T p).Spot t a b c) :
    (S.slot' z h (.one r.live)).Natural (S.slot' z' h (.one r.live))
      (𝟙 _) ((S.part _).wire r b) ((S.part _).wire s c)
  knot {i a x} (hi : i ∈ T.B) (ha : a ∈ T.A) (hx : x ∈ T.L)
    (m : (o.hall T).Meet) :
    Four o.rot (S.base (.ba hi ha) m.ba)
      (S.base (.al ha hx) m.ac)
      (S.base (.bal hi ha hx) m.up)
      (S.base (.bal' hi ha hx) m.dn)

structure Render (D : Show T o) where
  part (v : Voice) : (S.part v).Render (D.deck v)

end Scenic
end BSD.P4.Dawn

namespace BSD.P4.Dawn.Scenic.Render

variable {T : Theme} {o : Pit} {S : Scenic T o} {D : Show T o}
    (r : S.Render D)
    (c : S.Clear)

def exposure : D.Exposure where
  calm v := (r.part v).calm
  film {p i j k} z :=
    { app := fun t => (S.base z (.native (t := t))).via
        ((r.part _).see i _) ((r.part _).see j _) ((r.part _).see k _)
      naturality := fun {t t'} h =>
        (c.inc z (.native (t := t)) (.native (t := t'))
          (homOfLE ((Fork T p).a.monotone' h))
          (homOfLE ((Fork T p).b.monotone' h))
          (homOfLE ((Fork T p).c.monotone' h))).travel
          (Mix.via_matches ..) (Mix.via_matches ..)
          ((r.part _).inc i _) ((r.part _).inc j _) ((r.part _).inc k _) }

variable {p : Duet}
    {i i' : State T (p.left.axes T)}
    {j j' : State T (p.right.axes T)}
    {k k' : State T (p.out.axes T)}
    {t x y w} {F : List (Edge ℝ)}

lemma base_matches (z : p.Join i j k) (h : (Fork T p).Spot t x y w) :
    Mix.Matches ((o.merge T p).stamp ((r.exposure c).film z) h) (S.base z h)
      ((r.part _).see i x) ((r.part _).see j y) ((r.part _).see k w) := by
  obtain ⟨rfl,rfl,rfl⟩ := h
  exact Mix.via_matches ..

lemma slot_matches (z : p.Join i j k) (h : (Fork T p).Spot t x y w)
    (l : Bright (p.left.axes T) F) :
    Mix.Matches ((o.merge T p).stamp
      ((r.exposure c).slot z (l.active (Fork.active T p))) h) (S.slot z h l)
      ((r.part _).view i F x) ((r.part _).see j y) ((r.part _).view k F w) :=
  Mix.epi_matches (r.base_matches c z h)
    ((r.part _).proj i F x) (.identity _) ((r.part _).proj k F w)
    ((o.merge T p).forward.raw_leg (((r.exposure c).film z).π_slot _ _) h)
    (c.proj z h l)

lemma slot'_matches (z : p.Join i j k) (h : (Fork T p).Spot t x y w)
    (l : Bright (p.right.axes T) F) :
    Mix.Matches ((o.merge T p).stamp
      ((r.exposure c).slot' z (l.active (Fork.active' T p))).flip h) (S.slot' z h l)
      ((r.part _).see i x) ((r.part _).view j F y) ((r.part _).view k F w) :=
  Mix.epi_matches (r.base_matches c z h)
    (.identity _) ((r.part _).proj j F y) ((r.part _).proj k F w)
    ((o.merge T p).forward.raw_leg₂
      (d := ((r.exposure c).slot' z (l.active (Fork.active' T p))).flip)
      (((r.exposure c).film z).flip.π_slot ((r.exposure c).calm _ _)
        (l.active (Fork.active' T p))) h)
    (c.proj' z h l)

private lemma identity (v : Voice) (σ) (d) :
    ProjectsTo ((r.part v).see σ d) ((r.part v).see σ d)
      ((o.room v).see.map (𝟙 _)) (𝟙 _) := by
  rw [(o.room v).see.map_id]
  exact ProjectsTo.identity _

section
universe u v k l r' s
variable {A B E : Room.{u,v,k,l,r',s}} (m : Merge Form A B E)
    {X X' : Form ⥤ A.Ch} {Y Y' : Form ⥤ B.Ch} {Z Z' : Form ⥤ E.Ch}

private lemma square {e : m.split.Expo X Y Z} {e' : m.split.Expo X' Y' Z'}
    {f : X ⟶ X'} {g : Y ⟶ Y'} {h : Z ⟶ Z'}
    (n : ∀ {t x y z} (s : m.Spot t x y z),
      Mix.Natural (m.stamp e s) (m.stamp e' s)
        (A.see.map (f.app x)) (B.see.map (g.app y)) (E.see.map (h.app z))) :
    e.Square e' f g h :=
  fun t => n (.native (t := t))

private lemma square' {e : m.split.flip.Expo Y X Z} {e' : m.split.flip.Expo Y' X' Z'}
    {f : X ⟶ X'} {g : Y ⟶ Y'} {h : Z ⟶ Z'}
    (n : ∀ {t x y z} (s : m.Spot t x y z),
      Mix.Natural (m.stamp e.flip s) (m.stamp e'.flip s)
        (A.see.map (f.app x)) (B.see.map (g.app y)) (E.see.map (h.app z))) :
    e.Square e' g f h :=
  square m n

end

lemma wire {e} (z : p.Join i j k) (z' : p.Join i' j k')
    (f : Run e i i') (g : Run e k k') :
    ((r.exposure c).film z).Keeps ((r.exposure c).film z')
      ((D.deck _).play f) ((D.deck _).play g) := by
  refine (Split.Expo.keeps_iff _ _ ((r.exposure c).calm _ _)
    (Fork.slot T p f.live) ..).mpr ?_
  refine square (o.merge T p) ?_
  intro t a b c₀ s
  exact (without_expected_type (c.wire z z' f g s).travel
    (r.slot_matches c z s (.one f.live))
    (r.slot_matches c z' s (.one f.live))
    ((r.part _).wire f _) (r.identity ..) ((r.part _).wire g _))

lemma wire' {e} (z : p.Join i j k) (z' : p.Join i j' k')
    (f : Run e j j') (g : Run e k k') :
    ((r.exposure c).film z).flip.Keeps ((r.exposure c).film z').flip
      ((D.deck _).play f) ((D.deck _).play g) := by
  refine (Split.Expo.keeps_iff _ _ ((r.exposure c).calm _ _)
    (Fork.slot' T p f.live) ..).mpr ?_
  refine square' (o.merge T p) ?_
  intro t a b c₀ s
  exact (without_expected_type (c.wire' z z' f g s).travel
    (r.slot'_matches c z s (.one f.live))
    (r.slot'_matches c z' s (.one f.live))
    (r.identity ..) ((r.part _).wire f _) ((r.part _).wire g _))

lemma knot {i a x} (hi : i ∈ T.B) (ha : a ∈ T.A) (hx : x ∈ T.L)
    (m : (o.hall T).Meet) :
    (((r.exposure c).piece hi ha hx).patch m).Coherent := by
  have := (o.room _).lower ((S.part .b).mild (.b hi) m.b)
  have := (o.room _).lower ((S.part .a).mild (.a ha) m.a)
  have := (o.room _).lower ((S.part .l).mild (.l hx) m.c)
  exact Four.reflect _ (c.knot hi ha hx m)
    (r.base_matches c (.ba hi ha) m.ba)
    (r.base_matches c (.al ha hx) m.ac)
    (r.base_matches c (.bal hi ha hx) m.up)
    (r.base_matches c (.bal' hi ha hx) m.dn)

lemma clear : (r.exposure c).Clear where
  wire := r.wire c
  wire' := r.wire' c
  knot hi ha hx _ := r.knot c hi ha hx _

end BSD.P4.Dawn.Scenic.Render


namespace BSD.P4.Dawn.Stamp

universe u v k l r s

/-- The stamp compatibility with a product identification. -/
def Product {Λ : Type*} [AddCommGroup Λ] [Preorder Λ] [IsOrderedAddMonoid Λ]
    {A B C : Room.{u,v,k,l,r,s}} (m : Socket Λ A B C)
    {X : A.View} {Y : B.View} {Z : C.View} {a : A.P} {b : B.P} {i j n : ℤ}
    (u : Stamp A a X i) (v : Stamp B b Y j) (w : Stamp C (m.μ.obj a b) Z n)
    (p : Mix m.outer X Y Z) : Prop :=
  Cross m u v w p.hom

end BSD.P4.Dawn.Stamp

end OAI.NumberTheory.BirchSwinnertonDyer
