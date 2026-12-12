import OAI.CategoryTheory.DG.Displayed
import OAI.CategoryTheory.DG.InducedDiagram
import OAI.CategoryTheory.DG.SplitData

/-!
Cartesian and cocartesian lifts transport labellings along changes of the underlying diagram and of
its labels.
-/

namespace OAI.CategoryTheory.DG.DiagramLabelling

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category

open RepLift ArrowUnit

attribute [local irreducible] MarkedDG.Hom.arrowUnit ArrowUnit.tensorCode BigradedDG.tensor
  BigradedDG.Cochain.coh

universe v u

variable {J : Type u} [Category.{v} J] [HasProjections J]
  {X Y Z : SplitDiagram J MarkedDG} {L M N : SplitDiagram J Type}

variable (J) in
def forgetComparison : SplitDiagram J LabelledDG ⥤ SplitDiagram J (MarkedDG × Type) :=
  (base J).prod' (label J) ⋙ SplitDiagram.zipping J MarkedDG Type

def projectedSketch {x : J → LabelledDG} (S : SplitData x) :
    SplitData (fun i => LabelledDG.π.obj (x i)) where
  map hf := LabelledDG.π.map (S.map hf)
  unit he := LabelledDG.π.mapIso (S.unit he)
  split c := LabelledDG.π.map (S.split c)

lemma project_eq_projectedSketch {x : J → LabelledDG} (S : SplitData x) :
    S.project LabelledDG.π = projectedSketch S := by
  apply SplitData.ext
  · intros; rfl
  · intros; exact comp_id _
  · intros; exact comp_id _

lemma project_total (s : DiagramLabelling X L) :
    s.total.splitData.project LabelledDG.π = (X.zip L).splitData :=
  project_eq_projectedSketch _

abbrev Marks (X : SplitDiagram J MarkedDG) (L : SplitDiagram J Type) :=
  ∀ i, L.obj i → (X.obj i).Obj

def point (m : Marks X L) (i : J) : LabelledDG := ⟨X.obj i, L.obj i, m i⟩

private theorem cast_representsIso {A B : LabelledDG} (f : A ⟶ B)
    (a : LabelledDG.π.obj A ⟶ LabelledDG.π.obj B) (h : LabelledDG.π.map f = a) (z) :
    RepresentsIso (a.1.obj (A.mark z)) (B.mark (a.2 z)) (f.arrowUnit z) := by
  subst a; exact f.representsIso z

section
variable (X L) (m : Marks X L) (S : SplitData (point m)) (e : projectedSketch S =
    (X.zip L).splitData)

private def normalize : SplitData (point m) where
  map hf := ⟨X.map hf, L.map hf, (S.map hf).arrowUnit,
    cast_representsIso _ _ (congrArg (fun s => s.map hf) e)⟩
  unit he := LabelledDG.iso (X.unit he) (L.unit he) (S.unit he).hom.arrowUnit
    (cast_representsIso _ _ (congrArg (fun s => (s.unit he).hom) e))
  split c := ⟨X.split c, L.split c, (S.split c).arrowUnit,
    cast_representsIso _ _ (congrArg (fun s => s.split c) e)⟩

private theorem normalize_eq : normalize X L m S e = S := by
  apply SplitData.ext
  · intro i j f hf
    exact LabelledDG.hom_ext (congrArg (fun s => (s.map hf).1) e.symm)
      (congrArg (fun s => (s.map hf).2) e.symm) (fun _ => rfl)
  · intro i he
    exact LabelledDG.hom_ext (congrArg (fun s => (s.unit he).hom.1) e.symm)
      (congrArg (fun s => (s.unit he).hom.2) e.symm) (fun _ => rfl)
  · intro i j k p q c
    exact LabelledDG.hom_ext (congrArg (fun s => (s.split c).1) e.symm)
      (congrArg (fun s => (s.split c).2) e.symm) (fun _ => rfl)

def of (h : S.Laws) : DiagramLabelling X L :=
  pack ((normalize X L m S e).complete (by rwa [normalize_eq]))

theorem total_of (h : S.Laws) :
    (of X L m S e h).total.splitData = S :=
  normalize_eq X L m S e

end

variable {s : DiagramLabelling X L} {t : DiagramLabelling Y M} {w : DiagramLabelling Z N}
    {f : X ⟶ Y} {g : L ⟶ M} {f' : Y ⟶ Z} {g' : M ⟶ N}

namespace Hom

lemma total_cast (a : s.Hom t f g) {i : X ⟶ Y} {j : L ⟶ M}
    (e : f = i) (d : g = j) :
    (a.cast e d).total = a.total := by subst i j; rfl

def of (a : s.total ⟶ t.total) (e : (forgetComparison J).map a = SplitDiagram.Hom.zip f g) :
    s.Hom t f g :=
  (packHom a).cast (congrArg SplitDiagram.Hom.fst e) (congrArg SplitDiagram.Hom.snd e)

lemma total_of (a : s.total ⟶ t.total) (e : (forgetComparison J).map a = SplitDiagram.Hom.zip f g) :
    (Hom.of a e).total = a :=
  total_cast (packHom a) _ _

lemma total_ext {a b : s.Hom t f g} (h : a.total = b.total) : a = b :=
  Hom.ext fun x z => congrArg (fun k => (k.app x).arrowUnit z) h

end Hom

abbrev Components (L : SplitDiagram J Type) (Y : SplitDiagram J MarkedDG) :=
  ∀ x, L.obj x → ArrowUnit (Y.obj x).dg

def RepresentsComparison (m : Marks X L) (n : Marks Y M) (f : X ⟶ Y) (g : L ⟶ M)
    (p : Components L Y) :
    Prop :=
  ∀ x z, RepresentsIso ((f.app x).obj (m x z)) (n x (g.app x z)) (p x z)

def RepresentsComparison.arrow {m : Marks X L} {n : Marks Y M} {p : Components L Y}
    (h : RepresentsComparison m n f g p) (x : J) :
    point m x ⟶ point n x :=
  ⟨f.app x, g.app x, p x, h x⟩

def Hom.ofCoherent {p : Components L Y} (h : RepresentsComparison s.mark t.mark f g p)
    (c : s.total.splitData.Coherent t.total.splitData h.arrow) :
    s.Hom t f g :=
  Hom.of ⟨h.arrow, c.natural, c.unit, c.split⟩ rfl

omit [Category J] [HasProjections J] in
lemma cartFamily {x y : J → LabelledDG} {a : ∀ i, x i ⟶ y i}
    (h : ∀ i, MarkedDG.QuasiFullyFaithful (a i).base) : SplitData.CartFamily LabelledDG.π a :=
  ⟨fun i => LabelledDG.cart _ (h i),
    fun i j => LabelledDG.cart _ ((h i).tensor (h j)),
    fun i j k => LabelledDG.cart _ ((h i).tensor ((h j).tensor (h k)))⟩

section Cart
variable (t f g) (ff : ∀ i, MarkedDG.QuasiFullyFaithful (f.app i))
  (m : Marks X L) (p : Components L Y)
  (say : RepresentsComparison m t.mark f g p)

include ff in
private lemma existsCartesian :
    ∃ S : SplitData (point m), S.Laws ∧ projectedSketch S = (X.zip L).splitData ∧
      S.Coherent t.total.splitData say.arrow := by
  have h : (X.zip L).splitData.Coherent (t.total.splitData.project LabelledDG.π)
      (SplitDiagram.Hom.zip f g).app := by
    rw [project_total]; exact (SplitDiagram.Hom.zip f g).coherent
  obtain ⟨S, l, e, c⟩ := SplitData.extendCart (X.zip L).laws t.total.laws
    (a := say.arrow) h (cartFamily (a := say.arrow) ff)
  rw [project_eq_projectedSketch] at e
  exact ⟨S, l, e, c⟩

def cartesianObj : DiagramLabelling X L :=
  let h := existsCartesian t f g ff m p say
  of X L m h.choose h.choose_spec.2.1 h.choose_spec.1

def liftCart : (t.cartesianObj f g ff m p say).Hom t f g :=
  Hom.ofCoherent say (by
    unfold cartesianObj
    dsimp only
    rw [total_of]
    exact (existsCartesian t f g ff m p say).choose_spec.2.2)

end Cart

section Co
variable (s f g) (bij : ∀ i, Function.Bijective (g.app i))
  (n : Marks Y M) (p : Components L Y)
  (say : RepresentsComparison s.mark n f g p)

include bij in
private lemma existsCocartesian :
    ∃ T : SplitData (point n), T.Laws ∧ projectedSketch T = (Y.zip M).splitData ∧
      s.total.splitData.Coherent T say.arrow := by
  have h : (s.total.splitData.project LabelledDG.π).Coherent (Y.zip M).splitData
      (SplitDiagram.Hom.zip f g).app := by
    rw [project_total]; exact (SplitDiagram.Hom.zip f g).coherent
  obtain ⟨S, l, e, c⟩ := SplitData.extendCo s.total.laws (Y.zip M).laws
    (a := say.arrow) h (fun i => LabelledDG.co _ (bij i))
  rw [project_eq_projectedSketch] at e
  exact ⟨S, l, e, c⟩

def cocartesianObj : DiagramLabelling Y M :=
  let h := existsCocartesian s f g bij n p say
  of Y M n h.choose h.choose_spec.2.1 h.choose_spec.1

def liftCo : s.Hom (s.cocartesianObj f g bij n p say) f g :=
  Hom.ofCoherent say (by
    unfold cocartesianObj
    dsimp only
    rw [total_of]
    exact (existsCocartesian s f g bij n p say).choose_spec.2.2)

end Co

section
variable {S T U : SplitDiagram J LabelledDG}

private lemma proj_coherent
    (k : (forgetComparison J).obj S ⟶ (forgetComparison J).obj T) {a : ∀ i, S.obj i ⟶ T.obj i}
    (h : (fun i => LabelledDG.π.map (a i)) = k.app) :
    (S.splitData.project LabelledDG.π).Coherent (T.splitData.project LabelledDG.π)
      (fun i => LabelledDG.π.map (a i)) := by
  rw [project_eq_projectedSketch, project_eq_projectedSketch, h]
  exact k.coherent

lemma cart_forgetComparison {f : T ⟶ U} (hf : ∀ i, MarkedDG.QuasiFullyFaithful (f.app i).base) :
    Cartesian (forgetComparison J) f := by
  intro S g k e
  have lift (i : J) : ∃! h, LabelledDG.π.map h = k.app i ∧ h ≫ f.app i = g.app i :=
    LabelledDG.cart _ (hf i) _ _ (congrArg (fun m => m.app i) e)
  choose a ha1 ha2 using fun i => (lift i).exists
  have cof : S.splitData.Coherent T.splitData a :=
    f.coherent.via_cart (cartFamily hf) (proj_coherent k (funext ha1))
      ((funext ha2).symm ▸ g.coherent)
  refine ⟨⟨a, cof.natural, cof.unit, cof.split⟩,
    ⟨SplitDiagram.Hom.ext (funext ha1), SplitDiagram.Hom.ext (funext ha2)⟩, ?_⟩
  rintro b ⟨m, n⟩
  exact SplitDiagram.Hom.ext (funext fun i => (lift i).unique
    ⟨congrArg (fun z => z.app i) m, congrArg (fun z => z.app i) n⟩
    ⟨ha1 i, ha2 i⟩)

lemma co_forgetComparison {f : S ⟶ T} (hf : ∀ i, Cocartesian LabelledDG.π (f.app i)) :
    Cocartesian (forgetComparison J) f := by
  intro U g k e
  have lift (i : J) : ∃! h, LabelledDG.π.map h = k.app i ∧ f.app i ≫ h = g.app i :=
    hf i _ _ (congrArg (fun m => m.app i) e)
  choose a ha1 ha2 using fun i => (lift i).exists
  have cof : T.splitData.Coherent U.splitData a :=
    f.coherent.via_co hf (proj_coherent k (funext ha1))
      ((funext ha2).symm ▸ g.coherent)
  refine ⟨⟨a, cof.natural, cof.unit, cof.split⟩,
    ⟨SplitDiagram.Hom.ext (funext ha1), SplitDiagram.Hom.ext (funext ha2)⟩, ?_⟩
  rintro b ⟨m, n⟩
  exact SplitDiagram.Hom.ext (funext fun i => (lift i).unique
    ⟨congrArg (fun z => z.app i) m, congrArg (fun z => z.app i) n⟩
    ⟨ha1 i, ha2 i⟩)

end

namespace Hom

lemma cart_total (a : s.Hom t f g) (ff : ∀ i, MarkedDG.QuasiFullyFaithful (f.app i)) :
    Cartesian (forgetComparison J) a.total :=
  cart_forgetComparison ff

lemma co_total (a : s.Hom t f g) (bij : ∀ i, Function.Bijective (g.app i)) :
    Cocartesian (forgetComparison J) a.total :=
  co_forgetComparison fun i => LabelledDG.co _ (bij i)

variable {i : X ⟶ Z} {j : L ⟶ N}

lemma factors_cart (b : t.Hom w f' g') (ff : ∀ i, MarkedDG.QuasiFullyFaithful (f'.app i))
    (e : f ≫ f' = i) (d : g ≫ g' = j) (c : s.Hom w i j) :
    ∃! a : s.Hom t f g, a.total ≫ b.total = c.total := by
  have h := b.cart_total ff c.total (SplitDiagram.Hom.zip f g) (congrArg₂ SplitDiagram.Hom.zip e d)
  obtain ⟨a, ha, r⟩ := h.exists
  refine ⟨Hom.of a ha, by simpa only [Hom.total_of], fun a' ea => total_ext ?_⟩
  rw [Hom.total_of]
  exact h.unique ⟨rfl, ea⟩ ⟨ha, r⟩

lemma factors_co (a : s.Hom t f g) (bij : ∀ i, Function.Bijective (g.app i))
    (e : f ≫ f' = i) (d : g ≫ g' = j) (c : s.Hom w i j) :
    ∃! b : t.Hom w f' g', a.total ≫ b.total = c.total := by
  have h := a.co_total bij c.total (SplitDiagram.Hom.zip f' g') (congrArg₂ SplitDiagram.Hom.zip e d)
  obtain ⟨b, hb, r⟩ := h.exists
  refine ⟨Hom.of b hb, by simpa only [Hom.total_of], fun b' eb => total_ext ?_⟩
  rw [Hom.total_of]
  exact h.unique ⟨rfl, eb⟩ ⟨hb, r⟩

end Hom

end

end OAI.CategoryTheory.DG.DiagramLabelling

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category ArrowUnit

attribute [local irreducible] MarkedDG.Hom.arrowUnit ArrowUnit.tensorCode BigradedDG.tensor
  BigradedDG.Cochain.coh

universe v w t u r s

variable {J : Type u} [Category.{v} J] [HasProjections J]
  {K : Type r} [Category.{w} K] [HasProjections K]

namespace SplitDiagram
open MarkedDG MonoidalCategory

private lemma paired_named (A : DG.DGCat) : PresentsObject A A.marked := rfl

private lemma pairSplit {A B C : DG.DGCat} (f : A ⟶ B ⊗ C) :
    PresentsMorphism f (strict f : A.marked ⟶ B.marked ⊗ C.marked) :=
  presentsMorphism f

private lemma pairLeft (A : DG.DGCat) :
    PresentsMorphism (λ_ A).inv (λ_ A.marked).inv :=
  presentsMorphism _

private lemma pairUnit {A : DG.DGCat} (e : A ≅ 𝟙_ DG.DGCat) :
    PresentsMorphism e.hom ((Q.mapIso e).hom : A.marked ⟶ 𝟙_ MarkedDG) :=
  presentsMorphism _

/-- Project a `SplitDiagram` into `MarkedDG`, strictly on splits and units. -/
def named (X : SplitDiagram J DG.DGCat) : SplitDiagram J MarkedDG where
  obj x := (X.obj x).marked
  map hf := strict (X.map hf)
  unit he := Q.mapIso (X.unit he)
  split c := strict (X.split c)
  map_id x := congrArg strict (X.map_id x)
  map_comp hf hg := (presentsMorphism _).transfer ((presentsMorphism _).comp (presentsMorphism _)) (X.map_comp hf hg)
  unit_natural hf hx hy :=
    ((presentsMorphism _).comp (presentsMorphism _)).transfer (presentsMorphism _) (X.unit_natural hf hx hy)
  natural c d f l r p q :=
    ((presentsMorphism _).comp (pairSplit _)).transfer
      ((pairSplit _).comp ((presentsMorphism _).tensor (presentsMorphism _))) (X.natural c d f l r p q)
  flip c := (pairSplit _).transfer
    ((pairSplit _).comp ((paired_named _).swap (paired_named _))) (X.flip c)
  cons c eq he :=
    ((pairSplit _).comp ((pairUnit _).right (paired_named _))).transfer (pairLeft _) (X.cons c eq he)
  coassoc d e f g p q r :=
    ((pairSplit _).comp (((pairSplit _).right (paired_named _)).comp
      ((paired_named _).assoc (paired_named _) (paired_named _)))).transfer
      ((pairSplit _).comp ((paired_named _).whisker (pairSplit _))) (X.coassoc d e f g p q r)

def Hom.named {X Y : SplitDiagram J DG.DGCat} (f : X ⟶ Y) : X.named ⟶ Y.named where
  app x := strict (f.app x)
  natural ha :=
    ((presentsMorphism _).comp (presentsMorphism _)).transfer ((presentsMorphism _).comp (presentsMorphism _)) (f.natural ha)
  unit he := ((presentsMorphism _).comp (pairUnit _)).transfer (pairUnit _) (f.unit he)
  split c := ((presentsMorphism _).comp (pairSplit _)).transfer
    ((pairSplit _).comp ((presentsMorphism _).tensor (presentsMorphism _))) (f.split c)

variable (J) in
def name : SplitDiagram J DG.DGCat ⥤ SplitDiagram J MarkedDG where
  obj := named
  map := Hom.named
  map_id _ := rfl
  map_comp f g := SplitDiagram.Hom.ext <| funext fun x => Q.map_comp (f.app x) (g.app x)

lemma named_weakEq {X Y : SplitDiagram J DG.DGCat} (f : X ⟶ Y) (x) :
    MarkedDG.DKEquivalence (f.named.app x) ↔ DGCat.DKEquivalence (f.app x) := Q_dk _

end SplitDiagram

namespace DiagramLabelling

variable {X Y Z : SplitDiagram J MarkedDG} {L M N : SplitDiagram J Type}
  {s : DiagramLabelling X L} {t : DiagramLabelling Y M} {w : DiagramLabelling Z N}
  {f : X ⟶ Y} {g : L ⟶ M} {f' : Y ⟶ Z} {g' : M ⟶ N}

section
variable {F : K ⥤ J}

def restrict (s : DiagramLabelling X L) (h : PreservesCuts F) :
    DiagramLabelling ((h.pull MarkedDG).obj X) ((h.pull Type).obj L) :=
  pack ((h.pull LabelledDG).obj s.total)

def Hom.restrict (a : s.Hom t f g) (h : PreservesCuts F) :
    (s.restrict h).Hom (t.restrict h) ((h.pull MarkedDG).map f) ((h.pull Type).map g) :=
  packHom ((h.pull LabelledDG).map a.total)

lemma EssentiallySurjective.restrict (r : s.EssentiallySurjective) (h : PreservesCuts F) :
    (s.restrict h).EssentiallySurjective :=
  fun x => r (F.obj x)

end

namespace Hom

def StrictLabels (a : s.Hom t f g) : Prop := ∀ x z, a.arrowUnit x z = 1

namespace StrictLabels
variable {a : s.Hom t f g} (h : a.StrictLabels)
include h

lemma mark (x z) : (f.app x).obj (s.mark x z) = t.mark x (g.app x z) :=
  representsIso_one.mp (by rw [← h x z]; exact a.representsIso x z)

lemma map {x y : J} {u : x ⟶ y} (hu : Active u) (z) :
    (f.app y).arrowUnit (s.map hu z) = t.map hu (g.app x z) := by
  simpa only [h _ _, map_one, mul_one, one_mul] using a.natural hu z

lemma unit {x : J} (hx : IsEmpty (Slot x)) (z) :
    s.unit hx z = t.unit hx (g.app x z) := by
  simpa only [h _ _, map_one, one_mul] using (a.unit hx z).symm

open MonoidalCategory in
lemma split {x i j : J} {p : x ⟶ i} {q : x ⟶ j} (c : Cuts p q) (z) :
    (f.app i ⊗ₘ f.app j).arrowUnit (s.split c z) = t.split c (g.app x z) := by
  simpa only [h _ _, tensorMarked_one, map_one, one_mul, mul_one] using (a.split c z).symm

lemma restrict {F : K ⥤ J} (u : PreservesCuts F) : (a.restrict u).StrictLabels :=
  fun x => h (F.obj x)

end StrictLabels
end Hom

/-! ## Pushforward and reindexing -/

lemma bij_id (L : SplitDiagram J Type) (i) : Function.Bijective ((𝟙 L : L ⟶ L).app i) :=
  Function.bijective_id

open MonoidalCategory

def Hom.ofStrictLabels
    (mark : ∀ x z, (f.app x).obj (s.mark x z) = t.mark x (g.app x z))
    (map : ∀ ⦃x y : J⦄ {u : x ⟶ y} (hu : Active u) z,
      (f.app y).arrowUnit (s.map hu z) = t.map hu (g.app x z))
    (unit : ∀ ⦃x : J⦄ (hx : IsEmpty (Slot x)) z,
      s.unit hx z = t.unit hx (g.app x z))
    (split : ∀ ⦃x i j : J⦄ {p : x ⟶ i} {q : x ⟶ j} (c : Cuts p q) z,
      (f.app i ⊗ₘ f.app j).arrowUnit (s.split c z) = t.split c (g.app x z)) :
    s.Hom t f g where
  arrowUnit _ _ := 1
  representsIso x z := representsIso_one.mpr (mark x z)
  natural ha z := by rw [map,map_one,mul_one,one_mul]
  unit he z := by rw [unit,map_one,one_mul]
  split c z := by rw [split,map_one,tensorMarked_one,mul_one,one_mul]

def copy (s : DiagramLabelling X L)
    (mark : Marks X L)
    (map : ∀ {x y : J} {a : x ⟶ y}, Active a → L.obj x → ArrowUnit (X.obj y).dg)
    (unit : ∀ {x : J}, IsEmpty (Slot x) → L.obj x → ArrowUnit (𝟙_ MarkedDG).dg)
    (split : ∀ {x i j : J} {p : x ⟶ i} {q : x ⟶ j}, Cuts p q → L.obj x →
      ArrowUnit (X.obj i ⊗ X.obj j).dg)
    (e : s.mark = mark) (em : @DiagramLabelling.map _ _ _ _ _ s = @map)
    (eu : @DiagramLabelling.unit _ _ _ _ _ s = @unit)
    (es : @DiagramLabelling.split _ _ _ _ _ s = @split) :
    DiagramLabelling X L where
  mark := mark
  map := map
  unit := unit
  split := split
  representsIso_map := by subst_vars; exact s.representsIso_map
  representsIso_unit := by subst_vars; exact s.representsIso_unit
  representsIso_split := by subst_vars; exact s.representsIso_split
  map_id := by subst_vars; exact s.map_id
  map_comp := by subst_vars; exact s.map_comp
  unit_natural := by subst_vars; exact s.unit_natural
  natural := by subst_vars; exact s.natural
  flip := by subst_vars; exact s.flip
  unit_left := by subst_vars; exact s.unit_left
  coassoc := by subst_vars; exact s.coassoc

def push (f : X ⟶ Y) (s : DiagramLabelling X L) : DiagramLabelling Y L :=
  let m : Marks Y L := fun x z => (f.app x).obj (s.mark x z)
  have h : RepresentsComparison s.mark m f (𝟙 L) 1 := fun _ _ => representsIso_one.mpr rfl
  let t := s.cocartesianObj f (𝟙 L) (bij_id L) m 1 h
  let a := s.liftCo f (𝟙 L) (bij_id L) m 1 h
  have p : a.StrictLabels := fun _ _ => rfl
  t.copy m (fun hu z => (f.app _).arrowUnit (s.map hu z)) s.unit
    (fun c z => (f.app _ ⊗ₘ f.app _).arrowUnit (s.split c z))
    rfl
    (by funext x y u hu z; exact (p.map hu z).symm)
    (by funext x hx z; exact (p.unit hx z).symm)
    (by funext x i j l r c z; exact (p.split c z).symm)

def toPush (f : X ⟶ Y) (s : DiagramLabelling X L) : s.Hom (push f s) f (𝟙 L) :=
  Hom.ofStrictLabels (fun _ _ => rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)

lemma strictLabels_toPush : (toPush f s).StrictLabels := fun _ _ => rfl

private theorem id_tensor_arrowUnit (A B : MarkedDG) (p : ArrowUnit (A ⊗ B).dg) :
    (𝟙 A ⊗ₘ 𝟙 B).arrowUnit p = p := by
  rw [id_tensorHom_id, MarkedDG.id_arrowUnit]

lemma qff_id (X : SplitDiagram J MarkedDG) (i) :
    MarkedDG.QuasiFullyFaithful ((𝟙 X : X ⟶ X).app i) :=
  MarkedDG.qff_id _

def reindex (g : L ⟶ M) (t : DiagramLabelling Y M) : DiagramLabelling Y L :=
  let m : Marks Y L := fun x z => t.mark x (g.app x z)
  have h : RepresentsComparison m t.mark (𝟙 Y) g 1 := fun _ _ => representsIso_one.mpr rfl
  let s := t.cartesianObj (𝟙 Y) g (qff_id Y) m 1 h
  let a := t.liftCart (𝟙 Y) g (qff_id Y) m 1 h
  have p : a.StrictLabels := fun _ _ => rfl
  s.copy m (fun hu z => t.map hu (g.app _ z))
    (fun he z => t.unit he (g.app _ z)) (fun c z => t.split c (g.app _ z))
    rfl
    (by funext x y u hu z; rw [← p.map hu z]; exact (MarkedDG.id_arrowUnit _).symm)
    (by funext x hx z; exact p.unit hx z)
    (by funext x i j l r c z; rw [← p.split c z]; exact (id_tensor_arrowUnit _ _ _).symm)

def fromReindex (g : L ⟶ M) (t : DiagramLabelling Y M) : (reindex g t).Hom t (𝟙 Y) g :=
  Hom.ofStrictLabels (fun _ _ => rfl)
    (by intros; exact MarkedDG.id_arrowUnit _) (by intros; rfl) (by intros; exact id_tensor_arrowUnit _ _ _)

/-! ## Factorization bijections -/

def Hom.join (a : s.Hom t f g) (b : t.Hom w f' g')
    {i : X ⟶ Z} {j : L ⟶ N} (e : f ≫ f' = i) (d : g ≫ g' = j) :
    s.Hom w i j :=
  (a.comp b).cast e d

namespace Hom
variable {i : X ⟶ Z} {j : L ⟶ N}

lemma total_join (a : s.Hom t f g) (b : t.Hom w f' g')
    (e : f ≫ f' = i) (d : g ≫ g' = j) :
    (a.join b e d).total = a.total ≫ b.total :=
  total_cast (a.comp b) e d

private theorem bij_aux {A B : Type*} (f : A → B)
    (h : ∀ b, ∃! a, f a = b) : Function.Bijective f :=
  ⟨fun _ _ p => (h _).unique p rfl, fun b => (h b).exists⟩

lemma join_eq (a : s.Hom t f g) (b : t.Hom w f' g')
    (e : f ≫ f' = i) (d : g ≫ g' = j) (c : s.Hom w i j) :
    a.join b e d = c ↔ a.total ≫ b.total = c.total := by
  rw [← total_join a b e d]
  exact ⟨congrArg _, total_ext⟩

lemma post_bij (b : t.Hom w f' g') (ff : ∀ x, MarkedDG.QuasiFullyFaithful (f'.app x))
    (e : f ≫ f' = i) (d : g ≫ g' = j) :
    Function.Bijective (fun a : s.Hom t f g => a.join b e d) := by
  refine bij_aux _ fun c => ?_
  simp only [join_eq]
  exact b.factors_cart ff e d c

lemma pre_bij (a : s.Hom t f g) (bij : ∀ x, Function.Bijective (g.app x))
    (e : f ≫ f' = i) (d : g ≫ g' = j) :
    Function.Bijective (fun b : t.Hom w f' g' => a.join b e d) := by
  refine bij_aux _ fun c => ?_
  simp only [join_eq]
  exact a.factors_co bij e d c

end Hom

lemma tgt (f : X ⟶ Y) (g : L ⟶ M) (h : ∀ x, MarkedDG.DKEquivalence (f.app x))
    (t : DiagramLabelling Y M) :
    ∃ s : DiagramLabelling X L, Nonempty (s.Hom t f g) := by
  choose m p say using fun x z => (h x).cover (t.mark x (g.app x z))
  exact ⟨_, ⟨t.liftCart f g (fun x => (h x).qff) m (fun x z => (p x z)⁻¹)
    (fun x z => (say x z).inv)⟩⟩

end DiagramLabelling

end

end OAI.CategoryTheory.DG
