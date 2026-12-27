module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Post
public import OAI.NumberTheory.BirchSwinnertonDyer.Sections
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Zigzag

/-!
# Frame fields calculating a wide diagram

`Outputs V R` asserts concentration on a predicate p and identifies
sections there up to isomorphism. We typically use it with p high
(e.g. all wide twists).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter

namespace BSD.P2
open SharedCat
attribute [local instance] Abelian.hasFiniteBiproducts
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

section

variable {I : Type*} [Finite I] {W : Type} [AddCommGroup W] [PartialOrder W]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {p q : T → Prop} {r : RayData I W T} {R S : ChDiagram T C}
variable {V V' : Subtype p ⥤ C}

structure Outputs (V : Subtype p ⥤ C) (R : ChDiagram T C) : Prop where
  conc (d : T) (hd : p d) : InZero (R.obj d)
  iso : Nonempty (includePred p ⋙ H0 R ≅ V)


def BiSquares (V : Subtype p ⥤ C) (x y : Cut T) : Prop :=
  ∀ ⦃a b c d : Subtype p⦄, a.val + x.val = b.val → a.val + y.val = c.val →
    b.val + y.val = d.val →
    ∀ (f : a ⟶ b) (g : a ⟶ c) (r : b ⟶ d) (s : c ⟶ d),
      IsPullback (V.map f) (V.map g) (V.map r) (V.map s) ∧
      IsPushout (V.map f) (V.map g) (V.map r) (V.map s)

namespace RayData

structure Tail (r : RayData I W T) (p : T → Prop) : Prop where
  high : ∀ᶠ d in r.high, p d
  add {d : T} (h : p d) (i : I) (b : Bool) (w : Cut W) :
    p (d + (r.rayCut i b w).val)

def Squares (r : RayData I W T) (V : Subtype p ⥤ C) : Prop :=
  ∀ (i : I) (x y : Cut W), BiSquares V (r.rayCut i false x) (r.rayCut i true y)

end RayData

namespace Outputs

lemma of_iso {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T] {p : T → Prop}
    {R : ChDiagram T C} {V V' : Subtype p ⥤ C} (h : Outputs V R) (e : V ≅ V') : Outputs V' R :=
  ⟨h.conc,⟨h.iso.some ≪≫ e⟩⟩


lemma rel {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T] {p : T → Prop}
    {R S : ChDiagram T C} {V : Subtype p ⥤ C} (h : Outputs V R) (e : DQRel R S) : Outputs V S :=
  ⟨fun d hd => (h.conc d hd).rel (e.app d),
   ⟨Functor.isoWhiskerLeft _ (e.symm.homologyIso 0) ≪≫ h.iso.some⟩⟩

lemma high (h : Outputs V R) (hp : ∀ᶠ d in r.high, p d) : r.ConcentratedHigh R :=
  hp.mono h.conc

lemma sound (h : Outputs V R) (hp : ∀ᶠ d in r.high, p d) (hr : r.Recovers R) : r.Sound R :=
  ⟨hr,h.high hp⟩

variable (F : C ⥤ D) [PreservesFiniteLimits F] [PreservesFiniteColimits F]

lemma post (h : Outputs V R) : Outputs (V ⋙ F) (cpost F R) where
  conc _ hd := (Sends.post F R).inZero (h.conc _ hd)
  iso := ⟨Functor.isoWhiskerLeft _ (cohomPost F R 0) ≪≫ Functor.isoWhiskerRight h.iso.some F⟩

variable [LinearOrder I] {X : Sh I T C}

lemma of_Γ {I : Type*} [Finite I] {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {p : T → Prop} {V : Subtype p ⥤ C} [LinearOrder I] {X : Sh I T C}
    (hc : ∀ d, p d → Concentrated X d) (e : includePred p ⋙ Γ X ≅ V) :
    Outputs V (RΓ X) :=
  ⟨hc,⟨Functor.isoWhiskerLeft _ (ΓzeroIso X) ≪≫ e⟩⟩

def Γiso (h : Outputs V (RΓ X)) : includePred p ⋙ Γ X ≅ V :=
  Functor.isoWhiskerLeft _ (ΓzeroIso X).symm ≪≫ h.iso.some

lemma push (h : Outputs V (RΓ X)) : Outputs (V ⋙ F) (RΓ ((Sh.push F).obj X)) :=
  (h.post F).rel (.iso (Sh.RΓpush F X))

end Outputs


variable (F : C ⥤ D) [PreservesFiniteLimits F] [PreservesFiniteColimits F]

omit [Abelian C] in
lemma BiSquares.of_iso [Abelian C] {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {p : T → Prop} {V V' : Subtype p ⥤ C}
    {x y : Cut T} (h : BiSquares V x y) (e : V ≅ V') : BiSquares V' x y := by
  intro a b c d h₁ h₂ h₃ f g i j
  obtain ⟨l,r⟩ := h h₁ h₂ h₃ f g i j
  refine ⟨l.of_iso (e.app _) (e.app _) (e.app _) (e.app _) ?_ ?_ ?_ ?_,
          r.of_iso (e.app _) (e.app _) (e.app _) (e.app _) ?_ ?_ ?_ ?_⟩ <;>
    exact e.hom.naturality _

omit [Abelian C] [Abelian D] in
lemma BiSquares.post [Abelian C] [Abelian D]
    {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T] {p : T → Prop}
    {V : Subtype p ⥤ C} (F : C ⥤ D) [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {x y : Cut T} (h : BiSquares V x y) : BiSquares (V ⋙ F) x y := by
  intro a b c d h₁ h₂ h₃ f g i j
  obtain ⟨l,r⟩ := h h₁ h₂ h₃ f g i j
  exact ⟨l.map F,r.map F⟩

omit [Abelian C] [Abelian D] in
lemma BiSquares.of_post [Abelian C] [Abelian D]
    {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T] {p : T → Prop}
    {V : Subtype p ⥤ C} (F : C ⥤ D) [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [F.Faithful] {x y : Cut T} (h : BiSquares (V ⋙ F) x y) :
    BiSquares V x y := by
  intro a b c d h₁ h₂ h₃ f g i j
  obtain ⟨l,r⟩ := h h₁ h₂ h₃ f g i j
  have e : V.map f ≫ V.map i = V.map g ≫ V.map j := by rw [← V.map_comp, ← V.map_comp]; rfl
  have : F.ReflectsIsomorphisms := by
    constructor
    intro X Y f _
    have : Mono f := F.mono_of_mono_map inferInstance
    have : Epi f := F.epi_of_epi_map inferInstance
    exact isIso_of_mono_of_epi _
  have := reflectsLimit_of_reflectsIsomorphisms (cospan (V.map i) (V.map j)) F
  have := reflectsColimit_of_reflectsIsomorphisms (span (V.map f) (V.map g)) F
  exact ⟨.of_map F e l,.of_map F e r⟩

lemma RayData.Squares.of_iso {I : Type*} [Finite I] {W : Type} [AddCommGroup W] [PartialOrder W]
    {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T] {p : T → Prop}
    {r : RayData I W T} {V V' : Subtype p ⥤ C} (h : r.Squares V) (e : V ≅ V') : r.Squares V' :=
  fun i x y => (h i x y).of_iso e

lemma RayData.Squares.post {I : Type*} [Finite I] {W : Type} [AddCommGroup W] [PartialOrder W]
    {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T] {p : T → Prop}
    {r : RayData I W T} {V : Subtype p ⥤ C}
    (F : C ⥤ D) [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (h : r.Squares V) : r.Squares (V ⋙ F) :=
  fun i x y => (h i x y).post F

lemma RayData.Squares.of_post {I : Type*} [Finite I] {W : Type} [AddCommGroup W] [PartialOrder W]
    {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T] {p : T → Prop}
    {r : RayData I W T} {V : Subtype p ⥤ C}
    (F : C ⥤ D) [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [F.Faithful] (h : r.Squares (V ⋙ F)) : r.Squares V :=
  fun i x y => (h i x y).of_post F

end


variable {I P S : Type*} {W : Type}
variable [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
variable [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
variable [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W]
variable {lo hi : I → W} {G : Rules (Twist I P S)} {R R' : ChDiagram (Twist I P S) C}
variable {V V' : WideTwist P S hi ⥤ C}

structure Calculates (V : WideTwist P S hi ⥤ C) (R : ChDiagram (Twist I P S) C) : Prop
    extends Outputs V R where
  cr : Chinese R

def CRSquares (V : WideTwist P S hi ⥤ C) : Prop :=
  ∀ (i : I) {p q : Cut P}, apart p.val q.val → BiSquares V (unaryCut i p) (unaryCut i q)

variable (F : C ⥤ D) [PreservesFiniteLimits F] [PreservesFiniteColimits F]

lemma CRSquares.of_iso (h : CRSquares V) (e : V ≅ V') : CRSquares V' :=
  fun i _ _ ha => (h i ha).of_iso e

lemma CRSquares.post (h : CRSquares V) : CRSquares (V ⋙ F) :=
  fun i _ _ ha => (h i ha).post F


lemma CRSquares.of_post [F.Faithful] (h : CRSquares (V ⋙ F)) : CRSquares V :=
  fun i _ _ ha => (h i ha).of_post F

omit [Abelian C] in
lemma CRSquares.squares [Abelian C] {I P S : Type*} {W : Type}
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
    [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W] {hi : I → W} {V : WideTwist P S hi ⥤ C}
    (h : CRSquares V) (A : Atlas P) : (A.rays I S).Squares V :=
  fun i x y => h i (A.apart_cut x y)

lemma Calculates.of_iso (h : Calculates V R) (e : V ≅ V') : Calculates V' R :=
  ⟨h.toOutputs.of_iso e,h.cr⟩

lemma Calculates.rel (h : Calculates V R) (e : DQRel R R') : Calculates V R' :=
  ⟨h.toOutputs.rel e,h.cr.rel e⟩

lemma Calculates.post (h : Calculates V R) : Calculates (V ⋙ F) (cpost F R) :=
  ⟨h.toOutputs.post F,h.cr.post F⟩

lemma Calculates.push [Finite I] [LinearOrder I] {X : Sh I (Twist I P S) C}
    (h : Calculates V (RΓ X)) :
    Calculates (V ⋙ F) (RΓ ((Sh.push F).obj X)) :=
  (h.post F).rel (.iso (Sh.RΓpush F X))

variable [IsOrderedAddMonoid W]

lemma IsFrame.calculates (h : IsFrame lo hi G R) : Calculates (H0wide hi R) R :=
  ⟨⟨fun _ => h.toInertia.inZero,⟨Iso.refl _⟩⟩,h.cr⟩

variable [Finite I] [SeamSite S] [IsDirectedOrder W]

lemma Atlas.tail (A : Atlas P) (hi : I → W) : (A.rays I S).Tail (Twist.WideWith hi) where
  high := A.wideWith_high hi
  add hd i b w := hd.add_unary i (A.cut b w).2

lemma Calculates.sound (h : Calculates V R) (A : Atlas P) : (A.rays I S).Sound R :=
  h.toOutputs.sound (A.wideWith_high hi) (h.cr.recovers A)

end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
