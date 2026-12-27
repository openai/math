module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Projective
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Map
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PreservesSite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Post
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Change
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotPre

/-!
# Reindexing, rules, projective operations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter

namespace BSD.P2
open SharedCat
attribute [local instance] Abelian.hasFiniteBiproducts

universe v

variable {I P S : Type*} {W : Type}
variable [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
variable [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
variable [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W]

variable {lo hi : I → W} {G : Rules (Twist I P S)}
variable {B : Type*} [Category.{v} B] [Preadditive B]

namespace IsProjectiveFrame

variable {X Y : WideTwist P S hi ⥤ B} (h : IsProjectiveFrame lo hi G X)
include h

lemma of_iso (e : X ≅ Y) : IsProjectiveFrame lo hi G Y := by
  obtain ⟨R,hR,⟨i⟩⟩ := h
  exact ⟨R,hR,⟨i ≪≫ Functor.isoWhiskerRight e _⟩⟩

lemma map_same {D : Type*} [Category.{v} D] [Preadditive D]
    (F : B ⥤ D) [F.Additive] : IsProjectiveFrame lo hi G (X ⋙ F) := by
  obtain ⟨R,hR,⟨i⟩⟩ := h
  exact ⟨_, hR.post (Obj.change F),
    ⟨H0widePost _ _ _ ≪≫ Functor.isoWhiskerRight i (Obj.change F)⟩⟩
lemma weaken_rules {G' : Rules (Twist I P S)}
    (hg : ∀ ⦃a b g⦄, G' a b g → G a b g) :
    IsProjectiveFrame lo hi G' X := by
  obtain ⟨R,hR,i⟩ := h
  refine ⟨R,?_,i⟩
  exact
    { toInertia := hR.toInertia
      cr := hR.cr
      single := hR.single
      contact := hR.contact
      pair t := hR.pair (hg t)
      guard t := hR.guard (hg t) }

end IsProjectiveFrame

section

variable [IsOrderedAddMonoid W] {l m : I → W}

variable (P S) in
def wideInclusion (h : hi ≤ m) : WideTwist P S m ⥤ WideTwist P S hi :=
  (show Monotone (fun d => (⟨d.1,d.2.mono h⟩ : WideTwist P S hi))
    from fun _ _ e => e).functor

@[simp] lemma wideInclusion_obj
    {I P S : Type*} {W : Type}
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
    [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W]
    {hi : I → W}
    [IsOrderedAddMonoid W] {m : I → W}
    (h : hi ≤ m) (d) :
    ((wideInclusion P S h).obj d).val = d.val := rfl

lemma IsProjectiveFrame.weaken {X : WideTwist P S hi ⥤ B}
    (h : IsProjectiveFrame lo hi G X) (hl : lo ≤ l) (hm : hi ≤ m) :
    IsProjectiveFrame l m G (wideInclusion P S hm ⋙ X) := by
  obtain ⟨R,hR,⟨i⟩⟩ := h
  exact ⟨R,hR.weaken hl hm,⟨Functor.isoWhiskerLeft (wideInclusion P S hm) i⟩⟩

end


variable {P' S' : Type*} {W' : Type}
variable [AddCommGroup P'] [PartialOrder P'] [IsOrderedAddMonoid P'] [Apart P']
variable [AddCommGroup S'] [PartialOrder S'] [IsOrderedAddMonoid S'] [Apart S'] [Nulls S'] [SeamFlip S']
variable [AddCommGroup W'] [PartialOrder W'] [Mass P' W'] [Mass S' W']
variable (φ : GeoMap P S P' S')
variable {lo' hi' : I → W'} {G' : Rules (Twist I P' S')}

namespace GeoMap

variable (I) in
def tmap : TMap (Twist I P S) (Twist I P' S') :=
  TMap.ofHom φ.twistHom

@[simp] lemma tmap_apply
    {I P S : Type*} {W : Type}
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
    [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W]
    {P' S' : Type*} {W' : Type}
    [AddCommGroup P'] [PartialOrder P'] [IsOrderedAddMonoid P'] [Apart P']
    [AddCommGroup S'] [PartialOrder S'] [IsOrderedAddMonoid S'] [Apart S'] [Nulls S'] [SeamFlip S']
    [AddCommGroup W'] [PartialOrder W'] [Mass P' W'] [Mass S' W']
    (φ : GeoMap P S P' S')
    (d) : φ.tmap I d = φ.twist d := rfl

@[simp] lemma tmap_lin
    {I P S : Type*} {W : Type}
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
    [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W]
    {P' S' : Type*} {W' : Type}
    [AddCommGroup P'] [PartialOrder P'] [IsOrderedAddMonoid P'] [Apart P']
    [AddCommGroup S'] [PartialOrder S'] [IsOrderedAddMonoid S'] [Apart S'] [Nulls S'] [SeamFlip S']
    [AddCommGroup W'] [PartialOrder W'] [Mass P' W'] [Mass S' W']
    (φ : GeoMap P S P' S') : (φ.tmap I).lin = φ.twistHom := rfl

def poleCut : Cut P →+o Cut P' := (TMap.ofHom φ.pole).cut

def edgeCut : Cut S →+o Cut S' := (TMap.ofHom φ.seam).cut

abbrev cut : Cut (Twist I P S) →+o Cut (Twist I P' S') := (φ.tmap I).cut

@[simp] lemma coe_poleCut
    {P S : Type*} {W : Type}
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
    [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W]
    {P' S' : Type*} {W' : Type}
    [AddCommGroup P'] [PartialOrder P'] [IsOrderedAddMonoid P'] [Apart P']
    [AddCommGroup S'] [PartialOrder S'] [IsOrderedAddMonoid S'] [Apart S'] [Nulls S'] [SeamFlip S']
    [AddCommGroup W'] [PartialOrder W'] [Mass P' W'] [Mass S' W']
    (φ : GeoMap P S P' S')
    (p) : (φ.poleCut p).val = φ.pole p.val := rfl
@[simp] lemma coe_edgeCut
    {P S : Type*} {W : Type}
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
    [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W]
    {P' S' : Type*} {W' : Type}
    [AddCommGroup P'] [PartialOrder P'] [IsOrderedAddMonoid P'] [Apart P']
    [AddCommGroup S'] [PartialOrder S'] [IsOrderedAddMonoid S'] [Apart S'] [Nulls S'] [SeamFlip S']
    [AddCommGroup W'] [PartialOrder W'] [Mass P' W'] [Mass S' W']
    (φ : GeoMap P S P' S')
    (p) : (φ.edgeCut p).val = φ.seam p.val := rfl

@[simp] lemma cut_unary
    {I P S : Type*} {W : Type}
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
    [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W]
    {P' S' : Type*} {W' : Type}
    [AddCommGroup P'] [PartialOrder P'] [IsOrderedAddMonoid P'] [Apart P']
    [AddCommGroup S'] [PartialOrder S'] [IsOrderedAddMonoid S'] [Apart S'] [Nulls S'] [SeamFlip S']
    [AddCommGroup W'] [PartialOrder W'] [Mass P' W'] [Mass S' W']
    (φ : GeoMap P S P' S')
    (i : I) (p : Cut P) :
    (φ.tmap I).cut (unaryCut i p) = unaryCut i (φ.poleCut p) := by
  apply Subtype.ext
  simp

@[simp] lemma cut_seam
    {I P S : Type*} {W : Type}
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
    [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W]
    {P' S' : Type*} {W' : Type}
    [AddCommGroup P'] [PartialOrder P'] [IsOrderedAddMonoid P'] [Apart P']
    [AddCommGroup S'] [PartialOrder S'] [IsOrderedAddMonoid S'] [Apart S'] [Nulls S'] [SeamFlip S']
    [AddCommGroup W'] [PartialOrder W'] [Mass P' W'] [Mass S' W']
    (φ : GeoMap P S P' S')
    (i j : I) (s : Cut S) :
    (φ.tmap I).cut (seamCut i j s) = seamCut i j (φ.edgeCut s) := by
  apply Subtype.ext
  simp

@[simp] lemma cut_eq
    {I P S : Type*} {W : Type}
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
    [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W]
    {P' S' : Type*} {W' : Type}
    [AddCommGroup P'] [PartialOrder P'] [IsOrderedAddMonoid P'] [Apart P']
    [AddCommGroup S'] [PartialOrder S'] [IsOrderedAddMonoid S'] [Apart S'] [Nulls S'] [SeamFlip S']
    [AddCommGroup W'] [PartialOrder W'] [Mass P' W'] [Mass S' W']
    (φ : GeoMap P S P' S') : φ.cut = (φ.tmap I).cut := rfl

def PreservesRules (G : Rules (Twist I P S)) (G' : Rules (Twist I P' S')) : Prop :=
  ∀ ⦃a b g⦄, G a b g → G' (φ.cut a) (φ.cut b) (φ.cut g)

end GeoMap

variable {a b g : Cut (Twist I P S)}

lemma OneCut.map (h : OneCut a) : OneCut (φ.cut a) := by
  cases h <;> simp
  · exact .unary ..
  · exact .seam ‹_› _

lemma Contact.map (h : Contact a b) : Contact (φ.cut a) (φ.cut b) := by
  cases h with
  | unary h => simp; exact .unary h _ _
  | seam h => simp; exact .seam h _ _
  | separated h e => simp; exact .separated h (e.map φ)

section

variable [Edges S] [Edges S'] [GuardSite P S] [GuardSite P' S'] [Triangles S] [Triangles S']
variable (hs : PreservesSite φ.pole φ.seam)
include hs

lemma CompactRule.map (h : CompactRule a b g) :
    CompactRule (φ.cut a) (φ.cut b) (φ.cut g) := by
  cases h <;> simp
  case costPin h _ _ _ e t => exact .costPin h (hs.edge e) (hs.costPin t)
  case costEdges h _ _ _ e d ha t =>
    exact .costEdges h (hs.edge e) (hs.edge d) (φ.apart_seam ha) (hs.costEdges t)
  case covers h _ _ _ e t => exact .covers h (hs.edge e) (hs.covers t)
  case side h _ _ _ e t => exact .side h (hs.edge e) (hs.side t)

lemma FrameRule.map (h : FrameRule a b g) :
    FrameRule (φ.cut a) (φ.cut b) (φ.cut g) := by
  cases h <;> simp
  case costPin h _ _ _ t => exact .costPin h (hs.costPin t)
  case costEdges h _ _ _ e d ha t =>
    exact .costEdges h (hs.edge e) (hs.edge d) (φ.apart_seam ha) (hs.costEdges t)
  case covers h _ _ _ e t => exact .covers h (hs.edge e) (hs.covers t)
  case side h _ _ _ e t => exact .side h (hs.edge e) (hs.side t)
  case triangle h h' h'' _ _ _ d e f t =>
    exact .triangle h h' h'' (hs.edge d) (hs.edge e) (hs.edge f) (hs.triangle t)

lemma GeoMap.preservesCompactRule :
    φ.PreservesRules (I := I) CompactRule CompactRule :=
  fun _ _ _ h => h.map φ hs

lemma GeoMap.preservesFrameRule :
    φ.PreservesRules (I := I) FrameRule FrameRule :=
  fun _ _ _ h => h.map φ hs

end

variable {C : Type*} [Category* C] [Abelian C]
variable {R : ChDiagram (Twist I P' S') C}

lemma Chinese.precomp (h : Chinese R) (ha : φ.PreservesApart) :
    Chinese ((φ.tmap I).functor ⋙ R) := by
  intro i p q hp
  apply SlotAcyclic.precomp
  simp only [List.map_cons,List.map_nil,φ.cut_unary]
  exact h i (ha hp)

lemma Expected.precomp
    {I P S : Type*}
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
    {P' S' : Type*}
    [AddCommGroup P'] [PartialOrder P'] [IsOrderedAddMonoid P'] [Apart P']
    [AddCommGroup S'] [PartialOrder S'] [IsOrderedAddMonoid S'] [Apart S'] [Nulls S'] [SeamFlip S']
    {C : Type*} [Category* C] [Abelian C]
    {R : ChDiagram (Twist I P' S') C}
    {f : TMap (Twist I P S) (Twist I P' S')}
    {ps} (h : Expected R (ps.map f.cut)) :
    Expected (f.functor ⋙ R) ps where
  ge _ := (KSlot.ge_precomp ..).mpr (h.ge _)
  le _ := (KSlot.le_precomp ..).mpr (by simpa using h.le _)

variable [Finite I]

lemma Inertia.precomp
    {I P S : Type*} {W : Type}
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
    [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W]
    {lo hi : I → W}
    {P' S' : Type*} {W' : Type}
    [AddCommGroup P'] [PartialOrder P'] [IsOrderedAddMonoid P'] [Apart P']
    [AddCommGroup S'] [PartialOrder S'] [IsOrderedAddMonoid S'] [Apart S'] [Nulls S'] [SeamFlip S']
    [AddCommGroup W'] [PartialOrder W'] [Mass P' W'] [Mass S' W']
    (φ : GeoMap P S P' S')
    {lo' hi' : I → W'}
    {C : Type*} [Category* C] [Abelian C]
    {R : ChDiagram (Twist I P' S') C}
    [Finite I]
    (h : Inertia lo' hi' R)
    (hl : φ.scale ∘ lo = lo') (hu : φ.scale ∘ hi = hi') :
    Inertia lo hi ((φ.tmap I).functor ⋙ R) where
  lower {D U} hw := h.lower (D := φ.twist D) (by simpa [hl] using hw.map φ)
  upper hw := h.upper (hu ▸ hw.map φ)

lemma IsFrame.precomp (h : IsFrame lo' hi' G' R)
    (ha : φ.PreservesApart) (hg : φ.PreservesRules G G')
    (hl : φ.scale ∘ lo = lo') (hu : φ.scale ∘ hi = hi') :
    IsFrame lo hi G ((φ.tmap I).functor ⋙ R) where
  toInertia := h.toInertia.precomp φ hl hu
  cr := h.cr.precomp φ ha
  single t := .precomp (h.single (t.map φ))
  contact t := .precomp (h.contact (t.map φ))
  pair t := .precomp (h.pair (hg t))
  guard t := .precomp (h.guard (hg t))

@[simp] lemma GeoMap.scale_zero
    {I P S : Type*} {W : Type}
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
    [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W]
    {P' S' : Type*} {W' : Type}
    [AddCommGroup P'] [PartialOrder P'] [IsOrderedAddMonoid P'] [Apart P']
    [AddCommGroup S'] [PartialOrder S'] [IsOrderedAddMonoid S'] [Apart S'] [Nulls S'] [SeamFlip S']
    [AddCommGroup W'] [PartialOrder W'] [Mass P' W'] [Mass S' W']
    (φ : GeoMap P S P' S')
    [Finite I] : φ.scale ∘ (0 : I → W) = 0 := funext (fun _ => map_zero _)

lemma IsFrame.precomp_zero (h : IsFrame 0 0 G' R)
    (ha : φ.PreservesApart) (hg : φ.PreservesRules G G') :
    IsFrame 0 0 G ((φ.tmap I).functor ⋙ R) :=
  h.precomp φ ha hg φ.scale_zero φ.scale_zero

def GeoMap.wides (hu : φ.scale ∘ hi = hi') :
    WideTwist P S hi ⥤ WideTwist P' S' hi' :=
  (show Monotone (fun d => (⟨φ.twist d.val,hu ▸ d.2.map φ⟩ : WideTwist P' S' hi'))
    from fun _ _ h => φ.twistHom.monotone' h).functor

@[simp] lemma GeoMap.wides_obj
    {I P S : Type*} {W : Type}
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
    [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W]
    {hi : I → W}
    {P' S' : Type*} {W' : Type}
    [AddCommGroup P'] [PartialOrder P'] [IsOrderedAddMonoid P'] [Apart P']
    [AddCommGroup S'] [PartialOrder S'] [IsOrderedAddMonoid S'] [Apart S'] [Nulls S'] [SeamFlip S']
    [AddCommGroup W'] [PartialOrder W'] [Mass P' W'] [Mass S' W']
    (φ : GeoMap P S P' S')
    {hi' : I → W'}
    [Finite I]
    (hu : φ.scale ∘ hi = hi') (d) :
    ((φ.wides hu).obj d).val = φ.twist d.val := rfl

variable {X : WideTwist P' S' hi' ⥤ B}

namespace IsProjectiveFrame

lemma precomp (h : IsProjectiveFrame lo' hi' G' X)
    (ha : φ.PreservesApart) (hg : φ.PreservesRules G G')
    (hl : φ.scale ∘ lo = lo') (hu : φ.scale ∘ hi = hi') :
    IsProjectiveFrame lo hi G (φ.wides hu ⋙ X) := by
  obtain ⟨R,hR,⟨i⟩⟩ := h
  exact ⟨_,hR.precomp φ ha hg hl hu,⟨Functor.isoWhiskerLeft (φ.wides hu) i⟩⟩

lemma precomp_zero {X : WideTwist P' S' (0 : I → W') ⥤ B}
    (h : IsProjectiveFrame 0 0 G' X)
    (ha : φ.PreservesApart) (hg : φ.PreservesRules G G') :
    IsProjectiveFrame 0 0 G (φ.wides φ.scale_zero ⋙ X) :=
  h.precomp φ ha hg φ.scale_zero φ.scale_zero

variable [Edges S] [Edges S'] [GuardSite P S] [GuardSite P' S'] [Triangles S] [Triangles S']

lemma precomp_frameRule (h : IsProjectiveFrame lo' hi' FrameRule X)
    (ha : φ.PreservesApart) (hs : PreservesSite φ.pole φ.seam)
    (hl : φ.scale ∘ lo = lo') (hu : φ.scale ∘ hi = hi') :
    IsProjectiveFrame lo hi FrameRule (φ.wides hu ⋙ X) :=
  h.precomp φ ha (φ.preservesFrameRule hs) hl hu

end IsProjectiveFrame

variable {A : ChDiagram (Twist I P S) C} {d : Twist I P S}

lemma Chinese.translate
    {I P S : Type*}
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
    {C : Type*} [Category* C] [Abelian C]
    [Finite I]
    {A : ChDiagram (Twist I P S) C}
    (h : Chinese A) (d : Twist I P S) :
    Chinese ((TMap.translate d).functor ⋙ A) :=
  fun _ _ _ hp => SlotAcyclic.precomp (h _ hp)

lemma IsFrame.translate_of_inertia (h : IsFrame lo hi G A)
    {l m : I → W} (hin : Inertia l m ((TMap.translate d).functor ⋙ A)) :
    IsFrame l m G ((TMap.translate d).functor ⋙ A) where
  toInertia := hin
  cr := h.cr.translate d
  single t := .precomp (h.single t)
  contact t := .precomp (h.contact t)
  pair t := .precomp (h.pair t)
  guard t := .precomp (h.guard t)

variable [IsOrderedAddMonoid W]

lemma Twist.BigOn.translate_null
    {I P S : Type*} {W : Type}
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
    [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W]
    {hi : I → W}
    [Finite I]
    {d : Twist I P S}
    [IsOrderedAddMonoid W]
    {x : Twist I P S} {U : Set I}
    (h : x.BigOn U (hi - d.width)) (hd : d.Null) :
    (x+d).BigOn U hi :=
  h.change (fun i _ j _ => by simpa using hd i j)
    (fun i _ => le_of_eq (by simp [sub_sub_eq_add_sub]))

lemma Inertia.translate_null (h : Inertia lo hi A) (hd : d.Null) :
    Inertia (lo + d.width) (hi - d.width) ((TMap.translate d).functor ⋙ A) where
  lower {D U} hw := h.lower (D := D + d) (by
    rw [neg_add]
    apply Twist.BigOn.translate_null _ hd.neg
    simpa using hw)
  upper hw := h.upper (hw.translate_null hd)

lemma IsFrame.translate_null (h : IsFrame lo hi G A) (hd : d.Null) :
    IsFrame (lo + d.width) (hi - d.width) G ((TMap.translate d).functor ⋙ A) :=
  h.translate_of_inertia (h.toInertia.translate_null hd)

def translateWide (hi : I → W) (hd : d.Null) :
    WideTwist P S (hi - d.width) ⥤ WideTwist P S hi :=
  (show Monotone (fun x => (⟨x.val + d,x.2.big.translate_null hd⟩ : WideTwist P S hi))
    from fun x y h => add_le_add_left (show x.val ≤ y.val from h) d).functor

@[simp] lemma translateWide_obj (hd : d.Null) (x) :
    ((translateWide hi hd).obj x).val = x.val + d := rfl

lemma IsProjectiveFrame.translate_null {Y : WideTwist P S hi ⥤ B}
    (h : IsProjectiveFrame lo hi G Y) (hd : d.Null) :
    IsProjectiveFrame (lo + d.width) (hi - d.width) G (translateWide hi hd ⋙ Y) := by
  obtain ⟨R,hR,⟨i⟩⟩ := h
  exact ⟨_,hR.translate_null hd,⟨Functor.isoWhiskerLeft (translateWide hi hd) i⟩⟩

end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
