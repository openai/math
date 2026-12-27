module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Across.DensePath
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Txn.Rel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.LocalHigh

/-!
# High sections through transactions

A `Channel` is a realization comparison compatible with the change
in a transaction. It gives a link at each transaction position (on
the global sections). This lets us compare motions, or transport
motions *forward* along a transaction.

To show that two motions agree in a channel, it suffices to check at
high matched pairs, provided matching persists through simultaneous
bumps. This uses only openness on the target (of either compared
motion, if aligned), not localization.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P2 SharedCat _root_.CategoryTheory CategoryTheory Limits Filter

section Sheaf
open Across

variable {I T : Type*} [Finite I] {W : Type} [AddCommGroup W] [PartialOrder W]
  [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  {r : RayData I W T} {C : Type*} [Category* C] [Abelian C]
  [IsOrderedAddMonoid W]
  [HasColimitsOfShape (Cut W) C] [HasExactColimitsOfShape (Cut W) C]
  {X : Sh I T C}

omit [HasColimitsOfShape (Cut W) C] [HasExactColimitsOfShape (Cut W) C] in
theorem openPath (h : r.IsWeak X) : OpenPath r X := h.iso_rise

theorem densePath (h : r.IsSheaf X) : DensePath r X :=
  ⟨openPath h.toIsWeak, fun x c => ⟨h.coneColimit x c⟩⟩

variable {Y : Sh I T C} {D : Type*} [Category* D]
  {F : C ⥤ D} [PreservesLimitsOfShape (Chart I) F] [PreservesColimitsOfShape (Cut W) F]
  {s : T → T → Prop}

def StableMatch (r : RayData I W T) (s : T → T → Prop) : Prop :=
  ∀ ⦃x y⦄, s x y → ∀ c (w : Cut W), s (x + r.bump c w) (y + r.bump c w)

theorem across_sections (h : StableMatch r s) (hx : r.IsSheaf X) (hy : r.IsWeak Y) :
    Function.Bijective (fun f : Across.One (charts I F) X Y s => f.Γ) := by
  constructor
  · intro f g e
    change f.Γ = g.Γ at e
    apply Across.ext
    intro x y a
    exact app_ext_high (densePath hx) (openPath hy)
      (fun c => .of_forall fun w => ⟨h a c w, h a c w, by rw [e]⟩)
  · intro g
    obtain ⟨f,hf⟩ := lift_high (densePath hx) (openPath hy)
      (fun _ _ a c => .of_forall (h a c)) g
    exact ⟨f, Across.ext fun _ _ a => hf _ _ a a⟩

omit [IsOrderedAddMonoid W] in
theorem StableMatch.corners (h : StableMatch r s) (ps qs) :
    StableMatch r (Corners s ps qs) :=
  fun _ _ a c w => a.add (fun _ _ m => h m c w)

end Sheaf

variable {E H : Type*} [Category* E] [Category* H] {L : E ⥤ H}

structure Link (L : E ⥤ H) (X : E) (A : H) where
  iso : L.obj X ≅ A

namespace Link

variable {X Y Z : E} {A B D : H} (x : Link L X A) (y : Link L Y B) (z : Link L Z D)

/-- Transport an arrow. -/
def send (f : X ⟶ Y) : A ⟶ B := x.iso.inv ≫ L.map f ≫ y.iso.hom

structure Reads (f : X ⟶ Y) (g : A ⟶ B) : Prop where
  comm : L.map f ≫ y.iso.hom = x.iso.hom ≫ g

theorem reads (f : X ⟶ Y) : x.Reads y f (x.send y f) := ⟨by simp [send]⟩

namespace Reads

theorem id : x.Reads x (𝟙 X) (𝟙 A) := ⟨by simp⟩

variable {x y z} {f : X ⟶ Y} {g : A ⟶ B} {f' : Y ⟶ Z} {g' : B ⟶ D}

attribute [reassoc] Reads.comm

@[reassoc] theorem inv_comm (h : x.Reads y f g) :
    g ≫ y.iso.inv = x.iso.inv ≫ L.map f := by
  rw [← cancel_epi x.iso.hom, ← h.comm_assoc, Iso.hom_inv_id_assoc,
    Iso.hom_inv_id,Category.comp_id]

theorem unique (h : x.Reads y f g) {g' : A ⟶ B} (h' : x.Reads y f g') : g = g' :=
  (cancel_epi x.iso.hom).mp (h.comm.symm.trans h'.comm)

theorem detects (h : x.Reads y f g) {f' : X ⟶ Y} (h' : x.Reads y f' g) :
    L.map f = L.map f' :=
  (cancel_mono y.iso.hom).mp (h.comm.trans h'.comm.symm)

theorem comp (h : x.Reads y f g) (h' : y.Reads z f' g') :
    x.Reads z (f ≫ f') (g ≫ g') := ⟨by rw [L.map_comp, Category.assoc,h'.comm,h.comm_assoc]⟩

theorem of_epi (h : x.Reads y f g) (h' : x.Reads z (f ≫ f') (g ≫ g')) (e : Epi (L.map f)) :
    y.Reads z f' g' :=
  ⟨by rw [← cancel_epi (L.map f), ← L.map_comp_assoc,h'.comm,h.comm_assoc]⟩

theorem of_mono (h : y.Reads z f' g') (h' : x.Reads z (f ≫ f') (g ≫ g')) (e : Mono g') :
    x.Reads y f g :=
  ⟨by rw [← cancel_mono g',Category.assoc,Category.assoc,← h.comm,
    ← L.map_comp_assoc,h'.comm]⟩

variable (x y) [Preadditive E] [Preadditive H] [L.Additive]

theorem zero : x.Reads y 0 0 := ⟨by simp⟩

variable {x y}

theorem add (h : x.Reads y f g) {f₁ g₁} (h' : x.Reads y f₁ g₁) :
    x.Reads y (f+f₁) (g+g₁) := ⟨by simp [h.comm, h'.comm]⟩

theorem sum {ι : Type*} [Fintype ι] {f : ι → (X ⟶ Y)} {g : ι → (A ⟶ B)}
    (h : ∀ i, x.Reads y (f i) (g i)) :
    x.Reads y (∑ i, f i) (∑ i, g i) :=
  ⟨by rw [Functor.map_sum,Preadditive.sum_comp,Preadditive.comp_sum]
      simp only [(h _).comm]⟩

end Reads
end Link

section High
open Across
variable {I T : Type*} [Finite I] {W : Type} [AddCommGroup W] [PartialOrder W]
  [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  {r : RayData I W T} {C : Type*} [Category* C] [Abelian C] {X : Sh I T C}
  {F : C ⥤ E} [PreservesLimitsOfShape (Chart I) F] [PreservesLimitsOfShape (Chart I) L]

/-- Test a link reading into sections by increasing the target. -/
theorem Link.Reads.of_high (op : OpenPath r X)
    {A : E} {B D : H} {t : T} {x : Link L A B} {y : Link L (F.obj ((Γ X).obj t)) D}
    {f : A ⟶ F.obj ((Γ X).obj t)} {g : B ⟶ D}
    (h : ∀ c, ∃ (w : Cut W) (Z : H)
      (z : Link L (F.obj ((Γ X).obj (t + r.bump c w))) Z) (j : D ⟶ Z),
      let i := F.map ((Γ X).map (homOfLE (up r t c w)))
      y.Reads z i j ∧ x.Reads z (f ≫ i) (g ≫ j)) :
    x.Reads y f g := by
  constructor
  rw [← Iso.eq_comp_inv]
  apply op.Γ_ext (F' := F ⋙ L)
  intro c
  obtain ⟨w,Z,z,j,p,q⟩ := h c
  refine ⟨w, ?_⟩
  let i := F.map ((Γ X).map (homOfLE (up r t c w)))
  change L.map f ≫ L.map i = ((x.iso.hom ≫ g) ≫ y.iso.inv) ≫ L.map i
  rw [Category.assoc, Category.assoc, ← p.inv_comm, ← L.map_comp,
    ← Category.assoc g, ← Category.assoc, Iso.eq_comp_inv]
  exact q.comm

end High

variable {C D : Type*} [Category* C] [Category* D]

/-- Change-of-realization square. -/
structure Channel (F : C ⥤ E) (G : D ⥤ H) (P : C ⥤ D) (L : E ⥤ H) where
  gate (X : C) : L.obj (F.obj X) ≅ G.obj (P.obj X)
  natural {X Y : C} (f : X ⟶ Y) :
    L.map (F.map f) ≫ (gate Y).hom = (gate X).hom ≫ G.map (P.map f)

namespace Channel

variable {F : C ⥤ E} {G : D ⥤ H} {P : C ⥤ D} (Q : Channel F G P L)

def ofIso (e : F ⋙ L ≅ P ⋙ G) : Channel F G P L :=
  ⟨e.app,fun f => e.hom.naturality f⟩

attribute [reassoc] natural

/-- Extend to isomorphic targets. -/
def cast {X : C} {Y : D} (i : P.obj X ≅ Y) : Link L (F.obj X) (G.obj Y) :=
  ⟨Q.gate X ≪≫ G.mapIso i⟩

theorem cast_reads {X X' : C} {Y Y' : D} (i : P.obj X ≅ Y) (i' : P.obj X' ≅ Y')
    {f : X ⟶ X'} {g : Y ⟶ Y'} (e : P.map f ≫ i'.hom = i.hom ≫ g) :
    (Q.cast i).Reads (Q.cast i') (F.map f) (G.map g) := by
  constructor
  simp only [cast, Iso.trans_hom, Functor.mapIso_hom]
  rw [Q.natural_assoc, ← G.map_comp, e,G.map_comp,Category.assoc]

variable [Abelian C] [Abelian D] {I T J U : Type*}
  [Finite I] [Finite J] [LinearOrder I] [LinearOrder J]
  [AddCommGroup T] [AddCommGroup U] [Preorder T] [Preorder U]
  [IsOrderedAddMonoid T] [IsOrderedAddMonoid U]
  {τ σ : TMap T U}
  {X X' : Sh I T C} {Y Y' : Sh J U D} (S : Txn P τ X Y) (R : Txn P σ X' Y')

/-- Channel at sections. -/
def atSec (t : T) :
    Link L (F.obj ((Γ X).obj t)) (G.obj ((Γ Y).obj (τ t))) :=
  Q.cast (S.app t)

theorem atSec_inc {t t' : T} (h : t ≤ t') :
    (Q.atSec S t).Reads (Q.atSec S t') (F.map ((Γ X).map (homOfLE h)))
      (G.map ((Γ Y).map (homOfLE (τ.monotone h)))) :=
  Q.cast_reads _ _ (S.naturality h)

theorem atSec_rel {d e} {f : Sat X X' d} {g : Sat Y Y' e}
    (rel : S.Rel R f g)
    (t t' : T) (h : t + d ≤ t') :
    (Q.atSec S t).Reads (Q.atSec R t')
      (F.map (f.Γ.app t t' h)) (G.map (g.Γ.app _ _ (rel.fee h))) :=
  Q.cast_reads _ _ (rel.comm t t' h)

theorem atSec_nat (R : Txn P τ X' Y') {f : X ⟶ X'} {g : Y ⟶ Y'}
    (rel : S.NatRel R f g)
    (t : T) :
    (Q.atSec S t).Reads (Q.atSec R t)
      (F.map ((Γmap f).app t)) (G.map ((Γmap g).app (τ t))) :=
  Q.cast_reads _ _ (rel t)

variable {r : T → T → Prop} {s : U → U → Prop}
  (f : Across.One F (Γ X) (Γ X') r) (g : Across.One G (Γ Y) (Γ Y') s)

/-- Two motions agree in the channel, wherever both defined. -/
def Tracks : Prop :=
  ∀ x y h k, (Q.atSec S x).Reads (Q.atSec R y) (f.app x y h) (g.app (τ x) (σ y) k)

variable {W : Type} [AddCommGroup W] [PartialOrder W] {a : RayData I W T}

theorem atSec_high [PreservesLimitsOfShape (Chart I) F] [PreservesLimitsOfShape (Chart I) L]
    (op : Across.OpenPath a X')
    (x y h k)
    (bump : ∀ c, ∃ w : Cut W,
      let x' := x + a.bump c w
      let y' := y + a.bump c w
      ∃ h k, (Q.atSec S x').Reads (Q.atSec R y') (f.app x' y' h) (g.app _ _ k)) :
    (Q.atSec S x).Reads (Q.atSec R y) (f.app x y h) (g.app _ _ k) := by
  apply Link.Reads.of_high op
  intro c
  obtain ⟨w,h',k',p⟩ := bump c
  refine ⟨w,_,_,_, Q.atSec_inc R (Across.up a y c w), ?_⟩
  rw [← f.naturality (Across.up a x c w) _ h h',
    ← g.naturality (τ.monotone (Across.up a x c w)) _ k k']
  exact (Q.atSec_inc S _).comp p

/-- Transport motions to sections sampled by transactions. -/
def push :
    Across.One G (τ.functor ⋙ Γ Y) (σ.functor ⋙ Γ Y') r where
  app x y h := (Q.atSec S x).send (Q.atSec R y) (f.app x y h)
  naturality hx hy h k := by
    have u := (Q.atSec_inc S hx).comp ((Q.atSec S _).reads (Q.atSec R _) (f.app _ _ k))
    rw [f.naturality hx hy h k] at u
    exact u.unique (((Q.atSec S _).reads _ _).comp (Q.atSec_inc R hy))


section Slot
open Across
variable [Abelian E] [Abelian H]
  [PreservesFiniteLimits F] [PreservesFiniteLimits G] [PreservesFiniteLimits L]
  [PreservesFiniteColimits F] [PreservesFiniteColimits G] [PreservesFiniteColimits L]
  [F.Additive] [G.Additive]
  (f : Across.One (charts I F) X X' r) (g : Across.One (charts J G) Y Y' s)
  (track : Q.Tracks S R f.Γ g.Γ)
  (ps qs : List (Cut T)) (us vs : List (Cut U))
  (S' : Txn P τ (QSlot X ps) (QSlot Y us))
  (R' : Txn P σ (QSlot X' qs) (QSlot Y' vs))
  (ss : S.NatRel S' (QSlot.π X ps) (QSlot.π Y us))
  (rr : R.NatRel R' (QSlot.π X' qs) (QSlot.π Y' vs))

include ss rr track

/-- Pass a reading to slots when projection is epic on sections in the source. -/
theorem atSec_slot_epi (x y h k) (epi : Epi ((Γmap (QSlot.π X ps)).app x)) :
    (Q.atSec S' x).Reads (Q.atSec R' y)
      ((f.qslot ps qs).Γ.app x y h)
      ((g.qslot us vs).Γ.app (τ x) (σ y) k) := by
  apply (Q.atSec_nat S S' ss x).of_epi
  · rw [π_qslot_Γ,π_qslot_Γ]
    exact (track x y h.top k.top).comp (Q.atSec_nat R R' rr y)
  · infer_instance

variable [IsOrderedAddMonoid W] [IsDirectedOrder W]

open scoped Cut

theorem tracks_slot (op : OpenPath a (QSlot X' qs))
    (epi : ∀ᶠ x in a.high, Epi ((Γmap (QSlot.π X ps)).app x))
    (st : StableMatch a (fun x y =>
      Corners r ps qs x y ∧ Corners s us vs (τ x) (σ y))) :
    Q.Tracks S' R' (f.qslot ps qs).Γ (g.qslot us vs).Γ := by
  intro x y h k
  apply atSec_high _ _ _ _ _ op
  intro c
  obtain ⟨w,e⟩ := (a.path_eventually epi x c).exists
  obtain ⟨h',k'⟩ := st ⟨h,k⟩ c w
  exact ⟨w,h',k',atSec_slot_epi _ _ _ _ _ track _ _ _ _ _ _ ss rr _ _ _ _ e⟩

end Slot

end Channel

namespace Across
variable {T U T' U' : Type*} [Preorder T] [Preorder T'] [Preorder U] [Preorder U']
  {X : T' ⥤ C} {Y : U' ⥤ C} {r : T → U → Prop} {F : C ⥤ D}

private inductive Chosen {τ : T ⥤ T'} {σ : U ⥤ U'}
    (f : Across.One F (τ ⋙ X) (σ ⋙ Y) r) :
    (x : T') → (y : U') → (F.obj (X.obj x) ⟶ F.obj (Y.obj y)) → Prop
  | old (a b h) : Chosen f (τ.obj a) (σ.obj b) (f.app a b h)

/-- Transfer from a full sub-order to a sparse relation on the ambient order,
assuming every pair comes from the original relation up to equality. -/
theorem lift_image (τ : T ⥤ T') (σ : U ⥤ U')
    (f : Across.One F (τ ⋙ X) (σ ⋙ Y) r) (s : T' → U' → Prop)
    (ho₁ : ∀ ⦃x y⦄, τ.obj x ≤ τ.obj y → x ≤ y)
    (ho₂ : ∀ ⦃x y⦄, σ.obj x ≤ σ.obj y → x ≤ y)
    (image : ∀ x y, s x y → ∃ a b, r a b ∧ τ.obj a = x ∧ σ.obj b = y) :
    ∃ g : Across.One F X Y s, ∀ a b h k, g.app (τ.obj a) (σ.obj b) k = f.app a b h := by
  have nat (x y g x' y' g') (q : Chosen f x y g) (q' : Chosen f x' y' g')
      (hx : x ≤ x') (hy : y ≤ y') :
      F.map (X.map (homOfLE hx)) ≫ g' = g ≫ F.map (Y.map (homOfLE hy)) := by
    cases q; cases q'
    exact f.naturality (ho₁ hx) (ho₂ hy) _ _
  have one (x y) (h : s x y) : ∃ g, Chosen f x y g := by
    obtain ⟨a,b,k,rfl,rfl⟩ := image x y h
    exact ⟨_, .old a b k⟩
  choose g hg using one
  refine ⟨⟨g,fun i j h k => nat _ _ _ _ _ _ (hg _ _ h) (hg _ _ k) i j⟩,
    fun a b h k => ?_⟩
  simpa using nat _ _ _ _ _ _ (.old a b h) (hg _ _ k) le_rfl le_rfl

end Across

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
