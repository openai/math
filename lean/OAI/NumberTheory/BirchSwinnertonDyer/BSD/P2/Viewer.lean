module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Snip
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dawn.Glint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TransRep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SatHigh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.Local
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cut.CutDirected

/-!
# Upgrading transactions to the charts

Suppose the axes match, and both the source and the twistPull of
the target are honest PMats for the same rays. Then a transaction
comes from an isomorphism of sheaves (after coefficient change).
We give the isomorphism and compatibility with Sat-arrows.

This gets used for arithmetic Reader constructions: tests of
motion and depth comparison on all the cells and arrows needed.
-/

public noncomputable section

set_option maxHeartbeats 20000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open _root_.CategoryTheory CategoryTheory SharedCat
open scoped Cut


variable {I : Type*} [Finite I] [LinearOrder I]
variable {T U : Type*}
  [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {P Q R : Type*} [Category.{0} P] [Category.{0} Q] [Category.{0} R]
  [Preadditive P] [Preadditive Q] [Preadditive R]
variable {W : Type}
  [AddCommGroup W] [PartialOrder W] [IsOrderedAddMonoid W] [IsDirectedOrder W]

/-- The source and pullback are PMats on the same rays. -/
@[expose] def PairedPM (r : RayData I W T) (τ : TMap T U)
    (X : Sh I T (Obj P)) (Y : Sh I U (Obj Q)) :=
  IsPMat r X ∧ IsPMat r (τ.functor ⋙ Y)

variable {r : RayData I W T} {τ σ : TMap T U}
  {X X' : Sh I T (Obj P)} {Y Y' : Sh I U (Obj Q)}

omit [IsOrderedAddMonoid W] [IsDirectedOrder W] in
lemma PairedPM.push (h : PairedPM r τ X Y) (G : Q ⥤ R) [G.Additive] :
    PairedPM r τ X ((Sh.push (Obj.change G)).obj Y) :=
  ⟨h.1, h.2.change G⟩

namespace Txn

variable {F : P ⥤ Q} [F.Additive]
  (S : Txn (Obj.change F) τ X Y) (h : PairedPM r τ X Y)

/-- The induced isomorphism of sheaves. -/
def sharpen : (Sh.push (Obj.change F)).obj X ≅ τ.functor ⋙ Y :=
  (h.1.change F).toIsSheaf.liftIso h.2.toIsSheaf
    ((Sh.Γpush _ _).symm ≪≫ S.iso)

def sharp (x : T) : X.obj x ⋙ Obj.change F ≅ Y.obj (τ x) :=
  (S.sharpen h).app x


omit [IsDirectedOrder W] in
@[reassoc]
lemma sec_sharp (x : T) :
    (Sh.secPush (Obj.change F) (X.obj x)).hom ≫ (sections I _).map (S.sharp h x).hom =
      (S.app x).hom := by
  have e : (Sh.Γpush _ X).hom ≫ Γmap (S.sharpen h).hom = S.iso.hom := by
    simp only [sharpen, RayData.IsSheaf.liftIso, RayData.IsSheaf.Γmap_lift, Iso.trans_hom,
      Iso.symm_hom, Iso.hom_inv_id_assoc]
  exact NatTrans.congr_app e x

omit [IsDirectedOrder W] in
lemma sharp_le {x y : T} (l : x ≤ y) :
    Functor.whiskerRight (X.map (homOfLE l)) (Obj.change F) ≫ (S.sharp h y).hom =
      (S.sharp h x).hom ≫ Y.map (homOfLE (τ.monotone l)) :=
  (S.sharpen h).hom.naturality _

variable {S} {d : T} {e : U}

lemma Rel.sharp {S' : Txn (Obj.change F) σ X' Y'}
    {f : Sat X X' d} {g : Sat Y Y' e}
    (a : S.Rel S' f g) (k : PairedPM r σ X' Y') (x y : T) (l : x + d ≤ y) :
    Functor.whiskerRight (f.app x y l) (Obj.change F) ≫ (S'.sharp k y).hom =
      (S.sharp h x).hom ≫ g.app (τ x) (σ y) (a.fee l) := by
  suffices (f.push (Obj.change F)).append (S'.sharpen k).hom =
      (g.reindex₂ τ.functor σ.functor (fun _ => a.fee le_rfl)).prepend (S.sharpen h).hom from
    congrArg (fun u => u.app x y l) this
  apply Sat.ext_Γ_high (h.1.change F).toIsSheaf k.2.toIsSheaf
  refine Filter.Eventually.of_forall fun t => ?_
  change (sections I _).map (Functor.whiskerRight (f.app t _ le_rfl) (Obj.change F) ≫
      (S'.sharp k (t+d)).hom) =
    (sections I _).map ((S.sharp h t).hom ≫ g.app _ _ (a.fee le_rfl))
  rw [← cancel_epi (Sh.secPush (Obj.change F) (X.obj t)).hom, Functor.map_comp,
    Functor.map_comp, ← Sh.secPush_naturality_assoc, S'.sec_sharp, S.sec_sharp_assoc]
  exact a.comm ..


lemma NatRel.sharp {S' : Txn (Obj.change F) τ X' Y'} {f : X ⟶ X'} {g : Y ⟶ Y'}
    (a : S.NatRel S' f g) (k : PairedPM r τ X' Y') (x : T) :
    Functor.whiskerRight (f.app x) (Obj.change F) ≫ (S'.sharp k x).hom =
      (S.sharp h x).hom ≫ g.app (τ x) := by
  simpa [Sat.ofNat_app] using a.ofNat.sharp h k x x (add_zero x).le

end Txn


open P4.Dawn

/-- Explicit alternative to `Viewer.Sees`. Also a utility for
isolating costly definitional equalities. -/
@[expose] def DetectLook (F G : Obj P ⥤ Obj Q)
    [Limits.PreservesFiniteLimits F] [Limits.PreservesFiniteLimits G]
    (A : Chart I ⥤ Obj P) {x y : Q}
    (c : RepBy (F.obj ((sections I _).obj A)) x)
    (d : RepBy (G.obj ((sections I _).obj A)) y)
    (f : A ⋙ F ⟶ A ⋙ G) (a : x ⟶ y) : Prop :=
  c.Rel d ((Sh.secPush F A).hom ≫ (sections I _).map f ≫ (Sh.secPush G A).inv) a

omit [AddCommGroup T] [IsOrderedAddMonoid T] in
lemma sees_detect (v : Viewer P) {x t} (b : Seal X t x) (f) (a) :
    v.Sees b f a ↔ DetectLook v.l v.r (X.obj t)
      (b.rep.change v.L) (b.rep.change v.R) f a := .rfl

/-! ### The adjacent reader's labels

The input is a self transaction scaling/reindexing twists,
lifted to charts by sharpening. Look at twists where it pays
into the same twist, e.g. at actual formal pitches. We get
labels there by increasing twists.
-/

namespace Txn

abbrev moving (F : P ⥤ P) [F.Additive] : Viewer P where
  Q := P
  L := F
  R := 𝟭 P

variable {F : P ⥤ P} [F.Additive] {a : TMap T T}
  (S : Txn (Obj.change F) a X X) (h : PairedPM r a X X)
  (S' : Txn (Obj.change F) a X' X') (k : PairedPM r a X' X')
  {t u : T}

/-- The label for `moving` at a twist. -/
def move (l : a t ≤ t) : (moving F).Look (X.obj t) :=
  (S.sharp h t).hom ≫ X.map (homOfLE l)

omit [IsDirectedOrder W] in
private lemma follows_move (l : a t ≤ t) (m : a u ≤ u)
    (f : X.obj t ⟶ X'.obj u) (g : X.obj (a t) ⟶ X'.obj (a u))
    (s : Functor.whiskerRight f (Obj.change F) ≫ (S'.sharp k u).hom =
      (S.sharp h t).hom ≫ g)
    (z : g ≫ X'.map (homOfLE m) = X.map (homOfLE l) ≫ f) :
    (moving F).Follows (S.move h l) (S'.move k m) f := by
  change Functor.whiskerRight f (Obj.change F) ≫ (S'.sharp k u).hom ≫ X'.map (homOfLE m) =
    ((S.sharp h t).hom ≫ X.map (homOfLE l)) ≫ f
  rw [← Category.assoc, s, Category.assoc, z, Category.assoc]

omit [IsDirectedOrder W] in
lemma move_le (l : a t ≤ t) (m : a u ≤ u) (w : t ≤ u) :
    (moving F).Follows (S.move h l) (S.move h m) (X.map (homOfLE w)) :=
  follows_move _ _ _ _ _ _ _ _ (S.sharp_le h w) (by rw [← X.map_comp, ← X.map_comp]; rfl)

variable {S S'}

lemma Rel.move {d e} {f : Sat X X' d} {g : Sat X X' e} (p : S.Rel S' f g)
    (ag : g.Agrees f)
    (l : a t ≤ t) (m : a u ≤ u) (w : t + d ≤ u) :
    (moving F).Follows (S.move h l) (S'.move k m) (f.app _ _ w) :=
  follows_move _ _ _ _ _ _ _ _ (p.sharp h k _ _ w) (ag.square ..)


lemma NatRel.move {f : X ⟶ X'} (p : S.NatRel S' f f)
    (l : a t ≤ t) :
    (moving F).Follows (S.move h l) (S'.move k l) (f.app t) :=
  follows_move _ _ _ _ _ _ _ _ (p.sharp h k t) (f.naturality _).symm

variable (S)
omit [IsDirectedOrder W] in
lemma sees_move (l : a t ≤ t) {x} (b : Seal X t x) :
    (moving F).Sees b (S.move h l) (S.repMap b.rep b.rep l) := by
  have z : (Sh.secPush (𝟭 (Obj P)) (X.obj t)).inv = 𝟙 ((Γ X).obj t) := by
    erw [← cancel_epi (Sh.secPush (𝟭 (Obj P)) (X.obj t)).hom,
      Iso.hom_inv_id, Category.comp_id]
    apply Γ_hom_ext
    intro c
    erw [Category.id_comp]
    exact (Sh.Γpush_hom_π (𝟭 (Obj P)) X t c).symm
  rw [sees_detect]
  change DetectLook (Obj.change F) (𝟭 (Obj P)) (X.obj t) (b.rep.change F) b.rep
    ((S.sharp h t).hom ≫ X.map (homOfLE l)) _
  unfold DetectLook
  erw [z, Category.comp_id, Functor.map_comp, S.sec_sharp_assoc]
  exact S.rel_repMap ..

/-- Transition condition on a label, when `pin` projects from
a sealed peak. -/
@[expose] def Keeps {x x₀} (b : Seal X t x) (pin : x ⟶ x₀) (f : F.obj x₀ ⟶ x₀) : Prop :=
  ∃ l : a t ≤ t, S.repMap b.rep b.rep l ≫ pin = F.map pin ≫ f

@[expose] def TracksGlint {x} (g : Glint X t x) (f : F.obj x ⟶ x) : Prop :=
  S.Keeps g.hat g.pin f ∧ ∀ i, a (g.pane.arm i) ≤ g.pane.arm i

omit [IsDirectedOrder W]

variable {S}

lemma Keeps.sees {x} {b : Seal X t x} {f}
    (p : S.Keeps b (𝟙 _) f) (l : a t ≤ t) :
    (moving F).Sees b (S.move h l) f := by
  obtain ⟨_,z⟩ := p
  rw [Category.comp_id, F.map_id, Category.id_comp] at z
  exact z ▸ S.sees_move h l b

lemma TracksGlint.reads {x} {g : Glint X t x} {f}
    (p : S.TracksGlint g f) (l : a t ≤ t) :
    (moving F).Reads g (S.move h l) f := by
  obtain ⟨⟨m,k⟩,arm⟩ := p
  exact ⟨S.move h m, _, ⟨⟨S.move h (arm false), S.move h (arm true),
    S.move_le h _ _ _, S.move_le h _ _ _, S.move_le h _ _ _, S.move_le h _ _ _⟩⟩,
    S.sees_move h m g.hat, k.symm⟩

end Txn


/-! ### Compatibility survives exterior product -/

namespace Stack

variable {J K : Type*} [Finite J] [LinearOrder J] [Finite K] [LinearOrder K]
  {V : Type*} [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
  {b : TMap₂ T U V} {α : TMap T T} {β : TMap U U} {γ : TMap V V}
  {Y : Sh J U (Obj Q)} {Z : Sh K V (Obj R)}
  {μ : BiAdd P Q R} {i : P ⥤ P} {j : Q ⥤ Q} {k : R ⥤ R}
  [i.Additive] [j.Additive] [k.Additive]
  {S : Stack μ.day b X Y Z}
  {p : Txn (Obj.change i) α X X} {q : Txn (Obj.change j) β Y Y}
  {w : Txn (Obj.change k) γ Z Z}
  {sq : μ.Compare μ i j k}

@[expose] def SelfTrans (S : Stack μ.day b X Y Z) (p : Txn (Obj.change i) α X X)
    (q : Txn (Obj.change j) β Y Y) (w : Txn (Obj.change k) γ Z Z) (sq : μ.Compare μ i j k) :=
  ∀ t u, S.TransAt S p q w sq.day t u

namespace SelfTrans

variable {t u} {x : P} {y : Q}
  (h : S.SelfTrans p q w sq)
include h

lemma advance (l : α t ≤ t) (m : β u ≤ u) : γ (b t u) ≤ b t u :=
  (h t u).twist.trans (b.monotone l m)


lemma keeps {x₁ y₁} {r : Seal X t x₁} {s : Seal Y u y₁}
    {π : x₁ ⟶ x} {ψ : y₁ ⟶ y} {f g}
    (px : p.Keeps r π f) (qy : q.Keeps s ψ g)
    {a : k.obj (μ.obj x y) ⟶ μ.obj x y}
    (e : (sq.app x y).hom ≫ a = μ.map f g) :
    w.Keeps (Seal.via S r s) (μ.map π ψ) a := by
  obtain ⟨l,hx⟩ := px
  obtain ⟨m,hy⟩ := qy
  refine ⟨h.advance l m,?_⟩
  have z := (h t u).repMap r.rep s.rep (Seal.via S r s).rep
    r.rep s.rep (Seal.via S r s).rep l m (h.advance l m) le_rfl le_rfl
  have via := Seal.via_iso S r s
  rw [repIsoTo_rfl] at via
  rw [repMap_self,via,Iso.refl_hom,Category.comp_id,k.map_id,Category.id_comp] at z
  rw [← cancel_epi (sq.app x₁ y₁).hom, ← Category.assoc, ← z, ← sq.naturality_assoc,
    e, μ.comp_map, hx, hy, μ.comp_map]

variable {v} {a : k.obj (μ.obj x y) ⟶ μ.obj x y}

lemma tracks_right {r : Glint X t x} {s : Seal Y u y} {f g}
    (px : p.TracksGlint r f) (qy : q.Keeps s (𝟙 _) g)
    (e : (sq.app x y).hom ≫ a = μ.map f g) (z : b t u = v) :
    w.TracksGlint (Glint.extendRight S r s z) a :=
  ⟨h.keeps px.1 qy e, fun i => h.advance (px.2 i) qy.choose⟩


lemma tracks_left {r : Seal X t x} {s : Glint Y u y} {f g}
    (px : p.Keeps r (𝟙 _) f) (qy : q.TracksGlint s g)
    (e : (sq.app x y).hom ≫ a = μ.map f g) (z : b t u = v) :
    w.TracksGlint (Glint.extendLeft S r s z) a :=
  ⟨h.keeps px qy.1 e, fun i => h.advance px.choose (qy.2 i)⟩

end SelfTrans
end Stack
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
