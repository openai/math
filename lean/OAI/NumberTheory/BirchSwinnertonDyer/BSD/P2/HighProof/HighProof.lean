module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Pt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seed
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.Pullbacks.RKE
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameRecover
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SlotSh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotPre
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CartSq

/-!
# Recovery for section comparisons

Implementation file for the high-test API.

* Sections are computed by right Kan extension from any high region.
  This remains true after any change of twist respecting ray pairs.
  Thus we can uniquely extend natural comparison isomorphisms from high
  sections.
* To verify concentration transfer, apply recovery for higher cohomology.
* For binary comparisons extend one argument at a time, in the order
  guaranteeing the frozen product functor is exact.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open _root_.CategoryTheory CategoryTheory Limits Filter BSD.SharedCat

variable {I J K : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
variable [Finite K] [LinearOrder K]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {V : Type*} [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
variable [Abelian C] [Abelian D] [Abelian E]

variable {A B H : Type}
variable [AddCommGroup A] [PartialOrder A]
variable [AddCommGroup B] [PartialOrder B]
variable [AddCommGroup H] [PartialOrder H]

variable [IsOrderedAddMonoid A] [IsDirectedOrder A]
variable [IsOrderedAddMonoid B] [IsDirectedOrder B]
variable [IsOrderedAddMonoid H] [IsDirectedOrder H]
variable {X : Sh I T C} {Y : Sh J U D} {Z : Sh K V E}
variable {r : RayData I A T} {s : RayData J B U} {t : RayData K H V}


namespace HighProof
open scoped Cut

variable {F : C ⥤ D} {τ σ : TMap T U}

omit [IsOrderedAddMonoid B] [IsDirectedOrder B] in
lemma transfer [IsOrderedAddMonoid B] [IsDirectedOrder B]
    {X : Sh I T C} {Y : Sh J U D} {r : RayData I A T} {s : RayData J B U}
    {F : C ⥤ D} {τ : TMap T U}
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (e : Γ X ⋙ F ≅ τ.functor ⋙ Γ Y)
    (rays : τ.Rays r s)
    (hX : r.IsWeak X) (hY : s.IsWeak Y)
    (cx : r.ConcentratedHigh (RΓ X))
    (cy : ∀ᶠ x in r.high, Concentrated Y (τ x)) :
    ∀ ⦃x⦄, Concentrated X x → Concentrated Y (τ x) := by
  have u : r.Sound (RΓ X) := ⟨hX.recovers,cx⟩
  have v : r.Sound (τ.functor ⋙ RΓ Y) := ⟨hY.recovers.precomp rays,cy⟩
  have w := (Sends.post F (RΓ X)).trans ((u.post F).sends_full v
    (cohomPost F _ 0 ≪≫ Functor.isoWhiskerRight (ΓzeroIso X) F ≪≫ e ≪≫
      Functor.isoWhiskerLeft _ (ΓzeroIso Y).symm))
  exact fun _ => w.inZero


omit [LinearOrder I] [LinearOrder J] [IsDirectedOrder B] [IsOrderedAddMonoid B] in
private lemma see (hY : s.IsWeak Y) (hτ : τ.Rays r s)
    {x : T} {M : D} {f g : M ⟶ (Γ Y).obj (τ x)}
    (h : ∀ᶠ x' in r.high, ∀ i : x ≤ x',
      f ≫ (Γ Y).map (homOfLE (τ.monotone i)) = g ≫ (Γ Y).map (homOfLE (τ.monotone i))) :
    f = g :=
  (hY.pullbacks.precomp hτ).high_ext (h.mono fun _ hx i => hx i.le)

omit [IsOrderedAddMonoid B] [IsDirectedOrder B] in
lemma agrees [IsOrderedAddMonoid B] [IsDirectedOrder B]
    {X : Sh I T C} {Y : Sh J U D} {r : RayData I A T} {s : RayData J B U}
    {F : C ⥤ D} {τ σ : TMap T U}
    {F' : C ⥤ D} (hY : s.IsWeak Y) (hσ : σ.Rays r s)
    (S : Txn F τ X Y) (S' : Txn F' σ X Y) (u : F ⟶ F') (h : ∀ x, τ x ≤ σ x)
    (e : ∀ᶠ x in r.high,
      u.app _ ≫ (S'.app x).hom = (S.app x).hom ≫ (Γ Y).map (homOfLE (h x))) :
    S.Agrees S' u h := by
  intro x
  apply see hY hσ
  filter_upwards [e] with y ey
  intro i
  rw [Category.assoc, ← S'.naturality i, ← u.naturality_assoc, ey,
    S.naturality_assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
  simp

lemma extendTxn [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (S : Txn.Seed F τ r s X Y) :
    ∃ R : Txn F τ X Y, ∀ {x} (hx : S.p x), R.app x = S.app hx := by
  obtain ⟨e,he,_⟩ := (S.weakY.pullbacks.precomp S.rays).iso_high S.hp
    (S.weakX.pullbacks.map F) (fun _ => S.app) (fun _ _ a b i => S.naturality a b i.le)
  exact ⟨⟨e.app, fun h => e.hom.naturality (homOfLE h),
    fun h => transfer e S.rays S.weakX S.weakY S.highX (S.hp.mono fun _ => S.conc) h⟩, he _⟩


section Stack

variable {μ : BiAdd C D E} {τ : TMap₂ T U V}

omit [IsOrderedAddMonoid H] [IsDirectedOrder H] in
lemma extStack [IsOrderedAddMonoid H] [IsDirectedOrder H]
    {X : Sh I T C} {Y : Sh J U D} {Z : Sh K V E}
    {r : RayData I A T} {s : RayData J B U} {t : RayData K H V}
    {μ : BiAdd C D E} {τ : TMap₂ T U V}
    (hZ : t.IsWeak Z)
    (hl : ∀ x, (τ.left x).Rays s t)
    (hr : ∀ y, (τ.right y).Rays r t)
    {S S' : Stack μ τ X Y Z} (e : ∀ᶠ x in r.high, ∀ᶠ y in s.high, S.app x y = S'.app x y) :
    S = S' := by
  refine Stack.ext fun x y => Iso.ext (see hZ (hr y) ?_)
  filter_upwards [e] with x' hx'
  intro i
  have q : (S.app x' y).hom = (S'.app x' y).hom := by
    apply see hZ (hl x')
    filter_upwards [hx'] with y' hy'
    intro j
    erw [← S.naturality (le_refl x') j, hy', S'.naturality]
  erw [← S.naturality i (le_refl y), q, S'.naturality]

private structure Plane (μ : BiAdd C D E) (τ : TMap₂ T U V)
    (X : Sh I T C) (Y : Sh J U D) (Z : Sh K V E)
    (p : T → Prop) (q : U → Prop) where
  app {x y} : p x → q y →
    (μ.obj ((Γ X).obj x) ((Γ Y).obj y) ≅ (Γ Z).obj (τ x y))
  nat {x x' y y'} (hx : p x) (hy : q y) (hx' : p x') (hy' : q y')
      (i : x ≤ x') (j : y ≤ y') :
    μ.map ((Γ X).map (homOfLE i)) ((Γ Y).map (homOfLE j)) ≫ (app hx' hy').hom =
      (app hx hy).hom ≫ (Γ Z).map (homOfLE (τ.monotone i j))
  conc {x y} : p x → q y → Concentrated X x → Concentrated Y y → Concentrated Z (τ x y)

private def Plane.flip {p q} (R : Plane μ τ X Y Z p q) :
    Plane μ.flip τ.flip Y X Z q p where
  app hy hx := R.app hx hy
  nat hy hx hy' hx' j i := R.nat hx hy hx' hy' i j
  conc hy hx u v := R.conc hx hy v u


set_option backward.isDefEq.respectTransparency false in
private lemma fill {p q} (R : Plane μ τ X Y Z p q)
    (hq : ∀ᶠ y in s.high, q y)
    (hY : s.IsWeak Y) (hZ : t.IsWeak Z)
    (cy : s.ConcentratedHigh (RΓ Y))
    (hl : ∀ x, (τ.left x).Rays s t)
    (ex : ∀ ⦃x⦄, p x →
      PreservesFiniteLimits (μ.left ((Γ X).obj x)) ∧
        PreservesFiniteColimits (μ.left ((Γ X).obj x))) :
    ∃ S : Plane μ τ X Y Z p (fun _ => True),
      ∀ {x y} (hx : p x) (hy : q y), S.app hx (y := y) trivial = R.app hx hy := by
  have h (x) (hx : p x) :
      ∃ e : Γ Y ⋙ μ.left ((Γ X).obj x) ≅ (τ.left x).functor ⋙ Γ Z,
        ∀ y (hy : q y), e.app y = R.app hx hy := by
    obtain ⟨_,_⟩ := ex hx
    refine ((hZ.pullbacks.precomp (hl x)).iso_high hq
      (hY.pullbacks.map (μ.left ((Γ X).obj x)))
      (fun _ => R.app hx) ?_).exists
    intro y y' hy hy' j
    simpa using! R.nat hx hy hx hy' le_rfl j.le
  choose e he using h
  let a (x) (hx : p x) (y) :
      μ.obj ((Γ X).obj x) ((Γ Y).obj y) ≅ (Γ Z).obj (τ x y) := (e x hx).app y
  have n (x) (hx : p x) {y y'} (j : y ≤ y') :
      μ.map (𝟙 _) ((Γ Y).map (homOfLE j)) ≫ (a x hx y').hom =
        (a x hx y).hom ≫ (Γ Z).map (homOfLE (τ.monotone le_rfl j)) :=
    (e x hx).hom.naturality _
  refine ⟨⟨fun hx _ => a _ hx _, ?_, ?_⟩, fun hx => he _ hx _⟩
  · intro x x' y y' hx _ hx' _ i j
    apply see hZ (hl x')
    filter_upwards [hq] with z hz
    intro k
    have m : μ.map ((Γ X).map (homOfLE i)) (𝟙 _) ≫ (a x' hx' z).hom =
        (a x hx z).hom ≫ (Γ Z).map (homOfLE (τ.monotone i le_rfl)) := by
      rw [show a x hx z = _ from he x hx z hz,
        show a x' hx' z = _ from he x' hx' z hz]
      simpa using R.nat hx hz hx' hz i le_rfl
    have h := congrArg (μ.map (𝟙 ((Γ X).obj x)) ((Γ Y).map (homOfLE (j.trans k))) ≫ ·) m
    rw [BiAdd.comp_map_assoc, Category.id_comp, Category.comp_id, ← Category.assoc,
      n x hx, Category.assoc, ← Functor.map_comp] at h
    rw [Category.assoc, ← n x' hx' k, BiAdd.comp_map_assoc, Category.comp_id,
      ← Functor.map_comp, Category.assoc, ← Functor.map_comp]
    simpa using h
  · intro x y hx _ ux uy
    obtain ⟨_,_⟩ := ex hx
    apply transfer (e x hx) (hl x) hY hZ cy _ uy
    filter_upwards [hq,cy] with y hy vy
    exact R.conc hx hy ux vy


lemma extendStack (S : Stack.Seed μ τ r s t X Y Z) :
    ∃ R : Stack μ τ X Y Z, ∀ {x y} (hx : S.p x) (hy : S.q y), R.app x y = S.app hx hy := by
  let P : Plane μ τ X Y Z S.p S.q :=
    ⟨S.app, S.naturality, fun hx hy _ _ => S.conc hx hy⟩
  obtain ⟨Q,hQ⟩ := fill P S.hq S.weakY S.weakZ S.highY S.rays_left (fun _ => S.exact_left)
  obtain ⟨W,hW⟩ := fill Q.flip S.hp S.weakX S.weakZ S.highX S.rays_right
    (fun _ _ => S.exact_right _)
  exact ⟨⟨fun _ _ => W.flip.app trivial trivial, W.flip.nat trivial trivial trivial trivial,
    W.flip.conc trivial trivial⟩, fun hx hy => (hW trivial hx).trans (hQ hx hy)⟩

end Stack


section Sat

variable {X' : Sh I T C} {Y' : Sh J U D} {d : T} {e : U}

set_option backward.isDefEq.respectTransparency false in
omit [IsOrderedAddMonoid B] [IsDirectedOrder B] in
lemma rel [IsOrderedAddMonoid B] [IsDirectedOrder B]
    {X : Sh I T C} {Y : Sh J U D} {r : RayData I A T} {s : RayData J B U}
    {F : C ⥤ D} {τ σ : TMap T U} {X' : Sh I T C} {Y' : Sh J U D} {d : T} {e : U}
    {S : Txn F τ X Y} {R : Txn F σ X' Y'}
    {f : Sat X X' d} {g : Sat Y Y' e}
    (rays : σ.Rays r s) (hY : s.IsWeak Y')
    (fee : Txn.Fee τ σ d e)
    (comm : ∀ᶠ x in r.high, F.map (f.Γ.app x _ le_rfl) ≫ (R.app (x + d)).hom =
      (S.app x).hom ≫ g.Γ.app (τ x) (σ (x + d)) (fee le_rfl)) :
    S.Rel R f g := by
  refine .mk' fee (fun x => see hY ((TMap.Rays.translate r d).trans rays) ?_)
  filter_upwards [comm] with x' hx'
  intro i
  rw [Category.assoc, ← R.naturality (add_le_add_left i d), ← F.map_comp_assoc,
    f.Γ.post, ← f.Γ.pre (homOfLE i) le_rfl, F.map_comp_assoc, hx', S.naturality_assoc,
    Category.assoc, g.Γ.pre, g.Γ.post]
  rfl

variable [HasFilteredColimitsOfSize.{0,0} C] [AB5OfSize.{0,0} C]
variable [HasColimitsOfShape (Cut A) C]

lemma sat_ext {I : Type*} [Finite I] [LinearOrder I]
    {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {C : Type*} [Category* C] [Abelian C]
    {A : Type} [AddCommGroup A] [PartialOrder A] [IsOrderedAddMonoid A] [IsDirectedOrder A]
    {X : Sh I T C} {r : RayData I A T} {X' : Sh I T C} {d : T}
    [HasFilteredColimitsOfSize.{0,0} C] [AB5OfSize.{0,0} C] [HasColimitsOfShape (Cut A) C]
    (hX : r.IsSheaf X) (hX' : r.IsSheaf X')
    {f g : Sat X X' d} (h : ∀ᶠ x in r.high, f.Γ.app x _ le_rfl = g.Γ.app x _ le_rfl) :
    f = g := by
  rw [← Sat.ofAsNat_asNat f, ← Sat.ofAsNat_asNat g]
  have k := hX'.toIsWeak.translate d
  exact congrArg Sat.ofAsNat (hX.Γmap_injective k (k.pullbacks.nat_ext h))

lemma sat_lift {I : Type*} [Finite I] [LinearOrder I]
    {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {C : Type*} [Category* C] [Abelian C]
    {A : Type} [AddCommGroup A] [PartialOrder A] [IsOrderedAddMonoid A] [IsDirectedOrder A]
    {X : Sh I T C} {r : RayData I A T} {X' : Sh I T C} {d : T}
    [HasFilteredColimitsOfSize.{0,0} C] [AB5OfSize.{0,0} C] [HasColimitsOfShape (Cut A) C]
    (hX : r.IsSheaf X) (hX' : r.IsSheaf X')
    {p : T → Prop} (hp : ∀ᶠ x in r.high, p x)
    (a : ∀ x, p x → ((Γ X).obj x ⟶ (Γ X').obj (x + d)))
    (nat : ∀ {x y} (hx : p x) (hy : p y) (h : x ≤ y),
      (Γ X).map (homOfLE h) ≫ a y hy =
        a x hx ≫ (Γ X').map (homOfLE (add_le_add_left h _))) :
    ∃ f : Sat X X' d, ∀ x (hx : p x), f.Γ.app x _ le_rfl = a x hx := by
  have k := hX'.toIsWeak.translate d
  obtain ⟨f,hf,_⟩ := k.pullbacks.extends_high (G := Γ X) hp a
    (fun _ _ hx hy i => nat hx hy i.le)
  obtain ⟨g,rfl⟩ := (hX.Γmap_bijective k).surjective f
  refine ⟨Sat.ofAsNat g, fun x hx => ?_⟩
  change (Γmap (Sat.ofAsNat g).asNat).app x = _
  rw [Sat.asNat_ofAsNat]
  exact hf x hx

end Sat


variable [HasVectors C] [HasVectors D]

omit [LinearOrder I] [LinearOrder J]

private lemma at_deg {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
    {D : Type*} [Category* D] [Abelian D] {Y : Sh J U D} [HasVectors D]
    (y : Pt Y) {d : U} (e : y.deg = d) :
    ∃ v, y = ⟨d,v⟩ := by subst d; exact ⟨_,rfl⟩

omit [IsOrderedAddMonoid B] [IsDirectedOrder B] [HasVectors C] [HasVectors D] in
lemma ge_high [IsOrderedAddMonoid B] [IsDirectedOrder B]
    {X : Sh I T C} {Y : Sh J U D} {r : RayData I A T} {s : RayData J B U}
    [HasVectors C] [HasVectors D]
    {g : Pt X → Pt Y} (mono : Monotone g)
    (follows : ∃ τ : TMap T U, τ.Rays r s ∧ ∀ x, (g x).deg = τ x.deg)
    (hY : s.IsWeak Y) {x : Pt X} {a : Pt Y} (deg : a.deg ≤ (g x).deg)
    (high : ∀ᶠ d in r.high, ∀ h : x.deg ≤ d, a ≤ g (x.raise h)) :
    a ≤ g x := by
  obtain ⟨τ,rays,e⟩ := follows
  obtain ⟨v,hv⟩ := at_deg _ (e x)
  rw [hv]
  have da := deg.trans (e x).le
  refine ⟨da, ?_⟩
  change a.val.ap ((Γ Y).map (homOfLE da)) = v
  apply Vec.ext
  apply see hY rays
  filter_upwards [high] with d hd
  intro i
  suffices (a.val.ap ((Γ Y).map (homOfLE da))).ap ((Γ Y).map (homOfLE (τ.monotone i))) =
      v.ap ((Γ Y).map (homOfLE (τ.monotone i))) from congrArg Vec.hom this
  rw [← Vec.ap_comp, ← Functor.map_comp]
  obtain ⟨w,hw⟩ := at_deg (d := τ d) _ (e (x.raise i))
  have l := mono (x.le_raise i)
  have r := hd i
  rw [hw] at l r
  rw [hv] at l
  exact (Pt.val_ap_of_le r).trans (Pt.val_ap_of_le l).symm

end HighProof
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
