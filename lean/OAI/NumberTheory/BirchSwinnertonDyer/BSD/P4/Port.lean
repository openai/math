module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Scan.ScanRig
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Trace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ModelPush
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Land
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatRepr
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CartSq
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Bump
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Additive
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Virtual

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MatrixMaps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Budget.BudgetLight
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.High
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DaySlot

/-!
# Shelf comparisons

General tools for turning coherence assertions on scans into equations of
rigs. See `Pulls`, `GrowPort`, `StackPort`.

On a shelf a compatibility equation can always be checked high. There
everything is represented, so point-level assertions suffice.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4
open P2 SharedCat Log _root_.CategoryTheory CategoryTheory Limits Filter

namespace Rig

variable {P C : Type*} [Category* P] [Category* C] {F : P ⥤ C}
variable {a b c d : C} {u : Rig F a} {v : Rig F b} {w : Rig F c} {z : Rig F d}

lemma ap_square {i : u.rep ⟶ v.rep} {j : v.rep ⟶ z.rep}
    {k : u.rep ⟶ w.rep} {l : w.rep ⟶ z.rep} {x y s t}
    (hi : u.ap v i = x) (hj : v.ap z j = y) (hk : u.ap w k = s) (hl : w.ap z l = t)
    (e : i ≫ j = k ≫ l) :
    x ≫ y = s ≫ t := by rw [← hi, ← hj, ← hk, ← hl, ← ap_comp, ← ap_comp, e]

lemma of_ap_square (h : Function.Injective (u.ap z))
    {i : u.rep ⟶ v.rep} {j : v.rep ⟶ z.rep}
    {k : u.rep ⟶ w.rep} {l : w.rep ⟶ z.rep} {x y s t}
    (hi : u.ap v i = x) (hj : v.ap z j = y) (hk : u.ap w k = s) (hl : w.ap z l = t)
    (e : x ≫ y = s ≫ t) :
    i ≫ j = k ≫ l := by
  apply h
  rw [ap_comp _ v, ap_comp _ w, hi, hj, hk, hl, e]

end Rig

universe h
lemma Rig.LIso.iso
    {P C : Type*} [Category.{h} P] [Preadditive P] [Category* C] {F : Obj P ⥤ C}
    [(reps P ⋙ F).Faithful]
    {a b : C} {u : Rig F a} {v : Rig F b} {e} (h : u.LIso v e)
    (hu : u.Represented) (hv : v.Represented) :
    ∃ i : u.rep ≅ v.rep, u.ap v i.hom = e.hom := by
  obtain ⟨x,hx⟩ := h.hom
  have := h.iso_lift (hu.ap_injective hu) (hv.ap_injective hv) hx
  exact ⟨asIso x, hx⟩

namespace Scan

variable {R : Realization} [R.World]
variable {α I : Type} [Finite I] [LinearOrder I]
variable {a : Budget α} {A : α → AxBlock ℝ I}
variable {T U V : Type} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
variable [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
variable {D : Dial a I T}
variable {X : Room R A D} {Y : ∀ s : Sonde R a A, s.Room}
variable (S : Scan D X Y)

lemma repr {d} (h : Concentrated X d) : (S.rig d).Represented := S.pm.repr h

lemma pt_mk (s : Sonde R a A) {d} (x) :
    (S.test s).pt ⟨d,x⟩ = ⟨s.tw D d, (S.rig d).flash s x⟩ := rfl

omit [Finite I] [LinearOrder I] in
@[reassoc] lemma up_up (D : Dial a I T) (Y : ∀ s : Sonde R a A, s.Room)
    {x y z} (h : x ≤ y) (k : y ≤ z) :
    up D Y h ≫ up D Y k = up D Y (h.trans k) :=
  funext fun s => ((Γ (Y s)).map_comp ..).symm

variable {J K P Q : Type} [Finite J] [Finite K]
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [IsDirectedOrder P]
    [AddCommGroup Q] [PartialOrder Q] [IsOrderedAddMonoid Q] [IsDirectedOrder Q]
    {r : RayData J P U} {t : RayData K Q V}

include S in
lemma shelf_ext {τ : TMap U T} (h : τ.Rays r D.rays)
    {Z : Seen R a A} {d} {f g : Z ⟶ shelf D Y (τ d)}
    (high : ∀ᶠ d' in r.high, ∀ k : d ≤ d',
      f ≫ up D Y (τ.monotone k) = g ≫ up D Y (τ.monotone k)) :
    f = g := by
  funext s
  exact ((S.pmSense s).toIsWeak.pullbacks.precomp (h.trans (s.rays_tw D))).high_ext
    (high.mono fun _ hd k => congrFun (hd k.le) s)

include S in
lemma shelf_ext₂ {τ : TMap₂ U V T}
    (l : ∀ x, (τ.left x).Rays t D.rays) (p : ∀ y, (τ.right y).Rays r D.rays)
    {Z : Seen R a A} {x y} {f g : Z ⟶ shelf D Y (τ x y)}
    (high : ∀ᶠ x' in r.high, ∀ᶠ y' in t.high, ∀ (hx : x ≤ x') (hy : y ≤ y'),
      f ≫ up D Y (τ.monotone hx hy) = g ≫ up D Y (τ.monotone hx hy)) :
    f = g := by
  refine S.shelf_ext (d := x) (p y) ?_
  filter_upwards [high] with x' h
  intro hx
  refine S.shelf_ext (d := y) (l x') ?_
  filter_upwards [h] with y' h'
  intro hy
  erw [Category.assoc, Category.assoc]
  erw [up_up]
  exact h' hx hy

end Scan
end BSD.P4

namespace BSD.P4.Rig
open _root_.CategoryTheory CategoryTheory

variable {P C : Type*} [Category* P] [Category* C] {F : P ⥤ C}

abbrev Same {a : C} (u v : Rig F a) : Prop := u.LIso v (.refl _)

lemma Same.refl {a : C} (u : Rig F a) : u.Same u := u.lIso_refl

lemma LIso.same_symm {a : C} {u v : Rig F a} (h : u.Same v) : v.Same u := h.symm

lemma LIso.congr {a b : C} {u : Rig F a} {v : Rig F b} {i j}
    (h : u.LIso v i) (e : i.hom = j.hom) : u.LIso v j :=
  (Iso.ext e) ▸ h

lemma LIso.same_trans {a : C} {u v w : Rig F a} (h : u.Same v) (k : v.Same w) :
    u.Same w := (h.trans k).congr (Category.id_comp _)

lemma LIso.replace {a b : C} {u u' : Rig F a} {v v' : Rig F b} {e} (h : u.LIso v e)
    (hu : u.Same u') (hv : v.Same v') : u'.LIso v' e :=
  ⟨h.hom.replace hu hv, h.inv.replace hv hu⟩

end BSD.P4.Rig

/-!
# Sensed growth ports

`P : GrowPort D E r k τ X' Y'` is a compatible family of sensed
transactions (growth along `k`). To realize it on scans S and
H means finding a transaction `f` satisfying `P.Fits S H f`. Once we
have concentration at the target of high twists, high-to-high this
reduces precisely to liftability of the port iso on shelves.
-/

namespace BSD.P4.Scan
open P2 SharedCat Log _root_.CategoryTheory CategoryTheory Limits Filter

variable {R : Realization} [R.World]
variable {α β I J : Type} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
variable {a : Budget α} {b : Budget β}
variable {A : α → AxBlock ℝ I} {B : β → AxBlock ℝ J}
variable {T U : Type} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
variable [AddCommGroup U] [PartialOrder U] [IsOrderedAddMonoid U]

structure GrowPort (D : Dial a I T) (E : Dial b J U)
    (r : β → α) (k : ∀ i, (A (r i)).s ⊆ (B i).s) (τ : TMap T U)
    (X' : ∀ s : Sonde R a A, s.Room) (Y' : ∀ t : Sonde R b B, t.Room) where
  tw (t : Sonde R b B) : TMap (STw (t.over a A r).p I) (STw t.p J)
  test (t : Sonde R b B) :
    Txn (Obj.change (t.grow a r k)) (tw t) (X' (t.over a A r)) (Y' t)
  degree (t : Sonde R b B) (x) : tw t ((t.over a A r).tw D x) = t.tw E (τ x)
  rays : τ.Rays D.rays E.rays
  rays' (t : Sonde R b B) : (tw t).Rays (t.over a A r).sense.rays t.sense.rays

namespace GrowPort

variable {D : Dial a I T} {E : Dial b J U}
variable {r : β → α} {k : ∀ i, (A (r i)).s ⊆ (B i).s} {τ : TMap T U}
variable {X : Room R A D} {Y : Room R B E}
variable {X' : ∀ s : Sonde R a A, s.Room} {Y' : ∀ t : Sonde R b B, t.Room}
variable (P : GrowPort D E r k τ X' Y') (S : Scan D X X') (H : Scan E Y Y')
variable {le : (a.comp r).Le b} {f : Txn (Obj.change (House.grow r le k)) τ X Y}
variable {x x' : T} {y y' : U}

def land (x : T) (y : U) (e : τ x = y) :
    (Seen.grow r k).obj (shelf D X' x) ≅ shelf E Y' y :=
  Pi.isoMk fun t => (P.test t).land _ _ ((P.degree t x).trans (congrArg (t.tw E) e))

@[reassoc] lemma naturality_land (e : τ x = y) (e' : τ x' = y')
    (h : x ≤ x') (j : y ≤ y') :
    (Seen.grow r k).map (up D X' h) ≫ (P.land _ _ e').hom =
      (P.land _ _ e).hom ≫ up E Y' j :=
  funext fun t => (P.test t).naturality_land ..

variable (f)

def Fits : Prop :=
  ∀ t : Sonde R b B, S.Push H f (t.over a A r) t (P.test t)

def Lands (x : T) : Prop :=
  ((S.rig x).push (growSquare r le k)).ap (H.rig (τ x)) (f.app x).hom =
    (P.land x _ rfl).hom

private lemma flash_iff (t : Sonde R b B) (v : Vec (S.rig x).rep) :
    ((((S.rig x).push (growSquare r le k)).flash t
        (Vec.push (Obj.change (House.grow r le k)) v)).ap ((P.land x _ rfl).hom t) =
      (H.rig (τ x)).flash t ((Vec.push (Obj.change (House.grow r le k)) v).ap (f.app x).hom))
    ↔ (H.test t).pt (f.pt ⟨x,v⟩) = (P.test t).pt ((S.test (t.over a A r)).pt ⟨x,v⟩) := by
  erw [Rig.flash_grow]
  erw [Txn.pt_land f rfl, pt_mk, pt_mk, Txn.pt_land _ (P.degree t x), Pt.mk_eq_mk]
  exact eq_comm

variable {P S H f}

lemma Fits.lands_conc (hf : P.Fits S H f) (h : Concentrated X x) : P.Lands S H f x :=
  Rig.ap_eq_of_flash _ _
    ((S.repr h).spanned.push (Obj.change (House.grow r le k))) (H.repr (f.conc h))
    (by
      rintro t _ ⟨v,-,rfl⟩
      exact (P.flash_iff S H f t v).mpr ((hf t).pt _))

omit [Finite J] [LinearOrder J] in
private lemma ap_grow_up (S : Scan D X X')
    (r : β → α) (le : (a.comp r).Le b) (k : ∀ i, (A (r i)).s ⊆ (B i).s)
    (h : x ≤ x') :
    ((S.rig x).push (growSquare r le k)).ap ((S.rig x').push (growSquare r le k))
        ((Obj.change (House.grow r le k)).map ((Γ X).map (homOfLE h))) =
      (Seen.grow r k).map (up D X' h) :=
  (Rig.ap_push _ _).trans (congrArg _ (S.ap_up h))

lemma Fits.lands (hf : P.Fits S H f) (x : T) : P.Lands S H f x := by
  refine H.shelf_ext P.rays ?_
  filter_upwards [S.pm.conc_high] with x' hx'
  intro h
  exact (Rig.ap_square (ap_grow_up S r le k h) (hf.lands_conc hx')
    rfl (H.ap_up _) (f.naturality h)).symm.trans
      (P.naturality_land rfl rfl h (τ.monotone h))

lemma Fits.ap_land (hf : P.Fits S H f) (e : τ x = y) :
    ((S.rig x).push (growSquare r le k)).ap (H.rig y) (f.land _ _ e).hom =
      (P.land _ _ e).hom := by subst y; exact hf.lands x

lemma Fits.lIso_land (hf : P.Fits S H f) (e : τ x = y) :
    ((S.rig x).push (growSquare r le k)).LIso (H.rig y) (P.land _ _ e) :=
  .of_iso _ (hf.ap_land e)

lemma fits_high (h : ∀ᶠ x in D.rays.high, P.Lands S H f x) : P.Fits S H f := by
  intro t
  refine .of_high P.rays (P.rays' t) (fun x => (P.degree t x).symm) ?_
  filter_upwards [h] with x hx
  intro v
  refine (P.flash_iff S H f t v).mp ?_
  unfold Lands at hx
  rw [← hx]
  exact Rig.flash_ap ..

lemma Fits.unique {g} (hf : P.Fits S H f) (hg : P.Fits S H g) : f = g := by
  refine Txn.ext_high H.pm.toIsWeak P.rays ?_
  filter_upwards [S.pm.conc_high] with x hx
  apply Iso.ext
  exact ((S.repr hx).push _).ap_injective (H.repr (f.conc hx))
    ((hf.ap_land rfl).trans (hg.ap_land rfl).symm)

variable (P S H le)

lemma exists_fits (hc : ∀ᶠ x in D.rays.high, Concentrated Y (τ x))
    (high : ∀ᶠ x in D.rays.high, ((S.rig x).push (growSquare r le k)).LIso (H.rig (τ x))
      (P.land x _ rfl)) :
    ∃ f : Txn (Obj.change (House.grow r le k)) τ X Y, P.Fits S H f := by
  set z := growSquare (R := R) r le k
  let p (x) := Concentrated X x ∧ Concentrated Y (τ x) ∧
    ((S.rig x).push z).LIso (H.rig (τ x)) (P.land x _ rfl)
  have hop : ∀ᶠ x in D.rays.high, p x := S.pm.conc_high.and (hc.and high)
  have hr (x) (h : p x) : ((S.rig x).push z).Represented := (S.repr h.1).push _
  have hz (x) (h : p x) : Concentrated Y (τ x) := h.2.1
  choose app he using fun x (h : p x) => h.2.2.iso (hr x h) (H.repr (hz x h))
  let seed : Txn.Seed (Obj.change (House.grow r le k)) τ D.rays E.rays X Y :=
    { p := p
      hp := hop
      rays := P.rays
      weakX := S.pm.toIsWeak
      weakY := H.pm.toIsWeak
      highX := S.pm.conc_high
      conc := hz _
      app := app _
      naturality := fun hx hy h =>
        Rig.of_ap_square ((hr _ hx).ap_injective (H.repr (hz _ hy)))
          (ap_grow_up S r le k h) (he _ hy) (he _ hx) (H.ap_up _)
          (P.naturality_land ..) }
  obtain ⟨f,hf⟩ := Txn.extendable seed
  refine ⟨f, fits_high ?_⟩
  filter_upwards [hop] with x hx
  unfold Lands
  rw [hf hx]
  exact he x hx

end GrowPort
end BSD.P4.Scan

/-!
# Stack ports

Same protocol as `GrowPort`, with the Day products. Build a
`Fits` stack from shelf comparison on a product of high loci.
-/

namespace BSD.P4.Scan
open P2 SharedCat Log _root_.CategoryTheory CategoryTheory Limits Filter

variable {R : Realization} [R.World]
variable {α I J K : Type}
    [Finite I] [LinearOrder I] [Finite J] [LinearOrder J] [Finite K] [LinearOrder K]
variable {a : Budget α}
variable {A : α → AxBlock ℝ I} {B : α → AxBlock ℝ J} {C : α → AxBlock ℝ K}
variable {T U V : Type} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
variable [AddCommGroup U] [PartialOrder U] [IsOrderedAddMonoid U]
variable [AddCommGroup V] [PartialOrder V] [IsOrderedAddMonoid V]

structure StackPort (D : Dial a I T) (E : Dial a J U) (F : Dial a K V)
    (k : ∀ i, Forked (A i).s (B i).s (C i).s) (τ : TMap₂ T U V)
    (X' : ∀ s : Sonde R a A, s.Room) (Y' : ∀ t : Sonde R a B, t.Room)
    (Z' : ∀ u : Sonde R a C, u.Room) where
  tw (u : Sonde R a C) : TMap₂ (STw u.p I) (STw u.p J) (STw u.p K)
  test (u : Sonde R a C) :
    Stack (u.tensor k).day (tw u) (X' (u.withBlock A)) (Y' (u.withBlock B)) (Z' u)
  degree (u : Sonde R a C) (x y) :
    tw u ((u.withBlock A).tw D x) ((u.withBlock B).tw E y) = u.tw F (τ x y)
  left (x) : (τ.left x).Rays E.rays F.rays
  right (y) : (τ.right y).Rays D.rays F.rays
  left' (u : Sonde R a C) (x) : ((tw u).left x).Rays (u.withBlock B).sense.rays u.sense.rays
  right' (u : Sonde R a C) (y) : ((tw u).right y).Rays (u.withBlock A).sense.rays u.sense.rays

namespace StackPort

variable {D : Dial a I T} {E : Dial a J U} {F : Dial a K V}
variable {k : ∀ i, Forked (A i).s (B i).s (C i).s} {τ : TMap₂ T U V}
variable {X : Room R A D} {Y : Room R B E} {Z : Room R C F}
variable {X' : ∀ s : Sonde R a A, s.Room} {Y' : ∀ t : Sonde R a B, t.Room}
    {Z' : ∀ u : Sonde R a C, u.Room}
variable (P : StackPort D E F k τ X' Y' Z')
variable (S : Scan D X X') (H : Scan E Y Y') (G : Scan F Z Z')
variable {x x' : T} {y y' : U} {z z' : V}

def land (x : T) (y : U) (z : V) (e : τ x y = z) :
    (Seen.tensor k).obj (shelf D X' x) (shelf E Y' y) ≅ shelf F Z' z :=
  Pi.isoMk fun u => (P.test u).land _ _ _ ((P.degree u x y).trans (congrArg (u.tw F) e))

@[reassoc] lemma naturality_land (e : τ x y = z) (e' : τ x' y' = z')
    (h : x ≤ x') (j : y ≤ y') (l : z ≤ z') :
    (Seen.tensor k).map (up D X' h) (up E Y' j) ≫ (P.land _ _ _ e').hom =
      (P.land _ _ _ e).hom ≫ up F Z' l :=
  funext fun u => (P.test u).naturality_land ..

variable (f : Stack (House.tensor k).day τ X Y Z)

def Fits : Prop :=
  ∀ u : Sonde R a C, S.Stacks H G f (u.withBlock A) (u.withBlock B) u (P.test u)

def Lands (x : T) (y : U) : Prop :=
  ((S.rig x).tensor (tensorSquare k) (H.rig y)).ap (G.rig (τ x y)) (f.app x y).hom =
    (P.land x y _ rfl).hom

private lemma flash_iff (u : Sonde R a C) (v : Vec (S.rig x).rep) (w : Vec (H.rig y).rep) :
    ((((S.rig x).tensor (tensorSquare k) (H.rig y)).flash u
        (Vec.prod (House.tensor k).day v w)).ap ((P.land x y _ rfl).hom u) =
      (G.rig (τ x y)).flash u ((Vec.prod (House.tensor k).day v w).ap (f.app x y).hom))
    ↔ (G.test u).pt (f.pt ⟨x,v⟩ ⟨y,w⟩) =
      (P.test u).pt ((S.test (u.withBlock A)).pt ⟨x,v⟩) ((H.test (u.withBlock B)).pt ⟨y,w⟩) := by
  erw [Rig.flash_tensor]
  erw [Stack.pt_land f rfl, pt_mk, pt_mk, pt_mk, Stack.pt_land _ (P.degree u x y), Pt.mk_eq_mk]
  exact eq_comm

variable {P S H G f}

lemma Fits.lands_conc (hf : P.Fits S H G f) (hx : Concentrated X x) (hy : Concentrated Y y) :
    P.Lands S H G f x y :=
  Rig.ap_eq_of_flash _ _
    ((S.repr hx).spanned.prod (H.repr hy).spanned (House.tensor k).day)
    (G.repr (f.conc hx hy)) (by
      rintro u _ ⟨v,-,w,-,rfl⟩
      exact (P.flash_iff S H G f u v w).mpr ((hf u).pt _ _))

omit [Finite K] [LinearOrder K] in
private lemma ap_tensor_up (S : Scan D X X') (H : Scan E Y Y')
    (k : ∀ i, Forked (A i).s (B i).s (C i).s) (h : x ≤ x') (j : y ≤ y') :
    ((S.rig x).tensor (tensorSquare k) (H.rig y)).ap
      ((S.rig x').tensor (tensorSquare k) (H.rig y'))
      ((House.tensor k).day.map ((Γ X).map (homOfLE h)) ((Γ Y).map (homOfLE j))) =
    (Seen.tensor k).map (up D X' h) (up E Y' j) :=
  (Rig.ap_tensor _ _ _).trans (congrArg₂ _ (S.ap_up h) (H.ap_up j))

lemma Fits.lands (hf : P.Fits S H G f) (x y) : P.Lands S H G f x y := by
  refine G.shelf_ext₂ P.left P.right ?_
  filter_upwards [S.pm.conc_high] with x' hx'
  filter_upwards [H.pm.conc_high] with y' hy'
  intro h j
  exact (Rig.ap_square (ap_tensor_up S H k h j) (hf.lands_conc hx' hy')
    rfl (G.ap_up _) (f.naturality h j)).symm.trans
      (P.naturality_land rfl rfl h j (τ.monotone h j))

lemma Fits.ap_land (hf : P.Fits S H G f) (e : τ x y = z) :
    ((S.rig x).tensor (tensorSquare k) (H.rig y)).ap (G.rig z) (f.land _ _ _ e).hom =
      (P.land _ _ _ e).hom := by subst z; exact hf.lands x y

lemma Fits.lIso_land (hf : P.Fits S H G f) (e : τ x y = z) :
    ((S.rig x).tensor (tensorSquare k) (H.rig y)).LIso (G.rig z) (P.land _ _ _ e) :=
  .of_iso _ (hf.ap_land e)

lemma fits_high (h : ∀ᶠ x in D.rays.high, ∀ᶠ y in E.rays.high, P.Lands S H G f x y) :
    P.Fits S H G f := by
  intro u
  refine .of_high P.left P.right (P.left' u) (P.right' u) (fun x y => (P.degree u x y).symm) ?_
  filter_upwards [h] with x hx
  filter_upwards [hx] with y hy
  intro v w
  refine (P.flash_iff S H G f u v w).mp ?_
  unfold Lands at hy
  rw [← hy]
  exact Rig.flash_ap ..

lemma Fits.unique {g} (hf : P.Fits S H G f) (hg : P.Fits S H G g) : f = g := by
  refine Stack.ext_high G.pm.toIsWeak P.left P.right ?_
  filter_upwards [S.pm.conc_high] with x hx
  filter_upwards [H.pm.conc_high] with y hy
  apply Iso.ext
  exact ((S.repr hx).tensor _ (H.repr hy)).ap_injective (G.repr (f.conc hx hy))
    ((hf.ap_land rfl).trans (hg.ap_land rfl).symm)

variable (P S H G)

lemma exists_fits {p : T → Prop} {q : U → Prop}
    (hp : ∀ᶠ x in D.rays.high, p x) (hq : ∀ᶠ y in E.rays.high, q y)
    (hc : ∀ x y, p x → q y → Concentrated Z (τ x y))
    (high : ∀ x y, p x → q y →
      ((S.rig x).tensor (tensorSquare k) (H.rig y)).LIso (G.rig (τ x y)) (P.land x y _ rfl)) :
    ∃ f : Stack (House.tensor k).day τ X Y Z, P.Fits S H G f := by
  let p' (x) := p x ∧ Concentrated X x
  let q' (y) := q y ∧ Concentrated Y y
  have hp' : ∀ᶠ x in D.rays.high, p' x := hp.and S.pm.conc_high
  have hq' : ∀ᶠ y in E.rays.high, q' y := hq.and H.pm.conc_high
  have hr (x y) (hx : p' x) (hy : q' y) :=
    (S.repr hx.2).tensor (tensorSquare k) (H.repr hy.2)
  choose app he using fun x y (hx : p' x) (hy : q' y) =>
    (high x y hx.1 hy.1).iso (hr x y hx hy) (G.repr (hc _ _ hx.1 hy.1))
  let seed : Stack.Seed (House.tensor k).day τ D.rays E.rays F.rays X Y Z :=
    { p := p'
      q := q'
      hp := hp'
      hq := hq'
      rays_left := P.left
      rays_right := P.right
      weakX := S.pm.toIsWeak
      weakY := H.pm.toIsWeak
      weakZ := G.pm.toIsWeak
      highX := S.pm.conc_high
      highY := H.pm.conc_high
      conc := fun hx hy => hc _ _ hx.1 hy.1
      exact_left := fun hx => day_left_exact _ (S.repr hx.2)
      exact_right := fun _ => ⟨inferInstance, inferInstance⟩
      app := app _ _
      naturality := fun hx hy hx' hy' h j =>
        Rig.of_ap_square ((hr _ _ hx hy).ap_injective (G.repr (hc _ _ hx'.1 hy'.1)))
          (ap_tensor_up S H k h j) (he _ _ hx' hy') (he _ _ hx hy) (G.ap_up _)
          (P.naturality_land ..) }
  obtain ⟨f,hf⟩ := Stack.extendable seed
  refine ⟨f, fits_high ?_⟩
  filter_upwards [hp'] with x hx
  filter_upwards [hq'] with y hy
  unfold Lands
  rw [hf hx hy]
  exact he x y hx hy

end StackPort
end BSD.P4.Scan

/-!
# Reindexing comparisons

`Pulls` for ordinary twist maps, using strict reindexing of the sensor
families. As with GrowPort, equivalent to concentration and liftability
of the comparison (here just `LIso` identity) on high shelves.
-/

namespace BSD.P4.Scan
open P2 SharedCat Log _root_.CategoryTheory CategoryTheory Limits Filter

attribute [local instance] Vec.pushId

variable {R : Realization} [R.World]
variable {α β γ I : Type} [Finite I] [LinearOrder I]
variable {a : Budget α} {b : Budget β} {c : Budget γ}
variable {A : α → AxBlock ℝ I}
variable {X : Room R A (.ord a I)} {X' : ∀ s : Sonde R a A, s.Room}
variable (S : Scan (.ord a I) X X')
variable (r : β → α) (le : (a.comp r).LinLe b)
variable {Y : Room R (fun i => A (r i)) (.ord b I)}
variable (H : Scan (.ord b I) Y (fun t => X' (t.over a A r)))

abbrev PullTxn (X : Room R A (.ord a I))
    (r : β → α) (le : (a.comp r).LinLe b)
    (Y : Room R (fun i => A (r i)) (.ord b I)) :=
  Txn (Obj.change (House.pull A r le.le)) (Twist.reindexMap r le.lin) X Y

def FitsPull (f : PullTxn X r le Y) : Prop :=
  ∀ (t : Sonde R b (fun i => A (r i))) (v : Pt X),
    (H.test t).pt (f.pt v) = (S.test (t.over a A r)).pt v

def Pulls : Prop := ∃ f, S.FitsPull r le H f

local notation "τ" => Twist.reindexMap r le.lin

namespace FitsPull

variable (f : PullTxn X r le Y)

lemma iff_push : S.FitsPull r le H f ↔
    ∀ t : Sonde R b (fun i => A (r i)), S.Push H f (t.over a A r) t (.id _) :=
  ⟨fun h t => ⟨Twist.reindexMap_rays r le.lin, .id _, fun v => (h t v).trans (Txn.pt_id _).symm⟩,
   fun h t v => ((h t).pt v).trans (Txn.pt_id _)⟩

def Lands (x : OTb a I) : Prop :=
  ((S.rig x).pull r le.le).ap (H.rig (τ x)) (f.app x).hom = 𝟙 _

variable {S r le H f} {x x' : OTb a I}

lemma lands_conc (hf : S.FitsPull r le H f) (h : Concentrated X x) : Lands S r le H f x :=
  Rig.ap_eq_of_flash _ _
    ((S.repr h).spanned.push (Obj.change (House.pull A r le.le))) (H.repr (f.conc h))
    (by
      rintro t _ ⟨v,-,rfl⟩
      refine (Vec.ap_id _).trans (((S.rig x).flash_pull r le.le t v).trans ?_)
      exact Pt.mk_eq_mk.mp (hf t ⟨x,v⟩).symm)

private lemma ap_up (S : Scan (.ord a I) X X') (r : β → α) (le : (a.comp r).LinLe b)
    (h : x ≤ x') :
    ((S.rig x).pull r le.le).ap ((S.rig x').pull r le.le)
        ((Obj.change (House.pull A r le.le)).map ((Γ X).map (homOfLE h))) =
      (Seen.pull b r).map (up _ _ h) :=
  (Rig.ap_pull _ _ _).trans (congrArg _ (S.ap_up h))

lemma lands (hf : S.FitsPull r le H f) (x) : Lands S r le H f x := by
  refine H.shelf_ext (r := (Dial.ord a I).rays) (Twist.reindexMap_rays r le.lin) ?_
  filter_upwards [S.pm.conc_high] with x' hx'
  intro h
  exact (Rig.ap_square (FitsPull.ap_up S r le h) (hf.lands_conc hx')
    rfl (H.ap_up _) (f.naturality h)).symm.trans
      ((Category.comp_id _).trans (Category.id_comp _).symm)

lemma high (h : ∀ᶠ x in (Dial.ord a I).rays.high, Lands S r le H f x) :
    S.FitsPull r le H f := by
  refine (iff_push ..).mpr fun t =>
    .of_high (Twist.reindexMap_rays r le.lin) (.id _) (fun _ => rfl) ?_
  filter_upwards [h] with x hx
  intro v
  refine Eq.trans ?_ (Txn.pt_id _).symm
  refine Pt.mk_eq_mk.mpr ?_
  have e := Rig.flash_ap ((S.rig x).pull r le.le) (H.rig (τ x)) t
    (Vec.push (Obj.change (House.pull A r le.le)) v) (f.app x).hom
  unfold Lands at hx
  rw [hx] at e
  exact e.symm.trans ((Vec.ap_id _).trans ((S.rig x).flash_pull r le.le t v))

lemma unique {g} (hf : S.FitsPull r le H f) (hg : S.FitsPull r le H g) : f = g := by
  refine Txn.ext_high (r := (Dial.ord a I).rays) H.pm.toIsWeak (Twist.reindexMap_rays r le.lin) ?_
  filter_upwards [S.pm.conc_high] with x hx
  apply Iso.ext
  exact ((S.repr hx).pull r le.le).ap_injective (H.repr (f.conc hx))
    (Eq.trans (hf.lands x) (Eq.symm (hg.lands x)))

end FitsPull

namespace Pulls

variable {S r le H}

def txn (h : S.Pulls r le H) : PullTxn X r le Y := h.choose

lemma fits (h : S.Pulls r le H) : S.FitsPull r le H h.txn := h.choose_spec

lemma conc (h : S.Pulls r le H) {x} (hx : Concentrated X x) :
    Concentrated Y (τ x) := h.txn.conc hx

lemma lIso (h : S.Pulls r le H) (x) :
    ((S.rig x).pull r le.le).LIso (H.rig (τ x)) (.refl _) :=
  .of_iso (h.txn.app x) (h.fits.lands x)

lemma of_high (hc : ∀ᶠ x in (Dial.ord a I).rays.high, Concentrated Y (τ x))
    (high : ∀ᶠ x in (Dial.ord a I).rays.high,
      ((S.rig x).pull r le.le).LIso (H.rig (τ x)) (.refl _)) :
    S.Pulls r le H := by
  let p (x) := Concentrated X x ∧ Concentrated Y (τ x) ∧
    ((S.rig x).pull r le.le).LIso (H.rig (τ x)) (.refl _)
  have hop : ∀ᶠ x in (Dial.ord a I).rays.high, p x := S.pm.conc_high.and (hc.and high)
  have hr (x) (h : p x) := (S.repr h.1).pull r le.le
  choose app he using fun x (h : p x) => h.2.2.iso (hr x h) (H.repr h.2.1)
  let seed : Txn.Seed (Obj.change (House.pull A r le.le)) τ
      (Dial.ord a I).rays (Dial.ord b I).rays X Y :=
    { p := p
      hp := hop
      rays := Twist.reindexMap_rays _ _
      weakX := S.pm.toIsWeak
      weakY := H.pm.toIsWeak
      highX := S.pm.conc_high
      conc := fun h => h.2.1
      app := app _
      naturality := fun hx hy h =>
        Rig.of_ap_square ((hr _ hx).ap_injective (H.repr hy.2.1))
          (FitsPull.ap_up S r le h) (he _ hy) (he _ hx) (H.ap_up _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) }
  obtain ⟨f,hf⟩ := Txn.extendable seed
  refine ⟨f, FitsPull.high ?_⟩
  filter_upwards [hop] with x hx
  unfold FitsPull.Lands
  rw [hf hx]
  exact he x hx

lemma refl (S : Scan (.ord a I) X X') : S.Pulls id (.refl a) S :=
  of_high S.pm.conc_high (Eventually.of_forall fun x => (S.rig x).lIso_refl)

lemma trans {q : γ → β} {k : (b.comp q).LinLe c}
    {Z : Room R (fun i => A (r (q i))) (.ord c I)}
    {G : Scan (.ord c I) Z (fun u => X' (u.over a A (r ∘ q)))}
    (h : S.Pulls r le H) (g : H.Pulls q k G) :
    S.Pulls (r ∘ q) (le.then k) G :=
  of_high (S.pm.conc_high.mono fun _ hx => g.conc (h.conc hx))
    (Eventually.of_forall fun x =>
      Rig.LIso.same_trans ((h.lIso x).pull q k.le) (g.lIso (τ x)))

end Pulls

end BSD.P4.Scan

end OAI.NumberTheory.BirchSwinnertonDyer
