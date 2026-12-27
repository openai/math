module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Installation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Mark

/-!
# The aperture

Transport the green kernel characterization through agreement and
growth to the z-slot.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Scalar.Accord
open SharedCat Log ScalarCore
variable {A C I : Type} {P S R : Type*} [Ring R]
  [AddCommGroup P] [Lattice P] [Apart P] [Controls P] [Mass P ℝ]
  [HasOrdinary P] [RefinesPole P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
  [Controls S] [Mass S ℝ] [Apart S] [Nulls S]
  [IsOrderedAddMonoid P] [ControlsMass P] [ControlsMass S] [ControlsFlip S]
  [SeamSite S]
  {r : Pole} {hr : 0 ≤ mass r} {L : Plot R}
  {M : Support A R} {N : Support C R} {k : C ↪ A}
  {W : Scalar (WideLayout A S hr) L M}
  {V : Scalar (WideLayout C S (mass_ord_nonneg P hr)) L N}
  (g : Accord k W V)
  [W.Framed] [V.Framed] [Finite I] [LinearOrder I]
  (B : AxBlock C I)

theorem here_at
    {u : Twist I Pole S} {x : Twist A Pole S} {y : Twist C P S}
    (p : Located r (B.map k) u x)
    (q : Located (ordinary P r) B (ordTw P u) y)
    (a : (u.inflate r B.k).inflate r k = x)
    (b : ordTw P (u.inflate r B.k) = y) :
    ((g.txn B).app u).hom ≫ (V.atIso q).hom =
      (Obj.change (g.window B)).map (W.atIso p).hom ≫
        (reps _).map (g.here (p.wide.on B hr) _ _ a b).hom := by
  rcases p with ⟨w,rfl⟩
  rcases q with ⟨-,rfl⟩
  exact (g.move B).txn_iso w

theorem atApp
    {u : Twist I Pole S}
    (p : Located r (B.map k) u ((u.inflate r B.k).inflate r k))
    (q : Located (ordinary P r) B (ordTw P u) (ordTw P (u.inflate r B.k))) :
    ((g.txn B).app u).hom ≫ (V.atIso q).hom =
      (Obj.change (g.window B)).map (W.atIso p).hom ≫
        (reps _).map (g.e.hereApp (p.wide.on B hr)) :=
  g.here_at B p q rfl rfl

end BSD.P2.Scalar.Accord

namespace BSD.P3.Track
open P2 SharedCat Log Refinement
open scoped RootOrder

attribute [local irreducible] QSlot
attribute [local instance 2000] Preorder.smallCategory

variable {R : Realization} [R.World] {z : ℝ} {c p : Nat.Primes}
    (M : Refinement R z c p) (n : ℕ)
    {I : Type} [Finite I] [LinearOrder I]
    (B : AxBlock (Axis z) I)
    {D : Fine p I} {U : Plain I}

local notation "X" => (R.framem (c.val ^ n))
local notation "Y" => (M.fplus n)
local notation "F" => Obj.change (M.agreeOver n B)
local notation "τ" => Twist.ordMap (RefinedPole p)

section
variable (R)
omit [Finite I] [LinearOrder I] [R.World]

theorem startLoc (d : D.Green) :
    Located (inkRef R p) B D (sprHi R B D) :=
  ⟨d.wide,rfl⟩

theorem endLoc (p) (u : U.Green) :
    Located (inkRef R p) B (zoom p U) (zoom p (sprLo R B U)) :=
  ⟨(wide_ordTw ..).mpr u.wide,(ordTw_inflate ..).symm⟩

theorem viaLoc (u : U.Green) :
    Located R.ref B.ord U (big R.ref (sprLo R B U)) :=
  ⟨u.wide,(Twist.inflate_inflate ..).symm⟩

end

section
variable {σ : SeatMode p} {Xf : M.Chain} [(Xf n).GoodFrame]
  (h : Xf = (clothAt M σ).level)

abbrev cue : Scalar.Accord (incl z) (X) (Xf n) where
  ok := M.le_plus n
  e := M.forward h n

abbrev signal : Txn (F) τ ((X).mat B.ord) ((Xf n).mat B) :=
  (cue M n h).txn B

variable (d : D.Green) (u : U.Green) (l : D ≤ zoom p U)

def hatchPM :
    (Xf n).here ((startLoc R B d).on _) ⟶
      (M.agreeOver n B).obj ((X).here ((viaLoc R B u).on _)) :=
  (Xf n).hereMap _ ((endLoc R B p u).on _) (Weft.up B R l) ≫
    (M.forward h n).symm.hereApp (u.wide.on B R.ref_nn)

omit [LinearOrder I] [(Xf n).GoodFrame] in
theorem hatchPM_forward :
    hatchPM M n B h d u l ≫ (M.forward h n).hereApp (u.wide.on B R.ref_nn) =
      (Xf n).hereMap _ ((endLoc R B p u).on _) (Weft.up B R l) := by
  unfold hatchPM
  erw [Category.assoc, (M.forward h n).hereApp_symm_self,Category.comp_id]

theorem float_at :
    float (signal M n B h) l ≫
      (F).map ((X).atIso (viaLoc R B u)).hom =
    ((Xf n).atIso (startLoc R B d)).hom ≫
      (reps _).map (hatchPM M n B h d u l) := by
  let r :
      (M.agreeOver n B).obj ((X).here ((viaLoc R B u).on _)) ⟶
        (Xf n).here ((endLoc R B p u).on _) := (M.forward h n).hereApp (u.wide.on B R.ref_nn)
  have t :
      (F).map ((X).atIso (viaLoc R B u)).hom ≫ (reps _).map r =
        ((signal M n B h).app U).hom ≫ ((Xf n).atIso (endLoc R B p u)).hom :=
    ((cue M n h).atApp B _ _).symm
  have : IsIso ((reps _).map r) := by
    apply (isIso_comp_left_iff ((F).map ((X).atIso (viaLoc R B u)).hom) _).mp
    erw [t]
    infer_instance
  have : Mono ((reps _).map r) := (show ∀ {A B : Obj (RawOver (M.palettePlus n B.s))} (f : A ⟶ B) [IsIso f], Mono f from by intros; infer_instance) _
  unfold float
  erw [← cancel_mono ((reps _).map r),Category.assoc,Category.assoc,t,
    Category.assoc,Iso.inv_hom_id_assoc,← Functor.map_comp,hatchPM_forward]
  exact (Xf n).atMono (startLoc R B d) (endLoc R B p u) l _

abbrev visor :=
  RawOver.enlarge (show M.palettePlus n B.s ≤ R.paletteMod (c.val^n) B.booth.s from
    M.plus_le n B.s)

abbrev peer := Obj.change (visor M n B)
abbrev scan := peer M n B ⋙ poolTest R c n B.booth

abbrev reach (R : Realization) [R.World] (c : Nat.Primes) (n : ℕ) (B : AxBlock (Axis z) I) :=
  (R.framem (c.val ^ n)).grow free B.sub_booth

def hop : F ⋙ peer M n B ≅
    Obj.change (RawOver.enlarge ((R.paletteMod _).mono B.sub_booth.subset)) :=
  (Obj.changeComp (M.agreeOver n B) (visor M n B)).symm

omit [Finite I] [LinearOrder I] in
theorem hop_rep (x) :
    (hop M n B).hom.app ((reps _).obj x) = 𝟙 _ := by
  rfl

def curtain (U : Plain I) :
    (peer M n B).obj ((F).obj ((Γ ((X).mat B.ord)).obj U)) ⟶
      (film R c p n B.booth).obj (hang R.ref U) :=
  (hop M n B).hom.app _ ≫ ((reach R c n B).app U).hom ≫
    (filmπ R c p n B.booth).app _

def pinhole :
    (peer M n B).obj ((Γ ((Xf n).mat B)).obj D) ⟶ (film R c p n B.booth).obj (hang R.ref U) :=
  (peer M n B).map (float (signal M n B h) l) ≫ curtain M n B U

local notation "P" => peer M n B

private theorem route4 {C : Type*} [Category* C]
    {a b c g k v : C}
    {f : b ⟶ c} {z : c ⟶ g} {j : b ⟶ g}
    {r : g ⟶ v} {q : c ⟶ v}
    {i : a ⟶ b} {j' : a ⟶ k} {s : k ⟶ g} {r' : k ⟶ v}
    (e : f ≫ z = j) (p : z ≫ r = q)
    (h : j' ≫ s = i ≫ j)
    (t : s ≫ r = r') :
    i ≫ f ≫ q = j' ≫ r' := by
  rw [← p, ← Category.assoc f,e, ← Category.assoc, ← h,Category.assoc,t]

theorem curtain_at :
    curtain M n B U =
      (P).map ((F).map ((X).atIso (viaLoc R B u)).hom) ≫
        (glass R c p n B u).hom := by
  have a := (X).atGrow free B.sub_booth (viaLoc R B u) (loc R B u)
  have e := (hop M n B).hom.naturality ((X).atIso (viaLoc R B u)).hom
  rw [hop_rep] at e
  have t := route4 a (glass_in R c p n B u) e (Category.id_comp _)
  exact t

include u in theorem curtain_iso : IsIso (curtain M n B U) := by
  rw [curtain_at M n B u]
  infer_instance

private theorem route5 {C D : Type*} [Category* C] [Category* D] (H : C ⥤ D)
    {a b c g : C} {v : D}
    {x : a ⟶ b} {z : b ⟶ g} {y : a ⟶ c} {k : c ⟶ g}
    {r : H.obj g ⟶ v} {q : H.obj b ⟶ v}
    (e : x ≫ z = y ≫ k) (p : q = H.map z ≫ r) :
    H.map x ≫ q = H.map y ≫ H.map k ≫ r := by
  rw [p, ← Functor.map_comp_assoc,e,Functor.map_comp_assoc]

theorem pinhole_at :
    pinhole M n B h l =
      (P).map ((Xf n).atIso (startLoc R B d)).hom ≫
      (reps _).map ((visor M n B).map (hatchPM M n B h d u l)) ≫
        (glass R c p n B u).hom := by
  have t := route5 (P) (float_at M n B h d u l) (curtain_at M n B u)
  exact t

attribute [-instance] hasImage_comp_iso

private theorem iso_image {C D E : Type*} [Category* C] [Category* D] [Category* E] [Abelian E]
    (W : C ⥤ D) (G : D ⥤ E) {J : C ⥤ E} (i : W ⋙ G ≅ J)
    {v z : D} {a b : C} (j : v ≅ W.obj a)
    {g : W.obj b ⟶ z} {f : a ⟶ b} {h : v ⟶ z}
    (e : h = j.hom ≫ W.map f ≫ g) :
    imageSubobject (G.map h) =
      imageSubobject (J.map f ≫ i.inv.app _ ≫ G.map g) := by
  rw [e,G.map_comp,G.map_comp,Subobject.image_comp_epi]
  have t := i.inv.naturality f
  rw [Functor.comp_map] at t
  rw [← Category.assoc,t,Category.assoc,Subobject.image_comp_epi (i.inv.app _)]

local notation "Q" => poolTest R c n B.booth

include d u in
/-- Characterization of the new decreases. -/
theorem pinhole_green :
    imageSubobject ((Q).map (pinhole M n B h l)) =
      ((panel M n B σ).K (hang R.ref U) (gap l)).fmap Tray.fold := by
  rw [← mark_cloth M n B d u l Xf h,Subobject.fmap_image,Functor.map_comp]
  have t := iso_image (reps _) (Q) (R.applyReps _ _)
    ((P).mapIso ((Xf n).atIso (startLoc R B d)))
    (pinhole_at M n B h d u l)
  exact t


end

local notation "Q" => poolTest R c n B.booth

variable (d : D.Wide) (u : U.Wide) (l : D ≤ zoom p U)

def aperture :
    (peer M n B).obj ((Γ ((Y).mat B)).obj D) ⟶ (film R c p n B.booth).obj (hang R.ref U) :=
  (peer M n B).map (float (M.agreeTxn n B) l) ≫ curtain M n B U

theorem aperture_eq :
    aperture M n B l = pinhole M n B M.fromCloth l := by
  unfold aperture pinhole signal Refinement.agreeTxn Refinement.accord
  rw [M.agree_eq]

private theorem split_eq {C D : Type*} [Category* C] [Category* D] (W : C ⥤ D)
    {v z : D} {a b : C} (i : v ≅ W.obj a) (j : z ≅ W.obj b)
    (f : a ⟶ b) (k : IsSplitMono f) {g : v ⟶ z}
    (e : g ≫ j.hom = i.hom ≫ W.map f) :
    IsSplitMono g := by
  have eq : g = (i.hom ≫ W.map f) ≫ j.inv := by rw [← e, Category.assoc,Iso.hom_inv_id,Category.comp_id]
  rw [eq]
  infer_instance

omit [LinearOrder I] in
theorem split_inc {E : Fine p I} (h : D ≤ E) (hd : D.Wide) (he : E.Wide) :
    IsSplitMono ((Γ ((Y).mat B)).map (homOfLE h)) :=
  split_eq (reps _) ((Y).wideIso B hd) ((Y).wideIso B he)
    ((Y).hereMap (hd.on B _) (he.on B _) (Twist.inflate_mono _ _ h))
    (inferInstanceAs (IsSplitMono ((Y).hereMap (hd.on B _) (he.on B _) (Twist.inflate_mono _ _ h))))
    ((Y).wideIso_naturality B hd he h)

include d u in
theorem float_split :
    IsSplitMono (float (M.agreeTxn n B) l) := by
  have : IsSplitMono ((Γ ((Y).mat B)).map (homOfLE (show D ≤ τ U from l))) :=
    split_inc M n B l d ((wide_ordTw ..).mpr u)
  unfold float
  infer_instance


theorem scan_faithful : (reps _ ⋙ scan M n B).Faithful := by
  have k := Tray.Clean.probe (plate R c p n B.booth .absolute)
  have := k.faithful
  constructor
  intro x y f g h
  have e : (visor M n B).map f = (visor M n B).map g :=
    (reps _ ⋙ Q).map_injective h
  have e' := congrArg (fun x => x.raw) e
  exact Proj.Hom.raw_ext e'

private theorem faithful_aux {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (J : C ⥤ D) [J.Full] (G : D ⥤ E) (h : (J ⋙ G).Faithful)
    {x y} (a : J.essImage x) (b : J.essImage y) :
    Function.Injective (G.map («X» := x) («Y» := y)) := by
  obtain ⟨x',⟨i⟩⟩ := a
  obtain ⟨y',⟨j⟩⟩ := b
  intro f g e
  rw [← cancel_mono j.inv, ← cancel_epi i.hom]
  rw [← J.map_preimage (i.hom ≫ f ≫ j.inv),← J.map_preimage (i.hom ≫ g ≫ j.inv)]
  congr 1
  apply (J ⋙ G).map_injective
  simp [e]

theorem scan_injective {x y} (hx : (reps _).essImage x) (hy : (reps _).essImage y) :
    Function.Injective ((scan M n B).map («X» := x) («Y» := y)) :=
  faithful_aux _ _ (scan_faithful M n B) hx hy

end BSD.P3.Track

end OAI.NumberTheory.BirchSwinnertonDyer
