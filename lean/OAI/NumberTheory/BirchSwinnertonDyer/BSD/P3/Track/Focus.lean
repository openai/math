module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Stock
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Sensors

/-!
# Sensing through a window

In a finite block of axes, the evaluation of an ordinary green
section carrier identifies with the concrete screen. Image of
a prescribed projector is exactly K.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P3.Track

open P2 Refinement SharedCat Log
open scoped RootOrder Cut

variable {R : Realization} [R.World] {z : ℝ} {c p : Nat.Primes}
variable (M : Refinement R z c p) (σ : SeatMode p) (n : ℕ)
variable {I : Type} [Finite I] [LinearOrder I] (B : AxBlock (Axis z) I)
variable {D E : Fine p I} {U V : Plain I}

attribute [local irreducible] QSlot

section Geometry
variable (R)
omit [R.World] [LinearOrder I]

theorem fits_of_green {P : Type} [AddCommGroup P] [PartialOrder P] [Mass P ℝ]
    {x : Twist I P Seam} (h : x.Green) : Fits (shape x) := by
  rw [← outline_eq, fits_iff_green]; exact h

abbrev sprLo (x : Plain I) := x.inflate R.ref B.k
abbrev sprHi (x : Fine p I) := x.inflate (inkRef R p) B.k

theorem fresh (d : D.Green) : (Hi R z p).Good (sprHi R B D) :=
  (Firm.null_iff _).mpr ((Firm.of_green _ d).inflate _ (ink_nn ..))

theorem old (u : U.Green) : (Lo R z).Good (sprLo R B U) :=
  (Firm.null_iff _).mpr ((Firm.of_green _ u).inflate _ R.ref_nn)

theorem loc (u : U.Green) :
    Located R.ref B.booth (hang R.ref U) (big R.ref (sprLo R B U)) :=
  ⟨((Firm.of_green _ u).inflate _ R.ref_nn).wide,big_booth _ rfl⟩

omit [Finite I] in
theorem hmono (l : U ≤ V) : hang R.ref U ≤ hang R.ref V := Twist.inflate_mono _ _ l

end Geometry

section
variable (R c p)

local notation "W" => R.framem (c.val ^ n)
local notation "Q" => poolTest R c n B.booth

abbrev inlet (u : U.Green) := (W).here ((loc R B u).on R.ref_nn)

local notation "π" => filmπ R c p n B.booth

def glass (u : U.Green) :
    (reps _).obj (inlet R c n B u) ≅ (film R c p n B.booth).obj (hang R.ref U) :=
  have : IsIso ((π).app (hang R.ref U)) := (plays R _ p B.booth).passive (fits_of_green u)
  ((W).atIso (loc R B u)).symm ≪≫ asIso ((π).app _)

omit [LinearOrder I] in
@[reassoc]
theorem glass_in (u : U.Green) :
    ((W).atIso (loc R B u)).hom ≫ (glass R c p n B u).hom = (π).app _ := by
  exact Iso.hom_inv_id_assoc _ _

omit [LinearOrder I] in
theorem glass_naturality (u : U.Green) (v : V.Green)
    (f : inlet R c n B u ⟶ inlet R c n B v) (g)
    (h : (reps _).map f ≫ (glass R c p n B v).hom = (glass R c p n B u).hom ≫ g) :
    (R.read _ _).map f ≫ ((R.applyReps _ _).inv.app _ ≫ (Q).map (glass R c p n B v).hom) =
    ((R.applyReps _ _).inv.app _ ≫ (Q).map (glass R c p n B u).hom) ≫ (Q).map g := by
  rw [NatTrans.naturality_assoc,Category.assoc]
  congr 1
  exact (Functor.map_comp ..).symm.trans ((congrArg (Q).map h).trans (Functor.map_comp ..))

end

local notation "Q" => poolTest R c n B.booth
local notation "W" => R.framem (c.val ^ n)

abbrev panel (_ : Refinement R z c p) (n : ℕ) (B : AxBlock (Axis z) I)
    (σ' : SeatMode p) := (plate R c p n B.booth σ').E

def focus (u : U.Green) :
    (bill R c n).obj ((stock M).raw (old R B u)) ≅
      (panel M n B σ).V.obj (hang R.ref U) :=
  ObjectProperty.isoMk _ (((R.applyReps _ _).app (inlet R c n B u)).symm ≪≫
    (Q).mapIso (glass R c p n B u))

@[reassoc]
theorem focus_map (u : U.Green) (v : V.Green) (l : U ≤ V) :
    (bill R c n).map ((stock M).rawMap (old R B u) (old R B v) (Twist.inflate_mono _ _ l)) ≫
      (focus M σ n B v).hom =
    (focus M σ n B u).hom ≫ (panel M n B σ).inc (hmono R l) := by
  apply Tray.fold.map_injective
  refine glass_naturality R c p n B u v
    ((W).hereMap _ _ (Twist.inflate_mono _ _ (Twist.inflate_mono _ _ l)))
    ((film R c p n B.booth).map (homOfLE (hmono R l))) ?_
  apply (cancel_epi ((W).atIso (loc R B u)).hom).mp
  rw [← Category.assoc,← ScalarCore.atMono _ _ (loc R B v) (hmono R l),Category.assoc,glass_in,glass_in_assoc]
  exact (filmπ R c p n B.booth).naturality _

def color (u : U.Green) :
    End ((stock M).raw (old R B u)) →* End ((panel M n B σ).V.obj (hang R.ref U)) :=
  (focus M σ n B u).conj.toMonoidHom.comp ((bill R c n).mapEnd _)

local notation "F" => panel M n B σ

private theorem color_eq (u : U.Green) (a : End ((stock M).raw (old R B u))) (f : End (inlet R c n B u))
    (h : (pick R c n).map a.coeHom = f.coeHom.raw)
    (g) (k : (reps _).map f.coeHom ≫ (glass R c p n B u).hom = (glass R c p n B u).hom ≫ g)
    (t : End ((panel M n B σ).V.obj (hang R.ref U))) (s : (Q).map g = Tray.fold.map t.coeHom) :
    (color M σ n B u a).coeHom = t.coeHom := by
  change (focus M σ n B u).inv ≫ _ = _
  rw [Iso.inv_comp_eq]
  apply Tray.fold.map_injective
  rw [Tray.fold.map_comp,Tray.fold.map_comp,← s]
  change (R.evalMod _).map ((pick R c n).map a.coeHom) ≫ _ = _
  rw [h]
  exact glass_naturality R c p n B u u f.coeHom g k

variable (d : D.Green) (u : U.Green) (h : Tight D U)

local notation "tight" => h.inflate R.ref B.k
local notation "spotty" => spot M σ (fresh R B d) (old R B u) tight

private theorem color_on (i) (a : (tight).time (B.k i) ≠ 0) :
    imageSubobject (color M σ n B u (spotty (B.k i))).coeHom = (F).window (hang R.ref U) i (h.time i) := by
  have s : Sees R.ref B _ _ (hang R.ref U) _ := ⟨big_booth B rfl,h.key_inflate σ c R.ref B.k i⟩
  have w := lightSpot σ c (fresh R B d) (old R B u) tight (B.k i)
  have t : Ticket (shapeZ (hang R.ref U)) i (h.time i) (D.width i) := (s.on w).lit
  refine Eq.trans ?_ ((F).projector_image t)
  congr 1
  refine color_eq M σ n B u _ (s.gleamHere R n w)
    ((spot_on _ σ _ _ _ _ a n).trans (shine_eq R n w s)) (spark R n B.booth (s.on w)).coeHom ?_
    ((F).projector t) ((plate R c p n B.booth σ).flash_eval (s.on w).passive t)
  apply (cancel_epi ((W).atIso (loc R B u)).hom).mp
  rw [← Category.assoc]
  erw [← emit_rule _ (glow R n B.booth (s.on w)),Category.assoc,glass_in,glass_in_assoc]
  exact glow_π R n B.booth (s.on w)

private theorem color_off (i) (a : (tight).time i = 0) :
    imageSubobject (color M σ n B u (spotty i)).coeHom = ⊤ := by
  rw [spot_off _ σ _ _ _ _ a,map_one,Subobject.image_eq_top_iff]
  exact inferInstanceAs (Epi (𝟙 _))

theorem image_color (i) :
    imageSubobject (color M σ n B u (spotty (B.k i))).coeHom = (F).window (hang R.ref U) i (h.time i) := by
  by_cases a : (tight).time (B.k i) = 0
  · have e : h.time i = 0 := by
      rw [← a]; apply Subtype.ext; simp [Tight.time_val,zoom]
    rw [color_off M σ n B d u h _ a,e,Screen.window_zero]
  exact color_on M σ n B d u h _ a

theorem image_color_total :
    imageSubobject (color M σ n B u (stitch M σ (fresh R B d) (old R B u) tight)).coeHom =
      (F).K (hang R.ref U) (gap h.le) := by
  rw [Screen.K_pure _ _ h.pure,Screen.windows]
  apply eq_of_forall_le_iff
  intro Y
  rw [Gang.le_image, Finset.le_inf_iff]
  constructor
  · intro k i _
    change _ ≤ (F).window _ _ (h.time i)
    rw [← image_color M σ n B d u h]
    exact k _
  · intro k i
    by_cases a : i ∈ Set.range B.k
    · obtain ⟨j,rfl⟩ := a
      rw [image_color M σ n B d u h]
      exact k j (by simp)
    · rw [color_off M σ n B d u h]
      · exact le_top
      exact (tight).idle (r := R.ref) (fun z => a (Twist.live_inflate_subset _ _ _ z)) (fun z => a (Twist.live_inflate_subset _ _ _ z))

theorem image_stitch :
    imageSubobject ((bill R c n).map (stitch M σ (fresh R B d) (old R B u) tight).coeHom ≫
        (focus M σ n B u).hom) = (F).K (hang R.ref U) (gap h.le) :=
  (Subobject.image_comp_epi (focus M σ n B u).inv _).symm.trans
    (image_color_total M σ n B d u h)

section Gap
variable (j : D ≤ zoom p U) (k : D ≤ zoom p V)

omit [LinearOrder I] in
theorem shape_gap : shape U - shape (gap j).val = shape D := by
  rw [gap_val,map_sub,shape_zoom,sub_sub_cancel]

omit [LinearOrder I] in
theorem fits_gap (r) (d : D.Green) :
    Fits (shapeZ (hang r U) - shape (gap j).val) := by
  rw [shapeZ_hang,shape_gap]; exact fits_of_green d

theorem push_gap (l : U ≤ V) :
    ((F).K (hang R.ref U) (gap j)).push ((F).inc (hmono R l)) =
      (F).K (hang R.ref V) (gap k) := by
  rw [Screen.push_K _ _ ⟨V-U,sub_nonneg.mpr l⟩ (by simp)]
  congr 1
  apply Subtype.ext
  change zoom p (V-U) + (zoom p U - D) = zoom p V - D
  rw [map_sub]
  abel

theorem le_gap (i : E ≤ zoom p U) (h : D ≤ E) :
    (F).K (hang R.ref U) (gap j) ≤ (F).K (hang R.ref U) (gap i) :=
  (F).K_anti (show (zoom p U - E ≤ zoom p U - D) from sub_le_sub_left h _)

end Gap

attribute [-instance] hasImage_comp_iso in
theorem image_stitch_up (v : V.Green) (l : U ≤ V) (k : D ≤ zoom p V) :
    imageSubobject ((bill R c n).map
      ((stitch M σ (fresh R B d) (old R B u) tight).coeHom ≫
        (stock M).rawMap _ (old R B v) (Twist.inflate_mono _ _ l)) ≫
        (focus M σ n B v).hom) = (F).K (hang R.ref V) (gap k) := by
  rw [Functor.map_comp,Category.assoc,focus_map M σ n B u v l,← Category.assoc,
    Subobject.image_comp,image_stitch M σ n B d u h]
  exact push_gap M σ n B _ _ l

end BSD.P3.Track

end OAI.NumberTheory.BirchSwinnertonDyer
