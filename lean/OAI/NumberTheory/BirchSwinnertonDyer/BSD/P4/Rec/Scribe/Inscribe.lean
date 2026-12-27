module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Scribe.Imprint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Reeds
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import Mathlib.Algebra.Category.Grp.Ulift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Screen
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Chase

/-!
# Installing singleton descent

The leaf has the readings required by `Tint`:
a bud at a Flush contact gives finite discrepancy read zero,
and Betti discrepancy read the indicated dye input.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Rec.Scribe
open _root_.CategoryTheory CategoryTheory Limits Category Shore Rect SharedCat _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex

section

attribute [local instance] Abelian.hasFiniteBiproducts

private lemma mapThrough {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
    {ι : Type} [Finite ι] (F : C ⥤ D) [F.Additive] {X Y : ι → C} (f : ∀ v, X v ⟶ Y v)
    {W Z : D} (x : W ⟶ Z) (y : Z ⟶ F.obj (⨁ X))
    (h : ∀ v, x ≫ y ≫ F.map (biproduct.π X v ≫ f v) = 0) :
    x ≫ y ≫ F.map (biproduct.map f) = 0 := by
  rw [← cancel_mono (F.mapBiproduct Y).hom, Functor.mapBiproduct_hom, zero_comp]
  apply biproduct.hom_ext
  intro v
  erw [zero_comp, assoc, biproduct.lift_π, assoc, assoc, ← F.map_comp, biproduct.map_π]
  exact h v

end

variable (B : Basin) {C : Type*} [Category.{1} C] [Abelian C]
  (E : Air B.R ⥤ C) [E.Additive]
  {p : Site} {Y : Primary} (y : p.Admits Y)

local notation "J" => Air.lee E
local notation "J₀" => glaze (Air.lee E)

abbrev bowShore (B : Basin) (p : Site) (Y : Primary) :=
  (B.buoy Y B.bow).toShore.restrict p.S

abbrev bowLane (p : Site) (Y : Primary) : bowShore B p Y ⟶ (B.lane Y 1).restrict _ :=
  (B.fits_draw Y).strict_in.restrict

lemma holds_bowLane (p : Site) (Y : Primary) (a : p.S → ℝ) :
    Holds (bowLane B p Y) a a :=
  fun _ => (B.fits_draw Y).carry_allows (by simp)

lemma step_under :
    (B.capeStep p.guard y.good).under =
      (B.cArr Y B.bow_cell rfl).carry :=
  B.pond_arr_fixed Y B.bow_cell rfl

open Rope

lemma capeGive :
    B.capeGive p.guard y.good = bowLane B p Y := by
  apply Restrict.ext
  rw [Basin.capeGive, Restrict.comp_under, step_under B y]
  exact (Calm.comp_carry _ (B.give D₀ Y first)).symm

lemma pitch_v (p : Site) (s : Soundings) (i) (v : p.S) :
    levels p.S (s.pin p.S i) v = s.β v i := by
  rw [levels, Soundings.pin_finite, Soundings.depth_mem _ v.property, neg_neg]

variable {m : Marking Y} (t : B.Touch m)

/-- Lane Betti input carried to the marked extension. -/
abbrev dot : B.taper ⟶ (banks (B.lane m.E)).term 1 :=
  (B.dab t ≫ (fog B.R).map (B.laneCoeff m.ι 1).betti) ≫
    ((banks (B.lane m.E)).sum 1).inr

lemma potent_dot : (dot B t).Potent :=
  ((B.potent_dab t).comp (whole_fog _).potent).comp
    ((B.song m.E).motif.weather.banks.easy.sum.inr.potent 1)

abbrev outline :=
  t.b ≫ (fog B.R).map (B.cCoeff m.ι B.bow).carry.betti

private lemma dab_aux {G H : Type*} [Category G] [Category H] (F : G ⥤ H)
    {A B C D : G} {f : A ⟶ B} {g : A ⟶ C} {i : B ⟶ D} {j : C ⟶ D}
    (e : f ≫ i = g ≫ j) {K : H} (b : K ⟶ F.obj A) :
    (b ≫ F.map f) ≫ F.map i = (b ≫ F.map g) ≫ F.map j := by
  rw [assoc, assoc, ← F.map_comp, ← F.map_comp, e]

lemma dab_square :
    B.dab t ≫ (fog B.R).map (B.laneCoeff m.ι 1).betti =
      outline B t ≫ (fog B.R).map (B.draw m.E).carry.betti :=
  dab_aux (Calm.carry B.R ⋙ Shore.betti B.R ⋙ fog B.R) (B.draw_coeff m.ι) t.b

lemma dot_eq :
    dot B t = (outline B t ≫ (fog B.R).map (B.draw m.E).carry.betti) ≫
      ((banks (B.lane m.E)).sum 1).inr :=
  congrArg (· ≫ _) (dab_square B t)

private lemma markThrough {G H : Type*} [Category G] [Category H] (F : G ⥤ H) {A B C D E : G}
    (a : A ⟶ B) (i : B ⟶ C) (b : B ⟶ D) (j : D ⟶ E) (q : F.obj C ⟶ F.obj E)
    (h : F.map i ≫ q = F.map b ≫ F.map j) :
    F.map (a ≫ i) ≫ q = F.map ((a ≫ b) ≫ j) := by
  rw [F.map_comp, assoc, h, F.map_comp, F.map_comp, assoc]

variable (e : p.Admits m.E)

lemma dot_change :
    (J₀).map (B.fleck t) ≫ (brassChange J (changeCargo B y e m.ι)).f 1 =
      (J₀).map (dot B t) :=
  markThrough J₀ (B.dab t) ((banks (B.lane Y)).sum 1).inr
    ((fog B.R).map (B.laneCoeff m.ι 1).betti) ((banks (B.lane m.E)).sum 1).inr
    _
    (Slots.inr_dia (brassSlots J (cargo B y)) (brassSlots J (cargo B e))
      (fun n => (brass J p.S).map ((changeCargo B y e m.ι).f n)) 1)

variable {s : Soundings}

/-- The contact gives a meromorphic lift, ready for compressed descent. -/
lemma tint_dot (flush : B.Flush s p.S t) :
    Tint B E e (A := B.taper) s (B.leaf E m e) (B.bud E e t) (dot B t) where
  betti := (stamp B J p.guard e.good (f := bowLane B p m.E) (capeGive B e)
      (outline B t)
      (B.bud E e t ≫ (B.bundle E e).i.f 1 - (B.leaf E m e).lB)
      (B.bud_contact E e t)).trans (congrArg (J₀).map (dot_eq B t).symm)
  finite := flake B J p.guard e.good (f := bowLane B p m.E) (capeGive B e)
    (s.pin p.S) (holds_bowLane B p m.E _)
    _
    (mapThrough Pro.const
      (fun v : p.S => (B.rimReel E m.E (B.cape 0) v).headπ (levels p.S (s.pin p.S 1) v)) _ _
      (fun v => B.bud_head E e t v _ (by rw [pitch_v]; exact flush v v.property)))
  res := B.bud_k E e t

variable (u : p.Admits .unit)

lemma above_bud :
    (B.leaf E m e).Above (B.bundleMap E e u m.π)
      (B.bud E e t ≫ (B.bundleMap E e u m.π).X.f 1) := by
  rw [B.bud_unit]
  exact B.leaf_above E m e u

include u in
lemma exists_mark :
    ∃ i, i ≫ homologyMap (B.bundleMap E y e m.ι).map 1 = (B.leaf E m e).cl := by
  obtain ⟨t,_⟩ := B.exists_flush (Classical.arbitrary _) p.S m
  obtain ⟨r⟩ := B.reed_exists E y e u t
  exact ⟨_,r.cl_map (B.reed_ses E y m e u)⟩

open Filter

lemma eventually_permit (a : p.Admits Y) : ∀ᶠ s in atTop, Permit B p Y s := by
  filter_upwards [B.eventually_brisk Y, Soundings.eventually_ge_const (fun _ => 1)]
    with s b h
  exact ⟨a,b,p.guard,a.good,h⟩

lemma coarsen (p : Site) {r : Soundings} (k : s ≤ r) :
    Coarsen p.S (r.pin p.S) (s.pin p.S) := by
  intro i v
  rw [pitch_v, pitch_v]
  exact k ..

variable {B E e u} (w : B.Patina E p B.song)
  (d : Permit B p Y s)

local notation "T₀" => B.bundle E d.admit

variable {t}

include u in
/-- The leaf-compatible marking passes through all cutoffs. -/
lemma writes_dye (flush : B.Flush s p.S t)
    (i : (J₀).obj B.taper ⟶ (T₀).cone.homology 1)
    (neg : i ≫ homologyMap (B.bundleMap E d.admit e m.ι).map 1 = (B.leaf E m e).cl) :
    Writes (P := d.bout.vert) J₀ (d.bout.dye t)
      (i ≫ homologyMap (printMap w d) 1) := by
  obtain ⟨r,k,a,b,c⟩ := ((eventually_ge_atTop s).and
    ((eventually_permit B d.admit).and ((eventually_permit B e).and
      (eventually_permit B u)))).exists
  exact Tint.writes w a b d (coarsen p k) c m.designated i neg
    (above_bud B E t e u) (tint_dot B E t e flush) (B.fleck t) (dot_change B E d.admit t e)

include u in
lemma writes_paint (i : (J₀).obj B.taper ⟶ (T₀).cone.homology 1)
    (neg : i ≫ homologyMap (B.bundleMap E d.admit e m.ι).map 1 = (B.leaf E m e).cl) :
    Writes (P := d.bout.vert) J₀ (d.bout.paint m)
      (i ≫ homologyMap (printMap w d) 1) :=
  writes_dye (u := u) w d (B.exists_flush s p.S m).choose_spec i neg

include w in
lemma canonic (e : p.Admits m.E) (u : p.Admits .unit)
    (inj : ∀ Z, Function.Injective ((J₀).map (X := B.taper) (Y := Z))) :
    d.bout.Canonical m := by
  obtain ⟨i,h⟩ := exists_mark B E d.admit e u
  have hp := writes_paint (u := u) w d i h
  exact ⟨hp.closed inj, fun t hf =>
    hp.unique ((B.song Y).motif.pad d.bout.stable) inj (writes_dye (u := u) w d hf i h)⟩

variable (B E)

theorem compares (y : p.Admits Y)
    {s : Soundings} (h : B.Bout Y s p.S) :
    ∃ f : (B.bundle E y).cone ⟶ ink h.vert J₀,
      (∀ i : ℤ, 0 < i → QuasiIsoAt f i) ∧
      ∀ (m : Marking Y) (e : p.Admits m.E) (_u : p.Admits .unit),
        ∃ x, x ≫ homologyMap (B.bundleMap E y e m.ι).map 1 = (B.leaf E m e).cl ∧
          Writes (P := h.vert) J₀ (h.paint m) (x ≫ homologyMap f 1) := by
  obtain ⟨w⟩ := B.has_patina E p
  have d : Permit B p Y s := ⟨y,h⟩
  refine ⟨printMap w d, qi_printMap w d, ?_⟩
  intro m e u
  obtain ⟨i,neg⟩ := exists_mark B E y e u
  exact ⟨i,neg,writes_paint (u := u) w d i neg⟩

end BSD.P4.Rec.Scribe

namespace BSD.P4.Rec.Scribe
open _root_.CategoryTheory CategoryTheory Limits Shore Rect SharedCat

section

variable {G : Type*} [Category.{0} G] [Preadditive G]

lemma lens_inj (X Y : G) : Function.Injective
    ((preadditiveCoyoneda.obj (.op X) ⋙ AddCommGrpCat.uliftFunctor.{1,0}).map
      (X := X) (Y := Y)) := by
  intro f g h
  have h' : (preadditiveCoyoneda.obj (.op X)).map f =
    (preadditiveCoyoneda.obj (.op X)).map g :=
      (AddCommGrpCat.uliftFunctor.{1,0}).map_injective h
  have e : 𝟙 X ≫ f = 𝟙 X ≫ g :=
    ConcreteCategory.congr_hom h' (𝟙 X)
  simpa only [Category.id_comp] using e

end

/-- Evaluation to reflect arrow equalities. -/
abbrev pane (B : Basin) : Air B.R ⥤ AddCommGrpCat.{1} :=
  preadditiveCoyoneda.obj (.op ((Air.up _).obj B.taper)) ⋙ AddCommGrpCat.uliftFunctor

lemma glazed {R : P2.Realization} {D : Type*} [Category.{1} D] [Abelian D]
    (E : Air R ⥤ D) (X Y : Fog R)
    (h : Function.Injective (E.map (X := (Air.up _).obj X) (Y := (Air.up _).obj Y))) :
    Function.Injective ((glaze (Air.lee E)).map (X := X) (Y := Y)) :=
  fun _ _ e => (Air.up R).map_injective (h (PIP.const.map_injective e))

lemma pane_inj (B : Basin) (Z) :
    Function.Injective ((glaze (Air.lee (pane B))).map (X := B.taper) (Y := Z)) :=
  glazed (pane B) B.taper Z (lens_inj _ _)

variable {B : Basin} {Y : Primary} {s : Soundings} {m : Marking Y}

theorem canonical_paint {S : Finset Nat.Primes} (h : B.Bout Y s S)
    (e : Entry S m.E) (u : Entry S .unit) : h.Canonical m := by
  classical
  let p : Site := ⟨S,h.guard,{Y,m.E,.unit}⟩
  obtain ⟨w⟩ := B.has_patina (pane B) p
  have d : Permit B p Y s := ⟨⟨by simp [p],h.entry⟩,h⟩
  exact canonic w d ⟨by simp [p],e⟩ ⟨by simp [p],u⟩ (pane_inj B)

variable {p : Site} (b : Permit B p m.E s) {t : B.Touch m}

/-! ### Receipt for the differential in marked extension -/

lemma dot_compact (flush : B.Flush s p.S t) :
    (dot B t ≫ b.bout.vert.dB 1) ≫ (b.bout.vert.seg 2).fst ≫
        b.bout.vert.inc b.bout.vert.start 2 =
      dot B t ≫ b.bout.vert.dB 1 := by
  obtain ⟨w⟩ := B.has_patina (pane B) p
  exact Tint.compact w b (tint_dot B (pane B) t b.admit flush) (pane_inj B)

lemma potent_dot_lift :
    ((dot B t ≫ b.bout.vert.dB 1) ≫ (b.bout.vert.seg 2).fst).Potent := by
  have outlay := (B.song m.E).motif.outlay b.bout.stable
  exact ((potent_dot B t).comp (outlay.int_dB 1).potent).comp (outlay.seg_term.fst.potent 2)

open Filter

private lemma recap {G : Type*} [Category G] {A B C D E : G}
    {a : A ⟶ B} {b : B ⟶ C} {c : C ⟶ D} {d : D ⟶ E} {e : E ⟶ D}
    (h : ((a ≫ b) ≫ c) ≫ d ≫ e = (a ≫ b) ≫ c) :
    (((a ≫ b) ≫ c) ≫ d) ≫ e = a ≫ b ≫ c :=
  (Category.assoc ..).trans (h.trans (Category.assoc ..))

theorem exists_receipt {S : Finset Nat.Primes}
    (g : Guarded S) (h : Entry S m.E) :
    ∀ᶠ s : Soundings in atTop, ∀ t : B.Touch m, B.Flush s S t →
      ∃ (u : ℝ) (z : B.taper ⟶ (waves (B.lane m.E) u (s.pin S)).term 2),
        z.Potent ∧ z ≫ inc _ u (s.pin S) 2 =
          (B.dab t ≫ (fog B.R).map (B.laneCoeff m.ι 1).betti) ≫
            ((banks (B.lane m.E)).sum 1).inr ≫ dB (B.pair m.E).blocks 1 := by
  let p : Site := ⟨S,g,{m.E}⟩
  have e : p.Admits m.E := ⟨by simp [p],h⟩
  apply (eventually_permit B e).mono
  intro s b t flush
  exact ⟨_,_, potent_dot_lift b, recap (dot_compact b flush)⟩

end BSD.P4.Rec.Scribe

end OAI.NumberTheory.BirchSwinnertonDyer
