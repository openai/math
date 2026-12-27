module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Depth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Lengths
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Tags
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Budget

/-!
# Rational Laurent slots and depth
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable

open _root_.CategoryTheory CategoryTheory Limits SharedCat Stars

open Common P4 Raw Formal _root_.HomologicalComplex HomologicalComplex
open scoped Formal.Lengths

variable {C : Context} {S : Finset Nat.Primes}
variable (D : Sheet C) (M : FRep (GalS ℚ S))

open BirchSwinnertonDyer.CategoryTheory.Subobject (MapsTo)
namespace Push

abbrev hub (C : Context) (S : Finset Nat.Primes) :=
  (Node.glob S).base C.model.axes
abbrev Sky (C : Context) (S : Finset Nat.Primes) :=
  Subtype (hub C S).Valid

abbrev X (a : Sky C S) := D.wide a.val M.ab

variable (v : Place ℚ)

abbrev band (a : Sky C S) := (X D M a).band v

abbrev loc := (rational S).L M v

lemma broaden : (hub C S).Valid ≤ (Node.laur v).Ok C.model.axes :=
  fun _ h => ⟨h.1, fun i => Node.Hue.mono (h.2 i) (Node.toLaur S v)⟩

abbrev up (a : Sky C S) : Wheel C (.laur v) :=
  ⟨_, broaden v _ a.property⟩

abbrev budget : Budget G := (rational.has_budget M v).choose

/-- Actual slot, restricted even at long stars. -/
abbrev actual : Sky C S ⥤ Curr C :=
  (restrict (broaden v)).obj ((loc M v).system D)

lemma actual_map {a b : Sky C S} (f : a ⟶ b) :
    (actual D M v).map f =
      (move (a := up v a) (b := up v b) (le_refl D) le_rfl (leOfHom f)).app M.ab ≫
      D.act (up v b)
        ((Route.refl (loc M v)).turn b.val.face a.val.root b.val.root) :=
  (loc M v).system_map rfl D _ _ (homOfLE f.le)

lemma actual_same {a b : Sky C S} (f : a ⟶ b)
    (r : a.val.root = b.val.root) :
    (actual D M v).map f = ((D.shift D a.val b.val M.ab).localMap v).mapL :=
  ((loc M v).system_map_root rfl D (up v a) (up v b) (homOfLE f.le) r).trans
    (move_app ..)

/-- Flags at any stars in the sky. -/
abbrev slots (c : Child) : Sky C S ⥤ PIP C :=
  (restrict (broaden v)).obj ((loc M v).systemC c D) ⋙ Pro.const

abbrev kb : slots D M v .k ⟶ slots D M v .b :=
  Functor.whiskerRight ((restrict (broaden v)).map ((loc M v).systemTag D).kb) Pro.const

abbrev β : slots D M v .b ⟶ actual D M v ⋙ guests C :=
  Functor.whiskerRight ((restrict (broaden v)).map ((loc M v).systemTag D).ba) Pro.const

abbrev localTag (a : Sky C S) := D.tag (up v a) M.ab

lemma kb_app (a : Sky C S) :
    (kb D M v).app a = Pro.const.map (localTag D M v a).kb := by
  refine congrArg Pro.const.map ?_
  have h := ((loc M v).split_ι_relates D (up v a)).kb.symm
  change 𝟙 _ ≫ (localTag D M v a).kb = _ ≫ 𝟙 _ at h
  erw [Category.id_comp, Category.comp_id] at h
  exact h.symm

lemma β_app (a : Sky C S) :
    (β D M v).app a = Pro.const.map (localTag D M v a).ba := by
  refine congrArg Pro.const.map ?_
  have h := ((loc M v).split_ι_relates D (up v a)).ba
  change 𝟙 _ ≫ _ = _ ≫ (incl C).map (𝟙 _) at h
  erw [Category.id_comp, (incl C).map_id, Category.comp_id] at h
  exact h.symm

instance (a : Sky C S) : Mono ((kb D M v).app a) := by
  rw [kb_app]
  exact inferInstanceAs (Mono (Pro.const.map (localTag D M v a).kb))
instance (a : Sky C S) : Mono ((β D M v).app a) := by
  rw [β_app]
  exact inferInstanceAs (Mono (Pro.const.map (localTag D M v a).ba))

lemma existsJetLift (a : Sky C S) (d : ℝ) :
    Feeds (localTag D M v a).ba ((incl C).map ((band D M v a).jetι d)) :=
  (((desk C).per (X D M a)).laur_b _ _).mpr ⟨d, 𝟙 _, Category.id_comp _⟩

def lift (a : Sky C S) (d : ℝ) :=
  (existsJetLift D M v a d).choose

def jet (a : Sky C S) (d : ℝ) :
    (guests C).obj ((band D M v a).J d) ⟶ (slots D M v .b).obj a :=
  Pro.const.map (lift D M v a d)

@[reassoc]
lemma jet_β (a : Sky C S) (d : ℝ) :
    jet D M v a d ≫ (β D M v).app a = (guests C).map ((band D M v a).jetι d) := by
  rw [β_app]
  exact (Pro.const.map_comp _ _).symm.trans
    (congrArg Pro.const.map (existsJetLift D M v a d).choose_spec)

instance (a : Sky C S) (d : ℝ) : Mono (jet D M v a d) :=
  @mono_of_mono_fac _ _ _ _ _ _ _ _
    (inferInstanceAs (Mono ((guests C).map ((band D M v a).jetι d)))) (jet_β ..)

/-- ∞ slot is the depth kernel; real slots the ordinary jets. -/
def J (a : Sky C S) (d : WithTop ℝ) : Subobject ((slots D M v .b).obj a) :=
  WithTop.recTopCoe (Subobject.mk ((kb D M v).app a))
    (fun d => Subobject.mk (jet D M v a d)) d

open Subobject in
lemma maps_iff {A : Type*} [Category* A] [Abelian A] {X Y S T : A} {f : X ⟶ Y}
    {i : S ⟶ X} {j : T ⟶ Y} [Mono i] [Mono j] :
    MapsTo f (mk i) (mk j) ↔ Feeds j (i ≫ f) := by
  rw [← imageSubobject_mono i, MapsTo, ← image_comp, image_le_iff, mk_factors_iff]
  rfl

lemma roof ⦃a b : Sky C S⦄ (f : a ⟶ b) :
    MapsTo ((slots D M v .b).map f) (J D M v a ⊤) (J D M v b ⊤) :=
  maps_iff.mpr ⟨_, (kb D M v).naturality f⟩

lemma lift_cover {a b : Sky C S} (f : a ⟶ b) {d t : ℝ}
    (g : (band D M v a).J d ⟶ (band D M v b).J t)
    (e : g ≫ (band D M v b).jetι t =
      (band D M v a).jetι d ≫ (actual D M v).map f) :
    (guests C).map g ≫ jet D M v b t =
      jet D M v a d ≫ (slots D M v .b).map f := by
  apply (cancel_mono ((β D M v).app b)).mp
  rw [Category.assoc, jet_β, Category.assoc, (β D M v).naturality, jet_β_assoc]
  exact ((guests C).map_comp _ _).symm.trans
    ((congrArg (guests C).map e).trans ((guests C).map_comp ..))

open Subobject in
lemma cover {a b : Sky C S} (f : a ⟶ b) {d t : ℝ}
    (h : (budget M v).Covers a.val b.val d t) :
    MapsTo ((slots D M v .b).map f) (J D M v a d) (J D M v b t) := by
  have h' : MapsTo ((actual D M v).map f)
      (imageSubobject ((band D M v a).jetι d))
      (imageSubobject ((band D M v b).jetι t)) := by
    erw [actual_map]
    exact mapsTo_iff_le_pull.mpr
      ((rational.has_budget M v).choose_spec D (a := up v a) (b := up v b) f.le h)
  erw [MapsTo, ← image_comp, imageSubobject_mono ((band D M v b).jetι t),
    image_le_iff, mk_factors_iff] at h'
  obtain ⟨g,e⟩ := h'
  exact maps_iff.mpr ⟨_, lift_cover D M v f g e⟩

lemma real_ge_k (a : Sky C S) (d : ℝ) : J D M v a ⊤ ≤ J D M v a d := by
  obtain ⟨g,e⟩ := (((desk C).per (X D M a)).laur_k v (localTag D M v a).ka).mp
    ⟨𝟙 _, Category.id_comp _⟩ d
  refine Subobject.mk_le_mk_of_comm (Pro.const.map g) ?_
  apply (cancel_mono ((β D M v).app a)).mp
  rw [Category.assoc, jet_β, kb_app, β_app]
  exact (Pro.const.map_comp g _).symm.trans
    ((congrArg Pro.const.map e).trans (Pro.const.map_comp ..))

def tide : Depth (hub C S).Valid (PIP C) where
  L := slots D M v .b
  J := J D M v
  roof := roof D M v
  same {a b} f d e := by
    induction d with
    | top => exact roof D M v f
    | coe d => exact cover D M v f ⟨fun _ => le_rfl, fun ne => (ne e).elim⟩
  anti a d t h := by
    induction t with
    | top =>
      induction d with
      | top => exact le_rfl
      | coe d => exact real_ge_k D M v a d
    | coe t =>
      induction d with
      | top => exact ((WithTop.coe_lt_top t).not_ge h).elim
      | coe d =>
        rw [← Subobject.MapsTo.id_iff, ← (slots D M v .b).map_id]
        exact cover D M v _ ⟨fun _ => WithTop.coe_le_coe.mp h, fun ne => (ne rfl).elim⟩

def jetIso (a : Sky C S) (d : ℝ) :
    (guests C).obj ((band D M v a).J d) ≅ (tide D M v).J a d :=
  (Subobject.underlyingIso (jet D M v a d)).symm

@[reassoc]
lemma jetIso_arrow (a : Sky C S) (d : ℝ) :
    (jetIso D M v a d).hom ≫ ((tide D M v).J a d).arrow = jet D M v a d :=
  Subobject.underlyingIso_arrow (jet D M v a d)

def roofIso (a : Sky C S) :
    (slots D M v .k).obj a ≅ (tide D M v).J a ⊤ :=
  (Subobject.underlyingIso ((kb D M v).app a)).symm

@[reassoc]
lemma roofIso_arrow (a : Sky C S) :
    (roofIso D M v a).hom ≫ ((tide D M v).J a ⊤).arrow = (kb D M v).app a :=
  Subobject.underlyingIso_arrow ((kb D M v).app a)

end Push
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable
