module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Vessel

/-!
Motion and inner ambiguity.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ambient

open CategoryTheory
open Sites

open Function
variable {k l : Type} [Field k] [Field l]
variable {G H : Type} [Group G] [Group H]
variable {C : Type 2} [Category.{1} C]

/-- Motion accounts for all endomorphisms, uniquely. -/
class AllMoves (F : Frame k G) : Prop where
  bijective (sep : Bool) : Bijective (F.objectAction sep)

variable {F : Frame k G} {F' : Frame l H}
variable {p : F.site.Sh ⥤ C} {q : F'.site.Sh ⥤ C}
variable {s t : Bool}

/-- Compatibility with motion. -/
def Carries (y : leg p s ≅ leg q t) (φ : G ≃* H) : Prop :=
  ∀ g, action p s g ≫ y.hom = y.hom ≫ action q t (φ g)

variable [p.IsEquivalence] [q.IsEquivalence] [AllMoves F] [AllMoves F']

lemma action_bijective : Bijective (action p s) :=
  Bijective.comp (f := F.objectAction s) (g := fun f => p.map f) (show Bijective (fun f : End _ => p.map f) from
    ⟨p.map_injective,p.map_surjective⟩) (AllMoves.bijective s)

/-- The motion reading of a leg comparison. -/
def motion (y : leg p s ≅ leg q t) : G ≃* H :=
  (MulEquiv.ofBijective _ action_bijective).trans <|
    y.conj.trans (MulEquiv.ofBijective _ action_bijective).symm

lemma carries_motion (y : leg p s ≅ leg q t) : Carries y (motion y) := by
  intro g
  rw [← cancel_epi y.inv, y.inv_hom_id_assoc]
  exact ((MulEquiv.ofBijective _ action_bijective).apply_symm_apply
    (y.conj (action p s g))).symm

lemma carries_iff (y : leg p s ≅ leg q t) (φ : G ≃* H) :
    Carries y φ ↔ motion y = φ := by
  refine ⟨fun h => MulEquiv.ext (fun g => action_bijective.1
    ((cancel_epi y.hom).1 ((carries_motion y g).symm.trans (h g)))),?_⟩
  rintro rfl
  exact carries_motion _

/-- Any two leg identifications differ by unique motion, with resulting
inner change on groups. -/
lemma ambiguity (y y' : leg p s ≅ leg q t) :
    ∃! h : H, y.hom ≫ action q t h = y'.hom ∧
      ∀ g, motion y' g = h * motion y g * h⁻¹ := by
  obtain ⟨h,e⟩ := action_bijective.2 (y.inv ≫ y'.hom)
  have e' : y.hom ≫ action q t h = y'.hom := by rw [e,y.hom_inv_id_assoc]
  refine ⟨h, ⟨e',fun g => ?_⟩, fun k hk => action_bijective.1
    ((cancel_epi y.hom).1 (hk.1.trans e'.symm))⟩
  rw [← mul_left_inj h, mul_assoc, inv_mul_cancel,mul_one]
  apply (action_bijective (p := q) (s := t)).1
  rw [map_mul,map_mul]
  change action q t h ≫ action q t (motion y' g) = action q t (motion y g) ≫ action q t h
  rw [← cancel_epi y.hom,
    ← Category.assoc,e', ← carries_motion y' g,
    ← Category.assoc y.hom, ← carries_motion y g, Category.assoc,e']

lemma motion_quotient {y : leg p false ≅ leg q false} {v : leg p true ≅ leg q true}
    (h : quotient p ≫ v.hom = y.hom ≫ quotient q) :
    motion v = motion y := by
  apply (carries_iff v _).mp
  intro g
  rw [← cancel_epi (quotient p), ← Category.assoc, ← action_quotient,Category.assoc,
      h, ← Category.assoc, carries_motion y g, Category.assoc, action_quotient,
      ← Category.assoc (quotient p), h, Category.assoc]

omit [q.IsEquivalence] [AllMoves F] [AllMoves F'] in
lemma ambiguity_quotient {y y' : leg p false ≅ leg q false} {v v' : leg p true ≅ leg q true}
    (e : quotient p ≫ v.hom = y.hom ≫ quotient q)
    (e' : quotient p ≫ v'.hom = y'.hom ≫ quotient q) (h : H)
    (eq : y.hom ≫ action q false h = y'.hom) : v.hom ≫ action q true h = v'.hom := by
  rw [← cancel_epi (quotient p), ← Category.assoc,e,e',Category.assoc,
    ← action_quotient, ← Category.assoc,eq]

end OAI.NumberTheory.Langlands.FundamentalCurve.Ambient
