module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Selvage.Panel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Selvage.Shears
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Selvage.Tag
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Selvage.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Selvage.Launch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Recovery.Recovery

/-!
# The recovered sheaf realizing K
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter

namespace BSD.P3.Selvage
open P2 SharedCat Track
open scoped Cut RootOrder
attribute [local instance] Abelian.hasFiniteBiproducts

variable {I : Type} [Fintype I] [LinearOrder I] {p : Nat.Primes}
variable {A : Type*} [Category* A] [Abelian A]

variable [LengthInf A]
variable (F : Screen p I (LengthInf.Fin A))
local notation "r" => Atlas.rays I Seam (ordinaryAtlas (RefinedPole p))

/-- `K` at `D` gives exactly the positions for the recovered sheaf `Y`,
at ordinary twist `U`. -/
structure Anchor (Y : Sh I (Fine p I) A) (U : Plain I) (D : Root I) : Prop where
  shape : shapeZ D = shape U
  here : ∃ e : (Γ Y).obj (zoom p U) ≅ Tray.fold.obj (F.V.obj D),
    ∀ q, imageSubobject (QSlot.inc (Γ Y) q (zoom p U) ≫ e.hom) =
      Subobject.fmap Tray.fold (F.K D q)

variable [HasFilteredColimitsOfSize.{0,0} A]

structure Dressed (Y : Sh I (Fine p I) A) : Prop where
  sh : (r).IsSheaf Y
  all (U : Plain I) : ∃ D, Anchor F Y U D

open Badge

variable [AB5OfSize.{0,0} A] [F.Laced]

omit [LinearOrder I] in
private lemma anchor {Y} (ρ : Hanger I) (i : Γ Y ≅ diagram F ρ) (U) :
    Anchor F Y U (hoy ρ U) := by
  obtain ⟨j, e⟩ := iso_mono _ _ (image_plain F ρ U)
  refine ⟨hoy_shape .., i.app _ ≪≫ j, fun q => ?_⟩
  apply Subobject.push_injective (pace F ρ U)
  let f : zoom p U - q.val ⟶ zoom p U := homOfLE (sub_le_self _ q.property)
  change Subobject.push _ (imageSubobject ((Γ Y).map f ≫ i.hom.app _ ≫ j.hom)) = _
  rw [← Subobject.image_comp, Category.assoc, Category.assoc, e, i.hom.naturality_assoc,
    Subobject.image_comp_epi, Badge.bind, image_thread]

local notation "onAxes" => Finset.univ.erase (none : Option I)

private lemma convert_large {U} {D : Root I} (h : large (shapeZ D) U) :
    ∃ V : Finset (Option I), V ⊆ onAxes ∧ U.ncard = V.card ∧ D.BigOn V 0 := by
  classical
  refine ⟨(free '' U).toFinset, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Set.mem_toFinset.mp hx
    simp [free]
  · rw [← Set.ncard_eq_toFinset_card', Set.ncard_image_of_injective _ free.injective]
  · rw [Set.coe_toFinset]
    exact (SeamTuple.fits_restrict_iff _ _).mp h

private lemma axes_card : Nat.card I = (onAxes).card := by
  simp [Nat.card_eq_fintype_card]

omit [HasFilteredColimitsOfSize.{0,0} A] [AB5OfSize.{0,0} A] in
private lemma Wallet.primed {Y : Sh (Option I) (Root I) A} (w : Wallet onAxes Y) :
    Primed Y where
  cr := w.chinese
  lower h := by
    rw [← map_neg] at h
    obtain ⟨V, k, c, l⟩ := convert_large h
    rw [c]
    exact w.lower 0 List.nodup_nil (by simp) (by simpa) l
  upper h := by
    obtain ⟨V, k, c, l⟩ := convert_large h
    rw [c, axes_card]
    have x := w.high 0 List.nodup_nil (by simp) (by simpa) l
    rw [List.toFinset_nil, Finset.sdiff_empty] at x
    exact x

variable (E : ∀ {n}, PhaseBlock p n → Sh (Option I) (Root I) A)

/-- At any requested degree, recover the K positions by an actual sheaf
in the original category, with Liftable slot tests. -/
lemma exists_dressed (panel : ∀ n, Panel F (@E n))
    (warm : ∀ n B, Wallet onAxes (@E n B))
    (D) : ∃ Y U, Anchor F Y U D ∧ Dressed F Y ∧ Liftable F.b E Y := by
  obtain ⟨ρ, U, rfl⟩ := hoy_through D
  obtain ⟨i, good⟩ := Launch.unit ρ panel fun n B => (warm n B).primed
  let a := anchor F ρ (asIso ((r).unit (diagram F ρ))).symm
  exact ⟨_, _, a U, ⟨Recovery.isSheaf_loc .., fun V => ⟨_, a V⟩⟩, good⟩

end BSD.P3.Selvage

end OAI.NumberTheory.BirchSwinnertonDyer
