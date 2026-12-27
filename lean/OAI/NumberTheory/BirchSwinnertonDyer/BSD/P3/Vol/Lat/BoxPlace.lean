module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Box
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Adic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Red
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.RAb.Sigma
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.Products
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Kernel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.FiniteRank

/-!
# Boxes at finite and generic places

The box has generic component the sheaf direct sum. At finite places
the unit chart is the product.
-/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped ENNReal

namespace BSD.P3.Vol

open Probe Probe.RAb

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
open Filter Topology

namespace Lat

variable {P : Probe.{u}}

open SharedCat
attribute [local irreducible] Adic.Hat Frac.functor

variable [P.Saturated] {A : Type} (X : A → Lat P) (hx : HasBox X)

theorem boxι_generic (j : A) :
    (boxι X hx j).generic = (Frac.functor none).map (Sigma.ι (fun k ↦ (X k).disc) j) := by
  rw [generic_integral _ (integral_boxι ..), boxι_disc]

theorem boxπ_generic [DecidableEq A] (j : A) :
    (boxπ X hx j).generic = (Frac.functor none).map (Sigma.π (fun k ↦ (X k).disc) j) := by
  rw [generic_integral _ (integral_boxπ ..), boxπ_disc]

def boxGenericIso : (∐ fun j ↦ (X j).generic) ≅ (box X hx).generic :=
  asIso (sigmaComparison (Frac.functor none) (fun j ↦ (X j).disc))

@[reassoc (attr := simp)] theorem ι_boxGenericIso (j : A) :
    Sigma.ι _ j ≫ (boxGenericIso X hx).hom = (boxι X hx j).generic := by
  rw [boxι_generic]
  exact ι_comp_sigmaComparison ..

@[reassoc (attr := simp)] theorem boxGenericIso_π [DecidableEq A] (j : A) :
    (boxGenericIso X hx).hom ≫ (boxπ X hx j).generic = Sigma.π _ j := by
  rw [boxπ_generic]
  exact sigmaComparison_map_π (fun j ↦ (X j).disc) (Frac.functor none) j

theorem boxι_generic_ext {Y : P.RAb} {f g : (box X hx).generic ⟶ Y}
    (e : ∀ j, (boxι X hx j).generic ≫ f = (boxι X hx j).generic ≫ g) : f = g :=
  (cancel_epi (boxGenericIso X hx).hom).mp (Sigma.hom_ext _ _ fun j ↦ by
    rw [ι_boxGenericIso_assoc, ι_boxGenericIso_assoc, e])

theorem boxπ_generic_ext {Y : P.RAb} {f g : Y ⟶ (box X hx).generic}
    (e : ∀ j, f ≫ (boxπ X hx j).generic = g ≫ (boxπ X hx j).generic) : f = g := by
  classical
  refine (cancel_mono (boxGenericIso X hx).inv).mp (sigma_hom_ext _ fun j ↦ ?_)
  rw [← boxGenericIso_π X hx]
  simpa only [Category.assoc,Iso.inv_hom_id_assoc] using e j

variable {U : P.C}

/-- The finite partial identities are eventually the identity on a fixed
generic section, locally. -/
theorem boxCut_generic (x : (box X hx).generic U) :
    Loc (fun g ↦ ∀ᶠ s in atTop,
      (boxCut X hx s).generic ((box X hx).generic.res g x) =
        (box X hx).generic.res g x) := by
  classical
  refine (map_sigma_sum_loc (fun j ↦ (X j).disc) (Frac.functor none) x).mono fun g hg ↦ ?_
  filter_upwards [hg] with s hs
  simp only [boxCut, sum_generic, comp_generic, boxπ_generic, boxι_generic,
    sum_apply, RAb.comp_apply]
  exact hs

theorem red_box_iso (m : ℕ) (hm : 0 < m) :
    IsIso (Pi.lift (fun j ↦ Adic.Red.map m ((boxπ X hx j).disc (integral_boxπ ..)))) := by
  classical
  have := hx.countable
  simp only [boxπ_disc]
  refine map_sigma_to_pi_iso (fun j ↦ (X j).disc) (Adic.Red.functor m) ?_
  change ∑' j, (Adic.Red m (X j).disc).entropy ≠ ∞
  simp only [entropy_red _ _ hm, ENNReal.ofReal_mul (dim_nonneg _), ENNReal.tsum_mul_right]
  exact ENNReal.mul_ne_top hx.sum_ndim ENNReal.ofReal_ne_top

variable (p : Nat.Primes)

/-- Integral coordinate map at p. -/
def boxUnitπ (j : A) : (box X hx).unit p ⟶ (X j).unit p :=
  Adic.Hat.map p ((boxπ X hx j).disc (integral_boxπ ..))

theorem boxUnitπ_iso : IsIso (Pi.lift (boxUnitπ X hx p)) :=
  Adic.Hat.pi_lift_iso (p := p.val) (fun j ↦ (boxπ X hx j).disc (integral_boxπ ..))
    (fun _ ↦ red_box_iso X hx _ (pow_pos p.prop.pos _))

def boxUnitIso : (box X hx).unit p ≅ ∏ᶜ fun j ↦ (X j).unit p :=
  letI := boxUnitπ_iso X hx p
  asIso (Pi.lift (boxUnitπ X hx p))

@[reassoc (attr := simp)] theorem boxUnitIso_π (j : A) :
    (boxUnitIso X hx p).hom ≫ Pi.π _ j = boxUnitπ X hx p j :=
  Pi.lift_comp_π ..

@[reassoc] theorem boxUnitπ_ι (j : A) :
    boxUnitπ X hx p j ≫ (X j).unitι p = (box X hx).unitι p ≫ (boxπ X hx j).adic p :=
  (unitι_adic p _ (integral_boxπ ..)).symm

theorem boxπ_adic (j : A) :
    (boxπ X hx j).adic p = (Frac.functor (some p.val)).map (boxUnitπ X hx p j) :=
  adic_integral p _ (integral_boxπ ..)

theorem boxUnitπ_ext {Y : P.RAb} {f g : Y ⟶ (box X hx).unit p}
    (e : ∀ j, f ≫ boxUnitπ X hx p j = g ≫ boxUnitπ X hx p j) : f = g :=
  (cancel_mono (boxUnitIso X hx p).hom).mp (Pi.hom_ext _ _ fun j ↦ by
    rw [Category.assoc, Category.assoc, boxUnitIso_π,e])

theorem boxπ_adic_ext {Y : P.RAb} {f g : Y ⟶ (box X hx).adic p}
    (e : ∀ j, f ≫ (boxπ X hx j).adic p = g ≫ (boxπ X hx j).adic p) : f = g := by
  refine Frac.joint_mono (p := some p.val) (boxUnitπ X hx p)
    (fun _ _ ↦ boxUnitπ_ext X hx p) (fun j ↦ inferInstanceAs (Mono ((X j).unitι p))) f g ?_
  simpa only [boxπ_adic] using e

theorem boxπ_adic_mono : Mono (Pi.lift (fun j ↦ (boxπ X hx j).adic p)) where
  right_cancellation f g h := boxπ_adic_ext X hx p fun j ↦ by
    simpa only [Category.assoc, Pi.lift_comp_π] using congrArg (· ≫ Pi.π _ j) h

theorem boxUnitπ_lift {Y : P.RAb} (f : ∀ j, Y ⟶ (X j).unit p) :
    ∃ a, ∀ j, a ≫ boxUnitπ X hx p j = f j := by
  exact ⟨Pi.lift f ≫ (boxUnitIso X hx p).inv, fun j ↦ by
    rw [← boxUnitIso_π,Category.assoc,Iso.inv_hom_id_assoc,Pi.lift_comp_π]⟩

theorem boxUnitπ_sections (x : ∀ j, (X j).unit p U) :
    ∃ y, ∀ j, boxUnitπ X hx p j y = x j := by
  obtain ⟨z,hz⟩ := limit_exists (F := Discrete.functor (fun j ↦ (X j).unit p))
    (fun i ↦ x i.as) (by
      intro i j g
      obtain rfl : i = j := by ext; exact Discrete.eq_of_hom g
      rfl)
  refine ⟨(boxUnitIso X hx p).inv z, fun j ↦ ?_⟩
  rw [← RAb.comp_apply, ← boxUnitIso_π, Iso.inv_hom_id_assoc]
  exact hz ⟨j⟩

theorem boxπ_adic_section_ext {x y : (box X hx).adic p U}
    (e : ∀ j, (boxπ X hx j).adic p x = (boxπ X hx j).adic p y) : x = y := by
  refine (mono_iff _).mp (boxπ_adic_mono X hx p) U
    (RAb.limit_ext (Q := P) (F := Discrete.functor (fun j ↦ (X j).adic p)) fun ⟨j⟩ ↦ ?_)
  change Pi.π (fun k ↦ (X k).adic p) j _ = Pi.π (fun k ↦ (X k).adic p) j _
  rw [← RAb.comp_apply, ← RAb.comp_apply, Pi.lift_comp_π]
  exact e j

theorem boxπ_adic_unit :
    Subobject.mk ((box X hx).unitι p) =
      ⨅ j, (Subobject.mk ((X j).unitι p)).pull ((boxπ X hx j).adic p) := by
  apply Subobject.part_injective
  rw [Subobject.part_iInf]
  ext U x
  simp only [Subobject.part_mk, Subobject.part_pull, Part.iInf_apply, Part.preimage_apply,
    Part.image_apply_of_mono, Part.top_apply, true_and]
  constructor
  · rintro ⟨y,rfl⟩ j
    exact ⟨boxUnitπ X hx p j y, congr_apply (boxUnitπ_ι X hx p j) y⟩
  · intro h
    choose z e using h
    obtain ⟨y,hy⟩ := boxUnitπ_sections X hx p z
    exact ⟨y, boxπ_adic_section_ext X hx p fun j ↦ by
      rw [← RAb.comp_apply, ← boxUnitπ_ι,RAb.comp_apply,hy,e]⟩

namespace GoodBox

variable {I : Type*} {u : I → ℝ} {J K : I → Type}
  {G : Grading u J} {H : Grading u K}
  {X : ∀ i, J i → Lat P} {Y : ∀ i, K i → Lat P}
  (hx : GoodBox G X) (hy : GoodBox H Y)

theorem trunc_generic (i : I) (x : (hx.box i).generic U) :
    Loc (fun g ↦ ∀ᶠ n in atTop,
      (hx.trunc i n).generic ((hx.box i).generic.res g x) =
        (hx.box i).generic.res g x) :=
  (boxCut_generic _ _ x).mono fun _ h ↦ (G.tendsto_cut i).eventually h

theorem trunc_matrix_generic (i : I) (f : hx.box i ⟶ hy.box i)
    (x : (hx.box i).generic U) :
    Loc (fun g ↦ ∀ᶠ n in atTop,
      (hx.trunc i n ≫ f ≫ hy.trunc i n).generic ((hx.box i).generic.res g x) =
        f.generic ((hx.box i).generic.res g x)) := by
  refine ((hx.trunc_generic i x).and (hy.trunc_generic i (f.generic x))).mono fun g h ↦ ?_
  filter_upwards [h.1,h.2] with n e e'
  simpa only [comp_generic, RAb.comp_apply,e,f.generic.natural] using e'

end GoodBox
end Lat
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
