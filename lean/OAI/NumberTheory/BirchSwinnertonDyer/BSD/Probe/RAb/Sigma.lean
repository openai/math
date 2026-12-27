module

public import OAI.NumberTheory.BirchSwinnertonDyer.ProbeSubobject
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Sequential
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.RAb.Sections

/-!
# Sheaf direct sums

Sections locally have finite support. If coordinate costs sum, the tail locally vanishes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open scoped ENNReal

universe u

namespace BSD.Probe.RAb

variable {P : Probe.{u}} {U : P.C}

theorem cost_support {J : Type*} [Countable J] [P.Saturated] {X : P.RAb}
    (A : X.Part) (K : J → X.Part)
    (hs : ∑' j, h A (K j) ≠ ∞) :
    A ≤ ⨆ s : Finset J, ⨅ j : { j // j ∉ s }, K j := by
  set B := ⨆ s : Finset J, ⨅ j : { j // j ∉ s }, K j
  apply h_eq_zero.mp
  apply le_bot_iff.mp
  exact ge_of_tendsto' (ENNReal.tendsto_tsum_compl_atTop_zero hs) fun s ↦
    (h_anti_right _ (le_iSup (fun s : Finset J ↦ ⨅ j : { j // j ∉ s }, K j) s)).trans
      (h_iInf_le _ _)

theorem cost_support_loc {J : Type*} [Countable J] [P.Saturated] {X : P.RAb}
    (A : X.Part) (K : J → X.Part)
    (hs : ∑' j, h A (K j) ≠ ∞) {x : X U} (hx : A x) :
    Loc (fun g ↦ ∃ s : Finset J, ∀ j ∉ s, K j (X.res g x)) := by
  simpa [Part.iSup_apply, Part.iInf_apply] using cost_support A K hs hx

section
variable {J : Type*} (X : J → P.RAb) [HasCoproduct X]

theorem sigma_mem (A : (∐ X).Part) (h : A.IsGroup)
    (hall : ∀ j {U} (x : X j U), A (Sigma.ι X j x)) (y : (∐ X) U) : A y := by
  choose k hk using fun j ↦ lift_mono_exists h.inclusion (Sigma.ι X j)
    (fun x ↦ ⟨⟨_, hall j x⟩,rfl⟩)
  have : Sigma.desc k ≫ h.inclusion = 𝟙 _ :=
    Sigma.hom_ext _ _ fun j ↦ by rw [_root_.CategoryTheory.Limits.Sigma.ι_comp_desc_assoc, hk, Category.comp_id]
  have e : h.inclusion (Sigma.desc k y) = y := by rw [← comp_apply, this, id_apply]
  rw [← e]
  exact (Sigma.desc k y).prop

variable [DecidableEq J]

theorem sigma_sum_loc (x : (∐ X) U) :
    Loc (fun g ↦ ∀ᶠ s : Finset J in atTop,
      ∑ j ∈ s, Sigma.ι X j (Sigma.π X j ((∐ X).res g x)) = (∐ X).res g x) := by
  let A : (∐ X).Part := Part.localize (fun y ↦ ∀ᶠ s : Finset J in atTop,
      ∑ j ∈ s, Sigma.ι X j (Sigma.π X j y) = y) (by simp)
  change A x
  refine sigma_mem X A ⟨?_,?_⟩ ?_ x
  · intro _ a b ha hb
    refine (ha.and hb).mono fun g ⟨ha,hb⟩ ↦ ?_
    filter_upwards [ha,hb] with s as bs
    simp [Finset.sum_add_distrib, as, bs]
  · intro _ a ha
    refine ha.mono fun g ha ↦ ?_
    filter_upwards [ha] with s as
    simp [as]
  · intro j _ a
    refine Loc.pure fun g ↦ ?_
    filter_upwards [eventually_finset_mem_atTop j] with s js
    rw [(Sigma.ι X j).natural, Finset.sum_eq_single_of_mem j js,
      ← comp_apply (Sigma.ι X j), Sigma.ι_π_eq_id, id_apply]
    intro k _ hk
    rw [← comp_apply (Sigma.ι X j), Sigma.ι_π_of_ne X hk.symm]
    simp

theorem sigma_ext {x y : (∐ X) U} (h : ∀ j, Sigma.π X j x = Sigma.π X j y) :
    x = y := by
  refine (∐ X).sheaf.sep (((sigma_sum_loc X x).and (sigma_sum_loc X y)).mono ?_)
  intro _ g hg
  obtain ⟨s,hs,ht⟩ := (hg.1.and hg.2).exists
  rw [← hs, ← ht]
  simp only [← PreAb.Hom.natural,h]

theorem sigma_hom_ext {Y : P.RAb} {f g : Y ⟶ ∐ X}
    (h : ∀ j, f ≫ Sigma.π X j = g ≫ Sigma.π X j) : f = g :=
  hom_ext _ _ fun _ ↦ sigma_ext X fun j ↦ by rw [← comp_apply,h,comp_apply]

theorem sigma_desc_mono {Y : P.RAb} (u : (∐ X) ⟶ Y)
    {Z : J → P.RAb} (π : ∀ j, Y ⟶ Z j)
    (ι : ∀ j, X j ⟶ Z j) [∀ j, Mono (ι j)]
    (e : ∀ j, u ≫ π j = Sigma.π X j ≫ ι j) :
    Mono u := by
  constructor
  intro W f g h
  exact sigma_hom_ext X fun j ↦ by
    rw [← cancel_mono (ι j),Category.assoc,← e,← Category.assoc,h,
      Category.assoc,e,← Category.assoc]

/-- Summable-cost criterion for a part of a product to lie in a direct sum.
`Y` is a subobject of the product of `Z`, `X` is a sequence of subobjects of
`Z` such that their direct sum lands in `Y`. The part `A` of `Y` should project
into subparts `B j` of `X j` with summable discreteness costs. -/
theorem le_sigma_image [P.Saturated] [Countable J] {Y : P.RAb} (u : (∐ X) ⟶ Y)
    {Z : J → P.RAb} (π : ∀ j, Y ⟶ Z j)
    (ext : ∀ {U} {y z : Y U}, (∀ j, π j y = π j z) → y = z)
    (ι : ∀ j, X j ⟶ Z j) [∀ j, Mono (ι j)]
    (e : ∀ j, u ≫ π j = Sigma.π X j ≫ ι j)
    (A : Y.Part) (B : ∀ j, (Z j).Part)
    (hb : ∀ j, B j ≤ Part.image ⊤ (ι j)) (ha : ∀ j, A ≤ (B j).preimage (π j))
    (hs : ∑' j, h (B j) ⊥ ≠ ∞) :
    A ≤ Part.image ⊤ u := by
  have hs' : ∑' j, h A (Part.preimage ⊥ (π j)) ≠ ∞ :=
    ne_top_of_le_ne_top hs (ENNReal.tsum_le_tsum fun j ↦
      (h_mono_left (ha j) _).trans (h_preimage_le (B j) ⊥ (π j)))
  intro U y hy
  refine (Part.image_apply ..).mpr ((cost_support_loc A _ hs' hy).mono ?_)
  intro V g hg
  obtain ⟨s, supp⟩ := hg
  have (j : J) : ∃ x, ι j x = π j (Y.res g y) := by
    obtain ⟨x,_,hx⟩ := (Part.image_apply_of_mono ..).mp (hb j (ha j (A.res g hy)))
    exact ⟨x,hx⟩
  choose x hx using this
  refine ⟨∑ j ∈ s, Sigma.ι X j (x j), Part.top_apply _, ext fun j ↦ ?_⟩
  rw [← comp_apply, e, comp_apply, apply_sum]
  have hk (k : J) (hne : k ≠ j) : Sigma.π X j (Sigma.ι X k (x k)) = 0 := by
    rw [← comp_apply, Sigma.ι_π_of_ne _ hne, zero_apply]
  by_cases hj : j ∈ s
  · rw [Finset.sum_eq_single_of_mem j hj (fun k _ ↦ hk k), ← comp_apply (Sigma.ι X j),
      Sigma.ι_π_eq_id, id_apply, hx]
  · rw [Finset.sum_eq_zero (fun k h ↦ hk k (ne_of_mem_of_not_mem h hj)), (ι j).app_zero]
    exact (supp j hj).symm

end

universe v

variable {J : Type v} [UnivLE.{v,u}] [DecidableEq J] (X : J → P.RAb)

/-- Direct sum is product when entropies sum. -/
theorem sigma_to_pi_iso [P.Saturated] [Countable J] (hs : ∑' j, (X j).entropy ≠ ∞) :
    IsIso (Pi.lift (Sigma.π X)) := by
  have e (j : J) :
      Pi.lift (Sigma.π X) ≫ Pi.π X j = Sigma.π X j ≫ 𝟙 _ := by rw [Pi.lift_comp_π, Category.comp_id]
  have := sigma_desc_mono X _ _ _ e
  have ha := le_sigma_image X _ (Pi.π X) (fun h ↦ limit_ext fun ⟨j⟩ ↦ h j)
    (fun j ↦ 𝟙 (X j)) e ⊤ (fun _ ↦ ⊤) (by simp) (fun _ _ _ _ ↦ Part.top_apply _) hs
  have : Epi (Pi.lift (Sigma.π X)) := (epi_iff _).mpr fun _ y ↦
    ((Part.image_apply ..).mp (ha (Part.top_apply y))).mono fun _ ⟨x,_,hx⟩ ↦ ⟨x,hx⟩
  exact isIso_of_mono_of_epi _

variable (F : P.RAb ⥤ P.RAb) [F.PreservesZeroMorphisms]

theorem sigmaComparison_map_π (j : J) :
    sigmaComparison F X ≫ F.map (Sigma.π X j) = Sigma.π (fun j ↦ F.obj (X j)) j := by
  apply Sigma.hom_ext
  intro i
  rw [ι_comp_sigmaComparison_assoc, ← F.map_comp]
  by_cases h : i = j
  · subst i
    rw [Sigma.ι_π_eq_id, F.map_id, Sigma.ι_π_eq_id]
  · rw [Sigma.ι_π_of_ne _ h, F.map_zero, Sigma.ι_π_of_ne _ h]

theorem mono_sigmaComparison : Mono (sigmaComparison F X) :=
  ⟨fun _ _ h ↦ sigma_hom_ext _ fun j ↦ by
    rw [← sigmaComparison_map_π, ← Category.assoc, h, Category.assoc]⟩

variable [PreservesColimit (Discrete.functor X) F]

theorem map_sigma_to_pi_iso [P.Saturated] [Countable J]
    (hs : ∑' j, (F.obj (X j)).entropy ≠ ∞) :
    IsIso (Pi.lift (fun j ↦ F.map (Sigma.π X j))) := by
  have e : sigmaComparison F X ≫ Pi.lift (fun j ↦ F.map (Sigma.π X j))
      = Pi.lift (Sigma.π (fun j ↦ F.obj (X j))) :=
    Pi.hom_ext _ _ fun j ↦ by rw [Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π, sigmaComparison_map_π]
  have : IsIso (sigmaComparison F X ≫ Pi.lift (fun j ↦ F.map (Sigma.π X j))) :=
    e.symm ▸ sigma_to_pi_iso (fun j ↦ F.obj (X j)) hs
  exact IsIso.of_isIso_comp_left (sigmaComparison F X) _

theorem map_sigma_sum_loc (x : F.obj (∐ X) U) :
    Loc (fun g ↦ ∀ᶠ s : Finset J in atTop,
      ∑ j ∈ s, F.map (Sigma.ι X j)
        (F.map (Sigma.π X j) ((F.obj (∐ X)).res g x)) = (F.obj (∐ X)).res g x) := by
  obtain ⟨y,rfl⟩ : ∃ y, sigmaComparison F X y = x :=
    ⟨inv (sigmaComparison F X) x, by rw [← comp_apply, IsIso.inv_hom_id,id_apply]⟩
  refine (sigma_sum_loc _ y).mono fun g hg ↦ ?_
  filter_upwards [hg] with s hs
  rw [(sigmaComparison F X).natural]
  convert congrArg (sigmaComparison F X).app hs using 1
  rw [apply_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [← comp_apply (sigmaComparison F X), sigmaComparison_map_π, ← ι_comp_sigmaComparison, comp_apply]

end BSD.Probe.RAb

end OAI.NumberTheory.BirchSwinnertonDyer
