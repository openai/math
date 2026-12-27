module

public import Mathlib.Topology.MetricSpace.Isometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Saturation

/-!
# Degrees of cuts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory BSD.SharedCat
open scoped ZeroObject

universe u
variable {A : Arith.{u}} {X Y Z : A.C}

section Value
variable {C : Type u} [SmallCategory C] [Abelian C] {X Y : C}
  {M : Type*} [AddCommMonoid M] [PartialOrder M] (L : Len C M)

private theorem value_push_mono (f : X ⟶ Y) [Mono f] (S : Subobject X) :
    L.size (S.push f) = L.size S :=
  L.rk_of_mono (S.arrow ≫ f)

private theorem value_push (f : X ⟶ Y) (S : Subobject X) :
    L.size (S.push f) + L.size (S ⊓ Subobject.pull f ⊥) = L.size S := by
  have e : (kernelSubobject (S.arrow ≫ f)).push S.arrow =
      S ⊓ Subobject.pull f ⊥ := by
    rw [← Subobject.pull_bot, Subobject.pull_comp, Subobject.push_pull,
        imageSubobject_mono, Subobject.mk_arrow]
  rw [← e, value_push_mono L S.arrow, add_comm]
  exact L.size_kernel_add_rk _

private theorem value_pull_epi (f : X ⟶ Y) [Epi f] (T : Subobject Y) :
    L.size (T.pull f) = L.size T + L.size (Subobject.pull f ⊥) := by
  rw [← value_push L f (T.pull f), Subobject.push_pull_of_epi,
      inf_eq_right.mpr (Subobject.pull_mono _ bot_le)]

private theorem value_exchange (f : X ⟶ Y) (S : Subobject X) (T : Subobject Y) :
    L.size (S.push f ⊔ T) + L.size (S ⊓ T.pull f) = L.size S + L.size T := by
  have e : (S.push (f ≫ T.proj)).pull T.proj = S.push f ⊔ T := by
    rw [Subobject.push_comp, Subobject.pull_push, ← Subobject.pull_bot,
        Subobject.pull_proj_bot, sup_comm]
  have h := value_push L (f ≫ T.proj) S
  rw [Subobject.pull_comp, Subobject.pull_proj_bot] at h
  rw [← e, value_pull_epi, Subobject.pull_proj_bot, add_right_comm, h]

end Value

theorem subdeg_exchange (f : X ⟶ Y) (S : Subobject X) (T : Subobject Y) :
    subdeg (S.push f ⊔ T) + subdeg (S ⊓ T.pull f) = subdeg S + subdeg T :=
  congrArg degPart (value_exchange A.weight f S T)

theorem subdeg_modular (S T : Subobject X) :
    subdeg (S ⊔ T) + subdeg (S ⊓ T) = subdeg S + subdeg T := by
  simpa only [Subobject.push_id, Subobject.pull_id] using subdeg_exchange (𝟙 X) S T

theorem subdeg_push (f : X ⟶ Y) (S : Subobject X) :
    subdeg (S.push f) = subdeg S - subdeg (S ⊓ kernelSubobject f) := by
  rw [← Subobject.pull_bot]
  exact eq_sub_of_add_eq (congrArg degPart (value_push A.weight f S))

theorem subdeg_push_mono (f : X ⟶ Y) [Mono f] (S : Subobject X) :
    subdeg (S.push f) = subdeg S :=
  congrArg degPart (value_push_mono A.weight f S)

theorem subdeg_kernelSubobject (f : X ⟶ Y) :
    subdeg (kernelSubobject f) = deg (kernel f) :=
  subdeg_mk (kernel.ι f)

theorem subdeg_image (f : X ⟶ Y) :
    subdeg (imageSubobject f) = deg X - deg (kernel f) := by
  rw [deg_kernel, sub_sub_cancel]

theorem subdeg_pull (f : X ⟶ Y) (T : Subobject Y) :
    subdeg (T.pull f) = subdeg (imageSubobject f ⊓ T) + deg (kernel f) := by
  rw [← Subobject.push_pull, subdeg_push,
    inf_eq_right.mpr (Subobject.kernel_le_pull f T),
    subdeg_kernelSubobject, sub_add_cancel]

theorem subdeg_pull_epi (f : X ⟶ Y) [Epi f] (T : Subobject Y) :
    subdeg (T.pull f) = subdeg T + deg (kernel f) := by
  rw [subdeg_pull, ← Subobject.push_pull, Subobject.push_pull_of_epi]

/-! ### Sizes and distances on cuts -/

theorem size_cut_exchange (f : X ⟶ Y) (U : Cut X) (V : Cut Y) :
    size (pushCut f U ⊔ V) + size (U ⊓ pullCut f V) = size U + size V :=
  value_exchange (Length.std _) (A.η.map f) U V

theorem size_pushCut (f : X ⟶ Y) (U : Cut X) :
    size (pushCut f U) = size U - size (U ⊓ pullCut f ⊥) :=
  eq_sub_of_add_eq (value_push (Length.std _) (A.η.map f) U)

theorem size_pushCut_le (f : X ⟶ Y) (U : Cut X) :
    size (pushCut f U) ≤ size U := by
  rw [size_pushCut]
  exact sub_le_self _ (size_nonneg _)

theorem size_pullCut_bot (f : X ⟶ Y) :
    size (pullCut f ⊥) = mass (kernel f) := by
  rw [pullCut_bot, size_liftCut]
  exact mass_mk (kernel.ι f)

theorem size_pullCut (f : X ⟶ Y) (V : Cut Y) :
    size (pullCut f V) = size (pushCut f ⊤ ⊓ V) + size (pullCut f ⊥) := by
  rw [← pushCut_pullCut, size_pushCut, inf_eq_right.mpr (pullCut_mono f bot_le),
    sub_add_cancel]

theorem size_pushCut_mono (f : X ⟶ Y) [Mono (A.η.map f)] (U : Cut X) :
    size (pushCut f U) = size U :=
  value_push_mono (Length.std _) (A.η.map f) U

theorem size_pullCut_epi (f : X ⟶ Y) [Epi (A.η.map f)] (V : Cut Y) :
    size (pullCut f V) = size V + mass (kernel f) := by
  rw [size_pullCut, pushCut_top_of_epi, top_inf_eq, size_pullCut_bot]

theorem size_pullCut_iso (f : X ⟶ Y) [IsIso (A.η.map f)] (V : Cut Y) :
    size (pullCut f V) = size V := by
  rw [← size_pushCut_mono f, pushCut_pullCut_of_epi]

theorem dirDist_pushCut (f : X ⟶ Y) (U : Cut X) (V : Cut Y) :
    dirDist (pushCut f U) V = dirDist U (pullCut f V) := by
  rw [dirDist_eq_size_sup_sub, dirDist]
  exact sub_eq_sub_iff_add_eq_add.mpr (size_cut_exchange f U V)

theorem dirDist_pushCut_le (f : X ⟶ Y) (U V : Cut X) :
    dirDist (pushCut f U) (pushCut f V) ≤ dirDist U V := by
  rw [dirDist_pushCut, pullCut_pushCut]
  exact dirDist_mono le_rfl le_sup_right

theorem dirDist_pullCut_le (f : X ⟶ Y) (U V : Cut Y) :
    dirDist (pullCut f U) (pullCut f V) ≤ dirDist U V := by
  rw [← dirDist_pushCut, pushCut_pullCut]
  exact dirDist_mono inf_le_right le_rfl

theorem dist_pushCut_le (f : X ⟶ Y) (U V : Cut X) :
    dist (pushCut f U) (pushCut f V) ≤ dist U V := by
  rw [dist_eq_dirDist_add, dist_eq_dirDist_add U V]
  exact add_le_add (dirDist_pushCut_le f U V) (dirDist_pushCut_le f V U)

theorem lipschitz_pushCut (f : X ⟶ Y) :
    LipschitzWith 1 (pushCut f) :=
  .of_dist_le_mul fun U V => by simpa using dist_pushCut_le f U V

@[fun_prop] theorem continuous_pushCut (f : X ⟶ Y) :
    Continuous (pushCut f) :=
  (lipschitz_pushCut f).continuous

theorem dist_pullCut_le (f : X ⟶ Y) (U V : Cut Y) :
    dist (pullCut f U) (pullCut f V) ≤ dist U V := by
  rw [dist_eq_dirDist_add, dist_eq_dirDist_add U V]
  exact add_le_add (dirDist_pullCut_le f U V) (dirDist_pullCut_le f V U)

theorem lipschitz_pullCut (f : X ⟶ Y) :
    LipschitzWith 1 (pullCut f) :=
  .of_dist_le_mul fun U V => by simpa using dist_pullCut_le f U V

@[fun_prop] theorem continuous_pullCut (f : X ⟶ Y) :
    Continuous (pullCut f) :=
  (lipschitz_pullCut f).continuous

theorem isometry_pushCut (f : X ⟶ Y) [Mono (A.η.map f)] :
    Isometry (pushCut f) :=
  .of_dist_eq (fun U V => le_antisymm (dist_pushCut_le f U V) (by
    simpa only [pullCut_pushCut_of_mono] using
      dist_pullCut_le f (pushCut f U) (pushCut f V)))

theorem isometry_pullCut (f : X ⟶ Y) [Epi (A.η.map f)] :
    Isometry (pullCut f) :=
  .of_dist_eq (fun U V => le_antisymm (dist_pullCut_le f U V) (by
    simpa only [pushCut_pullCut_of_epi] using
      dist_pushCut_le f (pullCut f U) (pullCut f V)))

/-! ### Degree -/

variable {U V : Cut X}

theorem subdeg_sat (U : Cut X) : subdeg (sat U) = cutDeg U := rfl

@[simp] theorem cutDeg_top (X : A.C) : cutDeg (⊤ : Cut X) = deg X := by
  rw [← subdeg_sat, sat_top, subdeg_top]

@[simp] theorem cutDeg_bot (X : A.C) [Bundle X] : cutDeg (⊥ : Cut X) = 0 := by
  rw [← subdeg_sat, sat_bot, subdeg_bot]

theorem cutDeg_bot_nonneg (X : A.C) : 0 ≤ cutDeg (⊥ : Cut X) :=
  Torsion.deg_nonneg inferInstance

theorem subdeg_le_cutDeg (S : Subobject X) :
    subdeg S ≤ cutDeg (liftCut S) :=
  subdeg_le (le_sat_liftCut S) (rational_liftCut S).liftCut_sat.symm

theorem Saturated.cutDeg_liftCut {S : Subobject X} (hs : Saturated S) :
    cutDeg (liftCut S) = subdeg S := by
  rw [← subdeg_sat, hs.sat_liftCut]

theorem saturated_of_cutDeg_le {S : Subobject X} (h : cutDeg (liftCut S) ≤ subdeg S) :
    Saturated S := by
  have hr := rational_liftCut S
  have e := eq_of_subdeg_le (le_sat_liftCut S) hr.liftCut_sat.symm h
  rw [e]
  exact hr.saturated

theorem subdeg_eq_cutDeg (S : Subobject X) :
    subdeg S = cutDeg (liftCut S) ↔ Saturated S :=
  ⟨fun h => saturated_of_cutDeg_le h.ge, fun h => h.cutDeg_liftCut.symm⟩

theorem Rational.exchange {V : Cut Y} (hu : Rational U) (hv : Rational V)
    (f : X ⟶ Y) :
    cutDeg U + cutDeg V ≤ cutDeg (pushCut f U ⊔ V) + cutDeg (U ⊓ pullCut f V) := by
  conv_lhs => rw [← subdeg_sat, ← subdeg_sat V, ← subdeg_exchange f]
  apply add_le_add
  · simpa only [liftCut_sup, liftCut_push, hu.liftCut_sat, hv.liftCut_sat] using
      subdeg_le_cutDeg ((sat U).push f ⊔ sat V)
  · rw [← subdeg_sat, hu.sat_inf (hv.pull f), hv.sat_pull]

theorem Rational.exchange_le_iff {V : Cut Y} (hu : Rational U) (hv : Rational V)
    (f : X ⟶ Y) :
    cutDeg (pushCut f U ⊔ V) + cutDeg (U ⊓ pullCut f V) ≤ cutDeg U + cutDeg V ↔
      Saturated ((sat U).push f ⊔ sat V) := by
  rw [← subdeg_sat U, ← subdeg_sat V, ← subdeg_exchange f,
    ← subdeg_sat (U ⊓ _), hu.sat_inf (hv.pull f), hv.sat_pull, add_le_add_iff_right]
  have e : liftCut ((sat U).push f ⊔ sat V) = pushCut f U ⊔ V := by
    rw [liftCut_sup, liftCut_push, hu.liftCut_sat, hv.liftCut_sat]
  rw [← e]
  exact ⟨saturated_of_cutDeg_le, fun h => h.cutDeg_liftCut.le⟩

theorem Rational.supermodular (hu : Rational U) (hv : Rational V) :
    cutDeg U + cutDeg V ≤ cutDeg (U ⊔ V) + cutDeg (U ⊓ V) := by
  simpa only [pushCut_id, pullCut_id] using hu.exchange hv (𝟙 X)

theorem Rational.supermodular_le_iff (hu : Rational U) (hv : Rational V) :
    cutDeg (U ⊔ V) + cutDeg (U ⊓ V) ≤ cutDeg U + cutDeg V ↔
      Saturated (sat U ⊔ sat V) := by
  simpa only [pushCut_id, pullCut_id, Subobject.push_id] using
    hu.exchange_le_iff hv (𝟙 X)

theorem Rational.cutDeg_pull (hu : Rational U) (f : Y ⟶ X) :
    cutDeg (pullCut f U) = subdeg (imageSubobject f ⊓ sat U) + deg (kernel f) := by
  rw [← subdeg_sat, hu.sat_pull, subdeg_pull]

theorem Rational.cutDeg_pull_epi (hu : Rational U) (f : Y ⟶ X) [Epi f] :
    cutDeg (pullCut f U) = cutDeg U + deg (kernel f) := by
  rw [← subdeg_sat, hu.sat_pull, subdeg_pull_epi, subdeg_sat]

theorem Rational.cutDeg_push_ge (hu : Rational U) (f : X ⟶ Y) :
    cutDeg U - cutDeg (U ⊓ pullCut f ⊥) ≤ cutDeg (pushCut f U) := by
  apply sub_le_iff_le_add.mpr
  have h := hu.exchange (rational_bot _) f
  rw [sup_bot_eq] at h
  exact (le_add_of_nonneg_right (cutDeg_bot_nonneg _)).trans h

theorem Rational.le_cutDeg_push_mono (hu : Rational U) (f : X ⟶ Y) [Mono f] :
    cutDeg U ≤ cutDeg (pushCut f U) := by
  simpa only [liftCut_push, hu.liftCut_sat, subdeg_push_mono, subdeg_sat] using
    subdeg_le_cutDeg ((sat U).push f)

theorem Rational.cutDeg_push (hu : Rational U) (f : X ⟶ Y)
    (him : Saturated (imageSubobject f)) (hk : pullCut f ⊥ ≤ U) :
    cutDeg (pushCut f U) = cutDeg U - deg (kernel f) := by
  rw [← subdeg_sat, hu.sat_push f him hk, subdeg_push]
  rw [pullCut_bot, ← hu.le_sat_iff] at hk
  rw [inf_eq_right.mpr hk, subdeg_kernelSubobject, subdeg_sat]

theorem Rational.cutDeg_push_mono (hu : Rational U) (f : X ⟶ Y) [Mono f]
    (him : Saturated (imageSubobject f)) :
    cutDeg (pushCut f U) = cutDeg U := by
  rw [← subdeg_sat, hu.sat_push_mono f him, subdeg_push_mono, subdeg_sat]

theorem Rational.cutDeg_push_iso (hu : Rational U) (f : X ⟶ Y) [IsIso f] :
    cutDeg (pushCut f U) = cutDeg U :=
  hu.cutDeg_push_mono f (saturated_image_of_epi f)

theorem Rational.cutDeg_pull_iso (hu : Rational U) (f : Y ⟶ X) [IsIso f] :
    cutDeg (pullCut f U) = cutDeg U := by
  rw [← (hu.pull f).cutDeg_push_iso f, pushCut_pullCut_of_epi]

/-! ### Upper semicontinuity -/

theorem subdeg_bounded (X : A.C) :
    ∃ r, ∀ S : Subobject X, subdeg S ≤ r := by
  obtain ⟨B, hb, f, hf⟩ := exists_bundle_epi X
  obtain ⟨r, hr⟩ := A.deg_bounded B (bundle_iff.mp hb)
  refine ⟨r - deg (kernel f), fun S => ?_⟩
  rw [le_sub_iff_add_le, ← subdeg_pull_epi]
  exact hr _

theorem cutDeg_bounded (X : A.C) :
    ∃ r, ∀ U : Cut X, Rational U → cutDeg U ≤ r :=
  (subdeg_bounded X).imp fun _ h U _ => h (sat U)

private theorem isClosed_cutDeg_bundle (X : A.C) [hb : Bundle X] (r : ℝ) :
    IsClosed {U : Cut X | Rational U ∧ r ≤ cutDeg U} := by
  have e : {U : Cut X | Rational U ∧ r ≤ cutDeg U} =
      {U | ∃ S, liftCut S = U ∧ r ≤ subdeg S} := by
    ext U
    simp only [_root_.Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hu, h⟩; exact ⟨_, hu.liftCut_sat, h⟩
    · rintro ⟨S, rfl, h⟩; exact ⟨rational_liftCut _, h.trans (subdeg_le_cutDeg _)⟩
  rw [e]
  exact A.degree_usc X (bundle_iff.mp hb) r

theorem isClosed_cutDeg (X : A.C) (r : ℝ) :
    IsClosed {U : Cut X | Rational U ∧ r ≤ cutDeg U} := by
  obtain ⟨B, hb, f, hf⟩ := exists_bundle_epi X
  have e : {U : Cut X | Rational U ∧ r ≤ cutDeg U} =
      pullCut f ⁻¹' {U | Rational U ∧ r + deg (kernel f) ≤ cutDeg U} := by
    ext U
    simp only [_root_.Set.mem_ofPred_eq, Set.mem_preimage, rational_pull_iff]
    apply and_congr_right
    intro hu
    rw [hu.cutDeg_pull_epi f, add_le_add_iff_right]
  rw [e]
  exact (isClosed_cutDeg_bundle B _).preimage (continuous_pullCut f)

open Filter Topology

theorem le_cutDeg_of_frequently {ι : Type*} {l : Filter ι} {P : ι → Cut X}
    {r : ℝ} (hp : Tendsto P l (𝓝 U))
    (h : ∀ s < r, ∃ᶠ i in l, Rational (P i) ∧ s ≤ cutDeg (P i)) :
    Rational U ∧ r ≤ cutDeg U := by
  have hs : ∀ s < r, Rational U ∧ s ≤ cutDeg U :=
    fun s hs => (isClosed_cutDeg X s).mem_of_frequently_of_tendsto (h s hs) hp
  obtain ⟨s, h⟩ := exists_lt r
  exact ⟨(hs s h).1, le_of_forall_lt_imp_le_of_dense (fun t ht => (hs t ht).2)⟩

theorem le_cutDeg_of_tendsto_of_frequently {ι : Type*} {l : Filter ι} {P : ι → Cut X}
    {r : ℝ} {b : ι → ℝ} (hp : Tendsto P l (𝓝 U)) (hb : Tendsto b l (𝓝 r))
    (h : ∃ᶠ i in l, Rational (P i) ∧ b i ≤ cutDeg (P i)) :
    Rational U ∧ r ≤ cutDeg U := by
  apply le_cutDeg_of_frequently hp
  intro s hs
  have hbs : ∀ᶠ i in l, s ≤ b i := hb.eventually (le_mem_nhds hs)
  exact (h.and_eventually hbs).mono fun _ hh => ⟨hh.1.1, hh.2.trans hh.1.2⟩

theorem le_cutDeg_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {P : ι → Cut X}
    {r : ℝ} {b : ι → ℝ} (hp : Tendsto P l (𝓝 U)) (hb : Tendsto b l (𝓝 r))
    (h : ∀ᶠ i in l, Rational (P i) ∧ b i ≤ cutDeg (P i)) :
    Rational U ∧ r ≤ cutDeg U :=
  le_cutDeg_of_tendsto_of_frequently hp hb h.frequently

theorem isClosed_le_cutDeg {α : Type*} [TopologicalSpace α]
    {P : α → Cut X} {b : α → ℝ} (hp : Continuous P) (hb : Continuous b) :
    IsClosed {x | Rational (P x) ∧ b x ≤ cutDeg (P x)} :=
  isClosed_iff_frequently.mpr fun x =>
    le_cutDeg_of_tendsto_of_frequently (hp.tendsto x) (hb.tendsto x)

theorem eventually_cutDeg_lt {r : ℝ} (h : Rational U → cutDeg U < r) :
    ∀ᶠ V in 𝓝 U, Rational V → cutDeg V < r := by
  have h' : ∀ᶠ V in 𝓝 U, ¬ (Rational V ∧ r ≤ cutDeg V) :=
    (isClosed_cutDeg X r).isOpen_compl.mem_nhds fun hh => (h hh.1).not_ge hh.2
  exact h'.mono fun _ hh hv => lt_of_not_ge (fun hd => hh ⟨hv, hd⟩)

theorem le_cutDegree (r : ℝ) (U : Cut X) :
    (r : WithBot ℝ) ≤ cutDegree U ↔ Rational U ∧ r ≤ cutDeg U := by
  by_cases h : Rational U <;> simp [cutDegree, h]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H
