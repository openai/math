module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Level
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Place
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.PinPlace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Level.Unram

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGlobal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalRam
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Level.Discrim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TensorInertia
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Partition

/-!
# Residue of absolute place on intermediate fields
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
open P2

namespace Above

variable {p : Nat.Primes}

abbrev root (p : Nat.Primes) : Above p := PlaceOver.origin _

lemma decomp_root : (root p).decomp = (ratPlace p).decomp :=
  PlaceOver.stabilizer_origin _

lemma inertia_root : (root p).inertia = (ratPlace p).inertia := by
  ext σ
  rw [FPlace.mem_inertia_iff]
  change (_ ∧ _) ↔ _
  rw [decomp_root]
  rfl

variable (u : Above p) (E : IntermediateField ℚ Qbar) [NumberField E]

lemma exists_place : ∃ w : FPlace E, ∀ x : E, w.abs x = u.abs x := by
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq GQ (root p) u
  exact ⟨_, fun x => (ratPlace p).abs_over (g.symm.toAlgHom.comp E.val) x⟩

def place : FPlace E := (u.exists_place E).choose

lemma abs_place (x : E) : (u.place E).abs x = u.abs x :=
  (u.exists_place E).choose_spec x

lemma place_of {w : FPlace E} (h : ∀ x : E, w.abs x = u.abs x) : u.place E = w :=
  Place.finite.inj (Place.ext_abs fun x => (u.abs_place E x).trans (h x).symm)

lemma place_root (g : GQ) :
    (g • root p).place E = (ratPlace p).over (g.symm.toAlgHom.comp E.val) :=
  place_of _ E (fun _ => (ratPlace p).abs_over _ _)

lemma place_p : (u.place E).p = p := by
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq GQ (root p) u
  change ratPlace _ = ratPlace _
  rw [← FPlace.below_rat, place_root]
  exact (ratPlace p).below_over _

lemma place_fix {g : GQ} (hg : g ∈ E.fixingSubgroup) : (g • u).place E = u.place E := by
  apply place_of
  intro x
  rw [abs_place, ← u.abs_smul_apply g, show g x = x from hg x]

lemma exists_smul_of_place (v : Above p) (h : u.place E = v.place E) :
    ∃ σ ∈ E.fixingSubgroup, σ • u = v := by
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq GQ (root p) u
  obtain ⟨k, rfl⟩ := MulAction.exists_smul_eq GQ (root p) v
  rw [place_root, place_root, FPlace.over_eq_iff] at h
  obtain ⟨σ, hs, hx⟩ := h
  refine ⟨k * σ * g⁻¹, ?_, ?_⟩
  · intro x
    exact (congrArg k (hx x)).trans (k.apply_symm_apply _)
  · rw [mul_smul, inv_smul_smul, mul_smul]
    rw [← decomp_root] at hs
    rw [show σ • root p = _ from hs]

variable (K : Level)

lemma place_level : u.place K.toIntermediateField = (Fiber.res K u).finite :=
  place_of _ _ (fun x => by
    change (Place.finite _).abs x = _
    rw [Fiber.finite_mk]
    exact u.val.abs_res _)

lemma exists_smul (v : Above p) {K : Level} (h : Fiber.res K u = Fiber.res K v) :
    ∃ σ ∈ Gal K, σ • u = v :=
  exists_smul_of_place _ _ _ (by rw [place_level, place_level, h])

lemma map_inertia :
    u.inertia.map K.res = (Fiber.res K u).finite.inertiaOver ℚ := by
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq GQ (root p) u
  rw [← place_level, place_root]
  refine Eq.trans ?_ ((ratPlace p).map_inertia (g.symm.toAlgHom.comp K.toIntermediateField.val))
  have : (g • root p).inertia =
      (ratPlace p).inertia.map ((MulAut.conj g).toMonoidHom) := by
    rw [← inertia_root]
    ext σ
    rw [mem_inertia_smul]
    constructor
    · intro h
      exact ⟨_, h, by change g * (_ * _ * _) * _ = _; group⟩
    · rintro ⟨τ, h, rfl⟩
      simpa only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
        ← mul_assoc, inv_mul_cancel_left, inv_mul_cancel, one_mul, inv_mul_cancel_right]
  rw [this, Subgroup.map_map]
  congr 1
  apply MonoidHom.ext
  intro σ
  apply AlgEquiv.ext
  intro x
  apply Subtype.ext
  rw [MonoidHom.comp_apply, Level.coe_res]
  have h := GalAbs.quotient_apply (g.symm.toAlgHom.comp K.toIntermediateField.val) σ x
  exact (congrArg g h).symm.trans (g.apply_symm_apply _)

lemma inertia_le_iff : u.inertia ≤ Gal K ↔ K.Unram p := by
  have h := Level.unram_iff_ramificationIdx (Fiber.res K u).finite
  rw [Fiber.finite_p, ← FPlace.card_inertiaOver, ← map_inertia] at h
  rw [h, Subgroup.card_eq_one, Subgroup.map_eq_bot_iff]
  rw [Level.ker_res]

lemma eventually_inertia (K : Level) :
    ∀ᶠ p in Filter.cofinite, ∀ u : Above p, u.inertia ≤ Gal K := by
  simpa only [inertia_le_iff, implies_true, forall_const] using K.eventually_unram

open LocalFld WithZero in
private lemma norm_gap {L : Type} [NontriviallyNormedField L] [LocalFld L]
    [NormedAlgebra ℚ_[p] L] {x : L} (h : ‖x‖ < 1) :
    ‖x‖ ≤ (p : ℝ)^(-(localRam ℚ_[p] L : ℝ)⁻¹) := by
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr p.prop.pos
  rw [Real.rpow_neg hp.le, ← Real.inv_rpow hp.le,
    Real.le_rpow_inv_iff_of_pos (norm_nonneg x) (inv_nonneg.mpr hp.le)
      (Nat.cast_pos.mpr (localRam_pos _ _)), Real.rpow_natCast, ← norm_pow,
    ← Padic.norm_p, ← norm_algebraMap' L (p : ℚ_[p]), ← val_le_val, map_pow, val_algebraMap, val_padic_p]
  refine pow_le_pow_left' ?_ _
  rw [← val_lt_one, ← exp_zero] at h
  by_cases z : val L x = 0
  · simp [z]
  rw [← exp_log z] at h ⊢
  rw [exp_lt_exp] at h
  rw [exp_le_exp]
  omega

lemma gap {x : Qbar} (hx : x ∈ E) (h : u.abs x < 1) :
    u.abs x ≤ (p : ℝ)^(-((u.place E).ramificationIdx ℚ : ℝ)⁻¹) := by
  have hw : (u.place E).below ℚ = ratPlace p := by rw [FPlace.below_rat, place_p]
  let := (u.place E).completionAlg hw
  rw [← u.abs_place E ⟨_,hx⟩] at h ⊢
  rw [← ((u.place E).isCompletionTower hw).localRam_eq]
  exact norm_gap h

lemma gap_level {x : Qbar} (hx : x ∈ K.toIntermediateField) (h : u.abs x < 1) :
    u.abs x ≤ (p : ℝ)^(-((Fiber.res K u).finite.ramificationIdx ℚ : ℝ)⁻¹) := by
  rw [← place_level]
  exact u.gap _ hx h

private lemma e_mul_le {L M : Type} [Field L] [Field M] [NumberField L] [NumberField M]
    [Places L] [Places M] [Algebra L M] {w : FPlace M}
    (hur : (w.below L).ramificationIdx ℚ = 1) {d : ℕ} (hd : d ≤ w.ramificationIdx ℚ) :
    Module.finrank ℚ L * d ≤ Module.finrank ℚ M := by
  rw [← Module.finrank_mul_finrank ℚ L M]
  apply Nat.mul_le_mul_left
  apply hd.trans
  rw [FPlace.ramificationIdx_tower ℚ L, hur, one_mul,
    ← (w.below L).sum_ramification_inertia M]
  apply le_trans _ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ ⟨w,rfl⟩))
  exact Nat.le_mul_of_pos_right _ (FPlace.inertiaDeg_pos _ _)

/-- A small positive valuation above an unramified level forces a large field degree. -/
lemma degree_gap (hle : K.toIntermediateField ≤ E) (hur : K.Unram p)
    {x : Qbar} (hx : x ∈ E) (h : u.abs x < 1)
    {d : ℕ} (hl : (p : ℝ)⁻¹ ≤ u.abs x ^ d) :
    K.degree * d ≤ Module.finrank ℚ E := by
  let : Algebra K E := (IntermediateField.inclusion hle).toAlgebra
  have he : d ≤ (u.place E).ramificationIdx ℚ := by
    have hp : 1 < (p : ℝ) := by exact_mod_cast p.prop.one_lt
    have hh := hl.trans (pow_le_pow_left₀ (u.abs.nonneg x) (u.gap E hx h) d)
    rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_neg_one,
      Real.rpow_le_rpow_left_iff hp, neg_mul, neg_le_neg_iff, inv_mul_le_one₀
        (Nat.cast_pos.mpr (FPlace.ramificationIdx_pos _ _))] at hh
    exact_mod_cast hh
  have h1 := Level.unram_iff_ramificationIdx ((u.place E).below K)
  rw [FPlace.p_below, place_p] at h1
  exact e_mul_le (h1.mp hur) he

lemma mem_decomp_iff {σ : GQ} :
    σ ∈ u.decomp ↔ ∀ x, u.abs (σ x) = u.abs x := by
  refine ⟨fun h => u.abs_decomp h, fun h => ?_⟩
  refine Subtype.ext (AbsPlace.ext_abs ?_)
  rintro x
  obtain ⟨x, rfl⟩ := σ.surjective x
  exact (u.abs_smul_apply σ x).trans (h x).symm

end Above

abbrev GChart (E : IntermediateField ℚ Qbar) := Qbar ≃ₐ[E] AlgebraicClosure E

namespace GChart

variable {E : IntermediateField ℚ Qbar} (c : GChart E)

def gen (k L : Type) [Field k] [Field L] [Algebra k L] [IsAlgClosure k L] :
    L ≃ₐ[k] AlgebraicClosure k := IsAlgClosure.equiv ..

def standard (E : IntermediateField ℚ Qbar) : GChart E :=
  let _ : IsAlgClosure E Qbar := by constructor <;> infer_instance
  gen E Qbar

def incl : Qbar →ₐ[ℚ] AlgebraicClosure E :=
  c.toRingEquiv.toRingHom.toRatAlgHom

def pullRaw : GalAbs E →ₜ* GQ := GalAbs.restrict c.incl

lemma pullRaw_apply (σ : GalAbs E) (x : Qbar) :
    c (c.pullRaw σ x) = σ (c x) := GalAbs.restrict_apply c.incl σ x

def pull : GalAbs E →* E.fixingSubgroup :=
  (c.pullRaw.toMonoidHom.codRestrict E.fixingSubgroup (by
    intro σ x
    apply c.injective
    refine (c.pullRaw_apply σ x).trans ?_
    change σ (c (algebraMap E Qbar x)) = c (algebraMap E Qbar x)
    rw [c.commutes, σ.commutes]))

private lemma pull_apply (σ : GalAbs E) (x : Qbar) :
    c ((pull c σ).val x) = σ (c x) :=
  c.pullRaw_apply σ x

lemma pull_bijective : Function.Bijective (pull c) := by
  constructor
  · intro σ τ h
    ext y
    obtain ⟨x, rfl⟩ := c.surjective y
    rw [← pull_apply, ← pull_apply, h]
  · intro g
    let σ := (c.symm.trans (E.fixingSubgroupEquiv g)).trans c
    refine ⟨σ, Subtype.ext (AlgEquiv.ext fun x => c.injective ?_)⟩
    rw [pull_apply]
    change c (g.val (c.symm (c x))) = _
    rw [c.symm_apply_apply]

def gal : E.fixingSubgroup ≃* GalAbs E :=
  (MulEquiv.ofBijective _ c.pull_bijective).symm

lemma continuous_gal : Continuous c.gal := by
  have h : Continuous c.gal.symm :=
    c.pullRaw.continuous.subtype_mk _
  rw [(h.isClosedEmbedding c.gal.symm.injective).isEmbedding.continuous_iff]
  simp [continuous_id]

lemma gal_symm (σ : GalAbs E) (x) :
    c ((c.gal.symm σ).val x) = σ (c x) :=
  pull_apply ..

lemma gal_apply (g : E.fixingSubgroup) (x) :
    c.gal g (c x) = c (g.val x) := by rw [← gal_symm, MulEquiv.symm_apply_apply]

variable [NumberField E] {p : Nat.Primes}

def Frames (u : Above p) (w : FPlace E) := ∀ x, w.absClosure (c x) = u.abs x

open scoped LocalNorm in
lemma exists_frames (w : FPlace E) (hp : w.p = p) :
    ∃ u : Above p, c.Frames u w := by
  have hb : w.below ℚ = ratPlace p := by rw [FPlace.below_rat, hp]
  let := w.completionAlg hb
  let : NormedAlgebra (Place.finite (ratPlace p)).Completion (AlgebraicClosure w.Completion) :=
    NormedAlgebra.restrictScalars (ratPlace p).Completion w.Completion _
  obtain ⟨u, hu⟩ := PlaceOver.exists_embedding (.finite (ratPlace p))
    ((w.prolong.comp c.toAlgHom).toRingHom.toRatAlgHom)
  exact ⟨u, fun x => (hu x).symm⟩

variable {c} {u : Above p} {w : FPlace E}

lemma Frames.place (h : c.Frames u w) : u.place E = w := by
  apply Above.place_of
  intro x
  change _ = u.abs (algebraMap E _ x)
  rw [← h, c.commutes]
  exact (w.absClosure_algebraMap x).symm

lemma Frames.decomp (h : c.Frames u w) (g : E.fixingSubgroup) :
    g.val ∈ u.decomp ↔ c.gal g ∈ w.decomp := by
  rw [Above.mem_decomp_iff, FPlace.mem_decomp_iff, c.surjective.forall]
  simp_rw [gal_apply, h _]

lemma Frames.inertia (h : c.Frames u w) (g : E.fixingSubgroup) :
    g.val ∈ u.inertia ↔ c.gal g ∈ w.inertia := by
  rw [FPlace.mem_inertia_iff, c.surjective.forall, ← h.decomp]
  simp_rw [gal_apply, ← map_sub c, h _]
  rfl

lemma exists_chart (u : Above p) {w : FPlace E} (hw : u.place E = w) :
    ∃ c : GChart E, c.Frames u w := by
  obtain ⟨u', hu'⟩ := (standard E).exists_frames w (hw ▸ u.place_p E)
  obtain ⟨g, hg, e⟩ := u.exists_smul_of_place E u' (hw.trans hu'.place.symm)
  exact ⟨(E.fixingSubgroupEquiv ⟨g, hg⟩).trans (standard E), fun x =>
    (hu' (g x)).trans (e ▸ u.abs_smul_apply g x)⟩

def loc (c : GChart E) (w : FPlace E) : GalAbs w.Completion →* E.fixingSubgroup :=
  c.gal.symm.toMonoidHom.comp w.loc.toMonoidHom

lemma Frames.mem_loc (h : c.Frames u w) (σ : E.fixingSubgroup) :
    σ ∈ (c.loc w).range ↔ σ.val ∈ u.decomp := by
  rw [h.decomp]
  constructor
  · rintro ⟨τ, rfl⟩
    exact ⟨τ, (c.gal.apply_symm_apply _).symm⟩
  · rintro ⟨τ, ht⟩
    exact ⟨τ, (congrArg c.gal.symm ht).trans (c.gal.symm_apply_apply _)⟩

lemma Frames.loc_mem (h : c.Frames u w) (τ : GalAbs w.Completion) :
    (c.loc w τ).val ∈ u.decomp :=
  (h.mem_loc _).mp ⟨_, rfl⟩

lemma Frames.loc_mem_inertia (h : c.Frames u w) (τ : GalAbs w.Completion) :
    (c.loc w τ).val ∈ u.inertia ↔ τ ∈ localInertia w.Completion := by
  rw [h.inertia]
  change c.gal (c.gal.symm (w.loc τ)) ∈ _ ↔ _
  rw [MulEquiv.apply_symm_apply, FPlace.loc_mem_inertia]

open scoped LocalNorm

def embed (c : GChart E) (w : FPlace E) :
    Qbar →ₐ[E] AlgebraicClosure w.Completion :=
  w.prolong.comp c.toAlgHom

lemma Frames.norm (h : c.Frames u w) (x : Qbar) :
    ‖c.embed w x‖ = u.abs x := h x

lemma embed_loc (c : GChart E) (w : FPlace E) (τ : GalAbs w.Completion) (x : Qbar) :
    c.embed w ((c.loc w τ).val x) = τ (c.embed w x) :=
  (congrArg w.prolong (c.gal_symm (w.loc τ) x)).trans (w.loc_apply τ _)

lemma Frames.invariant (h : c.Frames u w) {x : Qbar}
    (hx : ∀ σ ∈ E.fixingSubgroup, σ ∈ u.decomp → σ x = x) :
    ∃ z : w.Completion, algebraMap _ _ z = c.embed w x := by
  change c.embed w x ∈ Set.range (algebraMap w.Completion _)
  rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
  intro τ
  rw [← embed_loc, hx _ (c.loc w τ).property (h.loc_mem τ)]

end GChart
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
