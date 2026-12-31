module

public import OAI.NumberTheory.Langlands.PlacesFrobenius
public import OAI.NumberTheory.Langlands.Place.OfEmb
public import OAI.NumberTheory.Langlands.AbsGal.DegreeSurjective
public import OAI.NumberTheory.Langlands.GaloisMap

import OAI.NumberTheory.Langlands.ClosureHom.ClosureContinuous
import OAI.NumberTheory.Langlands.ClosureHom.Coset
import OAI.NumberTheory.Langlands.FinPlace.Residue
import OAI.NumberTheory.Langlands.RingHom.IsGalois.GalRestrict
import OAI.NumberTheory.Langlands.DegreeMap
import OAI.NumberTheory.Langlands.ResidueGalSurjective

/-!
# Local projection of inertia and arithmetic Frobenius

Let `L/K` be an extension of number fields and `i : L → k̄` a local
embedding over a completion `g : K → k`, inducing a finite place `w` of L.
We compare the actions of `G_k` and of `Gal(L/K)` via `i`. Formulating the
comparison directly via `i` lets us specialize easily to different choices
of lifts or models of the extension.
-/

public noncomputable section

open NumberField

namespace OAI.NumberTheory.Langlands.FinPlace

variable {K L k : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [NontriviallyNormedField k] [LocalFld k] [IsUltrametricDist k]

/-- Hypotheses for the comparison lemmas. -/
structure Induces (w : FinPlace L) (g : K →+* k) (i : L →+* AlgClosure k) : Prop where
  dense : DenseRange g
  comm (x) : i (algebraMap K L x) = algebraMap k _ (g x)
  norm (y) : ‖i y‖ = w.toPlace.abv y

namespace Induces

open Langlands

variable {w : FinPlace L} {g : K →+* k} {i : L →+* AlgClosure k}
  (h : w.Induces g i)
include h

omit [NumberField K] in
lemma ofEmb : Place.ofEmb i = w.toPlace :=
  Place.ext fun y => (Place.abv_ofEmb i y).trans (h.norm y)

lemma norm_base (x : K) :
    ‖g x‖ = (w.restrict (algebraMap K L)).toPlace.abv x := by
  rw [abv_restrict, ← h.norm, h.comm, norm_algebraMap'']

omit h in
private lemma rc_le {A B : Type} [NontriviallyNormedField A] [LocalFld A] [IsUltrametricDist A]
    [NontriviallyNormedField B] [LocalFld B] [IsUltrametricDist B]
    (s : A →+* B) (hs : Isometry s) : resCard A ≤ resCard B := by
  rw [s.local_resCard_eq hs.continuous]
  exact Nat.le_self_pow (s.local_resDegree_pos hs.continuous).ne' _

lemma q : (w.restrict (algebraMap K L)).q = resCard k := by
  let v := (w.restrict (algebraMap K L)).toPlace
  rw [← resCard_comp]
  obtain ⟨s, hs, -⟩ := exists_extend_isometry g (algebraMap K v.Comp)
    h.dense fun x => by rw [v.norm_algebraMap, h.norm_base]
  exact le_antisymm (rc_le _ (v.isometry_extend _ h.norm_base)) (rc_le s hs)

lemma mem_decomp_iff (σ : Gal(L/K)) :
    σ ∈ w.decomp K ↔ ∃ t : AbsGal k, ∀ y, t (i y) = i (σ y) := by
  rw [w.toPlace.mem_decomp_iff, ← h.ofEmb, Place.restrict_ofEmb, eq_comm]
  exact ClosureHom.ofEmb_eq_iff _ _ h.dense h.comm (fun x => by
    change i (σ _) = _
    rw [σ.commutes, h.comm])

open IsLocalRing

lemma frob_pow {σ : Gal(L/K)} {t : AbsGal k} (ht : ∀ y, t (i y) = i (σ y))
    (n : ℕ) (hn : AbsGal.degree k t = .ofAdd n) (x : 𝓞 L) :
    σ • x - x ^ ((w.restrict (algebraMap K L)).q ^ n) ∈ w.asIdeal := by
  let x' : integers (AlgClosure k) := ⟨i x, by
    rw [mem_integers, h.norm]
    exact w.abv_int_le_one x⟩
  have hm : integers.gal k _ t x' - x' ^ (resCard k ^ n) ∈
      maximalIdeal (integers (AlgClosure k)) := by
    rw [← residue_eq_zero_iff, map_sub, sub_eq_zero, ← residueGal_residue,
      residueGal_eq_frob, hn, ZHat.frob_natCast, finiteFrob_pow_apply, map_pow]
    rfl
  rw [h.q, ← w.abv_int_lt_one_iff, ← h.norm]
  change ‖i (σ (x : L) - (x : L)^_)‖ < 1
  rw [map_sub, ← ht, map_pow]
  change ‖t x' - _‖ < 1
  rw [← integers.coe_gal]
  exact integers.mem_maximalIdeal.mp hm

lemma isArithFrobAt {σ : Gal(L/K)} {t : AbsGal k} (ht : ∀ y, t (i y) = i (σ y))
    (hn : AbsGal.degree k t = .ofAdd 1) :
    IsArithFrobAt (𝓞 K) σ w.asIdeal := by
  intro x
  have he := h.frob_pow ht 1 (by simpa using hn) x
  rwa [pow_one, FinPlace.q, Ideal.absNorm_apply, Submodule.cardQuot_apply] at he

lemma mem_inertia {σ : Gal(L/K)} {t : AbsGal k} (ht : ∀ y, t (i y) = i (σ y))
    (hn : t ∈ AbsGal.inertia k) : σ ∈ w.inertia K :=
  fun x => by simpa using h.frob_pow ht 0 (by
    rw [(AbsGal.mem_inertia _ _).mp hn]; simp) x

/-- Factorization through a compatible local closure embedding. -/
lemma exists_locLift :
    ∃ b : ClosureHom k w.Comp, Continuous b.base ∧
      ∀ y, b.bar (i y) = algebraMap w.Comp _ (algebraMap L _ y) := by
  obtain ⟨j, hj, he⟩ := exists_extend_isometry g
    ((algebraMap L w.Comp).comp (algebraMap K L)) h.dense
    (fun x => by rw [RingHom.comp_apply, Place.norm_algebraMap, h.norm_base, abv_restrict])
  let b := ClosureHom.of j
  have hc : Continuous b.base := hj.continuous
  have hf := b.base.finite_of_continuous_local hc
  let i' := (b.emb hf).comp (algebraMap L _)
  have h' (y) : b.bar (i' y) = algebraMap w.Comp _ (algebraMap L _ y) := b.bar_emb hf _
  have h₂ : w.Induces g i' := {
    dense := h.dense
    comm := fun x => by
      apply b.bar.injective
      rw [h', b.commutes]
      exact congrArg (algebraMap w.Comp _) (he x).symm
    norm := fun y => by
      rw [← (b.isometry_bar hc).norm_map_of_map_zero (map_zero _), h',
        norm_algebraMap'', Place.norm_algebraMap] }
  obtain ⟨t, ht⟩ := (ClosureHom.ofEmb_eq_iff _ _ h.dense h.comm h₂.comm).mp
    (h.ofEmb.trans h₂.ofEmb.symm)
  exact ⟨b.comp (.auto t), hc, fun y => by
    change b.bar (t (i y)) = _
    rw [ht, h']⟩

omit h in
private lemma degree_adjust {n : ℕ} (hn : 0 < n) (x : Multiplicative ZHat) :
    ∃ r : Fin n, ∃ y : Multiplicative ZHat, x * y ^ n = .ofAdd r.val := by
  let f (p : Fin n × ZHat) := (p.1.val : ZHat) + n • p.2
  have hc : Continuous f :=
    ((continuous_of_discreteTopology (f := fun r : Fin n => (r.val : ZHat))).comp continuous_fst).add
      (continuous_snd.const_smul n)
  have hx : x.toAdd ∈ Set.range f :=
    ZHat.denseRange_natCast.induction_on x.toAdd (isCompact_range hc).isClosed fun m =>
      ⟨(⟨m % n, Nat.mod_lt _ hn⟩, ↑(m / n)), by
        simpa [f, nsmul_eq_mul] using congrArg (Nat.cast (R := ZHat)) (m.mod_add_div n)⟩
  obtain ⟨⟨r, y⟩, he⟩ := hx
  refine ⟨r, .ofAdd (-y), ?_⟩
  change x.toAdd + n • -y = ↑r.val
  rw [← he]; simp [f]

/-- Every decomposition automorphism is realized at a nonnegative degree
strictly below the residue degree. -/
lemma exists_degree_lt {σ : Gal(L/K)} (hσ : σ ∈ w.decomp K) :
    ∃ (n : Fin (w.inertiaDeg K)) (t : AbsGal k),
      AbsGal.degree k t = .ofAdd n.val ∧ ∀ y, t (i y) = i (σ y) := by
  obtain ⟨t, ht⟩ := (h.mem_decomp_iff σ).mp hσ
  obtain ⟨b, hc, hb⟩ := h.exists_locLift
  obtain ⟨n, y, hy⟩ := degree_adjust (w.inertiaDeg_pos K) (AbsGal.degree k t)
  obtain ⟨s, rfl⟩ := AbsGal.degree_surjective w.Comp y
  have hd : resDegree k w.Comp = w.inertiaDeg K := by
    rw [resDegree, resCard_comp, ← h.q,
      ← q_pow_inertiaDeg (K := K) (w := w) rfl, Nat.log_pow (one_lt_q _)]
  refine ⟨n, t * b.galMap s, ?_, fun x => ?_⟩
  · rw [map_mul, AbsGal.degree_galMap b hc, hd, hy]
  · rw [AlgEquiv.mul_apply, ← ht]
    congr 1
    apply b.bar.injective
    rw [b.bar_galMap, hb, s.commutes]

open Polynomial in
omit h in
private lemma not_all_pow {R : Type} [CommRing R] [IsDomain R] [Finite R]
    {m : ℕ} (hm : 1 < m) (hc : m < Nat.card R) (ha : ∀ x : R, x ^ m = x) : False := by
  let := Fintype.ofFinite R
  have hne : (X ^ m - X : R[X]) ≠ 0 := by
    intro e
    simpa [hm.ne] using congrArg (fun p => coeff p 1) e
  have hb := card_le_degree_of_subset_roots (p := (X ^ m - X : R[X])) (Z := Finset.univ)
    (fun x _ => (mem_roots hne).mpr (by simp [IsRoot, ha]))
  apply hc.not_ge
  simpa [Nat.card_eq_fintype_card, hm.le] using hb.trans (natDegree_sub_le ..)

lemma mem_inertia_iff (σ : Gal(L/K)) :
    σ ∈ w.inertia K ↔ ∃ t ∈ AbsGal.inertia k, ∀ y, t (i y) = i (σ y) := by
  refine ⟨fun hσ => ?_, fun ⟨t, ht, he⟩ => h.mem_inertia he ht⟩
  obtain ⟨n, t, hn, ht⟩ := h.exists_degree_lt (w.inertia_le_decomp K hσ)
  suffices n.val = 0 from ⟨t, by simp [AbsGal.mem_inertia, hn, this], ht⟩
  let v := w.restrict (algebraMap K L)
  by_contra h0
  apply not_all_pow (R := 𝓞 L ⧸ w.asIdeal) (m := v.q ^ n.val)
    (one_lt_pow₀ v.one_lt_q h0)
  · change _ < w.q
    rw [← q_pow_inertiaDeg (v := v) rfl]
    exact pow_lt_pow_right₀ v.one_lt_q n.isLt
  · intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_pow]
    exact (Ideal.Quotient.eq.mpr (h.frob_pow ht n.val hn x)).symm.trans
      (Ideal.Quotient.eq.mpr (hσ x))

variable (r : AbsGal k →* Gal(L/K)) (hr : ∀ t x, t (i x) = i (r t x))
include hr

lemma range_eq : r.range = w.decomp K := by
  ext σ
  rw [h.mem_decomp_iff]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, hr t⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, AlgEquiv.ext fun x => i.injective ((hr t x).symm.trans (ht x))⟩

lemma map_inertia : (AbsGal.inertia k).map r = w.inertia K := by
  ext σ
  rw [h.mem_inertia_iff]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, hr t⟩
  · rintro ⟨t, ht, he⟩
    exact ⟨t, ht, AlgEquiv.ext fun x => i.injective ((hr t x).symm.trans (he x))⟩

omit hr

variable [IsGalois K L]

omit [NumberField K] in
lemma exists_intertwine (t : AbsGal k) : ∃ σ : Gal(L/K), ∀ y, t (i y) = i (σ y) := by
  obtain ⟨σ, hσ⟩ := ((RingHom.isGalois_algebraMap K L).mpr inferInstance).exists_pre
    i (t.toRingHom.comp i) (RingHom.ext fun x => by
      change i _ = t (i (algebraMap K L _))
      rw [h.comm, t.commutes])
  exact ⟨RingHom.galEquiv K L σ, fun y => (hσ y).symm⟩

lemma aFrob_apply (hu : w.ramIdx K = 1) (x) :
    AbsGal.aFrob k (i x) = i (w.arFrob K x) := by
  obtain ⟨σ, hσ⟩ := h.exists_intertwine (AbsGal.aFrob k)
  rw [hσ, arFrob_unique hu (h.isArithFrobAt hσ (AbsGal.degree_aFrob k))]

lemma inertia_apply (hu : w.ramIdx K = 1) {t : AbsGal k} (ht : t ∈ AbsGal.inertia k) (x) :
    t (i x) = i x := by
  obtain ⟨σ, hσ⟩ := h.exists_intertwine t
  have hm := h.mem_inertia hσ ht
  rw [← card_inertia, Subgroup.card_eq_one] at hu
  rw [hu, Subgroup.mem_bot] at hm
  rw [hσ, hm]; rfl

end Induces

omit [NumberField K] in
lemma exists_induces (g : K →+* k) (hg : DenseRange g) (i : L →+* AlgClosure k)
    (hi : ∀ x, i (algebraMap K L x) = algebraMap k _ (g x)) :
    ∃ w, Induces w g i := by
  obtain ⟨w, hw, -⟩ := Place.ofEmb_finite i
  exact ⟨w, hg, hi, fun x => by rw [hw, Place.abv_ofEmb]⟩

end OAI.NumberTheory.Langlands.FinPlace
