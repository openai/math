module

import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Subfield
import OAI.NumberTheory.Langlands.Place.Prolongation
import OAI.NumberTheory.Langlands.FinPlace.InertiaRestrict
import OAI.NumberTheory.Langlands.FinPlace.FrobRestrict
import OAI.NumberTheory.Langlands.LFieldCountable

/-!
# Contact orbits at places of Q-bar

Dictionary for toric:orbit. We may compute using any Galois
overfield of the label field.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

open _root_.NumberField

/-- An extension to Q-bar of a rational finite place. -/
structure Prolong where
  v : FinPlace ℚ
  av : AbsoluteValue (AlgClosure ℚ) ℝ
  base (x) : av (algebraMap ℚ _ x) = v.toPlace.abv x

namespace Prolong

open ArithmeticGeometry.Langlands

variable (P : Prolong) (K : GField)

section

variable {E : Type} [Field E] [NumberField E] (ι : E →+* AlgClosure ℚ)

private theorem found :
    ∃ w : FinPlace E, (∀ x, w.toPlace.abv x = P.av (ι x)) ∧
      w.restrict (algebraMap ℚ E) = P.v := by
  obtain ⟨w, he, hr⟩ := P.v.toPlace.exists_of_abv (algebraMap ℚ E)
    (P.av.comp ι.injective) (fun x => by
      change P.av (ι.toRatAlgHom _) = _
      rw [AlgHom.commutes, P.base])
  cases w with
  | infinite => rw [Place.restrict_infinite] at hr; cases hr
  | finite w =>
    rw [Place.restrict_finite] at hr
    exact ⟨w, DFunLike.congr_fun he, Place.finite_inj.mp hr⟩

def place : FinPlace E := (found P ι).choose

theorem abv (x) : (P.place ι).toPlace.abv x = P.av (ι x) :=
  (found P ι).choose_spec.1 x

theorem prime : (P.place ι).p = P.v.p := by
  rw [← ((found P ι).choose_spec.2 : (P.place ι).restrict (algebraMap ℚ E) = _),
    FinPlace.p_restrict]
  rfl

theorem exists_place (w : FinPlace E) : ∃ P : Prolong, P.place ι = w := by
  let h := (algebraMap w.Comp (AlgClosure w.Comp)).comp (algebraMap E w.Comp)
  let := h.toAlgebra
  let := ι.toAlgebra
  have : Algebra.IsAlgebraic E (AlgClosure ℚ) := Algebra.IsAlgebraic.tower_top (K := ℚ) E
  let f : AlgClosure ℚ →ₐ[E] AlgClosure w.Comp := IsAlgClosed.lift
  let a := (NormedField.toAbsoluteValue (AlgClosure w.Comp)).comp f.toRingHom.injective
  have e (x) : a (ι x) = w.toPlace.abv x := by
    change ‖f (algebraMap E _ x)‖ = _
    rw [f.commutes]
    exact (norm_algebraMap'' _).trans (w.toPlace.norm_algebraMap _)
  let P : Prolong := ⟨w.restrict (algebraMap ℚ E), a, fun x => by
    rw [FinPlace.abv_restrict, ← ι.toRatAlgHom.commutes]; exact e _⟩
  exact ⟨P, Place.finite_inj.mp (Place.ext fun x => (P.abv ι x).trans (e x))⟩

end

theorem restrict {K L : GField} (le : K ≤ L) :
    (P.place L.emb).restrict (GField.incl le) = P.place K.emb := by
  refine Place.finite_inj.mp (Place.ext fun x => ?_)
  change ((P.place L.emb).restrict _).toPlace.abv x = (P.place K.emb).toPlace.abv x
  rw [FinPlace.abv_restrict, P.abv, P.abv, GField.emb_incl]

/-- Absolute inertia / arithmetic Frobenius lift, in terms of
the corresponding prime ideal on the ring of integers. -/
@[expose] def Inertial (σ : AbsGal ℚ) : Prop :=
  ∀ x, IsIntegral ℤ x → P.av (σ x - x) < 1

@[expose] def Frobenius (σ : AbsGal ℚ) : Prop :=
  ∀ x, IsIntegral ℤ x → P.av (σ x - x ^ P.v.p.val) < 1

private theorem test (σ : AbsGal ℚ) (m : ℕ) :
    (∀ x, IsIntegral ℤ x → P.av (σ x - x ^ m) < 1) ↔
    ∀ K : GField, ∀ x : 𝓞 K, K.proj σ • x - x ^ m ∈ (P.place K.emb).asIdeal := by
  simp only [← FinPlace.abv_int_lt_one_iff]
  change _ ↔ ∀ K, ∀ x : 𝓞 (K : GField), (P.place K.emb).toPlace.abv
    (K.proj σ x - (x : K) ^ m) < 1
  simp only [P.abv, map_sub, map_pow, GField.emb_proj]
  constructor
  · intro h K x; exact h _ (x.property.map K.emb.toIntAlgHom)
  · intro h x hx
    obtain ⟨K, y, rfl⟩ := GField.exists_emb x
    exact h K ⟨y, (isIntegral_algHom_iff K.emb.toIntAlgHom K.emb.injective).mp hx⟩

theorem inertial_iff (σ : AbsGal ℚ) :
    P.Inertial σ ↔ ∀ K : GField, K.proj σ ∈ (P.place K.emb).inertia ℚ := by
  have h := P.test σ 1
  simp only [pow_one] at h
  exact h

theorem frobenius_iff (σ : AbsGal ℚ) :
    P.Frobenius σ ↔ ∀ K : GField, IsArithFrobAt (𝓞 ℚ) (K.proj σ) (P.place K.emb).asIdeal := by
  simp only [Frobenius, P.test, Price.frobenius_iff, P.prime]


private theorem simultaneous (r : ∀ K : GField, K.G → Prop)
    (res : ∀ {L M : GField} (le : L ≤ M) {σ}, r M σ → r L (GField.res le σ))
    {s : Set (AbsGal ℚ)} (hs : IsClosed s)
    (ne : ∀ K : GField, ∃ σ ∈ s, r K (K.proj σ)) :
    ∃ σ ∈ s, ∀ K : GField, r K (K.proj σ) := by
  let t (K : GField) := s ∩ K.proj ⁻¹' {σ | r K σ}
  have h (K) : IsClosed (t K) :=
    hs.inter ((isClosed_discrete _).preimage K.continuous_proj)
  have hh : Antitone t := by
    rintro K L le σ ⟨hσ, hr⟩
    exact ⟨hσ, by simpa [GField.res_proj] using res le (σ := L.proj σ) hr⟩
  obtain ⟨σ, hσ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    t hh.directed_ge ne (fun K => (h K).isCompact) h
  exact ⟨σ, (Set.mem_iInter.mp hσ ⊥).1, fun K => (Set.mem_iInter.mp hσ K).2⟩

theorem exists_frobenius : ∃ σ, P.Frobenius σ := by
  simp only [frobenius_iff]
  refine (simultaneous (fun K σ => IsArithFrobAt _ σ _) ?_ isClosed_univ ?_).imp
    (fun _ h => h.2)
  · intro L M le σ
    exact FinPlace.isArithFrobAt_restrict _ (Subsingleton.elim _ _)
      (P.restrict le) (fun x => (GField.incl_res le _ x).symm)
  · intro K
    obtain ⟨σ, h⟩ := K.surjective_proj ((P.place K.emb).arFrob ℚ)
    exact ⟨σ, Set.mem_univ _, by rw [h]; exact (P.place K.emb).isArithFrobAt ℚ⟩

theorem inertia_proj : ((P.place K.emb).inertia ℚ : Set K.G) =
    K.proj '' {σ | P.Inertial σ} := by
  ext τ
  constructor
  · intro hτ
    let s := K.proj ⁻¹' {τ}
    let r (L : GField) (u) := u ∈ (P.place L.emb).inertia ℚ
    have res {L M : GField} (le : L ≤ M) {σ} (h : r M σ) : r L (GField.res le σ) := by
      unfold r
      rw [← P.restrict le]
      exact FinPlace.inertia_of_commutes _ _ (GField.incl_res le σ) h
    refine (simultaneous r res (s := s) (isClosed_singleton.preimage K.continuous_proj) ?_).imp
      (fun σ h => ⟨(P.inertial_iff σ).mpr h.2, h.1⟩)
    intro L
    let M := K ⊔ L
    have le : K ≤ M := le_sup_left
    let := (GField.incl le).toAlgebra
    change τ ∈ (P.place K.emb).inertia ℚ at hτ
    rw [← FinPlace.map_inertia ℚ (show (P.place M.emb).restrict (algebraMap K M) = _
      from P.restrict le)] at hτ
    obtain ⟨σ, h, rfl⟩ := hτ
    obtain ⟨σ, rfl⟩ := M.surjective_proj σ
    refine ⟨σ, ?_, by simpa using res (show L ≤ M from le_sup_right) h⟩
    change _ = _
    rw [← GField.res_proj le]
    exact AlgEquiv.ext fun x => (GField.incl le).injective
      ((GField.incl_res le _ _).trans (((M.proj σ).restrictNormal_commutes K x).symm))
  · rintro ⟨σ, h, rfl⟩
    exact (P.inertial_iff _).mp h K

variable {K} {L : LField} (le : L ≤ K.toLField)

/-- Restricting along a label. -/
theorem place_label (g : K.G) :
    P.place (fieldLabel le g) =
      (P.place K.emb).restrict (poolMap (LField.incl le) g) :=
  Place.finite_inj.mp <| Place.ext fun x => by
    change (P.place _).toPlace.abv _ = ((P.place _).restrict _).toPlace.abv _
    rw [P.abv, FinPlace.abv_restrict, P.abv]
    rfl

/-- Matching via absolute inertia. -/
theorem matched_iff {φ : AbsGal ℚ} (hf : P.Frobenius φ) (j : ℤ) (g h : K.G) :
    (∃ b ∈ pool (fixer (LField.incl le)) h, Matched (P.place K.emb) j g b) ↔
      ∃ i, P.Inertial i ∧ ∀ x, fieldLabel le h x =
        (i * φ ^ (-j)) (fieldLabel le g x) := by
  have mf := matched_lift ((P.frobenius_iff φ).mp hf K) (-j)
  rw [zpow_neg]
  simp only [zpow_neg, inv_inv] at mf
  have step (i : AbsGal ℚ) (x : K) :
      (i * (φ ^ j)⁻¹) (K.emb x) =
        K.emb ((K.proj i * (K.proj φ ^ j)⁻¹) x) := by
    rw [← K.emb_proj, map_mul, map_inv, map_zpow]
  constructor
  · rintro ⟨b, hb, hm⟩
    obtain ⟨i, hi, hi'⟩ := (P.inertia_proj K).le ((mf b g).mp hm.symm)
    refine ⟨i, hi, fun x => ?_⟩
    rw [← (fieldLabel_eq le ..).mpr hb]
    change _ = (i * (φ ^ j)⁻¹) (K.emb (g.symm _))
    rw [step, hi', mul_inv_cancel_right, AlgEquiv.mul_apply, g.apply_symm_apply]
    rfl
  · rintro ⟨i, hi, e⟩
    refine ⟨g * (K.proj φ ^ j) * (K.proj i)⁻¹, (fieldLabel_eq le ..).mp ?_, ?_⟩
    · ext x
      rw [e]
      change K.emb ((g * (K.proj φ ^ j) * (K.proj i)⁻¹)⁻¹ _) =
        (i * _) (K.emb (g.symm _))
      rw [step, mul_inv_rev, inv_inv, mul_inv_rev, ← mul_assoc]
      rfl
    · nth_rw 1 [← neg_neg j]
      apply Matched.symm
      rw [mf, mul_assoc, mul_inv_rev, inv_inv, inv_mul_cancel_right]
      exact (P.inertial_iff _).mp hi K

theorem coefficient [BoxBranchAPI] {g h : K.G} {j : ℤ}
    (hm : ∃ b ∈ pool (fixer (LField.incl le)) h, Matched (P.place K.emb) j g b)
    (hne : j ≠ 0 ∨ fieldLabel le g ≠ fieldLabel le h) :
    let w := P.place (fieldLabel le g)
    let c := poolCoeff (coeff (P.place K.emb)) (fixer (LField.incl le)) j g h
    let l := logPrime P.v.p
    w = P.place (fieldLabel le h) ∧
    (j ≠ 0 → c = l / w.absRamIdx * min 1 (Real.exp (j * l))) ∧
    (j = 0 → ∀ π : 𝓞 L, w.intValuation π = WithZero.exp (-1) →
      P.av (fieldLabel le g π - fieldLabel le h π) = Real.exp (-c)) := by
  simp only [Ne, fieldLabel_eq] at hne
  obtain ⟨h₁, h₂, h₃⟩ := poolFormula _ _ (LField.incl le) (mem_fixer _) hm hne
  rw [P.prime] at h₂
  rw [place_label, place_label]
  refine ⟨h₁, h₂, fun hj π hπ => ?_⟩
  obtain ⟨hn, he⟩ := h₃ hj π hπ
  rw [he, neg_neg, Real.exp_log (((P.place K.emb).toPlace.abv.pos_iff).mpr hn), P.abv,
    map_sub K.emb]
  rfl

end Prolong

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
