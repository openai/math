module

public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.Imbalance
public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.TranslateAction

/-!
# The swirl bridge
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags FlagInterpolation
open scoped Matrix.Norms.Elementwise

open Nonstandard Availability

open Grid ValuedLattice Band
local notation "O" => ℤ_[2]

abbrev sole {I R : Type} (x : I → R) : Matrix I Unit R := Matrix.of (fun i _ => x i)

lemma splinter {I : Type} [Fintype I] {r : ℕ} {x : I → O}
    (h : ‖x‖ = ((2:ℝ)^r)⁻¹) :
    ∃ (V : Matrix I Unit O) (W : Matrix Unit I O), sole x = V * ((2^r : O) • (1 : Matrix Unit Unit O)) ∧ W * V = (1 : Matrix Unit Unit O) := by
  classical
  have d (i : I) : (2:O)^r ∣ x i := by
    have p := (norm_le_pi_norm x i).trans h.le
    have g := (PadicInt.norm_le_pow_iff_mem_span_pow (x i) r).mp (by simpa using p)
    simpa using Ideal.mem_span_singleton.mp g
  choose y a using d
  have f : x = (2^r : O) • y := funext a
  rw [f,norm_smul,norm_pow,show ‖(2:O)‖ = (2:ℝ)⁻¹ by simpa using (@PadicInt.norm_p 2 _),
    inv_pow,mul_eq_left₀ (by positivity)] at h
  obtain ⟨i,n⟩ := Function.ne_iff.mp (norm_pos_iff.mp (show 0 < ‖y‖ from h.symm ▸ zero_lt_one))
  have : Nonempty I := ⟨i⟩
  obtain ⟨j,m⟩ := Finite.exists_max (fun i => ‖y i‖)
  have q : IsUnit (eye O j * sole y) := by
    rw [Matrix.isUnit_iff_isUnit_det,det_unique]
    rw [mul_apply]
    simp only [eye_apply,sole,of_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true]
    apply PadicInt.isUnit_iff.mpr
    exact le_antisymm (PadicInt.norm_le_one _) (h ▸ ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr m))
  obtain ⟨A,e⟩ := isUnit_iff_exists_inv'.mp q
  exact ⟨sole y,A * eye O j, by rw [Matrix.mul_smul,Matrix.mul_one,f];rfl, by rwa [Matrix.mul_assoc]⟩

abbrev singleAction [M : World] (i : Ix) : Ix := ☆(FI.of Bool) |> (Ix.sum · i)

abbrev translateCoeffs [M : World] (i : Ix) :=
  ★((⬡(singleAction i)).α → i.α → O)

abbrev translateMatrix [M : World] [Arith M] [BandRules M] (i : Ix) (x : translateCoeffs i) (j : (singleAction i).E) :=
  asMat O i.E Unit ✧(sole (x j))

lemma imbalanced : ∀ᵂ M, ∀ [BandRules M] {k : ★ℝ} {r d : ★ℕ} (i : Ix) [Finite i.E] (x : translateCoeffs i),
    ☆(swirl r d x) → 0 < d → Subpower k (d : ★ℝ) → Imbalanced k r (translateMatrix i x) := by
  eventually M =>
  intro _ k r d i _ x swirl pos sub
  unfold translateMatrix
  constructor
  · obtain ⟨B,C,e,m⟩ : ∃ B C : iMat O i.E i.E,
        ☆(B * C = (d : O) • (1 : Matrix i.α i.α O)) ∧
        ☆(∀ j, B.col j = x (.inr j)) := by
      transfer [swirl]; obtain ⟨_,h⟩ := swirl.2; exact ⟨_,_,h,fun _ => rfl⟩
    refine ⟨asMat O i.E i.E B,⟨asMat O i.E i.E C,(d : ★ℤ),?_,?_,?_⟩,?_⟩
    · transfer [pos]; positivity
    · exact sub.of_le (by transfer; simp)
    · unfold oil
      lin_transfer [e]
      intro e; rw [e]
      ext a b
      rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply]
      by_cases h : a = b <;> simp [Matrix.one_apply,h]
    intro j
    obtain ⟨q,g⟩ : ∃ q : (singleAction i).E, ☆(B.col j = x q) := by transfer [m]; exact ⟨_,m _⟩
    refine ⟨q,?_⟩
    ext a b
    rw [mul_apply]
    simp only [pin_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    lin_transfer [g]
    intro h; exact congrFun h a
  unfold TemperatureBound ice
  lin_transfer [swirl]
  intro h; exact ⟨_,_,splinter h.1⟩

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
