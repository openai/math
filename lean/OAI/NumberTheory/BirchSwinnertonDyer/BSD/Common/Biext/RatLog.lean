module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.HeightFactsAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RatNormPrescribe

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

namespace Biext

variable {A B : GS ℚ} (M : Biext A B)

def adicLog (x : (M.obj (.id ℚ)).E) (p : Nat.Primes) : ℝ :=
  M.logNorm (algebraMap ℚ ℚ_[p]) (M.map (algebraMap ℚ ℚ_[p]) rfl x)

lemma localLog_rat (x : (M.obj (.id ℚ)).E) (v : Place ℚ) :
    M.localLog (.id ℚ) v x =
      M.logNorm (algebraMap ℚ v.Completion) (M.map (algebraMap ℚ v.Completion) rfl x) := by
  have h : v.localDegree = 1 := by
    cases v with
    | finite p => exact Module.finrank_self ℚ_[p]
    | infinite _ => exact Module.finrank_self ℝ
  rw [localLog,h,one_smul]
  rfl

variable [A.IsAV] [B.IsAV] (x : (M.obj (.id ℚ)).E)

lemma adicLog_finite : (Function.support (M.adicLog x)).Finite := by
  have inj : Function.Injective (fun p : Nat.Primes => (Place.finite p : Place ℚ)) :=
    fun _ _ h => Place.finite.inj h
  refine (((M.heightFacts _).finite x).preimage inj.injOn).subset (fun p h => ?_)
  show M.localLog _ (.finite p) x ≠ 0
  rw [M.localLog_rat]
  exact h

lemma adicLog_correction
    (h : ∀ p : Nat.Primes, ∃ a : ℚ_[p]ˣ, Real.log ‖(a : ℚ_[p])‖ = M.adicLog x p) :
    ∃ a : ℚˣ, ∀ p : Nat.Primes, Real.log ‖algebraMap ℚ ℚ_[p] a‖ = M.adicLog x p := by
  choose c hc using h
  have fin : Set.Finite {p : Nat.Primes | ‖(c p : ℚ_[p])‖ ≠ 1} := by
    refine (M.adicLog_finite x).subset (fun p ne hz => ne ?_)
    rw [← Real.exp_log (norm_pos_iff.mpr (c p).ne_zero),hc,hz,Real.exp_zero]
  obtain ⟨a,ha⟩ := exists_rat_prescribe_norm c fin
  exact ⟨a,fun p => by rw [ha,hc]⟩

lemma real_eq_of_zero (h : ∀ p, M.adicLog x p = 0) :
    M.logNorm (algebraMap ℚ ℝ) (M.map (algebraMap ℚ ℝ) rfl x) =
      -M.height (.id ℚ) ((M.obj _).fst x) ((M.obj _).snd x) := by
  rw [(M.heightFacts _).eq, neg_neg, finsum_eq_single _ (.infinite ratInf), localLog_rat]
  · rfl
  rintro (p | w) hw
  · rw [localLog_rat]
    exact h p
  · exact False.elim (hw (congrArg Place.infinite (Subsingleton.elim _ _)))

end Biext
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
