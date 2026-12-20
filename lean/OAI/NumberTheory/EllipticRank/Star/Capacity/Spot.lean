module

public import OAI.NumberTheory.EllipticRank.Star.Capacity.Cone
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sum
public import OAI.NumberTheory.RankCircuits.QPrice.Nonarch

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Star

namespace Capacity
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical

variable {S T I X : Type}

abbrev Rate {S : Type} (W : Finset S → ℝ) := OAI.NumberTheory.ExtendedRiemannHypothesis.Price W (trivAV ℚ)

variable {W : Finset S → ℝ} (p : Rate W)

def currency (x : Obj ℚ S) : ℝ :=
  Quotient.lift (fun r : Raw ℚ S => expBot (p.val r.lay r.val)) (by
    intro x y h
    change x.Rel y at h
    exact congrArg _ (le_antisymm (p.val_le_of_res h.symm.res) (p.val_le_of_res h.res))) x

def funds : Obj ℚ S →* ℝ where
  toFun := currency p
  map_one' := by
    change expBot (p.val (.subsingle _ Unit) (fun _ => 1)) = _
    rw [p.val_one, expBot_zero]
  map_mul' x y := by
    obtain ⟨x,rfl⟩ := x.exists_rep
    obtain ⟨y,rfl⟩ := y.exists_rep
    change expBot (p.val (x.lay.prod y.lay) (tmul x.val y.val)) = _
    rw [p.val_tmul, expBot_add]
    rfl

section
variable [Fintype S] [Nonempty S]

def bank : Spot S where
  q := funds p
  nonneg x := by
    obtain ⟨x,rfl⟩ := x.exists_rep
    exact expBot_nonneg _
  zero := expBot_eq_zero.mpr (p.val_eq_bot.mpr rfl)
  res := by
    intro x y h
    obtain ⟨x,rfl⟩ := x.exists_rep
    obtain ⟨y,rfl⟩ := y.exists_rep
    exact expBot_le_expBot.mpr (p.val_le_of_res h)
  K := Real.exp (W Finset.univ * Real.log 2)
  hp := Real.exp_pos _
  triangle := by
    intro _ _ _ h
    cases h with
    | atSum L a b =>
      refine (expBot_le_expBot.mpr (p.val_add_le (L := L) Finset.univ_nonempty (by simp) a b)).trans ?_
      rw [add_comm, expBot_add, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (expBot_nonneg _)
      rw [expBot_strictMono.monotone.map_max]
      exact max_le (le_add_of_nonneg_right (expBot_nonneg _)) (le_add_of_nonneg_left (expBot_nonneg _))

lemma bank_lot [Finite X] (L : Layout S X) (t : X → ℚ) :
    (bank p).q (lot L t) = expBot (p.val L t) := rfl

end

namespace Spot
open OAI.NumberTheory.RankCircuits
variable (s : Spot S)

lemma scalar [Finite X] (L : Layout S X) (t : X → ℚ) (c : ℚ) :
    s.q (lot L (c • t)) ≤ s.q (lot L t) := by
  rw [show c • t = fun i => t i * c by ext; exact mul_comm ..]
  exact s.res (Layout.res_mul t (L.pure_const _))

lemma eq_zero {x} : s.q x = 0 ↔ x = 0 :=
  ⟨fun h => of_not_not fun g => (s.pos g).ne' h, fun h => by rw [h,s.zero]⟩

def generalized : QPrice S (trivAV ℚ) true 1 where
  val L t := logBot (s.q (lot L t))
  val_eq_bot := logBot_eq_bot.trans (s.eq_zero.trans Raw.obj_zero)
  val_tmul L M t u := by
    change logBot (s.q (lot L t * lot M u)) = _
    rw [map_mul, logBot_mul]
  mono_kernel hf _ h :=
    logBot_mono (s.nonneg _) (s.res ((Layout.res_iff ..).mpr ⟨_,hf,h⟩))
  val_smul L c t := by
    by_cases hc : c = 0
    · subst c; simp [show lot L 0 = 0 from Raw.obj_zero.mpr rfl, s.zero]
    have g := s.scalar L (c • t) c⁻¹
    rw [inv_smul_smul₀ hc] at g
    rw [le_antisymm (s.scalar L t c) g]
    simp [trivAV_eq_one hc]
  binary _ _ := by
    refine ⟨Real.log (2*s.K), ?_⟩
    intro X _ L _ a b
    rw [← expBot_le_expBot, expBot_add, expBot_strictMono.monotone.map_max,
      expBot_logBot (s.nonneg _), expBot_logBot (s.nonneg _), expBot_logBot (s.nonneg _),
      expBot_coe, Real.exp_log (mul_pos (by simp) s.hp), mul_comm _ (2*_),
      mul_assoc, two_mul]
    exact (s.triangle (.atSum L a b)).trans (add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left ..) s.hp.le)
      (mul_le_mul_of_nonneg_left (le_max_right ..) s.hp.le))

def rate : Rate s.generalized.width :=
  s.generalized.toUnitPrice (trivAV_ultra _)

lemma lot_q [Finite X] (L : Layout S X) (t : X → ℚ) :
    s.q (lot L t) = expBot (s.rate.val L t) := (expBot_logBot (s.nonneg _)).symm

end Spot
end Capacity
end OAI.NumberTheory.EllipticRank.Star
