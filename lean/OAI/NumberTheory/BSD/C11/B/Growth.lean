module

public import OAI.NumberTheory.BSD.C11.B.QDegree
public import OAI.NumberTheory.BSD.C11.B.Biform
public import OAI.NumberTheory.BSD.Prob.Energy.Defs
public import OAI.NumberTheory.ShaFiniteness.Flags.Maps
import OAI.NumberTheory.BSD.Prob.Energy.Probe
import OAI.NumberTheory.ShaFiniteness.Flags.Push

/-!
# Growth control on raw error from EI payoff

A form of optimizer payoff sufficient to control the bare error biform.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.QDegree
open HeckeWeil.AR ShaFiniteness QHerm MeasureTheory
open scoped Matrix.Norms.Frobenius

variable {ι κ : Type} [Fintype ι] [Fintype κ] {L M : Type*} [RankLat L] [RankLat M]

/-- Scalar optimizer at test [y] is also regular for degree at [x],
with lower bound by the Euler. -/
public structure Pays (D : QDegree ι L) (e : Biform ι) : Prop where
  max (y) : (D.probe y).Maximizer (D.probe y).probe
  reg (x y) : (D.probe x).Regular (D.probe y).probe
  pay (x y) : e (rankOne x) (rankOne y) ≤ (D.probe x).spread (D.probe y).probe

variable {D : QDegree ι L} {e : Biform ι}

/-- Global one-sided estimate from optimizer payoff and energy bound. -/
public lemma Pays.global (h : D.Pays e) {δ : ℝ} (hδ : 0 ≤ δ)
    (hE : ∀ x, (D.probe x).energy ≤ δ * ‖x‖^4) (x y : QCol ι) :
    e (rankOne x) (rankOne y) ≤ 2 * δ * ‖x‖^2 * ‖y‖^2 := by
  have hk (z) : size (D.probe z).probe ≤ Real.sqrt (2 * δ) * ‖z‖^2 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [(h.max z).size_sq, mul_pow, Real.sq_sqrt (by positivity), ← pow_mul]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hE z) (by norm_num)
  apply le_trans (h.pay x y)
  apply le_trans ((h.max x).supports.spread_le (h.reg x y))
  apply le_trans (pair_le ..)
  apply le_trans (mul_le_mul (hk x) (hk y) (size_nonneg _) (by positivity))
  rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (by positivity), ← mul_assoc]


lemma map_regular {f : L → M} (g : Grade 1 f)
    (d : Degree L) (u : Degree M)
    (reg : ∀ U, d.reg U → u.reg (f U))
    (eq : ∀ U, d.reg U → u.d (f U) = d.d U)
    {z : F L} (hz : d.Regular z) :
    u.Regular (pushF f z) ∧ u.spread (pushF f z) = d.spread z := by
  have eq_top : u.d ⊤ = d.d ⊤ := by rw [← g.top, eq _ d.reg_top]
  have hae : layer u.d (pushF f z) =ᵐ[volume] layer d.d z := by
    filter_upwards [hz.reg] with t ht
    rw [layer, layer, pushF, g.toPush.cut_push, eq _ ht, eq_top]
  refine ⟨⟨?_, hz.int.congr hae.symm⟩, integral_congr_ae hae⟩
  filter_upwards [hz.reg] with t ht
  rw [pushF, g.toPush.cut_push]
  exact reg _ ht


/-- If y extends with identical energy and all probe evaluations extend
by a restriction rule along a cylinder lift, the upper bound can be
taken to depend only on the restriction. -/
public lemma Pays.cylinder (h : D.Pays e)
    {D' : QDegree κ M} {e' : Biform κ} (h' : D'.Pays e')
    {f : L → M} (g : Grade 1 f)
    (proj : QCol κ → QCol ι)
    (reg : ∀ U, D.reg U → D'.reg (f U))
    (eq : ∀ U, D.reg U → ∀ z, (D'.probe z).d (f U) = (D.probe (proj z)).d U)
    (y : QCol κ)
    (hen : (D'.probe y).energy = (D.probe (proj y)).energy) (x : QCol ι) :
    ∃ B, ∀ z, proj z = x → e' (rankOne z) (rankOne y) ≤ B := by
  let F := (D.probe (proj y)).probe
  have k (z) :=
    map_regular g (D.probe (proj z)) (D'.probe z) reg
      (fun U hU => eq U hU z) (h.reg (proj z) (proj y))
  have fmax : (D'.probe y).Maximizer (pushF f F) := by
    refine ⟨(k y).1, ?_⟩
    have he : (D'.probe y).obj (pushF f F) = (D'.probe y).energy := by
      rw [hen, ← (h.max _).obj_eq, Degree.obj,Degree.obj,(k y).2,pushF,g.size_push_sq,one_mul]
    rw [he]
    exact (h'.max y).finite.bound
  refine ⟨(D.probe x).spread F, ?_⟩
  rintro z rfl
  rw [← (k z).2, fmax.eq_probe]
  exact h'.pay z y

end OAI.NumberTheory.BSD.QDegree
