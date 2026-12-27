module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalInt.AdicLocal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Sharp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Dense
import Mathlib.Algebra.AlgebraicCard

/-!
# The norm topology on the tilt is induced by the coordinates
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

open Filter Topology

variable {p : Nat.Primes}

instance : IsAdicComplete (Ideal.span {(p : CpInt p)}) (CpInt p) :=
  LocalInt.isAdicComplete_p _ _

private lemma countableSub (K : Type*) [Field K] [Countable K] [Algebra K (Cp p)] :
    Countable (AlgebraicClosure K) ∧ Nonempty (AlgebraicClosure K →+* Cp p) :=
  ⟨Set.countable_univ_iff.mp ((Algebraic.countable K _).mono
    (fun _ _ => Algebra.IsAlgebraic.isAlgebraic _)),
    ⟨(IsAlgClosed.lift (R := K)).toRingHom⟩⟩

instance : SecondCountableTopology (Cp p) := by
  obtain ⟨_, ⟨i⟩⟩ := countableSub (p := p) ℚ
  have : TopologicalSpace.SeparableSpace (Cp p) :=
    ⟨_, Set.countable_range i, Cp.denseRange_qbar i⟩
  infer_instance

namespace Tilt

lemma coord_close {x y : Tilt p} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (n : ℕ) :
    ‖coord n x - coord n y‖ ≤ ‖(p : Cp p)‖ ↔
      ‖x - y‖ ≤ ‖(p : Cp p)‖ ^ ((p : ℕ)^n) := by
  have hp : 0 < (p : ℕ)^n := pow_pos p.2.pos n
  obtain ⟨x, rfl⟩ := IsAlgClosed.exists_pow_nat_eq x hp
  obtain ⟨y, rfl⟩ := IsAlgClosed.exists_pow_nat_eq y hp
  rw [norm_pow, pow_le_one_iff_of_nonneg (norm_nonneg _) hp.ne'] at hx hy
  rw [map_pow, map_pow, coord_pow, coord_pow, ← sub_pow_char_pow, norm_pow,
    pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) hp.ne']
  exact TiltInt.sharp_norm_sub_iff ⟨x,hx⟩ ⟨y,hy⟩

variable {α : Type*} {l : Filter α} {f : α → Tilt p} {x : Tilt p}

private lemma tendsto_bounded (hx : ‖x‖ ≤ 1) (hf : ∀ᶠ a in l, ‖f a‖ ≤ 1) :
    Tendsto f l (𝓝 x) ↔ ∀ n, Tendsto (fun a => coord n (f a)) l (𝓝 (coord n x)) := by
  have hp := LocalInt.norm_p_pos (Cp p) p
  have hp' := LocalInt.norm_p_lt_one (Cp p) p
  simp only [Metric.tendsto_nhds, dist_eq_norm]
  constructor
  · intro h n ε he
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one he hp'
    filter_upwards [hf, h _ (pow_pos hp ((p : ℕ)^(n+m)))] with a ha hap
    have hg := LocalInt.pow_gain ((coord_int_iff _ _).mpr ha) ((coord_int_iff _ _).mpr hx)
      ((coord_close ha hx _).mpr hap.le) m
    rw [coord_add_pow, coord_add_pow] at hg
    exact hg.trans_lt ((pow_le_pow_of_le_one hp.le hp'.le m.le_succ).trans_lt hm)
  · intro h ε he
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one he hp'
    filter_upwards [hf, h m _ hp] with a ha hap
    have hm' : m ≤ (p : ℕ)^m := (Nat.lt_pow_self p.2.one_lt).le
    exact ((coord_close ha hx _).mp hap.le).trans_lt
      ((pow_le_pow_of_le_one hp.le hp'.le hm').trans_lt hm)

private lemma tendsto_mul_const_iff_of_ne_zero {K : Type*} [NormedField K] {g : α → K}
    {x c : K} (hc : c ≠ 0) :
    Tendsto (fun a => g a * c) l (𝓝 (x*c)) ↔ Tendsto g l (𝓝 x) :=
  ⟨fun h => by simpa only [mul_inv_cancel_right₀ hc] using h.mul_const c⁻¹,
    fun h => h.mul_const c⟩

lemma tendsto_iff_coord :
    Tendsto f l (𝓝 x) ↔ ∀ n, Tendsto (fun a => coord n (f a)) l (𝓝 (coord n x)) := by
  by_cases h : Tendsto (fun a => ‖f a‖) l (𝓝 ‖x‖)
  · obtain ⟨c,hc,hc'⟩ := NormedField.exists_norm_lt (Tilt p)
      (show 0 < 1 / (‖x‖ + 1) by positivity)
    have hx : ‖x * c‖ < 1 := by
      rw [norm_mul, mul_comm]
      exact (mul_le_mul_of_nonneg_left (by linarith : ‖x‖ ≤ ‖x‖+1) hc.le).trans_lt
        ((lt_div_iff₀ (by positivity)).mp hc')
    have h' : ∀ᶠ a in l, ‖f a * c‖ ≤ 1 := by
      rw [norm_mul] at hx
      filter_upwards [(h.mul_const ‖c‖).eventually_lt_const hx] with a ha
      rw [norm_mul]
      exact ha.le
    have hne := norm_pos_iff.mp hc
    rw [← tendsto_mul_const_iff_of_ne_zero hne, tendsto_bounded hx.le h']
    refine forall_congr' fun n => ?_
    simp only [map_mul, tendsto_mul_const_iff_of_ne_zero ((map_ne_zero (coord n)).mpr hne)]
  · exact iff_of_false (fun hh => h hh.norm)
      (fun hh => h (by simpa only [norm_sharp] using (hh 0).norm))

lemma continuous_iff_coord [TopologicalSpace α] :
    Continuous f ↔ ∀ n, Continuous (fun a => coord n (f a)) := by
  simp only [continuous_iff_continuousAt, ContinuousAt, tendsto_iff_coord]
  exact forall_comm

lemma continuous_coord (n : ℕ) : Continuous (coord (p := p) n) :=
  (continuous_iff_coord.mp continuous_id') n

lemma embed : IsEmbedding (fun x : Tilt p => fun n => coord n x) where
  injective _ _ h := ext (congrFun h)
  toIsInducing := by
    rw [isInducing_iff_nhds]
    intro x
    apply le_antisymm
    · exact ((continuous_pi continuous_coord).tendsto x).le_comap
    · rw [← tendsto_id', tendsto_iff_coord, ← tendsto_pi_nhds]
      exact tendsto_comap

instance : SecondCountableTopology (Tilt p) := embed.secondCountableTopology

instance : ContinuousSMul (Gp p) (Tilt p) where
  continuous_smul := continuous_iff_coord.mpr fun n => by
    simp only [coord_smul]
    exact continuous_fst.smul ((continuous_coord n).comp continuous_snd)

end Tilt

instance : ContinuousSMul (Gp p) (TiltInt p) where
  continuous_smul := continuous_induced_rng.mpr
    (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))

instance : ContinuousSMul (Gp p) (CpInt p) where
  continuous_smul := continuous_induced_rng.mpr
    (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))

lemma TiltInt.continuous_sharp : Continuous (TiltInt.sharp (p := p)) :=
  continuous_induced_rng.mpr ((Tilt.continuous_coord 0).comp continuous_subtype_val)

instance : Algebra ℤ_[p] (Cp p) :=
  (inferInstance : Algebra (LocalInt ℚ_[p]) (Cp p))

instance : Algebra ℤ_[p] (CpInt p) :=
  LocalInt.alg ℚ_[p] (Cp p)

instance : IsScalarTower ℤ_[p] (CpInt p) (Cp p) :=
  .of_algebraMap_eq (fun _ => rfl)

instance : IsScalarTower ℤ_[p] ℚ_[p] (Cp p) :=
  .of_algebraMap_eq (fun _ => rfl)

instance : IsScalarTower ℤ_[p] (PadicAlgCl p) (Cp p) :=
  .to₁₃₄ _ ℚ_[p] _ _

instance : ContinuousSMul ℤ_[p] (Cp p) where
  continuous_smul :=
    have hc : Continuous (fun x : ℤ_[p] => (x : ℚ_[p])) := continuous_subtype_val
    (hc.comp continuous_fst).smul continuous_snd

instance : ContinuousSMul ℤ_[p] (CpInt p) where
  continuous_smul := continuous_induced_rng.mpr
    (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge
