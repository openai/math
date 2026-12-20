module
public import OAI.NumberTheory.BSD.RADCOM.C04.First.GaloisEnv
public import OAI.NumberTheory.BSD.RADCOM.C02.Tape.Base

public section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Join
open Filter IntermediateField

lemma exhausted : ∃ K : ℕ → NF, Tendsto K atTop atTop := by
  obtain ⟨f, hf⟩ := exists_surjective_nat KB
  choose k hk using fun n => NF.exists_mem (f n)
  refine ⟨fun i => (Finset.range i).sup k, tendsto_atTop.2 fun F => ?_⟩
  obtain ⟨a, ha⟩ := Field.exists_primitive_element ℚ F
  obtain ⟨n, hn⟩ := hf a
  have h : F ≤ k n := by
    let G := (k n).field.comap F.field.val
    have : ⊤ ≤ G := by
      refine ha.ge.trans (adjoin_simple_le_iff.mpr ?_)
      exact show (a : KB) ∈ k n from hn ▸ hk n
    intro x hx
    exact this (show (⟨x, hx⟩ : F) ∈ (⊤ : IntermediateField ℚ F) from trivial)
  exact (eventually_gt_atTop n).mono fun i hi => h.trans (Finset.le_sup (Finset.mem_range.mpr hi))

variable {E : Type} [Finite E]

lemma fields (F : ℕ → E → NF) :
    ∃ K : ℕ → NF, Tendsto K atTop atTop ∧
      (∀ n, IsGalois ℚ (K n)) ∧ ∀ n e, F n e ≤ K n := by
  obtain ⟨L, hL⟩ := exhausted
  let := Fintype.ofFinite E
  refine ⟨fun n => (L n ⊔ Finset.univ.sup (F n)).galoisEnv, ?_, ?_, ?_⟩
  · exact tendsto_atTop_mono (fun _ => le_sup_left.trans (NF.le_galoisEnv _)) hL
  · intro n; infer_instance
  · intro n e
    exact (Finset.le_sup (Finset.mem_univ e)).trans
      (le_sup_right.trans (NF.le_galoisEnv _))

open Tape Topology

lemma plan (F : E → NF) (g R W : ℕ) (hR : 0 < R) (hW : 0 < W) :
    ∃ M : WeightPlan, ∀ e, ∃ copies : ℕ, 0 < copies ∧ ∀ i,
      M.val i = (n i * R)^g * W * Module.finrank ℚ (F e) * copies := by
  let := Fintype.ofFinite E
  let d := ∏ e, Module.finrank ℚ (F e)
  let k := R^g * W * d
  have hd : 0 < d := Finset.prod_pos fun _ _ => Module.finrank_pos
  have hk : 0 < k := by unfold k; positivity
  have h : Tendsto (fun i => Real.log (((n i ^ g * k : ℕ) : ℝ)) / n i) limFilter (𝓝 0) := by
    have h0 : Tendsto (fun i => Real.log (n i) / n i) limFilter (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_n_real
    convert (h0.const_mul (g : ℝ)).add (tendsto_const_div_n (Real.log k)) using 1
    · ext i
      have := n_pos_real i
      rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow]
      ring
    · simp
  refine ⟨⟨_, fun i => mul_pos (pow_pos (n_pos i) _) hk, h⟩, fun e => ?_⟩
  obtain ⟨c, hc⟩ : Module.finrank ℚ (F e) ∣ d := Finset.dvd_prod_of_mem _ (Finset.mem_univ e)
  refine ⟨c, Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at hc; omega), fun i => ?_⟩
  change n i ^ g * k = _
  unfold k
  rw [hc, mul_pow]
  ring

end OAI.NumberTheory.BSD.RADCOM.C04.Join
