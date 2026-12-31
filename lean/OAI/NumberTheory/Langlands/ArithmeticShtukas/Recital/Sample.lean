module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital.Sustain
public import OAI.NumberTheory.Langlands.Ainf.Kernel

import OAI.NumberTheory.Langlands.Tilt.TiltClosed
import OAI.NumberTheory.Langlands.Witt.FrameZPow
import OAI.NumberTheory.Langlands.Witt.Adic
import OAI.NumberTheory.Langlands.Witt.BracketTheory

/-! Singleton algebra at cyclotomic samples: coefficient, ideal
(which is a depth-kernel under Frobenius-untwisted theta), separation. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital

open ArithmeticGeometry.Langlands
open Cyc Digit Fr LatticeModifications.Period

section
variable {p : ℕ} [Fact p.Prime]
local notation "A" => AinfC p
local notation "R" => FrameC p
local notation "emb" => algebraMap A R

local notation "θ" => Ainf.theta p (Cp p)

lemma theta_bound {d : ℝ} {x : A} (hx : x ∈ Cyc.ideal p d) :
    ‖θ x‖ ≤ Real.exp (-d) := by
  let r := ‖(p : unitBall (Cp p))‖
  have hr : r < 1 := by
    change ‖((p : unitBall (Cp p)) : Cp p)‖ < 1
    rw [Subring.coe_natCast, ← map_natCast (algebraMap ℚ_[p] (Cp p)), norm_algebraMap']
    exact Padic.norm_p_lt_one
  have h (n : ℕ) : ‖θ x‖ ≤ max (Real.exp (-d)) (r^n) := by
    induction n generalizing x with
    | zero => rw [pow_zero]; exact (θ x).2.trans (le_max_right ..)
    | succ n ih =>
      let t := WittVector.teichmuller p (x.coeff 0)
      have bound : ‖x.coeff 0‖ ≤ Real.exp (-d) := by
        rw [← Cyc.pRad_log (p:=p)]
        exact Witt.coeff_deep_of_bracket hx 0
      have ht := teich_mem.mpr bound
      obtain ⟨y,e⟩ := Witt.p_dvd_sub x
      change x - t = _ at e
      have hy := ih (x := y) (Witt.p_mul_mem_bracket.mp (e ▸ sub_mem hx ht))
      rw [sub_eq_iff_eq_add.mp e, map_add, map_mul, map_natCast]
      apply (IsUltrametricDist.norm_add_le_max ..).trans
      apply max_le
      · apply (norm_mul_le ..).trans
        apply (mul_le_mul_of_nonneg_left hy (norm_nonneg _)).trans
        rw [mul_max_of_nonneg _ _ (norm_nonneg _), pow_succ']
        exact max_le_max (mul_le_of_le_one_left (Real.exp_pos _).le hr.le) le_rfl
      · unfold t; rw [Ainf.theta_teichmuller]
        apply le_max_of_le_left
        change ‖Tilt.sharp (x.coeff 0).val‖ ≤ _
        rwa [Tilt.norm_sharp]
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (Real.exp_pos (-d)) hr
  simpa [hn.le] using h n

lemma theta_mem {b : A} (hb : Ainf.Generator b) (x : A) (d : ℝ) :
    x ∈ J d b ↔ ‖θ x‖ ≤ Real.exp (-d) := by
  constructor
  · intro h
    obtain ⟨y,hy⟩ := mem_J.mp h
    simpa [hb.1] using theta_bound hy
  · intro h
    obtain ⟨z,hz⟩ := Tilt.surjective_sharp (p := p) (θ x).val
    let y : O p := ⟨z, by rw [mem_unitBall, ← Tilt.norm_sharp, hz]; exact (θ x).2⟩
    let t := WittVector.teichmuller p y
    have ht : θ t = θ x := by rw [Ainf.theta_teichmuller]; exact Subtype.ext hz
    rw [← sub_add_cancel x t]
    apply add_mem
    · exact J_le.mp (J_dvd ((hb.theta_eq_zero _).mp (by rw [map_sub, ht, sub_self])))
    · apply J_base; apply teich_mem.mpr
      change ‖z‖ ≤ _
      rwa [← Tilt.norm_sharp, hz]

def root (p : ℕ) [Fact p.Prime] (n : ℕ) := algebraMap _ (Cp p) (Sen.zeta p (n+1))

theorem root_primitive (n : ℕ) :
    IsPrimitiveRoot (root p n) (p^(n+1)) :=
  (Sen.zeta_primitive ..).map_of_injective (algebraMap (QpBar p) (Cp p)).injective

lemma sharp_root (n : ℕ) : Tilt.sharp (1 + base p (-(n : ℤ))) = root p n := by
  let u := 1 + base p (-(n : ℤ))
  have e : u^(p^(n+1)) = (Tilt.eps p).val := by
    rw [pow_succ, pow_mul, ← step_nat]
    unfold u base
    rw [map_add, map_one, ← step_add, add_neg_cancel, step_zero, add_sub_cancel]
    exact congrArg Subtype.val (Tilt.epsRoot_pow p)
  change u.val 0 = _
  rw [← Tilt.val_pow_p_pow u (n+1), ← Tilt.val_pow, e, zero_add, Tilt.val_eps]
  rfl


def character (n : ℕ) (a : ℤ_[p]ˣ) :=
  root p n ^ (PadicInt.toZModPow (n+1) a.val).val

lemma character_primitive (n : ℕ) (a : ℤ_[p]ˣ) :
    IsPrimitiveRoot (character n a) (p^(n+1)) :=
  (root_primitive n).pow_of_coprime _ (by
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    exact a.isUnit.map _)

lemma character_sep (n : ℕ) (a b : ℤ_[p]ˣ)
    (h : PadicInt.toZModPow (n+1) a.val ≠ PadicInt.toZModPow (n+1) b.val) :
    character n a ≠ character n b := by
  intro he
  apply h
  exact ZMod.val_injective _ ((root_primitive n).pow_inj (ZMod.val_lt _) (ZMod.val_lt _) he)

def sample (a : ℤ_[p]ˣ) (k : ℤ) := Cyc.pow a (base p k)

lemma sample_good (a : ℤ_[p]ˣ) (k : ℤ) : Good (sample a k) := (good_base ..).pow _

lemma sample_step (a : ℤ_[p]ˣ) (k j : ℤ) : step j (sample a k) = sample a (j+k) := by
  rw [sample, ← pow_step, step_base, sample]

open Filter Topology in
lemma theta_sample (a : ℤ_[p]ˣ) (n : ℕ) :
    (θ (E (sample a (-(n : ℤ))))).val = character n a := by
  rw [E, Ainf.theta_teichmuller, Tilt.coe_sharpInt, Subring.coe_add, Subring.coe_one,
    (sample_good ..).disk.clip_val]
  refine tendsto_nhds_unique
    (Tilt.continuous_sharp.continuousAt.tendsto.comp (tendsto_const_nhds.add
      (tendsto_action a.val (good_base p _).disk)))
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop (n+1)] with l hl
  rw [Function.comp_apply, add_sub_cancel, map_pow, sharp_root]
  refine pow_eq_pow_of_modEq ?_ (root_primitive n).pow_eq_one
  rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
  simpa using (apprmod a.val hl).symm

theorem sample_gen (a : ℤ_[p]ˣ) : Ainf.Generator (geom (sample a 0)) := by
  apply Ainf.generator_of_norm
  · let q := θ (E (sample a 0))
    have e : q.val = character 0 a := by simpa [q] using theta_sample a 0
    have h : IsPrimitiveRoot q.val p := by rw [e]; simpa using character_primitive 0 a
    rw [geom, map_sum]; simp only [map_pow]
    apply Subtype.ext
    change ((∑ i ∈ Finset.range p, q^i : unitBall (Cp p)) : Cp p) = 0
    simpa using h.geom_sum_eq_zero (Nat.Prime.one_lt Fact.out)
  · rw [geom_coeff, norm_pow_eq, (sample_good ..).disk.clip_norm,
      ← (sample_good ..).exp, sample, v_pow, v_base]
    simp [Real.exp_neg, Real.exp_log (ppos p)]

lemma J_phi (x b : A) (d : ℝ) (j : ℤ) :
    boxPhi p j x ∈ J ((p : ℝ)^j * d) (boxPhi p j b) ↔ x ∈ J d b := by
  rw [mem_J, mem_J, (boxPhi p j).surjective.exists]
  simp only [← map_mul, ← map_sub, Cyc.ideal, mul_div_assoc, boxPhi_eq,
    Witt.frob_zpow_mem_bracket]

lemma sample_ideal (a : ℤ_[p]ˣ) (k : ℤ) (i : ℕ) (x : A) (d : ℝ) :
    boxPhi p (i+k) x ∈ J ((p : ℝ)^((i:ℤ)+k) * d) (modulus {i} (sample a k)) ↔
      ‖θ x‖ ≤ Real.exp (-d) := by
  have e : modulus {i} (sample a k) = boxPhi p (i+k) (geom (sample a 0)) := by
    rw [modulus_singleton, boxPhi_eq, ← (sample_good ..).disk.geom_step,
      sample_step, sample_step, add_zero]
  rw [e, J_phi, theta_mem (sample_gen a)]

lemma sample_coeff (a : ℤ_[p]ˣ) (k : ℤ) (n i : ℕ) :
    coeff n (sample a k) = boxPhi p (i+k) (E (sample a (-((n+i : ℕ):ℤ)))) := by
  rw [coeff, boxPhi_eq, ← (sample_good ..).disk.E_step, sample_step, sample_step]
  congr 2; omega

lemma touches {b : A} (hb : Ainf.Generator b) (x : A) (hx : θ x ≠ 0) :
    ∃ D, Cyc.ideal p D ≤ principal b ⊔ principal x := by
  refine ⟨-Real.log ‖θ x‖, fun y hy => ?_⟩
  have pos := norm_pos_iff.mpr hx
  have hd : θ x ∣ θ y := by
    have he := theta_bound hy
    rw [neg_neg, Real.exp_log pos] at he
    have hv : (θ x).val ≠ 0 := norm_pos_iff.mp pos
    exact ⟨⟨(θ y).val / (θ x).val, by
      rw [mem_unitBall, norm_div]; exact (div_le_one pos).mpr he⟩,
      Subtype.ext (mul_div_cancel₀ _ hv).symm⟩
  obtain ⟨z,hz⟩ := hd
  obtain ⟨u,rfl⟩ := Ainf.theta_surjective p (Cp p) z
  exact Submodule.mem_sup.mpr ⟨y-x*u,
    Ideal.mem_span_singleton.mpr ((hb.theta_eq_zero _).mp (by rw [map_sub,map_mul,hz,sub_self])),
    _, Ideal.mem_span_singleton.mpr (dvd_mul_right x u), sub_add_cancel _ _⟩

end

open EN ArithmeticIntersections.Meters

theorem Tone.sep {p : Nat.Primes} [DegreeAPI p] [Observation] {G : Geo finiteKit}
    {M : PhysicalModel p G} {w : ℝ} {m : ℕ} (r : Tone p m) (h : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Player M w)
    (hI : r.I = {0}) (a b : ℤ_[p.val]ˣ)
    (hne : PadicInt.toZModPow (r.n+1) a.val ≠ PadicInt.toZModPow (r.n+1) b.val) :
    r.dir M (sample a 0) ≠ r.dir M (sample b 0) := by
  let t := Ainf.theta p (Cp p)
  have he (u : ℤ_[p.val]ˣ) :
      (t (coeff r.n (sample u 0))).val = character r.n u := by
    rw [coeff, sample_step, add_zero, theta_sample]
  have hd : t (coeff r.n (sample a 0) - coeff r.n (sample b 0)) ≠ 0 := by
    rw [map_sub, sub_ne_zero]
    intro e
    exact character_sep _ a b hne ((he a).symm.trans (e ▸ he b))
  have gen (u : ℤ_[p.val]ˣ) : Ainf.Generator (modulus r.I (sample u 0)) := by
    simpa [hI, step_zero] using sample_gen u
  obtain ⟨_,hD⟩ := touches (gen a) _ hd
  exact r.dir_ne h (sample_good ..) (sample_good ..) (by simp [hI])
    (((gen b).theta_eq_zero _).mp (gen a).1) hD

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital
