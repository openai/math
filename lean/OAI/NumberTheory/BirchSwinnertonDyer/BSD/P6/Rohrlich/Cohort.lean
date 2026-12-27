module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Turn
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Rohrlich.Search
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Cyclo

/-! Galois conjugacy for the averages, transfer to elliptic hue. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Rohrlich

open BSD.Modular Common Filter Topology

private lemma power_auto {N : ℕ} [NeZero N] (m : ℕ) (hm : m.Coprime N) :
    ∃ σ : ℂ ≃+* ℂ, ∀ z : ℂ, z^N = 1 → σ z = z^m := by
  obtain ⟨σ,h⟩ := GF.cyc_surjective N (ZMod.unitOfCoprime m hm)
  refine ⟨σ,fun z hz => ?_⟩
  rw [GF.cyc_spec N σ hz,h,ZMod.coe_unitOfCoprime,ZMod.val_natCast]
  exact (pow_eq_pow_mod _ hz).symm

private lemma rot_char {q N : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {m : ℕ} (hm : m ≠ 0) (σ : ℂ ≃+* ℂ) (h : ∀ z : ℂ, z^N = 1 → σ z = z^m)
    (hd : q.totient ∣ N) (n : ℕ) : σ (χ n) = (χ n)^m := by
  by_cases u : IsUnit (n : ZMod q)
  · obtain ⟨k,rfl⟩ := hd
    apply h
    rw [pow_mul, ← u.unit_spec, char_power, one_pow]
  rw [χ.map_nonunit u, map_zero, zero_pow hm]

variable (E : EC ℚ) (p : ℕ) [Fact p.Prime]

/-- Transfer of vanishing between conjugate twists. -/
def Propagate : Prop :=
  ∀ (d : ℕ) [NeZero d] (ξ ξ' : DirichletCharacter ℂ d) (σ : ℂ ≃+* ℂ),
    (∀ n, σ (ξ n) = ξ' n) → E.hue ξ 1 = 0 → E.hue ξ' 1 = 0

private theorem result_one {d : ℕ} [NeZero d] (ψ : DirichletCharacter ℂ d)
    (transfer : Propagate E) :
    ∀ᶠ k : ℕ in atTop, ∀ χ : DirichletCharacter ℂ (p^k), χ.IsPrimitive →
      ∀ (r : ℕ) [NeZero r] (ξ : DirichletCharacter ℂ r),
        (∀ n : ℕ, ξ n = ψ n * χ n) → E.hue ξ 1 ≠ 0 := by
  have hp := Fact.out (p:=p.Prime)
  let B := d.totient * (p-1) * p
  have hd := Nat.totient_pos.mpr (NeZero.pos d)
  have hp' := hp.one_lt
  have hB : 0 < B := mul_pos (mul_pos hd (by omega)) hp.pos
  obtain ⟨L,hL,w⟩ := E.cusp_wash ψ
  have : NeZero L := ⟨hL⟩
  refine (search p w (E.qSeries_wash ψ) (by simp) ?_ B hB (dvd_mul_left ..)).mono ?_
  · obtain ⟨C,hC,h⟩ := E.an_bound (t:=0.51) (by norm_num)
    refine ⟨C,hC, fun n => ?_⟩
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (ψ.norm_le_one _)).trans ?_
    simpa using h n
  intro k hk χ hχ r hr ξ hξ zero
  apply hk χ hχ
  intro i
  let m := 1 + B*i
  have hm : m ≠ 0 := by unfold m; omega
  let N := B * p^k
  have : NeZero N := ⟨(mul_pos hB (NeZero.pos _)).ne'⟩
  have c : m.Coprime B := by simp [m]
  obtain ⟨σ,hσ⟩ := power_auto (N:=N) m
    (c.mul_right ((c.of_dvd_right (dvd_mul_left ..)).pow_right _))
  have dd : d.totient ∣ B := (dvd_mul_right ..).trans (dvd_mul_right ..)
  have dp : (p^k).totient ∣ N := by
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.totient_prime_pow_succ hp,mul_comm]
      exact mul_dvd_mul ((dvd_mul_left ..).trans (dvd_mul_right ..))
        (pow_dvd_pow _ (by omega))
  have hx : E.hue (ξ^m) 1 = 0 := by
    refine transfer r ξ _ σ ?_ zero
    intro s
    rw [← ZMod.natCast_zmod_val s, MulChar.pow_apply' _ hm,hξ,map_mul,
      rot_char χ hm σ hσ dp, rot_char ψ hm σ hσ (dd.trans (dvd_mul_right ..)), mul_pow]
  obtain ⟨_,_,hf⟩ := E.cusp_wash (ξ^m)
  obtain ⟨G,_,hG⟩ := (E.qSeries_wash (ξ^m)).primitive_one hf
  refine ⟨G, ?_, hx ▸ E.tendsto_hue _ hG⟩
  convert! hG using 1
  funext n
  have e : (ψ n)^m = ψ n := by
    by_cases u : IsUnit (n : ZMod d)
    · have : ψ n ^ B = 1 := by
        rw [← u.unit_spec, show B = d.totient * dd.choose from dd.choose_spec,
          pow_mul,char_power,one_pow]
      rw [show m = 1+B*i from rfl, pow_add,pow_mul,this,one_pow,mul_one,pow_one]
    rw [ψ.map_nonunit u,zero_pow hm]
  rw [MulChar.pow_apply' _ hm,hξ,mul_pow,e]
  unfold m
  ring

theorem cohort (d : ℕ) [NeZero d] (transfer : Propagate E) :
    ∀ᶠ k : ℕ in atTop, ∀ (ψ : DirichletCharacter ℂ d) (χ : DirichletCharacter ℂ (p^k)),
      χ.IsPrimitive → ∀ (r : ℕ) [NeZero r] (ξ : DirichletCharacter ℂ r),
        (∀ n : ℕ, ξ n = ψ n * χ n) → E.hue ξ 1 ≠ 0 :=
  eventually_all.mpr (fun ψ => result_one E p ψ transfer)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Rohrlich
