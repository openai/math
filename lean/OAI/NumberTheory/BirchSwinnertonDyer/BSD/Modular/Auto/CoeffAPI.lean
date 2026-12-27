module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Coeff
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.NumberTheory.Padics.ProperSpace

/-!
# Extensions and endomorphisms for p-primary coefficients
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto

open Function

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
variable {p : Nat.Primes}

theorem extend_divisible (hd : ∀ n : ℕ, n ≠ 0 → Surjective (fun x : C => n • x))
    (i : A →+ B) (hi : Injective i) (f : A →+ C) :
    ∃ g : B →+ C, ∀ a, g (i a) = f a := by
  let := divisibleByOfSMulRightSurj C ℕ (fun {n} => hd n)
  let := AddGroup.divisibleByIntOfDivisibleByNat C
  obtain ⟨g,hg⟩ := (Module.Baer.of_divisible C).extension_property_addMonoidHom i hi f
  exact ⟨g, DFunLike.congr_fun hg⟩

theorem divisible_of_p
    (ht : ∀ x : C, ∃ m : ℕ, p.val ^ m • x = 0)
    (hd : Surjective (fun x : C => p.val • x)) :
    ∀ n : ℕ, n ≠ 0 → Surjective (fun x : C => n • x) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn x
      by_cases hp : p.val ∣ n
      · obtain ⟨k,rfl⟩ := hp
        obtain ⟨y,rfl⟩ := hd x
        have hk := right_ne_zero_of_mul hn
        obtain ⟨z,rfl⟩ := ih k (lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hk) p.prop.one_lt) hk y
        exact ⟨z, mul_smul ..⟩
      obtain ⟨m,hm⟩ := ht x
      have hc := (p.prop.coprime_iff_not_dvd.mpr hp).pow_left m
      refine ⟨(p.val^m).gcdB n • x, ?_⟩
      have h := congrArg (fun z : ℤ => z • x) (Nat.gcd_eq_gcd_ab (p.val^m) n)
      rw [hc.gcd_eq_one, Nat.cast_one, one_smul, add_smul, mul_comm _ (Nat.gcdA ..),
        mul_smul, mul_smul, natCast_zsmul, natCast_zsmul, hm, smul_zero, zero_add] at h
      exact h.symm

namespace PMod

theorem extend (i : A →+ B) (hi : Injective i) (f : A →+ PMod p) :
    ∃ g : B →+ PMod p, ∀ a, g (i a) = f a :=
  extend_divisible nsmul_surjective i hi f

theorem send_gen
    (hd : ∀ n : ℕ, n ≠ 0 → Surjective (fun x : C => n • x))
    (x : C) (m : ℕ) (hm : p.val ^ m • x = 0) :
    ∃ f : PMod p →+ C, f (gen m) = x := by
  let f := ZMod.lift (p.val ^ m)
    ⟨zmultiplesHom C x, (natCast_zsmul x _).trans hm⟩
  obtain ⟨g,hg⟩ := extend_divisible hd (ι p m) (ι_injective m) f
  refine ⟨g, ?_⟩
  rw [← ι_one, hg, ← Int.cast_one]
  dsimp only [f]
  rw [ZMod.lift_coe]
  exact one_smul ℤ x

theorem hits
    (ht : ∀ x : C, ∃ m : ℕ, p.val ^ m • x = 0)
    (hd : Surjective (fun x : C => p.val • x)) (x : C) :
    ∃ f : PMod p →+ C, ∃ y, f y = x := by
  obtain ⟨m,hm⟩ := ht x
  obtain ⟨f,hf⟩ := send_gen (divisible_of_p ht hd) x m hm
  exact ⟨f, _, hf⟩

theorem smul_gen_eq (a b : ℤ_[p]) (n : ℕ) :
    a • gen n = b • (gen n : PMod p) ↔ ‖a-b‖ ≤ (p.val : ℝ)^(-(n:ℤ)) := by
  rw [← sub_eq_zero, ← sub_smul, smul_gen_eq_zero,
    ← RingHom.mem_ker, PadicInt.ker_toZModPow, PadicInt.norm_le_pow_iff_mem_span_pow]

theorem nsmul_gen_of_killed {x : PMod p} {n : ℕ} (h : p.val ^ n • x = 0) :
    ∃ k : ℕ, k • gen n = x := by
  obtain ⟨k,rfl⟩ := (killed_iff_range _ _).mp h
  refine ⟨k.val, ?_⟩
  rw [← ι_one, ← map_nsmul]
  simp

theorem end_scalar (f : PMod p →+ PMod p) :
    ∃ z : ℤ_[p], ∀ x, f x = z • x := by
  let t (n : ℕ) := {z : ℤ_[p] | z • gen n = f (gen n)}
  have ne (n) : (t n).Nonempty :=
    (killed_iff _ _).mp (by rw [← map_nsmul, pow_gen, map_zero])
  have cl (n) : IsClosed (t n) := by
    obtain ⟨z,hz⟩ := ne n
    change z • _ = _ at hz
    simp only [t, ← hz, smul_gen_eq]
    exact isClosed_le ((continuous_id.sub continuous_const).norm) continuous_const
  have dec (n) : t (n+1) ⊆ t n := by
    intro z hz
    change z • _ = _ at hz ⊢
    rw [← gen_succ, smul_comm z, hz, map_nsmul]

  obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    t dec ne (cl 0).isCompact cl
  have eqn (n) : z • gen n = f (gen n) := Set.mem_iInter.mp hz n
  refine ⟨z, fun x => ?_⟩
  obtain ⟨n,hn⟩ := exists_killed x
  obtain ⟨k,rfl⟩ := nsmul_gen_of_killed hn
  rw [map_nsmul, smul_comm z, eqn]

open Filter Topology

theorem tendsto_of_smul {ι : Type*} {l : Filter ι} {f : ι → ℤ_[p]} {a : ℤ_[p]}
    (h : ∀ x : PMod p, ∀ᶠ i in l, f i • x = a • x) :
    Tendsto f l (𝓝 a) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hp : (1:ℝ) < p.val := by exact_mod_cast p.prop.one_lt
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ε⁻¹ hp
  have hn' : (p.val : ℝ)^(-(n:ℤ)) < ε := by
    rw [zpow_neg, zpow_natCast]
    exact (inv_lt_comm₀ (pow_pos (by linarith) _) hε).mpr hn
  filter_upwards [h (gen n)] with i hi
  rw [dist_eq_norm]
  exact ((smul_gen_eq ..).mp hi).trans_lt hn'

theorem faithful {a b : ℤ_[p]} (h : ∀ x : PMod p, a • x = b • x) : a = b :=
  tendsto_nhds_unique (f := fun _ : ℕ => a) (l := atTop)
    tendsto_const_nhds (tendsto_of_smul (fun x => Eventually.of_forall fun _ => h x))

theorem addOrderOf_gen (p : Nat.Primes) (n : ℕ) :
    addOrderOf (gen n : PMod p) = p.val ^ n := by
  rw [← ι_one,
    addOrderOf_injective (ι p n) (ι_injective n),
    ZMod.addOrderOf_one]

theorem read_exact {x : A} {n : ℕ} (hx : addOrderOf x = p.val ^ n) :
    ∃ f : A →+ PMod p, f x = gen n := by
  let i := ZMod.lift (p.val ^ n) ⟨zmultiplesHom A x,
    (natCast_zsmul x _).trans (addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hx]))⟩
  have spec (k : ℕ) : i k = k • x := by
    rw [← Int.cast_natCast, ZMod.lift_coe]
    exact natCast_zsmul ..
  have hi : Injective i := by
    rw [injective_iff_map_eq_zero]
    intro k
    rw [← ZMod.natCast_zmod_val k, spec,
      ← addOrderOf_dvd_iff_nsmul_eq_zero, hx, ZMod.natCast_eq_zero_iff]
    exact id
  obtain ⟨f,hf⟩ := extend i hi (ι p n)
  exact ⟨f, by simpa [show i 1 = x by simpa using spec 1] using hf (↑(1 : ℕ))⟩

theorem detect {x : A} (ht : ∃ n : ℕ, p.val ^ n • x = 0)
    (hx : x ≠ 0) :
    ∃ f : A →+ PMod p, f x ≠ 0 := by
  obtain ⟨n,hn⟩ := ht
  obtain ⟨m,_,hm⟩ := (Nat.dvd_prime_pow p.prop).mp
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hn)
  obtain ⟨f,hf⟩ := read_exact hm
  refine ⟨f, fun hz => hx ?_⟩
  rw [← one_nsmul x, ← addOrderOf_dvd_iff_nsmul_eq_zero, hm, ← addOrderOf_gen, ← hf, hz, addOrderOf_zero]

/-- Inclusion of 𝔽_p. -/
noncomputable def ι₁ (p : Nat.Primes) : ZMod p →+ PMod p :=
  (ι p 1).comp (ZMod.ringEquivCongr (pow_one p.val).symm).toAddEquiv.toAddMonoidHom

@[simp] theorem ι₁_one : ι₁ p 1 = gen 1 := by simp [ι₁]

theorem ι₁_injective (p : Nat.Primes) : Injective (ι₁ p) :=
  (ι_injective 1).comp (ZMod.ringEquivCongr (pow_one p.val).symm).injective

theorem mem_range_ι₁ {x : PMod p} :
    x ∈ Set.range (ι₁ p) ↔ p.val • x = 0 := by
  conv_rhs => rw [← pow_one p.val, killed_iff_range]
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨_,rfl⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨z,rfl⟩ := (ZMod.ringEquivCongr (pow_one p.val).symm).surjective y
    exact ⟨z,rfl⟩

end PMod
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto
