module
public import Mathlib.Data.ZMod.Units
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Envelop
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.CyclTwo
import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray

open Common Patch Filter Topology
open Nat (Primes)

variable {R : Type} [CommRing R]

/-- Cyclotomic twist through auxiliary level M times p-power conductor. -/
structure Turns (p : Primes) (M : ℕ) [NeZero M] [TopologicalSpace R] (χ : Γ →* R) : Prop where
  continuous : Continuous χ
  trivial (g) : cyc ℚ p g = 1 → cycMod ℚ M g = 1 → χ g = 1

variable {p : Primes} {M : ℕ} [NeZero M] {χ : Γ →* R}

lemma lc_finite {A : Type*} [CommRing A] [Finite A] (f : ℤ_[p] →+* A) :
    IsLocallyConstant f := by
  obtain ⟨x,y,e,ne⟩ : ∃ x y, f x = f y ∧ x ≠ y := by
    by_contra! h
    have := Finite.of_injective f (fun _ _ => h _ _)
    exact not_finite ℤ_[p]
  rw [IsLocallyConstant.iff_eventually_eq]
  intro a
  filter_upwards [Metric.ball_mem_nhds a (norm_pos_iff.mpr (sub_ne_zero.mpr ne))] with b hb
  rw [Metric.mem_ball, dist_eq_norm] at hb
  rcases ValuationRing.dvd_total (x-y) (b-a) with ⟨c,h⟩|⟨c,h⟩
  · rw [← sub_eq_zero, ← map_sub, h, map_mul, map_sub, e, sub_self, zero_mul]
  · exfalso; apply hb.not_ge
    rw [h, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) c.norm_le_one

lemma padic_unique {A : Type*} [CommRing A] [Finite A] (f g : ℤ_[p] →+* A) : f = g := by
  let : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  ext x
  exact PadicInt.denseRange_natCast.induction_on x
    (isClosed_eq (lc_finite f).continuous (lc_finite g).continuous)
    (fun n => by simp)

lemma through_raise {A : Type*} [CommRing A] {j k : ℕ} [NeZero j] [NeZero k] (d : j ∣ k)
    {x : Γ → A} (ν : (ZMod j)ˣ →* A) (hν : ∀ g, x g = ν (cycMod ℚ _ g)) (g) :
    x g = ν.comp (ZMod.unitsMap d) (cycMod ℚ _ g) :=
  (hν g).trans (congrArg ν (Units.ext (cycMod_cast g d)))

lemma through_unique {A : Type*} [CommRing A] {j : ℕ} [NeZero j]
    {ν μ : (ZMod j)ˣ →* A} (e : ∀ g, ν (cycMod ℚ _ g) = μ (cycMod ℚ _ g)) :
    ν = μ := by
  ext a
  obtain ⟨g,rfl⟩ := Plate.cycMod_rat_surjective j a
  exact e g

private lemma cyc_down {N : ℕ} [NeZero N] (e : M ∣ N) {g : Γ}
    (h : cycMod ℚ N g = 1) : cycMod ℚ M g = 1 := by
  apply Units.ext
  rw [cycMod_cast g e, h, Units.val_one, map_one]
  rfl

omit [NeZero M] in
lemma pitch_dvd {i j : ℕ} (e : i ≤ j) : p.val ^ i * M ∣ p.val ^ j * M :=
  mul_dvd_mul_right (pow_dvd_pow _ e) _

namespace Turns
variable [TopologicalSpace R]

lemma weaken (h : Turns p M χ) {N : ℕ} [NeZero N] (e : M ∣ N) :
    Turns p N χ :=
  ⟨h.continuous, fun g hp hN => h.trivial g hp (cyc_down e hN)⟩

lemma kernel (h : Turns p M χ) (g) (hg : ∀ i : ℕ, cycMod ℚ (p.val ^ i * M) g = 1) :
    χ g = 1 := by
  apply h.trivial
  · apply Units.ext
    rw [← PadicInt.ext_of_toZModPow]
    intro i
    rw [cyc_toZModPow, cyc_down (dvd_mul_right _ _) (hg i), Units.val_one, Units.val_one, map_one]
  · exact cyc_down (dvd_mul_left _ _) (hg 0)

theorem through (h : Turns p M χ)
    {A : Type} [CommRing A] [TopologicalSpace A] [T2Space A] (f : R →+* A)
    (hf : Continuous f) (fin : (Set.range (f ∘ χ)).Finite) :
    ∃ (i : ℕ) (ν : (ZMod (p.val^i*M))ˣ →* A), ∀ g, f (χ g) = ν (cycMod ℚ _ g) := by
  let x := (pushC f χ).toHomUnits
  let U := (x.ker : Set Γ)
  have uo : IsOpen U := by
    let V := Set.range (f ∘ χ) \ {1}
    have : U = (f ∘ χ) ⁻¹' Vᶜ := by
      ext g
      change x g = 1 ↔ (f ∘ χ) g ∉ V
      rw [Units.ext_iff]
      simp only [V, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_range_self,
        true_and, not_not]
      rfl
    rw [this]
    exact fin.sdiff.isClosed.isOpen_compl.preimage (hf.comp h.continuous)
  let T := fun i : ℕ => ((cycMod ℚ (p.val^i*M)).ker : Set Γ)
  obtain ⟨i,hi⟩ : ∃ i, T i ⊆ U := by
    by_contra! bad
    let S := fun i => T i \ U
    have cl i : IsClosed (S i) :=
      (Subgroup.isClosed_of_isOpen _ (cycMod_open_ker ℚ _)).sdiff uo
    have hm : Antitone S := fun _ _ e _ h => ⟨cyc_down (pitch_dvd e) h.1,h.2⟩
    obtain ⟨g,hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S
      hm.directed_ge (fun i => Set.sdiff_nonempty.mpr (bad i)) (fun i => (cl i).isCompact) cl
    rw [Set.mem_iInter] at hg
    apply (hg 0).2
    change x g = 1
    apply Units.ext
    change f (χ g) = 1
    rw [h.kernel g (fun i => (hg i).1), map_one]
  let c := cycMod ℚ (p.val^i*M)
  let y := c.liftOfSurjective (Plate.cycMod_rat_surjective _) ⟨x,hi⟩
  refine ⟨i,(Units.coeHom _).comp y,fun g => ?_⟩
  change (x g).val = (y (c g)).val
  unfold y MonoidHom.liftOfSurjective
  rw [MonoidHom.liftOfRightInverse_comp_apply]

variable [Algebra ℤ_[p] R]

lemma probe (h : Turns p M χ) (a : Probe ℤ_[p] R) :
    ∃ (i : ℕ) (ν : (ZMod (p.val^i*M))ˣ →* a.A), ∀ g, a.f (χ g) = ν (cycMod ℚ _ g) := by
  let : TopologicalSpace a.A := ⊥
  have : DiscreteTopology a.A := ⟨rfl⟩
  exact h.through a.f.toRingHom a.lc.continuous (Set.toFinite _)

variable [IsTopologicalRing R] [CompactSpace R] [IsLinearTopology R R]

lemma continuous_scalar (p : Primes) [Algebra ℤ_[p] R] :
    Continuous (algebraMap ℤ_[p] R) := by
  apply Probe.continuous_of_all (B := ℤ_[p])
  intro a
  exact lc_finite (a.f.toRingHom.comp (algebraMap ℤ_[p] R))

lemma continuous_gear (h : Turns p M χ) (E : EC ℚ) : Continuous (E.gear p χ) :=
  E.continuous_gear p χ (continuous_scalar p) h.continuous

end Turns

/-! ### Smoothing conventions -/

lemma exists_knock (c : ℕ) : ∃ g, ∀ M : ℕ, ∀ [NeZero M], c.Coprime M →
    (cycMod ℚ M g).val = c := by
  induction c using Nat.recOnMul with
  | zero =>
    refine ⟨1, fun M _ h => ?_⟩
    obtain rfl : M = 1 := by simpa using h
    exact Subsingleton.elim _ _
  | one => exact ⟨1, fun _ _ _ => by simp⟩
  | prime q hq =>
    exact ⟨_, fun _ _ h => cycMod_arithFrob (ratPlace ⟨q,hq⟩) (hq.coprime_iff_not_dvd.mp h)⟩
  | mul a b ha hb =>
    obtain ⟨g,hg⟩ := ha
    obtain ⟨k,hk⟩ := hb
    refine ⟨g*k, fun M _ h => ?_⟩
    obtain ⟨h₁,h₂⟩ := Nat.coprime_mul_iff_left.mp h
    rw [map_mul, Units.val_mul, hg _ h₁, hk _ h₂, Nat.cast_mul]

/-- Frobenius lift for smoothing parameter c,
simultaneously for all levels coprime to c. -/
def knock (c : ℕ) : Γ := (exists_knock c).choose

lemma cycMod_knock {c : ℕ} (hc : c.Coprime M) :
    (cycMod ℚ M (knock c)).val = c :=
  (exists_knock c).choose_spec M hc

lemma cyc_knock {c : ℕ} (hc : c.Coprime p.val) :
    (cyc ℚ p (knock c)).val = c := by
  rw [← PadicInt.ext_of_toZModPow]
  intro i
  rw [cyc_toZModPow, cycMod_knock (hc.pow_right i), map_natCast]

/-- The smoothing cost at a twist. -/
def vaneCost (χ : Γ →* R) (c d : ℕ) : R :=
  (c^2 - c * χ ((knock c)⁻¹)) * (d^2 - d * χ ((knock d)⁻¹))

lemma map_vaneCost {A : Type} [CommRing A] (c d) (f : R →+* A) {ψ : Γ →* A}
    (hf : ∀ g, f (χ g) = ψ g) :
    f (vaneCost χ c d) = vaneCost ψ c d := by
  simp [vaneCost, hf]

/-- Smoothing parameter for conductor N and level D. -/
structure Suitable (N D c : ℕ) : Prop where
  gt : 1 < c
  safe : c.Coprime 6
  coprime : c.Coprime D
  level : c ≡ 1 [MOD N]

variable {N D c : ℕ}

lemma Suitable.mul (h : Suitable N D c) {k : ℕ} (hk : c.Coprime k) :
    Suitable N (D*k) c :=
  { h with coprime := h.coprime.mul_right hk }

lemma suitable_full [NeZero D] (hd : N ∣ D) :
    ∃ c, Suitable N D c ∧ c ≡ 1 [MOD D] := by
  have h : 6*D+1 ≡ 1 [MOD 6*D] := by simp [Nat.ModEq]
  have hc : Nat.Coprime (6*D+1) (6*D) := by simp
  obtain ⟨h₁,h₂⟩ := Nat.coprime_mul_iff_right.mp hc
  have hd' := h.of_dvd (dvd_mul_left D _)
  exact ⟨_, ⟨by simpa using Nat.mul_pos (by decide : 0 < 6) (NeZero.pos D), h₁,h₂,hd'.of_dvd hd⟩, hd'⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray
