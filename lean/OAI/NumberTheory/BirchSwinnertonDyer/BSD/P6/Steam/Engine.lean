module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Steam.Coach
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Quote
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand.Warp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Tight

/-!
# Integral systems for symbol jobs

Feed permits for matrix and additive symbols through squarefree
auxiliary levels to form integral Euler systems after normalization.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Steam

open Nat (Primes)
open Common Patch Brand
open scoped PowerSeries.WithPiTopology
open Spray Esis.Param Filter

variable {E : EC ℚ} {p : Primes} {τ : Branch p} {h : Γ}
variable {c d : ℕ}

/-- Smoothing choice, common to both recipes. -/
structure Fuel (E : EC ℚ) (p : Primes) (c : ℕ) : Prop where
  gt : 1 < c
  mod : c ≡ 1 [MOD 6 * E.conductor]
  cop : c.Coprime p.val

lemma exists_fuel (E : EC ℚ) (p : Primes) : ∃ c, Fuel E p c := by
  have hp := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 6) E.conductor_pos) p.prop.pos
  refine ⟨6 * E.conductor * p.val + 1, by omega, ?_, ?_⟩
  · simp [Nat.ModEq]
  · simp

lemma eventually_cop {n : ℕ} (hn : 0 < n) :
    ∀ᶠ p : Primes in cofinite, n.Coprime p.val := by
  have big : ∀ᶠ p : Primes in cofinite, n < p.val :=
    (Set.finite_Iic _).preimage (Set.injOn_of_injective Subtype.val_injective) |>.subset
      (fun _ h => not_lt.mp h)
  exact big.mono fun p hp =>
    (p.prop.coprime_iff_not_dvd.mpr (fun hd => hp.not_ge (Nat.le_of_dvd hn hd))).symm

lemma eventually_fuel (E : EC ℚ) : ∃ c, ∀ᶠ p in cofinite, Fuel E p c := by
  obtain ⟨c,hc⟩ := exists_fuel E ⟨2,Nat.prime_two⟩
  refine ⟨c,(eventually_cop (zero_lt_one.trans hc.gt)).mono fun p hp => ⟨hc.gt,hc.mod,hp⟩⟩

namespace Fuel

lemma ne (hc : Fuel E p c) : c ≠ 0 := (zero_lt_one.trans hc.gt).ne'

lemma level (hc : Fuel E p c) : c ≡ 1 [MOD E.conductor] :=
  hc.mod.of_dvd (dvd_mul_left ..)

lemma base (hc : Fuel E p c) : c.Coprime E.conductor := by
  rw [Nat.Coprime, hc.level.gcd_eq, Nat.gcd_one_left]

lemma safe (hc : Fuel E p c) : c.Coprime 6 := by
  rw [Nat.Coprime, (hc.mod.of_dvd (dvd_mul_right ..)).gcd_eq, Nat.gcd_one_left]

end Fuel

section Drive

variable {m : Finset Primes}

/-- Squarefree auxiliary level for auxiliary set m. -/
def span (m : Finset Primes) : ℕ := ∏ q ∈ m, q.val

instance : NeZero (span m) :=
  ⟨Finset.prod_ne_zero_iff.mpr fun q _ => q.prop.ne_zero⟩

private lemma gust_one (τ : Branch p) (m : Finset Primes) (M : ℕ) [NeZero M]
    (g : Γ) (h : cyc ℚ p g = 1) (hm : cycMod ℚ (M * span m) g = 1) :
    gust τ m g = 1 := by
  have ht : tips p m g = 1 := by
    funext q
    have dv : q.val.val ∣ M * span m :=
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun t : Primes => t.val) q.property) _
    have he : cycMod ℚ q.val.val g = 1 := by
      apply Units.ext
      rw [cycMod_cast g dv, hm, Units.val_one, Units.val_one, map_one]
    rw [tips_apply, tip_apply, he, map_one]; rfl
  change (galAux τ m g).val = 1
  rw [val_galAux, ht, gal_apply, h]
  simp

def excludes (c d D : ℕ) : Finset Primes :=
  omitAt c ∪ omitAt d ∪ omitAt D

def exceptions (E : EC ℚ) (p : Primes) (c d : ℕ) : Finset Primes :=
  excludes c d (p.val * E.conductor)

private lemma cop_span {D : ℕ} [NeZero D] (hm : Disjoint m (omitAt D)) :
    D.Coprime (span m) :=
  Nat.Coprime.prod_right fun q hq =>
    (q.prop.coprime_iff_not_dvd.mpr fun hd =>
      Finset.disjoint_left.mp hm hq (mem_omitAt.mpr hd)).symm

private lemma turns_gust (τ : Branch p) (m : Finset Primes) (M : ℕ) [NeZero M] :
    Turns p (M * span m) (gust τ m) :=
  ⟨continuous_gust _, gust_one _ _ _⟩

variable {t : Style} {B M D : ℕ} [NeZero B] [NeZero M] [NeZero D]

omit [NeZero B] [NeZero M] in
lemma run (j : Job E p t B M D c d) (hm : Disjoint m (excludes c d D)) :
    Job E p t B (M * span m) (D * span m) c d := by
  have : NeZero c := ⟨(zero_lt_one.trans j.left.gt).ne'⟩
  have : NeZero d := ⟨(zero_lt_one.trans j.right.gt).ne'⟩
  simp only [excludes, Finset.disjoint_union_right] at hm
  exact j.mul _ (NeZero.pos _) ((cop_span hm.2).of_dvd_left j.yard.left)
    (cop_span hm.1.1) (cop_span hm.1.2)

variable (j : Job E p t B M D c d) (P : Pin E)

/-- Permit choices for all auxiliary m on the corresponding extended job. -/
theorem exists_raw (τ : Branch p) :
    ∃ V : Entries E p, ∀ (m : Finset Primes) (hm : Disjoint m (excludes c d D)),
      (run j hm).Permits P (gust τ m) (V m) := by
  have each (m : Finset Primes) (hm : Disjoint m (excludes c d D)) :
      ∃ v, (run j hm).Permits P (gust τ m) v := by
    have := Tight.of_finite (Λ p) (A p m)
    have := Tight.linear (A p m)
    exact (run j hm).permits P (turns_gust _ _ M)
  choose! V hV using each
  exact ⟨V,hV⟩

def raw (τ : Branch p) : Entries E p :=
  (exists_raw j P τ).choose

theorem raw_permits (τ : Branch p) (hm : Disjoint m (excludes c d D)) :
    (run j hm).Permits P (gust τ m) (raw j P τ m) :=
  (exists_raw j P τ).choose_spec m hm

/-- Integral system on the branch. -/
def drive (τ : Branch p) (h : Γ) : Entries E p :=
  normalize τ h (raw j P τ)

private lemma edge_coprime {q : Primes} (hq : q ∉ m)
    (hd : Disjoint (insert q m) (excludes c d D)) :
    ¬ q.val ∣ D * span m := by
  rw [← mem_omitAt, omitAt_mul, span, omitAt_prod, Finset.mem_union]
  intro h
  rcases h with h|h
  · exact Finset.disjoint_left.mp hd (Finset.mem_insert_self ..)
      (Finset.mem_union_right _ h)
  · exact hq h

theorem drive_coach (τ : Branch p) (hh : E.axle p h ≠ 0) :
    Coach τ h (excludes c d D) (drive j P τ h) := by
  refine coach _ hh
    (fun hd => (raw_permits j P τ hd).continuous)
    (fun hd => (raw_permits j P τ hd).law) ?_
  intro m q hq hd
  have hi : m ⊆ insert q m := Finset.subset_insert ..
  let f : A p (insert q m) →ₐ[ℤ_[p]] A p m :=
    { aug p hi with commutes' := aug_algebraMap _ _ }
  have h1 := (raw_permits j P τ hd).map f (EC.continuous_aug p _ hi) (aug_gust τ hi)
  have := Tight.of_finite (Λ p) (A p m)
  have := Tight.linear (A p m)
  refine (raw_permits j P τ (hd.mono_left hi)).euler h1 (turns_gust τ m M) q
    (edge_coprime hq hd) ?_
  rw [span, span, Finset.prod_insert hq]
  ac_rfl

omit [NeZero M] in
private lemma relabel {M' D' : ℕ} [NeZero D'] {k : Job E p t B M' D' c d}
    {z : Γ → E.cofShape → Λ p} (hm : M' = M) (hd : D' = D)
    (hz : k.Permits P (wind τ) z) :
    j.Permits P (wind τ) z := by
  subst M' D'; exact hz

theorem seat_raw (τ : Branch p) :
    j.Permits P (wind τ) (seat (raw j P τ)) := by
  let f : A p ∅ →ₐ[ℤ_[p]] Λ p :=
    { trim p ∅ with commutes' := trim_algebraMap p ∅ }
  have hz := (raw_permits j P τ (Finset.disjoint_empty_left _)).map f
    (EC.continuous_trim _ _) (trim_gust τ)
  exact relabel j P (by simp [span]) (by simp [span]) hz

end Drive

def thread {e : ℤ} (P : Pin E) {y} (hy : E.Vane e y) : Comb E where
  toPin := P
  y := y
  good := hy.ne_zero
  e := e
  sign := by rcases hy.sign with h|h <;> simp [h]
  law := hy.conj

section Interpolation

variable {t : Style} {B M D : ℕ} [NeZero B] [NeZero M] [NeZero D]
variable (j : Job E p t B M D c d) (P : Pin E)
variable {y : E.cofShape → ℤ} (hy : E.Vane (sign τ) y)

/-- Critical interpolation (for the matrix system we'll then
move omitted Euler factors into the coefficient). -/
theorem drive_verse :
    E.Verse y p (wind τ) (omitAt M)
      (algebraMap _ _ (E.axle p h) * four (thread P hy) B t c d (wind τ))
      (seat (drive j P τ h)) := by
  have := Tight.linear (Λ p)
  have hv := (seat_raw j P τ).verse (C := thread P hy) (turns_wind M τ) (wind_conj τ)
  exact (hv.smul _).coin (continuous_wind τ) (seat_normalize _).symm

/-- Stronger in the additive case: arithmetic interpolation. -/
theorem drive_song (ht : ¬ t.Square) (hm : omitAt M = {p}) :
    Song τ y
      (algebraMap _ _ (E.axle p h) * four (thread P hy) B t c d (wind τ))
      (seat (drive j P τ h)) := by
  have hv : Song τ y (four (thread P hy) B t c d (wind τ)) (seat (raw j P τ)) := by
    intro w f hf
    rw [← hm]
    exact (seat_raw j P τ).fife (C := thread P hy) (turns_wind M τ) (wind_conj τ)
      (fun h => (ht h).elim) hf
  exact (hv.smul _).coin (seat_normalize _).symm

end Interpolation

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Steam
