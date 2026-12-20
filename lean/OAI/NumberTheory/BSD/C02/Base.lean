module
public import OAI.NumberTheory.RankCircuits.Place
public import OAI.NumberTheory.HeckeWeil.EN.Registers
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02

open NumberField Filter Topology
open scoped RankCircuits

@[ext]
structure NF where
  field : IntermediateField ℚ ℂ
  [nf : NumberField field]
  [gal : IsGalois ℚ field]
  [complex : IsTotallyComplex field]

attribute [instance] NF.nf NF.gal NF.complex

namespace NF

instance : CoeSort NF Type := ⟨fun F => F.field⟩

instance : Coe NF (IntermediateField ℚ ℂ) := ⟨field⟩

instance : PartialOrder NF := PartialOrder.lift field (by intro F K; exact NF.ext)

lemma le_def {F K : NF} : K ≤ F ↔ K.field ≤ F.field := Iff.rfl

abbrev inclusion {F K : NF} (h : K ≤ F) : K →ₐ[ℚ] F :=
  IntermediateField.inclusion h

variable (F K : NF)

abbrev deg : ℕ := Module.finrank ℚ F

lemma deg_pos : 0 < F.deg := Module.finrank_pos

abbrev Gal := F ≃ₐ[ℚ] F

/-- Log root discriminant. -/
def R : ℝ := Real.log |(discr F : ℝ)| / F.deg

lemma R_nonneg : 0 ≤ F.R := by
  have h : 1 ≤ |discr F| := Int.add_one_le_iff.mpr (abs_pos.mpr (discr_ne_zero F))
  exact div_nonneg (Real.log_nonneg (by exact_mod_cast h)) (by positivity)

/-- Measured places: all finite-place embeddings. -/
abbrev Pl := RankCircuits.FinPlace F

/-- Place weight, normalised to sum to 1 over each rational prime. -/
def wt (_ : F.Pl) : ℝ := (F.deg : ℝ)⁻¹

lemma wt_pos (v : F.Pl) : 0 < F.wt v :=
  inv_pos.mpr (by exact_mod_cast F.deg_pos)


lemma sum_wt (p : Nat.Primes) :
    ∑ σ : RankCircuits.FinEmb F p, F.wt ⟨p, σ⟩ = 1 := by
  simp [wt, deg, RankCircuits.FinEmb, Embeddings.card, Module.finrank_pos.ne']

lemma finite_Pl (n : ℕ) : ({v : F.Pl | (v.1 : ℕ) ≤ n} : Set F.Pl).Finite := by
  let r := {p : Nat.Primes | (p : ℕ) ≤ n}
  have hr : r.Finite :=
    (Set.finite_Iic n).preimage (Set.injOn_of_injective Subtype.val_injective)
  apply (hr.biUnion (fun p _ =>
    Set.finite_range (fun σ => (⟨p, σ⟩ : F.Pl)))).subset
  rintro ⟨p, σ⟩ hp
  exact Set.mem_iUnion₂.mpr ⟨p, hp, σ, rfl⟩

variable {F K}

abbrev Pl.restrict (v : F.Pl) (h : K ≤ F) : K.Pl :=
  ⟨v.1, v.2.comp (inclusion h).toRingHom⟩

end NF

set_option backward.isDefEq.respectTransparency false in
/-- Ultrafilter on the levels divisibly tending to infinity. -/
def divUF : Ultrafilter ℕ+ :=
  Ultrafilter.of (map (fun n : ℕ => (⟨n.factorial, n.factorial_pos⟩ : ℕ+)) atTop)

abbrev divF : Filter ℕ+ := divUF

set_option backward.isDefEq.respectTransparency false in
lemma eventually_dvd (d : ℕ+) : ∀ᶠ n in divF, d ∣ n := by
  apply Ultrafilter.of_le
  change ∀ᶠ n : ℕ in atTop, d ∣ (⟨n.factorial, n.factorial_pos⟩ : ℕ+)
  filter_upwards [eventually_ge_atTop (d : ℕ)] with n hn
  exact PNat.dvd_iff.mpr (Nat.dvd_factorial d.2 hn)

lemma divF_le_atTop : divF ≤ atTop :=
  le_iInf fun n => le_principal_iff.mpr <| (eventually_dvd n).mono fun _ h => PNat.le_of_dvd h

lemma tendsto_nat : Tendsto (fun n : ℕ+ => (n : ℕ)) divF atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_dvd ⟨b+1, Nat.succ_pos _⟩] with n hn
  exact le_trans (Nat.le_succ _) (PNat.le_of_dvd hn)

lemma tendsto_real : Tendsto (fun n : ℕ+ => (n : ℝ)) divF atTop :=
  tendsto_natCast_atTop_iff.mpr tendsto_nat

structure Scale where
  M : ℕ+ → ℕ+
  slow : Tendsto (fun n => Real.log (M n) / (n : ℝ)) divF (𝓝 0)

abbrev Scale.ent (s : Scale) : HeckeWeil.Ent.Scale where
  idx := ℕ+
  ul := divUF
  weight n := ((n : ℝ) * s.M n)⁻¹
  nonneg n := by positivity

end OAI.NumberTheory.BSD.C02
