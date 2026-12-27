module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Rules
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Original
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cruise.Launch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Components
public import OAI.NumberTheory.BirchSwinnertonDyer.IndepLight

/-!
# Base hypotheses for the contact law
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law

open Common BSDSpec BSDSpec.Abelian BSDSpec.P8.Law BSDSpec.Conductor
open _root_.CategoryTheory CategoryTheory Filter _root_.Function Function Set

@[expose] def Scalar (A : AV ℚ) (p : Nat.Primes) : Prop :=
  ∃ c : ZMod p.val, c ≠ 1 ∧ ∃ σ, ∀ v, A.ρₙ p.val σ v = c • v

variable {A : AV ℚ} {p q : Nat.Primes} {P : Biext A.toGS A.toGS}

structure Ground {A : AV ℚ} (P : Biext A.toGS A.toGS) (p : Nat.Primes) : Prop where
  odd : Odd p.val
  dual : P.IsDuality
  symm : P.IsAdjoint P.flip (𝟙 _) (𝟙 _)
  tame : A.ComponentUnit p.val
  sha : NoP A.Sha p
  scalar : Scalar A p

theorem autoDual_spec :
    AutoDual A.spec P.spec ↔ P.IsDuality ∧ P.IsAdjoint P.flip (𝟙 _) (𝟙 _) :=
  and_congr P.spec_isDuality (P.spec_symmetric (𝟙 _))

theorem spec_basis (A : AV ℚ) : ∃ y : Fin A.spec.rank → A.spec.rational, BasisModTorsion y :=
  A.exists_isMWBasis

theorem prime_power_self (p : Nat.Primes) : ∃ a, p.val = p.val ^ a := ⟨1,(pow_one _).symm⟩

section
variable (A p q) [Places (K q p.val)]

theorem selmer_spec (C : Completions (K q p.val)) :
    let E := A.spec.over (K q p.val)
    Nat.card (Sel E C (E.ntors p.val)) = p.val ^ A.spec.rank ↔ A.MinSel p (K q p.val) := by
  dsimp only
  let X := A.bc (algebraMap ℚ (K q p.val))
  change Nat.card (Sel X.spec C (X.spec.ntors p.val)) = _ ↔ _
  rw [Nat.card_congr (X.specSelLev C p.val).toEquiv]
  rfl

theorem minimal_spec :
    Minimal A.spec p q ↔ A.MinSel p (K q p.val) :=
  ⟨fun h => (selmer_spec A p q (Classical.choice (Completions.nonempty _))).mp (h _),
    fun h C => (selmer_spec A p q C).mpr h⟩

end

theorem card_minimal (A : AV ℚ) (p q : Nat.Primes) :
    let E := A.spec.over (K q p.val)
    ∀ C, Nat.card (Sel E C (E.ntors p.val)) = p.val ^ A.spec.rank ↔ Minimal A.spec p q :=
  letI := Places.canonical (K q p.val)
  fun C => (selmer_spec A p q C).trans (minimal_spec A p q).symm

theorem Scalar.noP (h : Scalar A p) : NoP (A.pts ℚ) p := by
  obtain ⟨c,hc,σ,e⟩ := h
  intro x hx
  let z : A.Short p.val := ⟨A.extend ℚ _ x, ntors.mem_iff.mpr <| by rw [← map_nsmul, hx, map_zero]⟩
  have ez : (c - 1) • z = 0 := by
    rw [sub_smul, ← e, one_smul, sub_eq_zero]
    exact Subtype.ext (GS.smul_extend ..)
  apply A.extend_injective ℚ (AlgebraicClosure ℚ)
  rw [map_zero]
  exact congrArg Subtype.val ((smul_eq_zero.mp ez).resolve_left (sub_ne_zero.mpr hc))

namespace Ground

variable (h : Ground P p)
include h

theorem rank : Module.finrank (ZMod p.val) (A.ShortMW p.val) = A.rank :=
  A.finrank_shortMW h.scalar.noP

theorem perfect : LinearMap.Nondegenerate (P.eP p.val) :=
  Biext.Universal.eP_nondegenerate _ h.dual.1

theorem separates (x : A.ShortMW p.val) (hx : ∀ u ∈ translations p A, u x = 0) : x = 0 := by
  obtain ⟨c,hc,σ,e⟩ := h.scalar
  exact translations_separate p A σ c e hc x hx

theorem multiplier : ∃ m : ℤ, Even m ∧ A.spec.KillsComponents m ∧ (m : ZMod p.val) = 1 := by
  obtain ⟨m,hm,hk⟩ := h.tame
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hm
  let k := ((2 : ZMod p.val)*m)⁻¹
  refine ⟨2*m*k.val, even_two.mul_right _ |>.mul_right _, (A.spec_killsComponents_iff _).mpr
    (hk.of_dvd (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)), ?_⟩
  push_cast
  rw [ZMod.natCast_zmod_val]
  exact mul_inv_cancel₀ (mul_ne_zero (two_ne h.odd) hm)

theorem cruise (hq : q ∈ eligible A.spec p) : Cruise P p q where
  dual := h.dual
  symm := ((P.isAdjoint_id_iff _).mp h.symm).symm
  good := ((eligible_iff ..).mp hq).1
  tame := h.tame
  base := h.scalar.noP
  sha := h.sha

theorem run (hq : q ∈ eligible A.spec p) (χ : Character q p.val) :
    Minimal A.spec p q ↔ χ.Run P :=
  letI := Places.canonical (K q p.val)
  (minimal_spec ..).trans ((h.cruise hq).minSel_iff_run χ (prime_power_self _))

theorem noP (hq : q ∈ eligible A.spec p) : NoP (A.pts (K q p.val)) p :=
  (h.cruise hq).noP (power q p.val (double_dvd h.odd hq)) (prime_power_self _)

theorem original (q) (hq : q ∈ eligible A.spec p) :
    let E := A.spec.over (K q p.val)
    ∀ C, Minimal A.spec p q ↔ ∀ u : Sel E C (E.ntors p.val),
      ∃ x, Kummer (A := E) (includePts A.spec _ x) u :=
  letI := Places.canonical (K q p.val)
  fun C => (card_minimal A p q C).symm.trans (card_iff_kummer _ _ _ _ (h.noP hq))

theorem stable [Places (K q p.val)] (hq : q ∈ eligible A.spec p) :
    Minimal A.spec p q ↔ A.Stable p (K q p.val) :=
  (minimal_spec ..).trans ((h.cruise hq).minSel_iff_stable
    (power q p.val (double_dvd h.odd hq)) (prime_power_self _))

theorem stability (q) (hq : q ∈ eligible A.spec p) (hm : Minimal A.spec p q) :
    Bijective (includePts A.spec (K q p.val)) ∧ ShaClean (A.spec.over (K q p.val)) p :=
  letI := Places.canonical (K q p.val)
  let hs := (h.stable hq).mp hm
  ⟨⟨A.extend_injective .., (h.cruise hq).points (power q p.val (double_dvd h.odd hq)) hs.1⟩,
    (shaClean_spec (A.bc (algebraMap ℚ (K q p.val))) p).mpr hs.2⟩

theorem tower (hq : q ∈ eligible A.spec p) (hm : Minimal A.spec p q)
    (n : ℕ) (hn : ∃ k : ℕ, n = p.val ^ k) (hd : n ∣ q.val - 1)
    [Places (K q n)] :
    Surjective (A.extend ℚ (K q n)) ∧ NoP (A.bc (algebraMap ℚ (K q n))).Sha p := by
  have : NeZero n := by obtain ⟨k,rfl⟩ := hn; infer_instance
  have hn' : Odd n := by obtain ⟨k,rfl⟩ := hn; exact h.odd.pow
  have hd' : 2*n ∣ q.val - 1 :=
    hn'.coprime_two_left.mul_dvd_of_dvd_of_dvd
      (dvd_trans (dvd_mul_right _ _) (double_dvd h.odd hq)) hd
  let χ := power q n hd'
  let c := h.cruise hq
  let := Places.canonical (K q p.val)
  have hs := (c.minSel_iff_stable χ hn).mp (c.propagate χ hn ((minimal_spec ..).mp hm))
  exact ⟨c.points χ hs.1, hs.2⟩

end Ground
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law
