module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Mild
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quad.Dirichlet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Steinberg
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Normalize

/-!
# Input conditions for modular patch and propagation

See [`run_three` and `run_five`](Start/Run.lean) for the two launch results.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

variable {p : Nat.Primes}

/-- Launch point for modularity over ℤp.
At spherical primes require a weak purity condition away from p. -/
structure Start.Launch (X : Start p) (ρ : GRep Gℚ ℤ_[p]) : Prop where
  mild : X.Mild
  restore : X.Restore ρ
  pure (q : Nat.Primes) : q ≠ p → ρ.UnramAt q →
    ρ.tr (Frob q) ^ 2 ≠ (q.val + 1 : ℤ_[p]) ^ 2
  finite : ∀ᶠ q in Filter.cofinite, ρ.UnramAt q

/-- Places where we need output control of U. -/
def GRep.Multiplicative (ρ : GRep Gℚ ℤ_[p]) (q : Nat.Primes) : Prop :=
  ¬ ρ.UnramAt q ∧ ∀ i ∈ Iq q, (ρ.loc q).tr i = 2

/-- Compare two launches at p=5; only plain slots (unramified
residually) off p need any condition. The only mismatch permitted
is a jump down from seed-ramified to goal-unramified in D. -/
def Start.Aligned (X : Start p) (ρ η : GRep Gℚ ℤ_[p]) (D : Finset Nat.Primes) : Prop :=
  ∀ q, q ≠ p → X.r.UnramAt q →
    ((ρ.UnramAt q ↔ η.UnramAt q) ∧ (¬ ρ.UnramAt q → ρ.tr (Frob q) = η.tr (Frob q))) ∨
    (ρ.UnramAt q ∧ ¬ η.UnramAt q ∧ q ∈ D)

variable {q : Nat.Primes} {X : Start p} {ρ : GRep Gℚ ℤ_[p]}

namespace Start

lemma Restore.unram (h : X.Restore ρ) (hu : ρ.UnramAt q) : X.r.UnramAt q :=
  h.red ▸ hu.extend _

lemma Restore.mult (h : X.Restore ρ) (hq : q ≠ p) (hu : X.r.UnramAt q)
    (hr : ¬ ρ.UnramAt q) : ρ.Multiplicative q :=
  ⟨hr, fun _ hi => (h.loc _).tr_two X.two_lt hq hu hi⟩

lemma Restore.tr_plain (h : X.Restore ρ) (hq : q ≠ p) (hu : X.r.UnramAt q)
    (hr : ¬ ρ.UnramAt q) : ρ.tr (Frob q) ^ 2 = (q.val + 1 : ℤ_[p]) ^ 2 :=
  (h.loc _).tr_Fq X.two_lt hq hu hr

lemma Restore.red_two (h : X.Restore ρ) (hm : ρ.Multiplicative q)
    (i : Gq q) (hi : i ∈ Iq q) : (X.r.loc q).tr i = 2 := by
  rw [← (h.loc q).red_tr,hm.2 i hi,map_ofNat]

lemma Restore.mild_mult (h : X.Restore ρ) (hm : ρ.Multiplicative q) :
    (X.r.loc q).Mild :=
  GRep.mild_of_unip X.two_ne (h.red_two hm)

lemma Restore.tame_mult (h : X.Restore ρ) (hq : q ≠ p) (hm : ρ.Multiplicative q) :
    (X.r.loc q).Tame :=
  (h.mild_mult hm).tame (X.cyclo.loc _) hq fun w hw => by
    rw [h.red_two hm w (Wq_le _ hw)]; ring

end Start

lemma GRep.Multiplicative.bend (D : Quad) (hq : q ∉ D.S) (hm : ρ.Multiplicative q) :
    (ρ.bend D).Multiplicative q := by
  refine ⟨(ρ.bend_unram_iff D hq).not.mpr hm.1,fun i hi => ?_⟩
  rw [loc_tr,bend_tr,D.gal_unram hq hi,Units.val_one,Int.cast_one,one_mul]
  exact hm.2 i hi

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
