module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spacing
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Excursion.ExcursionOps
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.ClockBasic

/-!
# Constant excursions, yearwise selection

Regular trips for any generic palette can be arranged using ample spacing.
We can select the donor (with prescribed Frobenius) and spacing already
from the integer clock bound of one year: it stabilizes and qualifies.
This allows generic agendas themselves to be given year by year.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {s : Stage g.d.N} {S : Finset Nat.Primes}

variable (g K s)

/-- Constant excursion specification. -/
@[ext] structure Road where
  d : Donor K
  pre : s.Packet → TimeGroup K

variable {g K s}

namespace Road

def excursion (r : Road g K s) (I : Type) : Excursion g K s I :=
  ⟨r.d, 0, fun _ => r.pre⟩

structure Wide (r : Road g K s) (S : Finset Nat.Primes) (B : ℝ) : Prop where
  prime : r.d.p ∉ S
  kernel (a) : g.frob (r.pre a) = 1
  gaps : Spacing.Gaps (fun a => (r.pre a).1.toAdd) B r.d.P

variable {r : Road g K s} {B : ℝ}

lemma Wide.ok (hr : r.Wide S B) : (r.excursion I).OK S U where
  prime := hr.prime
  stabilizes := by simp [excursion]
  kernel := .of_forall fun _ => by simp [excursion, Excursion.curr, hr.kernel]
  lim := ⟨_, tendsto_const_nhds⟩

lemma Wide.color (hr : r.Wide S B) {t} (ht : g.Packet s U.f t)
    (hb : ∀ᶠ i in U.f, ∀ j, |t i j| ≤ B) :
    (r.excursion I).Color U t := by
  obtain ⟨_, ht, hp⟩ := ht
  refine ⟨_, Config.tendsto_relag tendsto_const_nhds ht,
    Spacing.range hp (fun j => ?_) hr.gaps⟩
  exact le_of_tendsto (tendsto_pi_nhds.mp ht j).abs (hb.mono fun _ h => h j)

variable (g K s S)

lemma exists_wide [HasDonors g K] (hB : 0 ≤ B) (σ : Gal(g.E/ℚ)) :
    ∃ r : Road g K s, r.Wide S B ∧ g.frob r.d.F = σ := by
  let D := 2*B + 1
  have hd : 0 ≤ D := by unfold D; positivity
  obtain ⟨d, hp, hP, hσ⟩ := HasDonors.exists g K σ S (s.size*D+B)
  let f (a : s.Packet) := (a.val + 1 : ℝ) * D
  refine ⟨⟨d, fun a => (Multiplicative.ofAdd (f a), 1)⟩,
    ⟨hp, ?_, ?_⟩, hσ⟩
  · intro a
    change g.frob (K := K) 1 = 1
    rw [map_one]
  · change Spacing.Gaps f B d.P
    refine ⟨Lists.half_le_log d.p.property.one_lt, ?_, ?_, ?_⟩
    · intro a
      calc
        _ ≤ 1 * D := by unfold D; linarith
        _ ≤ f a := mul_le_mul_of_nonneg_right (by simp) hd

    · intro a
      have h : f a ≤ s.size*D :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast a.isLt) hd
      linarith
    · intro a b hab
      have h : f a ≤ b.val*D :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (show a.val+1 ≤ b.val from hab)) hd
      rw [show f b = b.val * D + D by simp [f, add_mul]]
      have : 2*B < D := by unfold D; linarith
      exact add_lt_add_of_le_of_lt h this

open Supply

variable [HasDonors g K]

def pickN (σ : Gal(g.E/ℚ)) (N : ℕ) : Road g K s :=
  (exists_wide g K s S (Nat.cast_nonneg N) σ).choose

/-- Default expedition for a year. -/
def pick (σ : Gal(g.E/ℚ)) (z : Face) (t : Col → g.clock.Color) : Road g K s :=
  pickN g K s S σ (Spacing.size g z t)

variable {g K s S} {x : Ramp g.clock I}

lemma picked (hx : g.Variegated s U x) (σ : Gal(g.E/ℚ)) :
    ∃ r : Road g K s, (r.excursion I).Eligible S U x ∧
      g.frob r.d.F = σ ∧ (∀ a, g.frob (r.pre a) = 1) ∧
      ∀ᶠ i in U.f, pick g K s S σ x.shape (x.colors i) = r := by
  obtain ⟨N, hn⟩ := Spacing.size_stable hx
  let r := pickN g K s S σ N
  obtain ⟨hw, hd⟩ : r.Wide S N ∧ g.frob r.d.F = σ :=
    (exists_wide g K s S (Nat.cast_nonneg N) σ).choose_spec
  refine ⟨r, ⟨⟨hx.nonempty, ?_⟩, hw.ok⟩, hd, hw.kernel, hn.mono fun _ => congrArg _⟩
  intro a ha
  exact hw.color (hx.all _ ha) (hn.mono fun _ hi => Spacing.size_le.mp hi.le _ ha)

end Road
end OAI.NumberTheory.Langlands.ArithmeticShtukas
