module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Tactus
public import OAI.NumberTheory.Langlands.BlochKato.TP.Amp.Schedule
import OAI.NumberTheory.Langlands.BlochKato.TP.Amp.Samples

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Set Filter Scale Amp
open scoped NNReal ENNReal Topology

namespace Concerto

variable {E : Point} {C : Concerto E Amp.w} {P : Tactus C}

variable {x y : ℕ} {S : Finset ℕ} {η : ℝ}
variable {j k : ℕ → ℕ} {e : ℕ → C.Edge x y}

/-- Stage sequence scheduled by a sequence of edges. -/
def later (C : Concerto E Amp.w) {x y} (e : ℕ → C.Edge x y)
    (k : ℕ → ℕ) : ℕ → ℕ := fun n => C.lag (e n) (k n)

namespace Tactus

def Reaches (k : ℕ → ℕ) : Prop :=
  ∀ᶠ n in uf.f, n ≤ 10*2^(k n)

/-- Sequence of edges available at a stage sequence. -/
structure Drive (P : Tactus C) (e : ℕ → C.Edge x y) (k : ℕ → ℕ) : Prop where
  fine : Fine k
  reaches : Reaches k
  legal : ∃ a : P.Chart, ∀ᶠ n in uf.f, P.Legal a (e n) (k n)

theorem Drive.ok (d : P.Drive e k) : ∀ᶠ n in uf.f, P.OK (e n) :=
  d.legal.choose_spec.mono (fun _ h => h.1)

theorem Steady.later_le (h : P.Steady) (d : P.Drive e j) :
    j ≤ᶠ[uf.f] k → C.later e j ≤ᶠ[uf.f] C.later e k :=
  fun le => (d.ok.and le).mono fun _ hl => h.lag_mono hl.1 hl.2

theorem Steady.later_cost (h : P.Steady) (d : P.Drive e k) :
    ∀ᶠ n in uf.f, (2:ℕ)^C.later e k n ≤ (2^(k n))^2 :=
  d.legal.choose_spec.mono fun _ l => h.lag_le l

theorem Reaches.tendsto (d : Reaches k) : Tendsto k uf.f atTop := by
  rw [tendsto_atTop]
  intro l
  filter_upwards [d, (eventually_ge_atTop (10*2^l)).filter_mono uf_le] with n n' lower
  exact (pow_right_strictMono₀ (show (1:ℕ)<2 from by decide)).le_iff_le.mp
    (by omega)

theorem high_reaches (d : High k) : Reaches k :=
  d.mono (by intro n h; omega)

theorem probe_reaches (d : Probe k) : Reaches k :=
  d.mono (by intro n h; omega)

theorem Drive.tendsto (d : P.Drive e k) : Tendsto k uf.f atTop :=
  d.reaches.tendsto

theorem Steady.drive_mono (h : P.Steady) (d : P.Drive e j)
    (le : j ≤ᶠ[uf.f] k) (k' : Fine k) : P.Drive e k where
  fine := k'
  reaches := (d.reaches.and le).mono fun _ a =>
    a.1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) a.2))
  legal := by
    obtain ⟨a,ha⟩ := d.legal
    exact ⟨a,(ha.and le).mono fun _ p => h.legal_mono p.1 p.2⟩

theorem Steady.drive (h : P.Steady) {f : C.Edge x y} (o : P.OK f)
    (fin : Fine k) (re : Reaches k) : P.Drive (fun _ => f) k := by
  obtain ⟨a,ha⟩ := h.chart o
  exact ⟨fin,re,a,(re.tendsto.eventually ha).mono fun _ q => ⟨o,q⟩⟩

theorem Steady.later_fine (h : P.Steady) (d : P.Drive e k) : Fine (C.later e k) := by
  refine (d.fine.plus d.fine).smaller ?_
  filter_upwards [h.later_cost d] with n bound
  rw [pow_two,← pow_add] at bound
  exact (pow_right_strictMono₀ (show (1:ℕ)<2 from by decide)).le_iff_le.mp bound

theorem Steady.beyond (h : P.Steady) {f : C.Edge x y} (o : P.OK f) (k' : Fine k) :
    ∃ l, P.Drive (fun _ => f) l ∧ k ≤ᶠ[uf.f] l := by
  obtain ⟨l,fl,hl,_⟩ := sample k'
  exact ⟨_, h.drive o (k'.larger fl)
    (high_reaches (hl.larger (.of_forall fun _ => le_max_right ..))),
    .of_forall fun _ => le_max_left ..⟩

end Tactus
