module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Beach
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Motor
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.ClockBasic
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.SparkMore
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
The short salary trajectory gives supporting geometry at zero offset.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open LatticeModifications Supply Travel Emission _root_.CategoryTheory

open Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {L : Ac.{0}} [Tensor L]


variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable (S : Finset Nat.Primes)

lemma room {p : ℕ} (h : 5 < p) : 1/2 ≤ Real.log p - 1 := by
  rw [le_sub_iff_add_le, ← Real.exp_le_exp, Real.exp_log (by positivity)]
  have b : Real.exp (1/2 + 1) ^ 2 < 27 := by
    rw [← Real.exp_nat_mul, show ((2 : ℕ):ℝ) * (1/2+1) = ((3 : ℕ):ℝ) * 1 by norm_num,
      Real.exp_nat_mul]
    have : Real.exp 1 ^ 3 < (3:ℝ)^3 := by gcongr; exact Real.exp_one_lt_d9.trans (by norm_num)
    exact this.trans_le (by norm_num)
  refine le_trans (b := (6:ℝ)) (by nlinarith) ?_
  exact_mod_cast Nat.succ_le_of_lt h

variable {S}

lemma spark_beach {p : Spark g} (hp : p.Short)
    (s : g.S₀ ⊆ S) {d : Donor K} (hd : d.p ∉ S) (split : g.frob d.F = 1) :
    Beach S (fullSpark p) (⟨d,1⟩ : Road g K (loose g)) := by
  refine ⟨hd,split,by simp,fun a _ => ⟨p.colors a,?_,?_⟩⟩
  · change Tendsto (fun _ => g.clock.shift (g.lag (loose g) (1 : (loose g).Packet → TimeGroup K))
      (p.colors a)) _ _
    simp
  exact (hp.short a).range.mono (room (g.good (fun h => hd (s h))).large)

lemma hub_beach {p : Spark g} {r : Road g K (loose g)}
    (h : Beach S (fullSpark p) r) :
    Beach S (hubOnly p) r :=
  ⟨h.prime,h.split,h.kernel,fun a e =>
    h.margin a (by rw [Finset.mem_singleton.mp e]; exact p.hub_mem)⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
