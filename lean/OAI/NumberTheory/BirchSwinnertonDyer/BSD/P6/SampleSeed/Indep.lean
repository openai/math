module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Hub
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Common
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Debut
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.HighOn.Activation

/-!
# Comparing columns at positive samples

* Rational descent of the strict relation space. Used to
  give simultaneous rational coordinates, also at infinity.
* Independence via the archimedean criterion.
* Propagation of correct rank.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed
open P4

variable (Y : SampleSeed) (n : ℕ)

/-- Correct rank propagates, regardless of the supply of marks. -/
theorem ready_of_ready (hn : 0 < n) (hf : ∃ p, Y.ready n p) (p : Nat.Primes) :
    Y.ready n p := by
  have := HighOn.enabled; exact Gala.sync hn hf p

section Rectangular

variable {κ : Type} [Fintype κ] (ms : κ → Symbol (Y.obj n))
variable (hn : 0 < n) (hb : ∀ i, (ms i).Backed) (hk : ∀ i, (ms i).BK)
include hn hb hk

theorem rectangular :
    CommonRelations (fun p i => (ms i).z p) (fun i => (ms i).arch) ∧
    (LinearIndependent ℝ (fun i => (ms i).arch) →
      ∀ p : Nat.Primes, LinearIndependent ℚ_[p] (fun i => (ms i).z p)) := by
  have := HighOn.enabled; exact Gala.rectangular ms hn hb hk

/-- Archimedean independence implies strict independence everywhere. -/
theorem independent_arch (ha : LinearIndependent ℝ (fun i => (ms i).arch))
    (p : Nat.Primes) :
    LinearIndependent ℚ_[p] (fun i => (ms i).z p) :=
  (Y.rectangular n ms hn hb hk).2 ha p

end Rectangular

variable (ms : Y.coeff.ι → Symbol (Y.obj n))

section Positive

variable (hn : 0 < n) (hb : ∀ i, (ms i).Backed) (hk : ∀ i, (ms i).BK)
include hn hb hk

theorem independent_bk (hd : Y.period n ms ≠ 0) (p : Nat.Primes) :
    LinearIndependent ℚ_[p] (fun i => (ms i).z p) :=
  Y.independent_arch n ms hn hb hk (Y.period_li n ms hd) p

/-- The marks already suffice for propagation
(detect fullness at one prime and propagate). -/
theorem ready_bk (hd : Y.period n ms ≠ 0)
    (hf : (∀ p : Nat.Primes, LinearIndependent ℚ_[p] (fun i => (ms i).z p)) → ∃ p, Y.ready n p)
    (p : Nat.Primes) :
    Y.ready n p := by
  have := HighOn.enabled; exact Gala.ready_marked hn hb hk hd hf p

/-- Rational generation of BK-backed symbols, given fullness at one prime. -/
theorem coordinates
    (hf : ∃ p, Y.ready n p ∧ LinearIndependent ℚ_[p] (fun i => (ms i).z p))
    {x : Symbol (Y.obj n)} (xb : x.Backed) (xk : x.BK) :
    ∃ t : Y.coeff.ι → ℚ, x = ∑ i, t i • ms i := by
  obtain ⟨p, hf, hi⟩ := hf
  let ys : Option Y.coeff.ι → Symbol (Y.obj n) := fun i => i.elim x ms
  have hr := (Y.rectangular n ys hn (fun | none => xb | some i => hb i)
    (fun | none => xk | some i => hk i)).1
  apply CommonRelations.coord (ms := ys) hr p
  have := Y.finite_pool n hn p
  change x.z p ∈ Submodule.span _ (Set.range fun i => (ms i).z p)
  rw [show Submodule.span ℚ_[p] (Set.range fun i => (ms i).z p) = (Y.obj n).pool p from
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (by
      rintro _ ⟨i, rfl⟩
      exact (hb i).mem_pool (hk i) p)) (by
      rw [finrank_span_eq_card hi, (Y.ready_iff_rank n hn p).mp hf])]
  exact xb.mem_pool xk p

theorem generate (hd : Y.period n ms ≠ 0) (hf : ∃ p, Y.ready n p)
    {x : Symbol (Y.obj n)} (xb : x.Backed) (xk : x.BK) :
    ∃ t : Y.coeff.ι → ℚ, x = ∑ i, t i • ms i := by
  obtain ⟨p, hp⟩ := hf
  exact Y.coordinates n ms hn hb hk ⟨p, hp, Y.independent_bk n ms hn hb hk hd p⟩ xb xk

end Positive

theorem ready_some (hm : Y.major n)
    (hf : ∃ p, (Y.obj n).Full p) : ∃ p, Y.ready n p :=
  hf.imp fun p => (Y.ready_iff_full n hm p).mpr

variable (hn : Y.major n) (hb : ∀ i, (ms i).Backed) (hd : Y.period n ms ≠ 0)
include hn hb hd

theorem independent (p : Nat.Primes) :
    LinearIndependent ℚ_[p] (fun i => (ms i).z p) :=
  Y.independent_bk n ms hn.pos hb (fun i => Y.bk n hn (hb i)) hd p

variable (hf : ∃ p, (Y.obj n).Full p)
include hf

theorem full_of_exists_full (p : Nat.Primes) : (Y.obj n).Full p :=
  (Y.ready_iff_full n hn p).mp
    (Y.ready_bk n ms hn.pos hb (fun i => Y.bk n hn (hb i)) hd (fun _ => Y.ready_some n hn hf) p)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed
