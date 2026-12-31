module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Vault.Backing
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.RackFlat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Process
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Total
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Kit.KitLive

/-!
# Power-request deck

A template can demand a finite list of powers of a given live variable,
recovering exactly the corresponding capped reading.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {N L : Type}

namespace Vault

open Template

variable [Finite L] {c : LocalScene p N}
variable {d : Cap c.s p N L} {z : d.Signal}
variable {cash fund : Probe c.D.data L}

open scoped NNRat

/-- A deck of powers. -/
abbrev burst {s : Scale} {V : Type} (f : Frame s) (j : V) (b : ℝ) (q : ℚ≥0) (n : ℕ) :
    Deck s p V where
  Flag := Fin (n+1)
  score t := (t.val : ℝ) * (q * b)
  slots := .one
  val t i _ _ := (MvPolynomial.X j ^ f.len q i) ^ t.val

lemma burst_legal {s : Scale} {V : Type} (f : Frame s) (j : V) (w : V → ℝ) (q : ℚ≥0) (n : ℕ) :
    (burst (p := p) f j (w j) q n).Legal f w where
  time i := Empty.elim i
  tame := by
    obtain ⟨m,hm⟩ := exists_nat_ge q
    refine (tame_powers (MvPolynomial.X j) (n*m)).mono (.of_forall fun i => ?_)
    have h := f.len_mono hm i
    rw [Frame.len_natCast] at h
    rintro _ ⟨t,b,a,rfl⟩
    refine ⟨_, ?_, (pow_mul _ (f.len q i) t.val).symm⟩
    rw [Nat.mul_comm, Nat.mul_assoc]
    exact Nat.mul_le_mul (Fin.is_le t) (h.trans (Nat.mul_le_mul_left m (f.k_le i)))
  cost ε hε := by
    filter_upwards [f.cast_len q] with i hi t b a
    refine (((gauss_X _).pow _).pow _).mono ?_
    rw [hi,sub_mul]
    exact (sub_le_self _ (by positivity)).trans_eq (by ring)

lemma Backing.Cert.burst_price [Process] [Helpers]
    {e : Backing c d} (h : e.Cert z cash fund) (j : d.Var) (q : ℚ≥0) (n : ℕ) :
    d.read c.reader z (burst c.frame j (d.weight j) q n) =
      c.frame.cap c.reader e.K.osc noPenalty e.caps
        (e.stamp.pair ((Offer.step c.frame (0,0) (e.actual j) (d.weight j) q).powers n)) := by
  let B := (Offer.step (N := N) c.frame (0,0) (e.actual j) (d.weight j) q).powers n
  have hb : B.Legal e.K.osc :=
    Offer.legal_powers ((h.live j).isOpen.legal_full _ (step_mem_full ..))
  obtain ⟨hv,hcap⟩ := Frame.cap_flat noPenalty e.caps c.readerLaw h.good.toValid (h.legal.pair hb) rfl
  rw [← hcap]
  refine (Helpers.gauge c.readerLaw hv
    (e.src.trans (.iso (.right _))) (e.dst.trans (.iso (.right _)))
    (g := d.extract z (burst c.frame j (d.weight j) q n)) ?_).2
  rintro l ⟨t,u⟩
  filter_upwards with i b a
  change d.get l t i b.1 a.1 (d.plug z ((MvPolynomial.X j ^ c.frame.len q i) ^ u.val)) =
    e.dst.factor i b.1 * 1 * (e.src.factor i a.1 * 1) *
    c.frame.kernel e.K.osc e.caps l i (e.dst.row i b.1) (e.src.row i a.1)
      (e.stampVal l t i * ((e.actual j l ^ c.frame.len q i) ^ u.val))
  rw [mul_one, mul_one, h.agrees, map_pow, map_pow]
  rw [show e.subst l (MvPolynomial.X j) = e.actual j l from MvPolynomial.bind₁_X_right ..]

end Vault

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
