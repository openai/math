module
import Mathlib.Data.Set.Finite.Lattice

public import OAI.Geometry.PlaneColoring.Voices.Gate.Pattern
public import OAI.Geometry.PlaneColoring.Voices.Board
import OAI.Algebra.FiniteSupportSums

/-!
One-sided hexagon lemma.

This variant of tuning deals in amplitudes rather than charges. Keep track
of a choice of triangle on each edge (a “side”). Even before treating faults,
turn and across are inverse to their respective reverse moves on the space of
weak signals for that side, and transport around the hexagon is trivial there.

Key reason: the send is *characterized* by the agreement on contributing edges
and the one-sided eigenlaw at destination. It additionally satisfies agreement
on all test pairs. Around the hexagon, agreement on the last third of the edges
is then redundant by the corner property.
-/

public section
open OAI.Algebra
namespace OAI.Geometry.PlaneColoring.Voices.Board

open Function Side

variable {P : Type*} {b : Board P} {t : ℚ} {x y z : Signal P} {g : Gate} {s : Side}

theorem Weak.ok (hx : b.Weak t s x) {p} (hp : x.f p ≠ 0) : b.ok x.g p := by
  have h := mul_ne_zero hx.nz hp
  rw [hx.law] at h
  obtain ⟨q, hq⟩ := exists_of_finsum_ne_zero h
  obtain ⟨hpq, h'⟩ := mul_ne_zero_iff.mp hq
  obtain ⟨hm, _⟩ := mul_ne_zero_iff.mp h'
  rw [m_eq] at hm
  obtain ⟨r, hr⟩ := exists_of_finsum_ne_zero hm
  exact b.B_ok hpq (b.w_ok hr)

/-! Turns. -/

@[simp] theorem R_g : (b.R x).g = x.g.R := rfl
@[simp] theorem L_g : (b.L x).g = x.g.L := rfl

theorem R_rot (b : Board P) (x : Signal P) (p) :
    (b.R x).f (b.rot x.g p) = x.f p := by simp [R]

theorem L_rot (b : Board P) (x : Signal P) (p) :
    (b.L x).f ((b.rot x.g.L).symm p) = x.f p := by simp [L]

@[simp] theorem R_L : b.R (b.L x) = x := by
  apply Signal.ext (by simp)
  ext; simp [R, L]

@[simp] theorem L_R : b.L (b.R x) = x := by
  apply Signal.ext (by simp)
  ext; simp [R, L]

private theorem R_weak : b.Weak t minus (b.R x) ↔ b.Weak t plus x := by
  have eq (p) :
      ∑ᶠ q, b.B (b.rot x.g p) q * (b.m (b.R x).g minus q * (b.R x).f q)
        = ∑ᶠ q, b.B p q * (b.m x.g plus q * x.f q) := by
    rw [← finsum_comp_equiv (b.rot x.g)]
    simp only [B_rot, R_g, R_rot, m_rot]
  constructor
  · intro h
    refine ⟨h.nz, ?_, fun p => ?_⟩
    · refine (h.finite.preimage (b.rot x.g).injective.injOn).subset fun p hp => ?_
      simpa [R_rot] using hp
    · rw [← b.R_rot x p, h.law, eq]
  · intro h
    refine ⟨h.nz, h.finite.preimage (b.rot x.g).symm.injective.injOn, fun p => ?_⟩
    obtain ⟨r, rfl⟩ := (b.rot x.g).surjective p
    rw [b.R_rot, h.law, eq]

theorem Weak.right (hx : b.Weak t plus x) : b.Weak t minus (b.R x) := R_weak.mpr hx

theorem Weak.left (hx : b.Weak t minus x) : b.Weak t plus (b.L x) :=
  R_weak.mp (by simpa using hx)

/-! Across an edge. -/

theorem green {f h k : P → ℚ} (hf : (support f).Finite)
    (e : ∀ p q, b.w g s p q ≠ 0 → h p = k q) :
    ∑ᶠ p, h p * (b.m g s p * f p)
      = ∑ᶠ q, k q * (∑ᶠ p, b.w g s p q * f p) := by
  simp only [m_eq, finsum_mul, mul_finsum]
  rw [finsum_comm_of_finite_rows hf]
  · refine finsum_congr fun q => finsum_congr fun p => ?_
    by_cases hw : b.w g s p q = 0
    · simp [hw]
    · rw [e p q hw]
  · intro p q h
    exact (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp h).2).2
  · intro p
    exact (b.w_finite g s p).subset fun _ h => (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp h).2).1

theorem push_eq {f h : P → ℚ} (e : ∀ p q, b.w g s p q ≠ 0 → f p = h q) (q) :
    ∑ᶠ p, b.w g s p q * f p = b.m g.A s.flip q * h q := by
  rw [m_eq, finsum_mul]
  refine finsum_congr fun p => ?_
  rw [w_A]
  by_cases hw : b.w g s p q = 0
  · simp [hw]
  · rw [e p q hw]

@[simp] theorem send_g : (b.send t s x).g = x.g.A := rfl
@[simp] theorem A_g : (b.A t x).g = x.g.A := rfl

theorem send_f (ht : t ≠ 0) (q) :
    t * (b.send t s x).f q =
      ∑ᶠ u, b.B q u * ∑ᶠ p, b.w x.g s p u * x.f p :=
  mul_div_cancel₀ _ ht

theorem Weak.agrees (hx : b.Weak t s x) {p q} (h : b.test x.g p q) :
    x.f p = (b.send t s x).f q := by
  apply mul_left_cancel₀ hx.nz
  rw [hx.law, send_f hx.nz]
  exact green hx.finite (fun _ _ => b.compare h)

private theorem push_finite {w : P → P → ℚ} {f : P → ℚ}
    (hw : ∀ p, (support (w p)).Finite) (hf : (support f).Finite) :
    (support fun q => ∑ᶠ p, w p q * f p).Finite := by
  refine (hf.biUnion (fun p _ => hw p)).subset fun q hq => ?_
  obtain ⟨p, hp⟩ := exists_of_finsum_ne_zero hq
  obtain ⟨hw', hf'⟩ := mul_ne_zero_iff.mp hp
  exact Set.mem_iUnion₂.mpr ⟨p, hf', hw'⟩

theorem Weak.sent (hx : b.Weak t s x) : b.Weak t s.flip (b.send t s x) := by
  refine ⟨hx.nz, ?_, fun p => ?_⟩
  · have hw := push_finite (b.w_finite x.g s) hx.finite
    refine (push_finite b.B_finite hw).subset fun q hq => ?_
    have : t * (b.send t s x).f q ≠ 0 := mul_ne_zero hx.nz hq
    rw [send_f hx.nz] at this
    exact this
  · rw [send_f hx.nz]
    exact finsum_congr fun q => congrArg _ (push_eq (fun _ _ h => hx.agrees (b.w_test h)) q)

/-- Sending is characterized by agreement on contributing edges and
the weak eigenlaw at destination. -/
theorem eq_send (hy : b.Weak t s.flip y) (eg : y.g = x.g.A)
    (e : ∀ p q, b.w x.g s p q ≠ 0 → x.f p = y.f q) :
    y = b.send t s x := by
  refine Signal.ext eg (funext fun r => mul_left_cancel₀ hy.nz ?_)
  rw [send_f hy.nz, hy.law, eg]
  exact finsum_congr fun q => congrArg _ (push_eq e q).symm

theorem Weak.send_send (hx : b.Weak t s x) :
    b.send t s.flip (b.send t s x) = x := by
  refine (eq_send (by simpa using hx) (by simp) ?_).symm
  intro q p hw
  rw [send_g, w_A] at hw
  exact (hx.agrees (b.w_test hw)).symm

theorem Weak.agrees_back (hx : b.Weak t s x) {p q} (h : b.test x.g.A p q) :
    (b.send t s x).f p = x.f q := by
  rw [hx.sent.agrees h, hx.send_send]

/-- Opposite paths across the hexagon agree, even for weak signals. -/
theorem Weak.hexagon (hx : b.Weak t plus x) :
    b.R (b.send t minus (b.R x)) = b.send t plus (b.L (b.send t plus x)) := by
  refine eq_send hx.right.sent.right x.g.hex ?_
  intro p q hw
  -- Complete the contributing edge pq (between destinations)
  -- with a port r at the starting gate.
  change b.w x.g.A.L plus p q ≠ 0 at hw
  obtain ⟨r, hr₁, hr₂⟩ := b.corner hw
  rw [Gate.R_L] at hr₁
  rw [← x.g.hex, Gate.L_R, Gate.R_L, Gate.A_A] at hr₂
  have e₁ := hx.agrees_back hr₁
  have e₂ := hx.right.agrees_back hr₂
  rw [R_rot] at e₂
  exact e₁.trans e₂.symm

end OAI.Geometry.PlaneColoring.Voices.Board
