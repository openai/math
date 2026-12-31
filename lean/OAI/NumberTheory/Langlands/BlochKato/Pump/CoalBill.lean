module

public import OAI.NumberTheory.Langlands.BlochKato.Pump.Deck.Nozzle
public import OAI.NumberTheory.Langlands.BlochKato.Pump.Deck.Ledger
import Mathlib.Tactic.LinearCombination

/-!
# The single-band χ lower bound

One of the pressure ledger inequalities. At a collection of symmetric
cuts, used for activating the cells of a band, we lower bound the sum
of single-cell areas. By symmetry we may test at a common cut, then
spectral charges combine and are controlled by the energy budget.
This is used also at medium apertures, to control mixed defects in
reading contact lengths from *below*.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Pump

open Section Section.Fam

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {B : Surface G}
  {F : Fam B.D}

lemma slot_compact {d : B.D} (h : B.Slot d) : (B.age d).Compact := by
  cases h with
  | rel _ hs =>
    obtain ⟨_, _, _, a⟩ := hs
    simpa using a.compact isCompact_Icc.isBounded
  | axis => simp; exact .zero

namespace Band
variable (b : Band B)

lemma sum_deg (i) : ∑ c, B.D.deg (b.d c) i = B.D.deg b.D i := by simp [D]

lemma energy_nn : 0 ≤ b.energy := add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

namespace Good

open Analysis.Langlands

variable {b} (g : b.Good)
include g

lemma nn (c) : 0 ≤ b.d c := (g.slot c).nonneg

lemma compact (c) : (B.age (b.d c)).Compact := slot_compact (g.slot c)

lemma split : Split Finset.univ b.d :=
  ⟨fun c _ => g.nn c, fun _ _ _ _ h => g.apart h⟩

lemma nnD : 0 ≤ b.D := g.split.total

lemma le (c) : b.d c ≤ b.D := g.split.le_total (Finset.mem_univ _)

lemma compactD : (B.age b.D).Compact := by
  rw [D, map_sum]
  exact Finset.sum_induction _ Age.Compact (fun _ _ => Age.Compact.add) .zero (fun c _ => g.compact c)

lemma deg (c i) : 0 ≤ B.D.deg (b.d c) i := B.D.deg_nonneg (g.nn c) i

lemma degD (i) : 0 ≤ B.D.deg b.D i := B.D.deg_nonneg g.nnD i

lemma leak_nn : 0 ≤ b.leak := g.degD _

lemma expectation (f) :
    b.T * b.p.expect f = ∑ c, B.D.deg (b.d c) b.i * f c := by
  rw [FinLaw.expect_univ, Finset.mul_sum]
  simp only [g.law, mass, ← mul_assoc, mul_div_cancel₀ _ g.pos.ne']

lemma cost_sum_le :
    ∑ c, B.D.deg (b.d c) false * B.D.deg (b.d c) true ≤ b.T * b.leak := by
  have e : b.T * b.leak = B.D.deg b.D false * B.D.deg b.D true := by
    unfold T leak; cases b.i; rfl; exact mul_comm ..
  rw [e, ← b.sum_deg false, Finset.sum_mul]
  exact Finset.sum_le_sum fun c _ =>
    mul_le_mul_of_nonneg_left (B.D.deg_mono (g.le c) true) (g.deg c false)

end Good

lemma energy_norm : ‖B.cls b.D‖ ^ 2 ≤ b.energy :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end Band

namespace Deck

open scoped RealInnerProductSpace

variable {D : Deck F} {s : Scale} {b : Band B} {x : F.Generic}

def dues (D : Deck F) (b : Band B) (f : b.Cell → F.Generic) :=
  ∑ c, D.pay (D.cup (b.d c) (f c))

variable [F.Sound] [ChargeAPI]

lemma Valid.dues_ge (h : D.Valid) (g : b.Good) {f} (a : D.Coals s x f) :
    b.T * D.charge F.free (!b.i) x ≤
      D.dues b f + (b.energy + b.leak * s 2 + (s 2)^2) := by
  let V := D.vector F.free x
  have one (c) :
      D.charge F.free (!b.i) x * B.D.deg (b.d c) b.i ≤
        D.pay (D.cup (b.d c) (f c)) +
        (‖B.cls (b.d c)‖^2 + s 2 * B.D.deg (b.d c) (!b.i)
          + ⟪V, B.cls (b.d c)⟫) := by
    have e : D.pay (D.cup (b.d c) (f c)) = D.pay (D.cup (b.d c) x) := by
      rcases a.like c with rfl|⟨σ, _, eq⟩
      · rfl
      · rw [← eq, aut_pay_cup]
    have z : -‖B.cls (b.d c)‖^2 ≤ rk x * B.form (b.d c) := by
      have r : 0 ≤ 1 - rk x / 2 := by linarith [show rk x ≤ 1 from (rk_mono le_top).trans_eq F.basic.rk_top]
      unfold Surface.form
      linear_combination
        (mul_nonneg r (sq_nonneg ‖B.cls (b.d c)‖)) +
        (mul_nonneg (rk_nonneg x) (mul_nonneg (g.deg c false) (g.deg c true)))
    have z' := mul_le_mul_of_nonneg_right (abs_le.mp (a.root.charge b.i)).1 (g.deg c (!b.i))

    have p := h.credit_cup (g.nn c) a.root.regular
    unfold credit at p
    rw [e]
    unfold V
    cases eb : b.i <;> rw [eb] at z' <;>
      simp only [Bool.not_false, Bool.not_true] at z' ⊢ <;>
      linear_combination z + z' + p
  have v : ⟪V, B.cls b.D⟫ ≤ ‖B.cls b.D‖^2 + (s 2)^2 := by
    apply (real_inner_le_norm V (B.cls b.D)).trans
    linear_combination
      (mul_le_mul_of_nonneg_right (h.vector_bound a.root) (norm_nonneg (B.cls b.D))) +
      (sq_nonneg (s 2 - ‖B.cls b.D‖))
  rw [Band.T, mul_comm, ← b.sum_deg, Finset.mul_sum]
  apply (Finset.sum_le_sum (fun c _ => one c)).trans
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    b.sum_deg, ← inner_sum, ← map_sum, ← Band.D]
  rw [dues, Band.energy, Band.leak]
  linear_combination v

lemma Valid.dues_hot (h : D.Valid) {i} (g : b.Hot s i) {f} (a : D.Coals s x f) :
    b.T * D.charge F.free (!b.i) x ≤ D.dues b f + b.T * s (-4000) := by
  refine (h.dues_ge g.toGood a).trans (add_le_add le_rfl ?_)
  rw [← div_le_iff₀' g.pos, add_div, add_div]
  have e : s.Cap (-10000) (b.energy / b.T) :=
    ⟨div_nonneg b.energy_nn g.pos.le, (div_le_iff₀' g.pos).mpr g.energy⟩
  have l : s.Cap (-10000) b.leak := ⟨g.leak_nn, g.leak⟩
  exact ((e.add ((l.mul (s.cap 2)).div _ g.large)).add ((s.cap 2).sq.div _ g.large)).atMost _

lemma Valid.dues_reverse (h : D.Valid) (g : b.Good)
    {o : Band B} {w : Belt b o} (r : w.Reverse s) {f} (a : D.Coals s x f) :
    -(D.dues b f) ≤ s 110 := by
  have lo := h.dues_ge g a
  have t : s.Cap 100 b.T := ⟨g.pos.le, r.mass⟩
  have e : s.Cap 100 b.energy := ⟨b.energy_nn, r.energy⟩
  have l : s.Cap 100 b.leak := ⟨g.leak_nn, r.leak⟩
  have p := ((t.mul (s.cap 2)).add ((e.add (l.mul (s.cap 2))).add (s.cap 2).sq)).atMost 110
  linear_combination lo + (mul_le_mul_of_nonneg_left (abs_le.mp (a.root.charge (!b.i))).1 t.nonneg) + p

end Deck
end OAI.NumberTheory.Langlands.BlochKato.Pump
