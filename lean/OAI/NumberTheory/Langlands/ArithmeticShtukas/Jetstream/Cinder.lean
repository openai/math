module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Thrust
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Porch
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.DialLamp
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Context

/-! Ballast from roasting. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream

open LatticeModifications PIT Supply Filter
open scoped Ac Topology

section
variable {B : Bench} (p : Lamp B)


lemma ballast_gap {X : p.C} (S : Sb X) (n) :
    Arena.ballast p S n = p.factor * gap (p.film.foot X n) S := by
  rw [gap_eq_bill]
  rfl

lemma ballast_arr {X Y : p.C} (e : IsoA X Y) (S : Sb X) (n) :
    Arena.ballast p (e.hom.push S) n ≤ Arena.ballast p S n := by
  have t : e.hom.push (p.film.foot X n) = p.film.foot Y n := by
    erw [Film.foot,← Mor.range_seq,← p.film.force_natural e.hom n,Mor.range_seq,e.hom_epic.range,Mor.push_top]
  rw [ballast_gap, ballast_gap, ← t]
  exact mul_le_mul_of_nonneg_left (e.hom.gap_push ..) p.pos.le

lemma ballast_anti {X : p.C} (S : Sb X) :
    Antitone (Arena.ballast p S) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [ballast_gap, ballast_gap]
  refine mul_le_mul_of_nonneg_left (gap_mono_left ?_ _) p.pos.le
  rw [Film.foot,Film.force,Mor.range_seq]
  rw [Film.foot, ← Mor.push_top (p.film.force X n)]
  exact Mor.push_mono _ le_top

end

variable {I : Type} {M : Machine I} {s : Station I}
variable {p : Lamps M}

theorem cinder (P : Plate p)
    (t : ∀ i, Atom (M.N i) Grade)
    {x} {A : I → Tokens} {m : I → Marker}
    (mark : Mark s x A m) (op : s.Open A)
    (dg : ∀ᶠ i in s.U.f, deg (A i) = (t i).g)
    (au : Auth s A (fun i => Office.file M i (A i)))
    (g : ∀ᶠ i in s.U.f, (p i).Good)
    (roast : P.Roast s x)
    (bound : Tendsto (fun i => (M.bench i).rank (t i).aux) s.U.f (𝓝 1)) :
    ∀ᶠ n in atTop,
      Tendsto (fun i => Arena.ballast (p i)
        (P.atom i (t i) (Office.file M i (word (t i)))) n / s.unit m i)
        s.U.f (𝓝 0) := by
  obtain ⟨N,d⟩ := roast
  have b := bound.mul (d _ _ mark op.spare _ au)
  rw [mul_zero] at b
  filter_upwards [eventually_ge_atTop N] with n hn
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds b
    (.of_forall fun i => div_nonneg (Arena.ballast_nonneg ..) (s.unit_pos m i).le) ?_
  filter_upwards [g,dg] with i gi di
  rw [← mul_div_assoc, ← gi.crack_wr]
  refine div_le_div_of_nonneg_right ((ballast_anti _ _ hn).trans ?_) (s.unit_pos m i).le
  let c : Posture (t i) (deg (A i)) (t i).aux := ⟨di,.refl _⟩
  rw [word_of c.deg, P.atom_posture gi.bright c]
  exact ballast_arr _ ((p i).eval.iso (c.iso _)) _ _

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream
