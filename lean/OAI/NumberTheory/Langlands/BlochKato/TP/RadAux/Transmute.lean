module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Budget.SensorPair
public import OAI.NumberTheory.Langlands.BlochKato.TP.Tri
import OAI.NumberTheory.Langlands.BlochKato.TP.RadAux.ScaleTri
import Mathlib.Algebra.Group.Subgroup.Order

/-!
# Sensor triangle transfer by scale matching
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace RadAux

variable {R U : Type} [CommRing R] [AddCommGroup U] [Lattice U] [Module ℝ U]
variable {B : Budget R U} {E : Point} [Module E.R R]
variable [B.toSpectrum.Resonates E]

private abbrev book (G : Type) [AddCommGroup G] (A : Subring B.Trunc) :=
  Color.part B.quiet A G

variable {H K : AddSubgroup R} {C D : Subring B.Trunc}
variable (G : Type) [AddCommGroup G]

private theorem page_inf (h : B.SensorPair E H C) (k : B.SensorPair E K D) :
    book G (C ⊓ D) = book G C ⊓ book G D := by
  rw [inf_eq_iInf]
  unfold book
  rw [Color.part_iInf]
  · rw [inf_eq_iInf]
    exact iInf_congr (by rintro (_|_) <;> rfl)
  · rintro (_|_)
    · exact k.quiet_le
    · exact h.quiet_le

variable [B.FiniteLength E]

variable {X Y : ℝ → AddSubgroup R} {A L T : ℝ → Subring B.Trunc}
variable (mx : Antitone X) (my : Antitone Y)
variable (hx : ∀ i, B.SensorPair E (X i) (A i))
variable (hy : ∀ i, B.SensorPair E (Y i) (L i))
variable (hz : ∀ i, B.SensorPair E (tri X Y i) (T i))

omit [B.FiniteLength E] in
include mx hx in
private theorem anti : Antitone (fun i => book G (A i)) :=
  fun i j h => (hx j).part_le (hx i) (mx h) G

include mx my hx hy hz in
private theorem over (t : ℝ) :
    tri (fun i => book G (A i)) (fun i => book G (L i)) t ≤ book G (T t) := by
  have meet := Budget.SensorPair.iInf (fun u : Set.Iio t => hz u)
  have le : (⨅ u : Set.Iio t, tri X Y u) ≤ tri X Y t :=
    le_tri_of_slack fun u h => iInf_le (fun v : Set.Iio t => tri X Y v) ⟨u,h⟩
  refine le_trans ?_ (meet.part_le (hz t) le G)
  rw [Color.part_iInf (fun u : Set.Iio t => (hz u).quiet_le)]
  refine le_iInf fun u => tri_le (anti G mx hx) (anti G my hy) (show u.val < t from u.prop) ?_
  intro i j hi hj eq
  rw [← page_inf G (hx i) (hy j)]
  exact ((hx i).inf (hy j)).part_le (hz u)
    (inf_le_tri mx my hi hj ((le_max_left _ _).trans eq.ge)) G

variable [Finite G] (hq : B.SensorPair E ⊥ B.quiet) (hs : B.Shimmers)
include hq hs

private theorem price (h : B.SensorPair E H C) :
    Label.factor G * E.dime H = E.dime (book G C) := by
  unfold book Point.dime
  rw [h.part_size_of_quiet hs hq, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Label.factor_nonneg G)]

include mx hx in
private theorem chain : Chain E (fun i => book G (A i)) where
  tidy i := (hx i).part_tidy_of_quiet hs hq G
  anti := anti G mx hx

include mx my hx hy hz

theorem transmute (t : ℝ) :
    Color.part B.quiet (T t) G =
      tri (fun i => Color.part B.quiet (A i) G) (fun i => Color.part B.quiet (L i) G) t := by
  have x : Chain E X := ⟨fun i => (hx i).tidy, mx⟩
  have y : Chain E Y := ⟨fun i => (hy i).tidy, my⟩
  have u := chain G mx hx hq hs
  have v := chain G my hy hq hs
  refine ((u.tri_tidy v t).eq_of_le ((hz t).part_tidy_of_quiet hs hq G)
    (over G mx my hx hy hz t) ?_).symm
  have cost (i j) : Label.factor G * E.dime (X i ⊓ Y j) =
      1 * E.dime (book G (A i) ⊓ book G (L j)) := by
    rw [one_mul, ← page_inf G (hx i) (hy j)]
    exact price G hq hs ((hx i).inf (hy j))
  have s := scale_tri (t := t) x y u v (Label.factor_nonneg G) zero_le_one cost
  rw [one_mul] at s
  exact ((price G hq hs (hz t)).symm.trans s).le

end RadAux
end OAI.NumberTheory.Langlands.BlochKato.TP
