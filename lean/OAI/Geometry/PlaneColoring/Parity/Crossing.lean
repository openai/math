module

public import OAI.Geometry.PlaneColoring.Parity.Centers
import OAI.Geometry.PlaneColoring.Parity.Shots
import OAI.Geometry.PlaneColoring.Cover.WordsResidual

/-!
# The crossing pattern in Case X

An exit and an entry of the crossing pattern give the boundary phases for the test.
If the phases are distinct and the samples differ at some position, a third phase
between them can witness an exit there.
-/

public section

namespace OAI.Geometry.PlaneColoring.Parity
open Words Set

variable {H : Cover} {x : ℂ} {p q : Shot} {a b : ℝ} {u v : Word}

/-- Insert the third phase. -/
private lemma middle_shot (hp : Valid H x p) (hq : Valid H x q) (h : p.α < q.α) :
    ∃ m, Valid H x m ∧ p.α < m.α ∧ m.α < q.α ∧ Switch H x p m q := by
  by_cases he : p.w true 3 = q.w false 3
  · obtain ⟨θ,h₁,h₂⟩ := exists_between h
    obtain ⟨m,hm,rfl⟩ := exists_shot H x θ
    exact ⟨m,hm,h₁,h₂,fun hn => (hn he).elim⟩
  · obtain ⟨m,hm,h₁,h₂,hs⟩ :=
      exit_shot (fun w => p.w true 3 = w 3) h (hp true) (hq false) rfl he
    exact ⟨m,hm,h₁,h₂,fun _ => hs⟩

private lemma cross_three : Cross (rho 3 u) ↔ Cross u := by
  exact ⟨fun h => ⟨h.2.1,h.1,h.2.2.2,h.2.2.1⟩,fun h => ⟨h.2.1,h.1,h.2.2.2,h.2.2.1⟩⟩

private lemma shift_three : ShiftCross (rho 3 u) ↔ ShiftCross u := by
  exact ⟨fun h => ⟨h.2.1,h.1,h.2.2.2,h.2.2.1⟩,fun h => ⟨h.2.1,h.1,h.2.2.2,h.2.2.1⟩⟩

namespace Tests

variable (T : Tests) [H.Good] (hx : Five H x) (hs : Shape H x 0 1 2 3 4)
include T hx hs

-- Normalized crossings are impossible by the tests.
private lemma no_crossing
    (h : a ≤ b) (gap : b < a + 1)
    (l : ∀ w ∈ (H.plot x).cl a false, Cross w)
    (hu : u ∈ (H.plot x).cl a true) (n : ¬ Cross u)
    (r : ∀ w ∈ (H.plot x).cl b true, ShiftCross w)
    (hv : v ∈ (H.plot x).cl b false) (m : ¬ ShiftCross v)
    (rot : 5 ∈ u 3 → 5 ∈ u 0) : False := by
  rcases eq_or_lt_of_le h with rfl|lt
  · exact T.single hx hs (valid_shot hv hu) ⟨l,n,r,m,rot⟩
  · obtain ⟨_,hu'⟩ := (H.plot x).nonempty_cl a false
    obtain ⟨_,hv'⟩ := (H.plot x).nonempty_cl b true
    have hp := valid_shot hu' hu
    have hq := valid_shot hv hv'
    obtain ⟨_,hm,h₁,h₂,h₃⟩ := middle_shot hp hq lt
    exact T.triple hx hs hp hm hq h₁ h₂ gap ⟨l,n,r,m,rot⟩ h₃

-- A crossing would come from any occurrence.
private lemma no_cross {θ : ℝ} (hw : H.plot x θ u) : ¬ Cross u := by
  intro hc
  have hw' := (H.plot_add_one ..).mpr hw
  have hc' : ShiftCross (rho 1 u) := hc
  have disj (y : ℝ) (w : Word) (hw : H.plot x y w) (h : Cross w) : ¬ ShiftCross w := by
    intro s
    exact Finset.disjoint_left.mp (Cover.plot_adjacent hw 5) s.1 h.1

  obtain ⟨a,b,ha,h,hb,⟨l,l'⟩,r,r'⟩ :=
    (H.plot x).twin {w | Cross w} {w | ShiftCross w}
      (show θ < θ + 1 by linarith)
      ((H.plot x).mem_cl hw true) ((H.plot x).mem_cl hw' false) hc hc' disj
  obtain ⟨v,hv,n⟩ := not_subset.mp l'
  obtain ⟨w,hw,m⟩ := not_subset.mp r'
  by_cases rot : 5 ∈ v 3 → 5 ∈ v 0
  · exact T.no_crossing hx hs h (by linarith) (fun _ h => l h) hv n
      (fun _ h => r h) hw m rot
  -- If needed, rotate by three
  push Not at rot
  refine T.no_crossing hx hs ?_ ?_ ?_
    ((H.cl_add_hex _ _ _ 3 _).mpr hv) (mt cross_three.mp n) ?_
    ((H.cl_add_hex _ _ _ 3 _).mpr hw) (mt shift_three.mp m)
    (fun _ => rot.1)
  · gcongr
  · linarith
  · intro z
    obtain ⟨z,rfl⟩ := (rho 3).surjective z
    rw [Cover.cl_add_hex, cross_three]
    exact fun hz => l hz
  · intro z
    obtain ⟨z,rfl⟩ := (rho 3).surjective z
    rw [Cover.cl_add_hex, shift_three]
    exact fun hz => r hz

/-- Hence all words are in Case U. -/
lemma striped : AllStriped H x := by
  intro θ w hw
  by_contra! h
  refine T.parse hx hs (valid_plot hw) ⟨h,fun k => ?_,fun k => ?_⟩
  · exact T.no_cross hx hs ((H.plot_add_hex _ _ _ k).mpr hw)
  · exact T.no_cross hx.reflect hs.reflect
      ((H.plot_reflect ..).mpr ((H.plot_add_hex _ _ _ k).mpr hw))

end Tests
end OAI.Geometry.PlaneColoring.Parity
