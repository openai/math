module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RectanglesAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EC.CountableEC
import OAI.NumberTheory.Langlands.ArithmeticIntersections.RectMove
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BackCut

/-!
# Rectangle approximation

Kernel theory gives approximation of the section cut by rectangles
in core factors. By cheap translation we move such a presentation to
one with clear factors in a diagonal extension (`RectMove`). Here we
bring that presentation back by existential closure.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter Arith
open scoped Ac

variable [LimitsAPI] [DiagonalAPI]

section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {R : Arith} [Ambient R] {Λ : Cardinal} {P : PrimePlaces R} {s : Sample P G}
variable {A B : R.Bundle}

private theorem rect_return (ec : R.EC Λ)
    (hs : s.Action) (hA : A.Neutral) (hB : B.Neutral)
    {Z : (A.tensor B).Cut} (hZ : (A.tensor B).Clear Z)
    {ι : Type} [Finite ι] {a : ι → A.Cut} {b : ι → B.Cut}
    (ha : ∀ j, s.Core A (a j)) (hb : ∀ j, s.Core B (b j)) :
    ∃ (a' : ι → A.Cut) (b' : ι → B.Cut),
      (∀ j, A.Clear (a' j)) ∧ (∀ j, B.Clear (b' j)) ∧
      dist Z (⨅ j, (a' j).boxPlus (b' j)) = dist Z (⨅ j, (a j).boxPlus (b j)) := by
  obtain ⟨T, L, i, l, m, d, F, hT, -⟩ := ec.exists_loop UFrame.omega
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) UFrame.omega.f atTop :=
    tendsto_natCast_atTop_atTop.mono_left UFrame.omega_le_atTop
  obtain ⟨x, y, hx, hy, he⟩ := d.rect_move ht hs hA hB hZ ha hb
  let C := A.tensor B
  obtain ⟨r, ca, cb, sub, dd, box, inf⟩ := ((F.backCut_clear A).and
    ((F.backCut_clear B).and ((F.backCut_sub C Z).and ((F.backCut_dist C).and
    ((F.backCut_boxPlus A B).and (ReturnFilter.backCut_iInf.{1} F C)))))).exists
  refine ⟨_, _, fun j => (ca _).mpr (hx j), fun j => (cb _).mpr (hy j), ?_⟩
  let u := m.gT.mul A.gen B.gen
  have hu : u.hom.push (⨅ j, (x j).boxPlus (y j)) =
      ⨅ j, u.hom.push ((x j).boxPlus (y j)) :=
    u.sub.map_iInf _
  erw [← dd, sub, hu, inf] at he
  simpa only [u, C, box] using he

end

theorem rectanglesAPI [KernelAPI] : RectanglesAPI where
  approx {G} _ _ _ _ _ _ _ _ {R} _ {_} ec {_ s _ k} hk {w} hw {A X} hx {ε} hε := by
    have laws := hk.sectionLaws
    obtain ⟨_, _, h⟩ := laws.approx hw hx (ε/2) (half_pos hε)
    obtain ⟨c, -, -, hc⟩ := h _ univ_mem
    let a (i : c.I) := s.act A (c.z i) X
    let b (i : c.I) := k.ker w ((c.p i).right (c.z i))
    obtain ⟨x, y, h1, h2, he⟩ := rect_return ec hk.sample.action hx.neutral
      (laws.core_ker hw 0).neutral (laws.clear_sections hw hx) (a := a) (b := b)
      (fun _ => hx.act_core _) (fun _ => laws.core_ker hw _)
    refine ⟨_, inferInstance, x, y, h1, h2, ?_⟩
    rw [← dist_eq_rdist, he, dist_eq_rdist]
    exact hc.trans_lt (half_lt_self hε)

end OAI.NumberTheory.Langlands.ArithmeticIntersections
