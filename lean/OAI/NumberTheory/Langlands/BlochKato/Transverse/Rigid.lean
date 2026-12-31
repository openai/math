module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Etch
import OAI.NumberTheory.Langlands.BlochKato.Sideways

/-! Zero-defect rigidity, phase version. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse
open Section Fam Model _root_.MeasureTheory Filter _root_.Topology
open scoped ENNReal RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}
  {m : Mesh} {n : ℕ}


variable {M : F.Model} {C : FlagChain F.Generic n} {R : Radar F}
  [F.Sound] [BasicAPI] [AxisAPI] [RRAPI]

omit [BasicAPI] [AxisAPI] in
private theorem flats (hm : M.Admissible) (hc : RegularFlag C) (hz : surplus M C = 0)
    (i) : Stamp (M.sect (C.lo i) (C.hi i)) (M.sect ⊥ (C.hi i) ⊔ F.rep (C.lo i)) 0 0 0 := by
  let d j := M.euler ⊥ (C.lo j) + M.euler (C.lo j) (C.hi j) - M.euler ⊥ (C.hi j)
  have w j := stamp_link hm.finite (F.rr.regular_bot.cell (hc.1 _) bot_le) (link hc.1 j)
  refine (w i).cast rfl rfl ((w i).nonneg.antisymm' ?_)
  refine (Finset.single_le_sum (f := d) (fun j _ => (w j).nonneg) (Finset.mem_univ i)).trans_eq ?_
  have bot : M.euler ⊥ ⊥ = 0 := by
    simp [euler, chiOn, resid, hilb, poly, polar, chargesOn]
  rw [← hz]
  change _ = (∑ j, M.euler (C.lo j) (C.hi j)) - M.euler ⊥ ⊤
  have e := C.sum_sub (M.euler ⊥)
  rw [bot,sub_zero] at e
  rw [← e,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun _ _ => ?_
  unfold d; ring

theorem rigidity (jet : R.JetLaws) (hm : M.Admissible) : Rigidity R M := by
  intro n C hc hz p hp
  have flat := flats hm hc hz
  have van i : ∀ᵐ z ∂legMeasure G p, ding (R.j p z) M (C.lo i) (C.hi i) = 0 := by
    refine (lintegral_eq_zero_iff' (jet.meas hp _ _)).mp
      (le_zero_iff.mp ((jet.cost_p hp _ _).trans_eq ?_))
    rw [(flat i).cost jet,ENNReal.ofReal_zero]
  filter_upwards [eventually_all.mpr van] with z vz
  intro V h
  refine Aligned.sharp (m := 1)
    ⟨?_,?_,fun i _ _ => ((jet.inv_j hp z).cut ..).trans (vz i)⟩ h
  · simpa only [mul_one] using fun j => (jet.film_tip hp z hm (hc.1 j))
  · intro i; rw [mul_one]
    exact (jet.film hp z hm (link hc.1 i))
