module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Fork.AJ
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Fork.Trim
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects.ReversalSpecVisible
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic

/-!
# Through test from the actual tape crossing; joint separator
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Fork

open ArithmeticIntersections Arith TimeGroup Filter Topology
open scoped Ac

variable {B E : Base} {r : Reversal B.R E.R}

variable {L M : ℝ} {t : Tape B.P L}
  {i j j' : Box L} {f : Box M} {c w : ℝ}

theorem box_shift0 (i : Box L) : i.shift 0 = i := by
  apply Box.ext <;> simp

namespace Bridge

variable (br : Bridge r) (ht : AJ t)

local notation:max "C" => r.bundle (t.T w)
local notation:max "X" i:arg => r.cut (K t w i)

private theorem move (br : Bridge r) (ht : AJ t) (hw : 0 ≤ w) (i : Box L) :
    (sm E).IsCoreFamily C (fun z => X (i.shift z.1.toAdd)) :=
  (br.iff _ _).mpr (ht.move hw i)

include br ht

private theorem code (hw : 0 ≤ w) (i) : (sm E).Code C (X i) := by
  refine ⟨?_, (r.rational_cut _ _).mpr (ht.rat hw i)⟩
  rw [← box_shift0 i]
  exact (br.move ht hw i).core_one

private theorem act (hw : 0 ≤ w) (i z) :
    (sm E).act C z (X i) = X (i.shift z.1.toAdd) := by
  have m : (sm E).act C z (X (i.shift 0)) = X (i.shift z.1.toAdd) :=
    (br.right.action.eq_act (br.move ht hw i) z).symm
  rwa [box_shift0] at m

private theorem hit (hi : i.mass ≤ w) (hj : j.mass ≤ w) (le : j' ≤ j)
    {p b} (h : Cross p 1 i j 0 (b * deltaPrime p)) :
    E.P.spDepth p b C (X j') ≤ E.P.spDepth p b C (X i) := by
  have := br.left.places.spec (Set.mem_univ p)
  have := br.right.places.spec (Set.mem_univ p)
  have hw := i.mass_pos.le.trans hi
  have d : r.Reflects (B.P.place p) (E.P.place p) := br.dual.prime p
  have flip (z) := d.windowCut_sp_visible (B.P.spec p) (E.P.spec p)
    (add_zero 0) (add_neg_cancel (b * deltaPrime p)) (ht.rat hw z).visible
  unfold PrimePlaces.spDepth PrimePlaces.sp depthLo
  erw [← flip, ← flip, d.windowCut_le_windowCut]
  exact (ht.cross hi hj h).trans ((B.P.spec p).sp_mono _ _ _ (ht.anti hw le))

private theorem through (hi : i.mass ≤ w) (g : Gap i j c) (tr : Trim j' j)
    (hh : Heart i j j' f) :
    Through (A := C) (X j') (X i) f := by
  intro γ u b hb he
  have hw := i.mass_pos.le.trans hi
  unfold ReturnGerm.directed ReturnGerm.lim
  apply Tendsto.limUnder_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [γ.tendsto_time.eventually (strike g tr hh u γ.time hb he)] with q hq
  rw [br.act ht hw, br.act ht hw]
  have hi' : (i.shift (-q.1)).mass ≤ w := by simpa [Box.mass] using hi
  have hj : (j.shift (pTime q)).mass ≤ w := by
    simpa [Box.mass] using g.mass.le.trans hi
  have le := br.hit ht hi' hj hq.1 (hq.2 q.2.1 q.1 rfl)
  erw [PPoint.scaledGap, Place.Eval.gap, inf_eq_left.mpr le, sub_self, zero_div]

/-- Mixed tune test. For a large-gap pair of boxes on one AJ tape we can find another
large-gap pair on the opposite AJ tape with a clear separator. The directed containment
is exact; ε enters only for thin distance. -/
theorem duel (hi : i.mass ≤ w) (g : Gap i j c)
    {a : Tape E.P M} (ha : AJ a) (hm : 0 < M) {ε : ℝ} (he : 0 < ε) :
    ∃ f s : Box M, Gap f s c ∧ ∃ v, f.mass < v ∧ s.mass < v ∧
      ∃ Z, Separator («C» := C) (X i) (X j) (K a v f) (K a v s) ε Z := by
  obtain ⟨j',tr,d⟩ := trim j he
  have hw := i.mass_pos.le.trans hi
  have near : dist (X j) (X j') < ε := by
    have hj := g.mass.le.trans hi
    rw [r.isometry_cut.dist_eq, dist_eq_rdist, rdist_of_le (ht.anti hw tr.le)]
    linarith only [d, ht.rank hj, ht.rank (tr.mass.le.trans hj)]
  obtain ⟨U,hU,δ,hd,q⟩ := ha.pulse (br.code ht hw i).core (br.code ht hw j).core
    (br.code ht hw j') near
  obtain ⟨f,s,g',hh,thin⟩ := focus g tr hm hU hd
  exact ⟨f,s,g', q f s thin (br.through ht hi g tr hh)⟩

end Bridge

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Fork
