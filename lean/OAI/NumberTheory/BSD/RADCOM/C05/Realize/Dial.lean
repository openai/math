module
public import OAI.NumberTheory.BSD.RADCOM.C05.Realize.FocusSpec
public import OAI.NumberTheory.BSD.RADCOM.C05.Sat.Service
public import OAI.NumberTheory.BSD.RADCOM.Region.Theory
import OAI.NumberTheory.BSD.RADCOM.C05.Grid.ShapeCap

/-!
# Tangents and compatible dials

A coordinate curve has a real unit tangent single-kind (project to
the tangent to find one); its capacity function in all widths is
read there. Choose a coordinate with nonzero component in a tangent,
a criterion independent of tangent and compatible with curve
refinements and adjoining points. Taking corresponding elementary
ray defines a `Dial` as required for saturation.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Realize

variable {k : Kinds} {r s : Finset ℕ} {F G : Face} {x : QCol ℕ} {c : Bool}

/-- A dial suitable for saturation. -/
def Transverse (d : Sat.Dial k) : Prop :=
  ∀ ⦃r F c x⦄, Tangent k r F c x → 0 < (d.v r F).sq.quad x

open HMat
open scoped Classical

lemma norm_quad (hx : x.Rows r) :
    (k.coord r).I.quad x = ‖x‖ ^ 2 := by
  rw [quad, Kinds.I_coord, mat_diagId, QMat.mul_assoc, hx.diagId_mul, QMat.tr_adj_mul_self]

lemma Tangent.pos (h : Tangent k r F c x) : 0 < (k.coord r).I.quad x :=
  h.unit.symm ▸ one_pos

lemma Tangent.ne_zero (h : Tangent k r F c x) : x ≠ 0 :=
  fun e => by simpa [e] using h.pos

variable [RegionTheory]

lemma tangent_exists (hf : (k.coord r).Curve F) :
    ∃ c x, Tangent k r F c x := by
  let I := (k.coord r).I
  let P := I.tproj F.cost
  have hc := hf.face.isCost
  have hP : P ≠ 0 := by
    obtain ⟨x,hx,hq,hs⟩ := hc.exists_curve_col hf.rank
    intro e
    have m : P * x = x := tproj_mul hs hx
    rw [e, QMat.zero_mul] at m
    simp [← m] at hq
  obtain ⟨i,j,hij⟩ : ∃ i j, P i j ≠ 0 :=
    not_forall.mp (show ¬ ∀ i, ∀ j, P i j = 0 from fun h => hP (QMat.ext h)) |>.imp
      fun _ h => not_forall.mp h
  let y := P * QMat.unitCol j
  have hy : y ≠ 0 := fun e => hij (by
    unfold y at e
    rw [← QMat.mul_unitCol_apply P j i (), e]
    rfl)
  have hr := (hc.tproj_colLE.rows (QMat.rows_diagId _)).mul (QMat.unitCol j)
  have hg : P.Graded (fun _ => qReal) k k :=
    Graded.tproj ((k.coord r).valid_self true).width hf.face.valid_cost.real.width
  have pin : k.Pin r (k j) (‖y‖⁻¹ • y) :=
    ⟨hr.smul _, (hg.mul (QMat.Graded.unitCol j)).smul_of_mem (fun _ => coe_mem_qReal _)⟩
  refine ⟨_, _, hf, pin, ?_, ?_⟩
  · dsimp only [y,P,I]
    rw [QMat.mul_smul, ← QMat.mul_assoc, hc.tproj_tangent, QMat.zero_mul, smul_zero]
  rw [norm_quad pin.rows, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy), one_pow]

omit [RegionTheory] in
lemma Tangent.support (h : Tangent k r F c x) : x.ColLE (k.coord r).I.mat := by
  exact QMat.colLE_diagId.mpr h.pin.rows

lemma Tangent.cap (h : Tangent k r F c x) (A) :
    (k.coord r).cap F A = (k.coord r).cap F (k.coord r).I * max (A.quad x) 0 := by
  have z := h.curve.face.isCost.capacity_curve_supported h.curve.rank A h.ker h.pos h.support
  rw [h.unit, div_one] at z
  exact z

theorem focusSpec : FocusSpec where
  node hf := hf.cases.imp_right tangent_exists
  point hf _ := hf.cap_const ..
  cap hx _ _ := hx.cap _

omit [RegionTheory] in
lemma Tangent.of_refines (h : Tangent k r G c x) (hf : (k.coord r).Curve F)
    (le : G.Refines F) : Tangent k r F c x :=
  ⟨hf, h.pin, (hf.face.refines_rowLE h.curve.face le).mul_eq_zero h.ker, h.unit⟩

omit [RegionTheory] in
lemma Tangent.union (h : Tangent k r F c x) (hg : (k.coord s).Point G)
    (hd : Disjoint r s) : Tangent k (r ∪ s) (F ∪ G) c x := by
  have hr := h.pin.rows.mono (Finset.subset_union_left (s₂ := s))
  have ha := k.apart_coord hd
  refine ⟨?_, ⟨hr,h.pin.graded⟩, ?_, ?_⟩
  · rw [k.coord_union hd]
    exact ha.curve_left h.curve hg
  · rw [ha.cost_union h.curve.face hg.face, mat_add, QMat.add_mul, h.ker, zero_add]
    exact QMat.mul_eq_zero_of_disjoint_support hg.face.valid_cost.coord.on.2 h.pin.rows hd.symm
  rw [norm_quad hr, ← norm_quad (k := k) h.pin.rows, h.unit]

private def eligible (k : Kinds) (r : Finset ℕ) (F : Face) (i : ℕ) : Prop :=
  0 < (k.coord r).cap F (QMat.unitRow i).sq

private lemma criterion (h : Tangent k r F c x) :
    eligible k r F = fun i => 0 < (QMat.unitRow i).sq.quad x := by
  funext i
  apply propext
  rw [eligible, h.cap, mul_pos_iff_of_pos_left h.curve.face.cap_self_pos, lt_max_iff,
    or_iff_left (lt_irrefl _)]

private lemma criterion' (h : Tangent k r F c x) (i : ℕ) :
    eligible k r F i ↔ x i () ≠ 0 := by
  rw [criterion h]
  dsimp only
  rw [QMat.sq_quad, sq_pos_iff, norm_ne_zero_iff]
  apply not_congr
  constructor
  · intro he
    rw [← QMat.unitRow_mul_apply i x (), he]
    rfl
  · intro he
    exact QMat.ext (fun _ _ => (QMat.unitRow_mul_apply ..).trans he)

private lemma pick (h : Tangent k r F c x) :
    eligible k r F (Classical.epsilon (eligible k r F)) := by
  apply Classical.epsilon_spec
  by_contra! hn
  exact h.ne_zero (QMat.ext fun i _ => not_not.mp ((criterion' h i).not.mp (hn i)))

/-- There is a dial always increasing the curve width. -/
theorem dial_exists (k : Kinds) : ∃ d : Sat.Dial k, Transverse d := by
  let v := fun r F => QMat.unitRow (Classical.epsilon (eligible k r F))
  refine ⟨⟨v, ?_, ?_, ?_⟩, ?_⟩
  · intro r F hf
    obtain ⟨c,x,h⟩ := tangent_exists hf
    exact (Kinds.RayOn.unitRow (h.pin.rows ((criterion' h _).mp (pick h)))).coord
  · intro r F G hf hg le
    obtain ⟨c,x,h⟩ := tangent_exists hg
    dsimp only [v]
    rw [criterion h, criterion (h.of_refines hf le)]
  · intro r s F G hd hf hg
    obtain ⟨c,x,h⟩ := tangent_exists hf
    dsimp only [v]
    rw [criterion (h.union hg hd), criterion h]
  · intro r F c x h
    exact Eq.mp (congrFun (criterion h) _) (pick h)

end OAI.NumberTheory.BSD.RADCOM.C05.Realize
