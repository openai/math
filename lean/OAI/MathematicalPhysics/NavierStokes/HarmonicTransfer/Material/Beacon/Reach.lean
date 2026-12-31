module

public import OAI.Analysis.AsymptoticField.Vacuum
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Params
import OAI.Analysis.AsymptoticField.Offset
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.Material.Beacon

open Analysis.AsymptoticField Matrix Set Filter Topology
open scoped FastCol Matrix.Norms.Elementwise

variable [Scale]

/-! ## Tangential control -/

section
/-- Right invertibility up to rank one. -/
def Spans (P : AsymptoticMatrix3) (k : ℝ) : Prop :=
  ∃ Q : AsymptoticMatrix3, ‖Q‖ ≤ k ∧ ∃ u v, 1 - P * Q = vecMulVec u v

variable {G P : AsymptoticMatrix3}

/-- Missing-column recovery: exploit this even without smooth frames. -/
lemma rank_bound (g : VacuumStrain G) (D : AsymptoticMatrix3) (r : ∃ u v, G - D = vecMulVec u v) :
    ‖G‖ ≤ ‖D‖ := by
  obtain ⟨u, v, e⟩ := r
  have h := VacuumStrain.recovered g.symm g.trace u v
  rw [← e, sub_sub_cancel] at h
  exact h ▸ VacuumStrain.norm_recover D v

variable {k : ℝ}

/-- Recover from tangential data, paying for tangential right inverse. -/
lemma tangential (g : VacuumStrain G) (p : Spans P k) :
    ‖G‖ ≤ ‖G * P‖ * k := by
  obtain ⟨Q, q, u, v, e⟩ := p
  refine (rank_bound g (G * P * Q) ?_).trans ((norm_matMul_le ..).trans
    (mul_le_mul_of_nonneg_left q (norm_nonneg _)))
  have r := congrArg (G * ·) e
  rw [mul_sub, mul_one, ← mul_assoc, mul_vecMulVec] at r
  exact ⟨_, _, r⟩

/-- Recover a norm bound from another extension off the sheet. -/
lemma extension (g : VacuumStrain G) (p : Spans P k) {H}
    (e : G * P = H * P) : ‖G‖ ≤ ‖H‖ := by
  obtain ⟨Q, _, u, v, eq⟩ := p
  have r := congrArg ((G - H) * ·) eq
  rw [mul_sub, mul_one, ← mul_assoc, sub_mul, e, sub_self, zero_mul, sub_zero,
    mul_vecMulVec] at r
  exact rank_bound g H ⟨_, _, r⟩

/-- Jacobian of a graph chart (before rail change of coordinates). -/
def Graph (C : AsymptoticMatrix3) : Prop :=
  ∀ i, i ≠ 2 → ∀ j, C i j = (1 : AsymptoticMatrix3) i j

namespace Graph

variable {C : AsymptoticMatrix3}

lemma det (h : Graph C) : C.det = C 2 2 := by
  simp [det_fin_three, h 0 (by decide), h 1 (by decide)]

lemma dyad (h : Graph C) : ∃ u v, 1 - C = vecMulVec u v := by
  refine ⟨fun i => if i = 2 then 1 else 0, (1 - C) 2, ?_⟩
  ext i j
  rw [vecMulVec_apply]
  split
  · subst i; rw [one_mul]
  · rw [zero_mul, Matrix.sub_apply, h _ (by assumption), sub_self]

lemma spans (h : Graph C) {A : AsymptoticMatrix3} {k}
    (ha : A.det ≠ 0) (hk : ‖A⁻¹‖ ≤ k) :
    Spans (A * C) k := by
  obtain ⟨u, v, e⟩ := h.dyad
  have r := congrArg (fun M => A * M * A⁻¹) e
  rw [mul_sub, sub_mul, mul_one, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha),
    mul_vecMulVec, vecMulVec_mul] at r
  exact ⟨_, hk, _, _, r⟩

end Graph

end

/-! ## Bank continuation estimate -/

/-- Set height label. -/
@[expose] public def level (h : 𝓡) (x : AsymptoticVector3) : AsymptoticVector3 :=
  fun i => if i = 2 then h else x i

lemma level_last (h x) : level h x 2 = h := ite_eq_left rfl

public lemma level_self (x : AsymptoticVector3) : level (x 2) x = x := by
  ext i; by_cases e : i = 2
  · subst i; exact level_last ..
  · exact ite_eq_right e

/-- Replace height by graph value. -/
@[expose] public def roof (H : AsymptoticVector3 → 𝓡) (x : AsymptoticVector3) : AsymptoticVector3 :=
  level (H x) x

/-- Geometric setup for the continuation estimate. -/
public structure Inlet where
  edge : Set 𝓡
  top : 𝓡
  dom : Set AsymptoticVector3
  connected : edge.OrdConnected
  greatest : IsGreatest edge top
  thin {h} : h ∈ edge → ‖top - h‖ ≤ scalePowerNorm (-1e7)
  open_dom : IsOpen dom
  sub {x : AsymptoticVector3} : x 2 ∈ edge → x ∈ dom

@[expose] public section
structure Reach extends Inlet where
  Q : AsymptoticVector3 → AsymptoticVector3
  H : AsymptoticVector3 → 𝓡
  B : AsymptoticVector3 → AsymptoticVector3

namespace Reach

variable (r : Reach)
def P := r.Q ∘ roof r.H
def V := r.B ∘ r.P
def G := jacobianWithin univ r.B ∘ r.P

/-- Preparatory hypotheses. -/
structure Coarse : Prop where
  regH : RegularOn r.H r.dom
  regQ : Regular r.Q
  regB : Regular r.B
  det {x : AsymptoticVector3} : x 2 ∈ r.edge → ‖(jacobianWithin univ r.P x).det‖ ≤ scalePowerNorm 1e5
  detQ {x : AsymptoticVector3} : x 2 ∈ r.edge → 1 ≤ ‖(jacobianWithin univ r.Q (roof r.H x)).det‖
  jetQ {x : AsymptoticVector3} : x 2 ∈ r.edge →
    JetBound (Metric.closedBall 0 1) r.Q (roof r.H x) (scalePowerNorm 20)
  jetH {h} : h ∈ r.edge → ∀ x,
    JetBound (Metric.closedBall 0 (scalePowerNorm (-1e5))) (r.H ∘ level h) x (scalePowerNorm 1e5)
  jetV {h} : h ∈ r.edge → ∀ x,
    JetBound (Metric.closedBall 0 (scalePowerNorm (-1e5))) (r.V ∘ level h) x (scalePowerNorm 1e5)
  pure {x : AsymptoticVector3} : x 2 ∈ r.edge → VacuumStrain (r.G x)

/-- Quietness input at the bank, through a possibly different extension.
`m` is a time weight. -/
structure Top (m : ℝ) (E : AsymptoticVector3 → AsymptoticVector3) : Prop where
  low : 1 ≤ m
  high : m ≤ scalePowerNorm 1e5
  agrees (x : AsymptoticVector3) : x 2 = r.top → r.V x = E (r.P x)
  jet (x : AsymptoticVector3) : x 2 = r.top →
    JetBound (Metric.closedBall 0 (Real.exp (-0.21))) E (r.P x) (Real.exp (-0.22) / m)

end Reach
end

lemma roof_reg {H : AsymptoticVector3 → 𝓡} {S} (hf : RegularOn H S) : RegularOn (roof H) S := by
  refine RegularOn.pi (f := roof H) fun i => ?_
  simp only [roof, level]
  by_cases h : i = 2
  · simpa only [ite_eq_left h]
  · simp only [ite_eq_right h]
    exact RegularOn.id.apply _

lemma level_regular (h) : Regular (level h) :=
  roof_reg (H := fun _ => h) (RegularOn.const _)

lemma is_graph {C : AsymptoticVector3 → AsymptoticVector3} {x} (hf : DifferentiableAt 𝓡 C x)
    (hc : ∀ y i, i ≠ 2 → C y i = y i) :
    Graph (jacobianWithin univ C x) := by
  intro i hi j
  have eq : (fun y => C y i) = (fun (y : AsymptoticVector3) => id y i) :=
    funext fun y => hc y i hi
  have e := jacobianWithin_row hf i
  rw [eq, ← jacobianWithin_row differentiableAt_id, jacobianWithin_id] at e
  exact congrFun e j

lemma slice_mem {S : Set 𝓡} {h} (hh : h ∈ S) (x) : level h x 2 ∈ S :=
  (level_last h x).symm ▸ hh

abbrev W := Metric.closedBall (0 : AsymptoticVector3) (scalePowerNorm (-3e5))

namespace Inlet

variable {a : Inlet} {F : AsymptoticVector3 → AsymptoticVector3}

lemma flat_regular (hf : RegularOn F a.dom) {h} (hh : h ∈ a.edge) :
    Regular (F ∘ level h) :=
  hf.comp (level_regular h) fun _ _ => a.sub (slice_mem hh _)

/-- Fields controlled weakly even in height. -/
structure Thin (a : Inlet) (F : AsymptoticVector3 → AsymptoticVector3) : Prop where
  reg : RegularOn F a.dom
  slope {x : AsymptoticVector3} : x 2 ∈ a.edge →
    ‖(jacobianWithin univ F x).col 2‖ ≤ scalePowerNorm 8e5
  jet {h} : h ∈ a.edge → ∀ x, JetBound W (F ∘ level h) x (scalePowerNorm 1e5)

namespace Thin

variable {h : 𝓡}

lemma gap (hf : a.Thin F) (hh : h ∈ a.edge) (x) :
    ‖F (level h x) - F (level a.top x)‖ ≤ scalePowerNorm (-9e6) := by
  have seg t (ht : t ∈ uIcc 0 (a.top - h)) :
    (level h x + t • (asymptoticUnitVec 2 : AsymptoticVector3)) 2 ∈ a.edge := by
    rw [uIcc_of_le (sub_nonneg.mpr (a.greatest.2 hh))] at ht
    simp only [Pi.add_apply, Pi.smul_apply, level_last,
      asymptoticUnitVec, Pi.single_eq_same, smul_eq_mul,
      mul_one]
    exact a.connected.out hh a.greatest.1
      ⟨le_add_of_nonneg_right ht.1, le_sub_iff_add_le'.mp ht.2⟩
  have eq : level a.top x = level h x + (a.top - h) • asymptoticUnitVec 2 := by
    ext i
    by_cases hi : i = 2 <;> simp [asymptoticUnitVec, level, hi]
  rw [norm_sub_rev, eq]
  refine (hf.reg.ni.dc_dirDerivWithin hf.reg.diff (fun t ht => a.sub (seg t ht)) ?_).trans
    ((mul_le_mul_of_nonneg_right (a.thin hh) (show 0 ≤ scalePowerNorm 8e5 by tfast)).trans (by tfast))
  intro t ht
  rw [← jacobianWithin_col, jacobianWithin_of_mem_nhds (a.open_dom.mem_nhds (a.sub (seg t ht)))]
  exact hf.slope (seg t ht)

/-- Two nearly equal slices thus also have nearly equal tangential derivatives. -/
lemma gap_jac (hf : a.Thin F) (hh : h ∈ a.edge) (x) :
    ‖jacobianWithin univ (F ∘ level h) x - jacobianWithin univ
      (F ∘ level a.top) x‖ ≤ scalePowerNorm (-8e6) := by
  have ru := flat_regular hf.reg hh
  have ht := a.greatest.1
  have rv := flat_regular hf.reg ht
  have r : RegularOn ((F ∘ level h) - (F ∘ level a.top)) univ :=
    RegularOn.sub ru rv
  have thick : JetThick univ W := fun _ _ _ _ _ _ => trivial
  have j := r.interp isOpen_univ Subset.rfl thick.step
    (fun y _ => (hf.jet hh y).sub (hf.jet ht y)) (fun y _ => hf.gap hh y) x trivial
  rw [← jacobianWithin_sub (hf.jet hh x).reg.diff (hf.jet ht x).reg.diff]
  exact (j.cjac (Real.exp_pos _) Subset.rfl).norm.trans (by tfast)

end Thin
end Inlet

namespace Reach
namespace Coarse

variable {r : Reach} (d : r.Coarse)
include d

lemma regP : RegularOn r.P r.dom :=
  RegularOn.comp (g := r.Q) (f := roof r.H) d.regQ (roof_reg d.regH) (mapsTo_univ _ _)

lemma regV : RegularOn r.V r.dom :=
  RegularOn.comp (g := r.B) (f := r.P) d.regB d.regP (mapsTo_univ _ _)

variable {x : AsymptoticVector3}

lemma roofDiff (hx : x 2 ∈ r.edge) :
    DifferentiableAt 𝓡 (roof r.H) x :=
  ((roof_reg d.regH).regAt (r.open_dom.mem_nhds (r.sub hx))).diff

lemma jacQ (hx : x 2 ∈ r.edge) :
    ‖jacobianWithin univ r.Q (roof r.H x)‖ ≤ scalePowerNorm 20 :=
  ((d.jetQ hx).cjac one_pos Subset.rfl).norm.trans (by tfast)

lemma invQ (hx : x 2 ∈ r.edge) :
    ‖(jacobianWithin univ r.Q (roof r.H x))⁻¹‖ ≤ scalePowerNorm 40 :=
  (norm_inv_matrix_le _).trans ((mul_le_mul
    (inv_le_one_of_one_le₀ (d.detQ hx))
    (pow_le_pow_left₀ (norm_nonneg _) (d.jacQ hx) 2)
    (sq_nonneg _) zero_le_one).trans (by tfast))

/-- Use the density bound to control thickness in actual lab units. -/
lemma slopeP (hx : x 2 ∈ r.edge) :
    ‖(jacobianWithin univ r.P x).col 2‖ ≤ scalePowerNorm 2e5 := by
  let C := jacobianWithin univ (roof r.H) x
  have g : Graph C := is_graph (d.roofDiff hx) fun _ _ hi => ite_eq_right hi
  have eq : jacobianWithin univ r.P x = jacobianWithin univ r.Q (roof r.H x) * C :=
    jacobianWithin_comp (d.jetQ hx).reg.diff (d.roofDiff hx)
  have h := d.det hx
  rw [eq, det_mul, norm_mul, g.det] at h
  have b : ‖C.col 2‖ ≤ scalePowerNorm 1e5 := by
    refine (pi_norm_le_iff_of_nonneg (by tfast)).mpr fun i => ?_
    change ‖C i 2‖ ≤ _
    by_cases hi : i = 2
    · subst i
      exact (le_mul_of_one_le_left (norm_nonneg _) (d.detQ hx)).trans h
    · rw [g i hi, one_apply_ne hi, norm_zero]; tfast
  rw [eq]
  exact (norm_mulVec_le _ (C.col 2)).trans ((mul_le_mul (d.jacQ hx) b
    (norm_nonneg _) (by tfast)).trans (by tfast))

variable {h : 𝓡}

lemma roofJet (hh : h ∈ r.edge) (x) :
    CJetOffset W (roof r.H ∘ level h) x 1 := by
  have hi : CJetOffset W (fun y => y) x 1 :=
    (CJetOffset.id_closedBall x zero_le_one).mono_set
      (Metric.closedBall_subset_closedBall (by tfast))
  have hf : CJetOffset W (r.H ∘ level h) x 1 :=
    (d.jetH hh x).toOffset.narrow_ball (by tfast) (by tfast) (by tfast)
  unfold CJetOffset
  refine JetBound.pi (f := fun y => roof r.H (level h y) - roof r.H (level h x))
    zero_le_one fun i => ?_
  by_cases e : i = 2
  · simp only [Pi.sub_apply, roof, level, ite_eq_left e]
    exact hf.offset
  · simp only [Pi.sub_apply, roof, level, ite_eq_right e]
    exact hi.offset.apply i

lemma thinP : r.toInlet.Thin r.P where
  reg := d.regP
  slope hx := (d.slopeP hx).trans (by tfast)
  jet {h} hh x := ((d.jetQ (slice_mem hh x)).comp (f := roof r.H ∘ level h)
    ((d.roofJet hh x).toMap.mono (fun _ hv => mem_closedBall_zero_iff.mpr hv))).mono
    (by tfast)

/-- Our chart tangents suffice. -/
lemma spans (hh : h ∈ r.edge) (x) :
    Spans (jacobianWithin univ (r.P ∘ level h) x) (scalePowerNorm 40) := by
  have hx := slice_mem hh x
  have df := (d.roofJet hh x).reg.diff
  have g := is_graph df
    (fun y i hi => by simp only [Function.comp_apply, roof, level, ite_eq_right hi])
  change Spans (jacobianWithin univ (r.Q ∘ (roof r.H ∘ level h)) x) _
  rw [jacobianWithin_comp (f := roof r.H ∘ level h) (d.jetQ hx).reg.diff df]
  exact g.spans (norm_pos_iff.mp (one_pos.trans_le (d.detQ hx))) (d.invQ hx)

lemma diffB (y) : DifferentiableAt 𝓡 r.B y :=
  (RegularOn.regAt d.regB univ_mem).diff

lemma chain (hh : h ∈ r.edge) (x) :
    jacobianWithin univ (r.V ∘ level h) x =
      r.G (level h x) * jacobianWithin univ (r.P ∘ level h) x :=
  jacobianWithin_comp (d.diffB _) (d.thinP.jet hh x).reg.diff

lemma coarseG (hx : x 2 ∈ r.edge) : ‖r.G x‖ ≤ scalePowerNorm 6e5 := by
  rw [← level_self x]
  refine (tangential (d.pure (slice_mem hx x)) (d.spans hx x)).trans ?_
  rw [← d.chain hx x]
  exact (mul_le_mul_of_nonneg_right
    ((d.jetV hx x).cjac (Real.exp_pos _) Subset.rfl).norm (by tfast)).trans (by tfast)

lemma thinV : r.toInlet.Thin r.V where
  reg := d.regV
  slope {x} hx := by
    have eq : jacobianWithin univ r.V x = r.G x * jacobianWithin univ r.P x :=
      jacobianWithin_comp (d.diffB _) (d.regP.regAt (r.open_dom.mem_nhds (r.sub hx))).diff
    rw [eq]
    exact (norm_mulVec_le _ ((jacobianWithin univ r.P x).col 2)).trans ((mul_le_mul
      (d.coarseG hx) (d.slopeP hx) (norm_nonneg _) (by tfast)).trans (by tfast))
  jet hh x := (d.jetV hh x).mono_set (Metric.closedBall_subset_closedBall (by tfast))

open IsUltrametricDist

/-- Transfer the comparison of chart-horizontal derivatives to a comparison even of full
velocity gradients, by the same missing-column argument. -/
lemma strain_gap (hh : h ∈ r.edge) (x) :
    ‖r.G (level h x) - r.G (level r.top x)‖ ≤ scalePowerNorm (-7e6) := by
  have ht := r.greatest.1
  have u := slice_mem hh x
  have v := slice_mem ht x
  refine (tangential ((d.pure u).sub (d.pure v)) (d.spans hh x)).trans ?_
  refine (mul_le_mul_of_nonneg_right (c := scalePowerNorm (-7.4e6)) ?_ (by tfast)).trans (by tfast)
  rw [sub_mul, ← d.chain hh x, ← sub_add_sub_cancel _ (jacobianWithin univ (r.V ∘ level r.top) x) _]
  refine (norm_add_le_max ..).trans (max_le ((d.thinV.gap_jac hh x).trans (by tfast)) ?_)
  rw [d.chain ht x, norm_sub_rev, ← mul_sub]
  exact (norm_matMul_le ..).trans ((mul_le_mul
    (d.coarseG v) (d.thinP.gap_jac hh x) (norm_nonneg _) (by tfast)).trans (by tfast))

variable {m : ℝ} {E : AsymptoticVector3 → AsymptoticVector3} (top : r.Top m E)
include top

/-- Small even at top (transfer from extension). -/
lemma strain_top (x) :
    ‖r.G (level r.top x)‖ ≤ Real.exp (-0.01) / m := by
  have ht := r.greatest.1
  have j := top.jet _ (level_last r.top x)
  have e : r.V ∘ level r.top = E ∘ (r.P ∘ level r.top) :=
    funext fun _ => top.agrees _ (level_last ..)
  have eq := (d.chain ht x).symm
  rw [e, jacobianWithin_comp (f := r.P ∘ level r.top) j.reg.diff (d.thinP.jet ht x).reg.diff] at eq
  refine (extension (d.pure (slice_mem ht x)) (d.spans ht x) eq).trans
    ((j.cjac (Real.exp_pos _) Subset.rfl).norm.trans ?_)
  rw [div_right_comm]
  exact div_le_div_of_nonneg_right (by tfast) (zero_le_one.trans top.low)

/-- Continue quietness from the bank through the collar. -/
public theorem quiet (hx : x 2 ∈ r.edge) :
    ‖r.V x‖ ≤ Real.exp (-0.01) / m ∧ ‖r.G x‖ ≤ Real.exp (-0.01) / m := by
  have mp := one_pos.trans_le top.low
  have small : scalePowerNorm (-7e6) ≤ Real.exp (-0.01) / m :=
    (le_div_iff₀ mp).mpr ((mul_le_mul_of_nonneg_left top.high (by tfast)).trans (by tfast))
  rw [← level_self x]
  constructor
  · rw [← sub_add_cancel (r.V _) (r.V (level r.top x))]
    refine (norm_add_le_max ..).trans (max_le ((d.thinV.gap hx x).trans
      (le_trans (by tfast) small)) ?_)
    rw [top.agrees _ (level_last ..)]
    exact (top.jet _ (level_last ..)).norm.trans
      (div_le_div_of_nonneg_right (by tfast) mp.le)
  · rw [← sub_add_cancel (r.G _) (r.G (level r.top x))]
    exact (norm_add_le_max ..).trans
      (max_le ((d.strain_gap hx x).trans small) (d.strain_top top x))

end Coarse
end Reach

end HarmonicTransfer.Material.Beacon

end

end OAI.MathematicalPhysics.NavierStokes
