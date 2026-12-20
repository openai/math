module
public import OAI.NumberTheory.BSD.C10.Twins.Profile
public import OAI.NumberTheory.BSD.C10.Project.CapFinite
import OAI.NumberTheory.BSD.C09.Quaternion.Basic

@[expose] public section
noncomputable section

set_option autoImplicit false

open Filter Topology Set OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage
open scoped Matrix Matrix.Norms.Frobenius Quaternion RealInnerProductSpace

namespace OAI.NumberTheory.BSD.C10.Carrier

variable {L M : Stage} [L.Tensor] [M.Tensor] [M.Full] {P : Carrier L M}

def Beam.F (B : P.Beam) (I : Idx) [Nonempty I] (E : L.Obj) (x : QCol I)
    (a : (P.cube I E).Cut) (t s : ℝ) : ℝ :=
  capCost len (B.W I E x) a t s

namespace Profile

/-- Within-cube vertical properties at arbitrary axes and coefficients. -/
structure Sound (π : P.Profile) : Prop where
  pressure (I : Idx) [Nonempty I] (E : L.Obj) (x : QCol I) :
    PressureOK len (π.W I E x)
  reg (I : Idx) [Nonempty I] (E : L.Obj) (a) :
    (π.D I E).reg a ↔ π.Visible I E a ∧ ∀ i : I,
      CapFinite len (π.W I E (QCol.e i)) a
  cap (I : Idx) [Nonempty I] (E : L.Obj) (x : QCol I) {a} (ha : (π.D I E).reg a) :
    Tendsto (fun u => π.F I E x a u u) atTop (𝓝 (-((π.D I E).d a).eval x))
  scale (I : Idx) [Nonempty I] (E : L.Obj) (x : QCol I) (t : ℝ)
      (p : Penalty (P.cube I E).Cut) (hp : ∀ a ∈ p, π.Visible I E a)
      {r : ℝ} (hr : 0 < r) :
    π.W I E (r • x) (r ^ 2 * t) (p.scale (r ^ 2)) = r ^ 2 * π.W I E x t p
  cont (I : Idx) [Nonempty I] (E : L.Obj)
      (p : Penalty (P.cube I E).Cut) (hp : ∀ a ∈ p, π.Visible I E a) :
    Continuous (fun z : QCol I × ℝ => π.W I E z.1 z.2 p)

namespace Sound

open QHerm

variable {π : P.Profile} (h : π.Sound)
  (I : Idx) [Nonempty I] (E : L.Obj)
  {a : (P.cube I E).Cut}

include h

theorem finite (x : QCol I) (ha : (π.D I E).reg a) :
    CapFinite len (π.W I E x) a :=
  CapFinite.of_tendsto (h.pressure I E x) (h.cap I E x ha)

theorem eval (x : QCol I) (ha : (π.D I E).reg a) :
    ((π.D I E).d a).eval x = -capSup len (π.W I E x) a := by
  rw [capSup_eq_of_tendsto (h.pressure I E x) (h.cap I E x ha), neg_neg]

theorem eval_le (x : QCol I) (ha : (π.D I E).reg a) {u : ℝ} (hu : 0 ≤ u) :
    ((π.D I E).d a).eval x ≤ -π.F I E x a u u := by
  rw [h.eval I E x ha]
  exact neg_le_neg ((h.finite I E x ha).le hu)

theorem nonpos (a : (P.cube I E).Cut) : (π.D I E).d a ≤ 0 := by
  by_cases ha : (π.D I E).reg a
  · intro x
    rw [eval_zero, h.eval I E x ha]
    exact neg_nonpos.mpr ((h.finite I E x ha).nonneg (h.pressure I E x))
  · rw [(π.D I E).d_eq_zero ha]

theorem d_top : (π.D I E).d ⊤ = 0 :=
  ext_eval fun x => by
    rw [h.eval I E x (π.D I E).reg_top, capSup_top (h.pressure I E x), neg_zero, eval_zero]

/-- Matrix closedness follows from a hypograph description using only finite caps. -/
theorem mem_hypograph (a : (P.cube I E).Cut) (Q : QHerm I) :
    (a, Q) ∈ (π.D I E).hypograph ↔
    π.Visible I E a ∧ ∀ x u, 0 ≤ u → Q.eval x ≤ -π.F I E x a u u := by
  constructor
  · rintro ⟨ha, hQ⟩
    exact ⟨π.visible ha, fun x _ hu => (hQ x).trans (h.eval_le I E x ha hu)⟩
  · rintro ⟨hv, hx⟩
    have ha := (h.reg I E a).mpr ⟨hv, fun i =>
      ⟨_, fun u hu => le_neg_of_le_neg (hx (QCol.e i) u hu)⟩⟩
    refine ⟨ha, fun x => ?_⟩
    change Q.eval x ≤ ((π.D I E).d a).eval x
    rw [h.eval I E x ha]
    exact le_neg_of_le_neg (capSup_le fun u hu => le_neg_of_le_neg (hx x u hu))

theorem closed : (π.D I E).Closed := by
  have eq : (π.D I E).hypograph = {z | π.Visible I E z.1} ∩
      ⋂ x : QCol I, ⋂ u, ⋂ (_ : 0 ≤ u), {z | z.2.eval x ≤ -π.F I E x z.1 u u} := by
    ext ⟨a, Q⟩
    simp only [mem_inter_iff, mem_iInter, mem_ofPred, h.mem_hypograph]
  rw [QDegree.Closed, eq]
  refine (isClosed_closure.preimage continuous_fst).inter ?_
  exact isClosed_iInter fun x => isClosed_iInter fun u => isClosed_iInter fun hu =>
    isClosed_le (by fun_prop)
      ((continuous_capCost (h.pressure I E x) hu).comp continuous_fst).neg

theorem usc {Z : QHerm I} (hZ : 0 ≤ Z) :
    UpperSemicontinuousOn (fun a => ⟪(π.D I E).d a, Z⟫) {a | (π.D I E).reg a} := by
  obtain ⟨x, rfl⟩ := exists_sum_rankOne hZ
  simp only [inner_sum, inner_rankOne]
  intro a ha c hc
  have hlim : Tendsto (fun u => ∑ i, -π.F I E (x i) a u u)
      atTop (𝓝 (∑ i, ((π.D I E).d a).eval (x i))) :=
    tendsto_finsetSum _ fun i _ => by simpa only [neg_neg] using (h.cap I E (x i) ha).neg
  obtain ⟨u, hu, huc⟩ := ((eventually_ge_atTop 0).and
      (hlim.eventually (gt_mem_nhds hc))).exists
  have hc : Continuous (fun b => ∑ i, -π.F I E (x i) b u u) :=
    continuous_finsetSum _ fun i _ => (continuous_capCost (h.pressure I E (x i)) hu).neg
  filter_upwards [self_mem_nhdsWithin,
      hc.continuousWithinAt.eventually (gt_mem_nhds huc)] with b hb hbc
  exact lt_of_le_of_lt (Finset.sum_le_sum fun i _ => h.eval_le I E (x i) hb hu) hbc

end Sound

end Profile
end OAI.NumberTheory.BSD.C10.Carrier
