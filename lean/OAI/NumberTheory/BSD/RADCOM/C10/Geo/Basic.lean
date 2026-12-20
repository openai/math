module

public import OAI.NumberTheory.BSD.RADCOM.C10.Geo.Defs
public import OAI.NumberTheory.BSD.RADCOM.HMat.Analysis
import OAI.NumberTheory.BSD.RADCOM.HMat.Positive

/-!
# Basic geometry operations

Variation, positive shifts of covariance, and changing the probe basis.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Geo

open Filter Topology

variable {Ω : Samples} {D C : Type} {a : D → C} (G : Geo Ω a) {Z : HMat D}

private theorem legal_of_le {I : Type} [Finite I] {P : Pins I} {X Y : HMat I}
    (h : P.Legal X) (e : X ≤ Y) : P.Legal Y := by
  obtain ⟨A, hA, hpos⟩ := h.above
  exact ⟨h.base_pos, A, hA, hpos.of_le (sub_le_sub e le_rfl)⟩

@[simp] theorem base_zero : G.base 0 = G.X := by simp [base]

theorem base_mono : Monotone G.base :=
  fun _ _ h => add_le_add le_rfl (HMat.push_mono G.B h)

theorem cov_mono (ω : Ω) : Monotone (fun Z => G.cov Z ω) :=
  fun _ _ h => add_le_add (G.base_mono h) le_rfl

theorem zero_mem_dom : 0 ∈ G.dom := by
  change G.P.Legal _
  rw [base_zero]; exact G.legal

theorem mem_dom_of_le {Z Z' : HMat D} (h : Z ∈ G.dom) (e : Z ≤ Z') :
    Z' ∈ G.dom :=
  legal_of_le h (G.base_mono e)

theorem mem_dom (h : 0 ≤ Z) : Z ∈ G.dom := G.mem_dom_of_le G.zero_mem_dom h

theorem smul_one_mem_dom [Finite D] {z : ℝ} (hz : 0 ≤ z) :
    z • (1 : HMat D) ∈ G.dom :=
  G.mem_dom (smul_nonneg hz HMat.posDef_one.nonneg)

theorem cov_legal (h : Z ∈ G.dom) (ω : Ω) : G.P.Legal (G.cov Z ω) :=
  legal_of_le h (le_add_of_nonneg_right (G.noise_nonneg ω))

theorem base_lipschitz : ∃ K, LipschitzWith K G.base :=
  ⟨_, (isometry_add_left G.X).lipschitzWith.comp (HMat.pushL G.B).lipschitzWith⟩

theorem continuous_base : Continuous G.base :=
  G.base_lipschitz.choose_spec.continuous

theorem isOpen_dom : IsOpen G.dom := by
  refine isOpen_iff_forall_mem_open.mpr fun Z h => ?_
  change G.P.Legal _ at h
  obtain ⟨A, hA, hpos⟩ := h.above
  refine ⟨(fun Z => G.base Z - A) ⁻¹' {M | M.PosDef}, fun Z' hz => ?_,
    HMat.isOpen_posDef.preimage (G.continuous_base.sub continuous_const), hpos⟩
  exact ⟨h.base_pos, A, hA, hz⟩

theorem continuous_noise : Continuous G.noise :=
  HMat.continuous_iff_apply.mpr G.noise_cont

theorem continuous_cov : Continuous (fun p : HMat D × Ω => G.cov p.1 p.2) :=
  (G.continuous_base.comp continuous_fst).add (G.continuous_noise.comp continuous_snd)

theorem continuous_cov_right (Z : HMat D) : Continuous (G.cov Z) :=
  continuous_const.add G.continuous_noise

section

variable {G} {H : Geo Ω a} (e : Ext G H)

theorem Ext.base_eq (Z : HMat D) : (H.base Z).select e.pe.anc = G.base Z := by
  rw [base, base, HMat.add_select, e.X_eq, HMat.select, ← HMat.push_mul, e.B_eq]

theorem Ext.cov_eq (Z : HMat D) (ω : Ω) :
    (H.cov Z ω).select e.pe.anc = G.cov Z ω := by
  rw [cov, cov, HMat.add_select, e.noise_eq, e.base_eq,
    HMat.select, ← HMat.push_adj, ← HMat.push_mul,
    QMat.select_mul_adj e.pe.anc.injective, HMat.push_one]

end

section Shift

variable [Finite D]

/-- Shift center by a nonnegative scalar probe parameter. -/
@[instance_reducible] def shift (z : ℝ) (hz : 0 ≤ z) : Geo Ω a where
  __ := G
  X := G.base (z • 1)
  legal := G.smul_one_mem_dom hz
  X_color := by
    rw [base, HMat.mat_add, HMat.mat_push, HMat.mat_smul, HMat.mat_one]
    have h : (z • (1 : QMat D D)).Colored a a :=
      QMat.Graded.one.smul_of_mem (fun _ => trivial)
    exact G.X_color.add ((G.B_color.mul h).mul G.B_color.adj)

variable (z : ℝ) (hz : 0 ≤ z)

theorem shift_base (Z : HMat D) : (G.shift z hz).base Z = G.base (z • 1 + Z) := by
  change G.X + (z • 1 : HMat D).push G.B + Z.push G.B = _
  rw [base, HMat.add_push, add_assoc]

theorem shift_cov (Z : HMat D) : (G.shift z hz).cov Z = G.cov (z • 1 + Z) := by
  funext ω; rw [cov, cov, shift_base]; rfl

theorem mem_shift_dom : Z ∈ (G.shift z hz).dom ↔ z • 1 + Z ∈ G.dom := by
  unfold dom; simp only [Set.mem_ofPred, shift_base]; rfl

variable {G} {H : Geo Ω a}

/-- Shift endpoints of an extension of geometry. -/
def Ext.shift (e : Ext G H) : Ext (G.shift z hz) (H.shift z hz) where
  __ := e
  X_eq := e.base_eq _

theorem Ext.shift_pe (e : Ext G H) : (e.shift z hz).pe = e.pe := rfl

end Shift

section Reprobe

variable {D' : Type}

/-- Forget colors; vary probe columns. -/
@[instance_reducible] def reprobe (L : QMat D D') : Geo Ω (fun _ : D' => ()) where
  __ := G
  c := fun _ => ()
  B := G.B * L
  X_color := by constructor <;> simp
  B_color := by constructor <;> simp

variable (L : QMat D D')

theorem reprobe_base (Z : HMat D') : (G.reprobe L).base Z = G.base (Z.push L) := by
  change G.X + Z.push (G.B * L) = _
  rw [base, HMat.push_mul]

theorem reprobe_cov (Z : HMat D') : (G.reprobe L).cov Z = G.cov (Z.push L) := by
  funext ω; rw [cov, cov, reprobe_base]; rfl

theorem mem_reprobe_dom {Z : HMat D'} : Z ∈ (G.reprobe L).dom ↔ Z.push L ∈ G.dom := by
  unfold dom; simp only [Set.mem_ofPred, reprobe_base]; rfl

variable {G} {H : Geo Ω a}

/-- Reprobe an extension of geometry. -/
def Ext.reprobe (e : Ext G H) : Ext (G.reprobe L) (H.reprobe L) where
  __ := e
  color := rfl
  B_eq := by
    change QMat.select e.pe.anc * (H.B * L) = G.B * L
    rw [← QMat.mul_assoc, e.B_eq]

theorem Ext.reprobe_pe (e : Ext G H) : (e.reprobe L).pe = e.pe := rfl

end Reprobe
end OAI.NumberTheory.BSD.RADCOM.C10.Geo
