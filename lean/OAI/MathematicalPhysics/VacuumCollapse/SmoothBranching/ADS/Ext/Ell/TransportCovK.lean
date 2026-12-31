module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EllTransportCov
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI

/-!
# Divergence and axial averaging in zoom

Use covariance and symmetry on zoom fields. Show compatibility of real
averaging with readings: if reading a symmetric shadow already, averaging
doesn't change that.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell

set_option autoImplicit false

@[expose] public section
noncomputable section
section
open scoped Extensions.Matrix

open EE.Spot AxK Ultra ZoomCalc Cal Filter
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

section
variable [Zoom] [AxK.Theory]

namespace Transport
variable {x : KV 4}

theorem near_srad {ε : K} (h : 0 < ε) :
    ∀ᶠ y in hood x, |srad y - srad x| < ε := by
  obtain ⟨p, hp⟩ := exists_low h.ne'
  rw [hood_zoom]
  refine ⟨p, ?_⟩
  intro y hy
  obtain ⟨q, hq, hy⟩ := mem_disc.mp hy
  have hv : High p (srad y - srad x) := ⟨q, hq, price_srad_sub hy⟩
  simpa [abs_of_pos h] using hv.abs_lt hp

theorem near_kBelt (hx : x ∈ kSourceAnn) : ∀ᶠ y in hood x, y ∈ kBelt := by
  obtain ⟨hl, hr⟩ := hx
  filter_upwards [near_srad (by norm_num : (0:K) < 0.1)] with y hy
  obtain ⟨h₁, h₂⟩ := abs_lt.mp hy
  exact .inl ⟨by linarith, by linarith⟩

theorem near_off_kAnn (hx : x ∉ kSourceAnn) : ∀ᶠ y in hood x, y ∉ kSourceAnn := by
  simp only [kSourceAnn, Set.mem_ofPred_eq, Set.mem_Icc, not_and_or, not_le] at *
  rcases hx with h|h <;>
    filter_upwards [near_srad (sub_pos.mpr h)] with y hy <;>
    obtain ⟨h₁, h₂⟩ := abs_lt.mp hy
  · left; linarith
  · right; linarith

structure KBody (g : KFieldM) : Prop where
  metric : ∀ x ∈ kBelt, IsMetricAt g x
  toric : ∀ x ∈ kBelt, ToricAt g x
  rev : ∀ x ∈ kBelt, ReversibleAt g x
end Transport

section
variable [Cal.ZoomTheory] [EE.Theory]
variable {g S : KFieldM}

/-- At every radius bearing stress assume the geometric hypotheses
on a neighborhood; elsewhere allow arbitrary failure. -/
theorem KSymM.divDen_of (hs : KSymM S) (r : K → Prop)
    (h : ∀ x, r (srad x) →
      niceM S x ∧ IsMetricAt g x ∧ ∀ᶠ y in hood x, ToricAt g y ∧ ReversibleAt g y)
    (off : ∀ x, ¬r (srad x) → ∀ᶠ y in hood x, S y = 0) :
    KSymV (divDen g S) := by
  have d {φ : KFieldV} {A : KMat 4 4} (v) (e : ∀ y, φ y = A *ᵥ y + v)
      (ha : A * Aᵀ = 1)
      (er : ∀ y, srad (φ y) = srad y)
      (eq : ∀ {g : KFieldM} {y}, ToricAt g y → ReversibleAt g y →
        g (φ y) = A * g y * Aᵀ) (x) :
      divDen g S (φ x) = A *ᵥ divDen g S x := by
    by_cases hx : r (srad x)
    · have j := affine_jac v e
      obtain ⟨hn, hg, -⟩ := h (φ x) (by rwa [er])
      exact divDen_orthogonal (j x).1 (fun y => (j y).2) ha hg hn
        ((h x hx).2.2.mono fun _ hy => eq hy.1 hy.2)
        (.of_forall fun y => eq (hs.toric y) (hs.rev y))
    · rw [divDen_of_vanish g (off x hx),
        divDen_of_vanish g (off (φ x) (by rwa [er])), Matrix.mulVec_zero]
  constructor
  · intro x t
    conv_rhs => rw [← Matrix.one_mulVec (divDen g S x)]
    exact d (t • dt) (fun y => by rw [shiftT_eq_add_smul, Matrix.one_mulVec])
      (by simp) (srad_shiftT t)
      (fun hg _ => by rw [hg.time, Matrix.transpose_one, one_mul, mul_one]) x
  · intro z
    exact d 0 (fun _ => by rw [rotM_mulVec, add_zero])
      (by rw [transpose_rotM, ← rotM_add, add_neg_cancel, rotM_zero])
      (srad_rot z) (fun hg _ => hg.axial z)
  · exact d 0 (fun _ => by rw [revM_mulVec, add_zero])
      (by rw [transpose_revM, revM_mul_self])
      srad_rev (fun _ hr => by rwa [transpose_revM])

theorem KSymM.divDen (hs : KSymM S) (hg : KSymM g)
    (hn : ∀ x, niceM S x) (hn' : ∀ x, niceM g x) (hd : ∀ x, (g x).det ≠ 0) :
    KSymV (divDen g S) :=
  hs.divDen_of (fun _ => True)
    (fun x _ => ⟨hn x, ⟨hn' x, .of_forall hg.symm, hd x⟩,
      .of_forall fun y => ⟨hg.toric y, hg.rev y⟩⟩)
    (fun _ h => False.elim (h trivial))

namespace Transport
theorem KBody.sym_div (hg : KBody g) (hs : KSymM S) (hn : ∀ x, niceM S x)
    (hsupp : Function.support S ⊆ kSourceAnn) : KSymV (divDen g S) := by
  apply hs.divDen_of (fun t => t ∈ Set.Icc 2.6 4)
  · intro x hx
    have h := near_kBelt (x := x) hx
    exact ⟨hn x, hg.metric x (hood_self h), h.mono fun _ hy => ⟨hg.toric _ hy, hg.rev _ hy⟩⟩
  · intro x hx
    exact (near_off_kAnn hx).mono fun _ hy => not_ne_iff.mp fun he => hy (hsupp he)
end Transport
end

/-! ## Averaging -/

namespace AxMean

def RK : Bool → K → KMat 4 4
  | false, z => rotM z
  | true, z => rotM z * revM

variable (b : Bool) {z : K} {zr : Hy ℝ} {x : KV 4} {xr : Hy (V 4)}

theorem reads_R (hz : Reads z zr) : Reads (RK b z) (R b zr) := by
  have h := model_rotM (Set.mem_univ _) hz
  cases b
  · exact h
  · exact h.mul reads_revM

theorem RK_vec {F : KFieldV} (h : KSymV F) :
    F (RK b z *ᵥ x) = RK b z *ᵥ F x := by
  cases b
  · rw [RK, rotM_mulVec, h.axial]
  · rw [RK, ← Matrix.mulVec_mulVec, revM_mulVec, rotM_mulVec, h.axial, h.rev,
      Matrix.mulVec_mulVec]

theorem RK_mat {F : KFieldM} (h : KSymM F) :
    F (RK b z *ᵥ x) = RK b z * F x * (RK b z)ᵀ := by
  cases b
  · rw [RK, rotM_mulVec, (h.toric x).axial]
  · rw [RK, ← Matrix.mulVec_mulVec, revM_mulVec, rotM_mulVec,
      (h.toric _).axial, h.rev, Matrix.transpose_mul, transpose_revM]
    simp only [mul_assoc]

omit [AxK.Theory] in
theorem reads_arc (hz : Ev (zr ∈ arc)) : ∃ z : K, Reads z zr :=
  ⟨_, Moderate.reads_ofZ (bound_arc continuous_id hz)⟩

end AxMean
end

open AxMean
theorem average_provider [AxK.Theory] : AverageTheory where
  avgV_model hf ht hm := by
    intro x _ xr hx
    have h := hm (Set.mem_univ _) hx
    apply h.of_flat_norm
    apply vecAction.flat hf
    intro b zr hz
    obtain ⟨z, hz⟩ := reads_arc hz
    have r := reads_R b hz
    have h' := hm (Set.mem_univ _) (r.mulVec hx)
    exact (h'.sub (r.mulVec h)).flat_norm_iff.mpr (sub_eq_zero.mpr (RK_vec b ht))
  avgM_model hf ht hm := by
    intro x _ xr hx
    have h := hm (Set.mem_univ _) hx
    apply h.of_flat_norm
    apply matAction.flat hf
    intro b zr hz
    obtain ⟨z, hz⟩ := reads_arc hz
    have r := reads_R b hz
    have rt : Reads (RK b z)ᵀ (R b zr)ᵀ := fun i j => r j i
    have h' := hm (Set.mem_univ _) (r.mulVec hx)
    exact (h'.sub ((r.mul h).mul rt)).flat_norm_iff.mpr (sub_eq_zero.mpr (RK_mat b ht))

end
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Ell.average_provider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell
