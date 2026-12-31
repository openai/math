module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Coordinates
public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Actual.Periods
public import OAI.NumberTheory.Langlands.MonodromyAPI
public import OAI.ArithmeticGeometry.Langlands.Sen.TateAPI
import OAI.NumberTheory.Langlands.PeriodGrade
import OAI.NumberTheory.Langlands.PeriodMatrix

/-!
## Producing the two bases

Semistable basis follows from p-adic monodromy. To find the adapted
de Rham basis we use generation by leading coefficients from the
graded comparison.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.BKF

namespace Actual

open ArithmeticGeometry.Langlands

open Module
open _root_.Matrix (diagonal)
open Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma select {K : Type} [Field K] (s : Set (ι → K)) (h : ⊤ ≤ Submodule.span K s) :
    ∃ A : Sq ι K, IsUnit A ∧ ∀ j, A.col j ∈ s := by
  obtain ⟨t, ht, hs, ind⟩ := exists_linearIndependent K s
  let b := Basis.mk ind (by rw [Subtype.range_val, hs];exact h)
  let c := Pi.basisFun K ι
  let d := b.reindex (b.indexEquiv c)
  refine ⟨c.toMatrix d, (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [← Basis.det_apply];exact c.isUnit_det d), fun j => ?_⟩
  have e : (c.toMatrix d).col j = d j := by
    funext i
    change c.toMatrix _ i j=_
    simp [c, Basis.toMatrix_apply]
  rw [e]
  unfold d
  rw [Basis.reindex_apply]
  have be : ⇑b = Subtype.val := Basis.coe_mk ..
  rw [be];exact ht (Subtype.property _)

variable [PeriodRings] [PeriodRingFacts]
variable {p : ℕ} [Fact p.Prime] {ρ : Gp p →* Sq ι ℤ_[p]}
    {X : FRep ℚ_[p] (Gp p)} {b : Basis ι ℚ_[p] X}

omit [PeriodRings] [PeriodRingFacts] in
lemma open_id (p : ℕ) [Fact p.Prime] : IsOpen (Set.range (MonoidHom.id (Gp p))) := by
  change IsOpen (Set.range id)
  simp

section
variable [Sen.TateH0]

lemma split (hb : Realizes ρ X b) (hd : X.DRAdmissible (.id _)) :
    ∃ (wt : ι → ℤ) (U : Sq ι (BdRPlus p)) (N : Sq ι (BdR p)), IsUnit U ∧
      N = diagonal (fun i => BdR.t p ^ wt i) * U.map (castO p) ∧
      ∀ g, N.map (gg _ g) = N * (ρ g).map (scal _) := by
  -- Choose filtered periods with jointly invertible leading coefficients.
  let s : Set (ι → Cp p) := {v | ∃ n y, y ∈ X.DdRFil (.id _) n ∧
    coord b (PT.lead p ℚ_[p] X n y) = v}
  have hs : ⊤ ≤ Submodule.span (Cp p) s := by
    intro v _
    obtain ⟨z, rfl⟩ := (coord b).surjective v
    refine hd.gen_lead (open_id p) (C := fun w => coord b w ∈ Submodule.span (Cp p) s)
      z (by simp) ?_ (fun _ _ hx hy => by rw [map_add];exact add_mem hx hy)
    intro n y hy a
    rw [funext (co_rmul b _ _)]
    exact (Submodule.span (Cp p) s).smul_mem a (Submodule.subset_span (show _ ∈ s from ⟨n, y, hy, rfl⟩))
  obtain ⟨A, hu, hA⟩ := select s hs
  choose n y hy ha using hA
  -- Remove t - power columnwise.
  let M : Sq ι (BdR p) := Matrix.of fun i j => coord b (y j) i
  have hi i j : ∃ a, BdR.scale p (n j) a = M i j := by
    obtain ⟨w, e⟩ := (hy j).2
    apply BdR.mem_fil.mp
    change coord b (y j) i ∈ _
    rw [← e, co_right]
    exact Subtype.property _
  choose d hd' using hi
  let D := Matrix.of d
  have du : IsUnit D := by
    rw [Matrix.isUnit_iff_isUnit_det] at hu ⊢
    let f := (BdRPlus.theta p).toRingHom
    have cast : f.mapMatrix D = A := Matrix.ext fun i j => by
      change BdRPlus.theta p (d i j) = A.col j i
      rw [← ha, PT.lead, co_right, ← BdR.coeff_scale (n j), hd']; rfl
    refine (BdRPlus.dvr p).isUnit ?_
    change f D.det ≠ _
    rw [f.map_det, cast]
    exact hu.ne_zero
  -- This is the required split, for N = M⁻¹.
  let U := back D
  let N := diagonal (fun i => BdR.t p ^ (-n i)) * U.map (castO p)
  have nm : N * M = 1 := by
    have e : M = D.map (castO p) * diagonal (fun i => BdR.t p ^ n i) := Matrix.ext fun i j => by
      rw [Matrix.mul_diagonal, ← hd', BdR.scale_apply, mul_comm];rfl
    unfold N U
    rw [e, mul_assoc, ← mul_assoc (Matrix.map _ _), ← Matrix.map_mul, back_mul du, mmap_one,
      one_mul, Matrix.diagonal_mul_diagonal]
    simp only [← zpow_add₀ (BdR.t_ne_zero p), neg_add_cancel, zpow_zero, Matrix.diagonal_one]
  refine ⟨_, U, N, back_unit du, rfl, fun g => ?_⟩
  have gi : (ρ g).map (scal _) * M.map (gg _ g) = M := Matrix.ext fun i j => by
    have e := hb.diag (BdR.rep (.id _)) g (y j)
    rw [(X.mem_periods _).mp (hy j).1 g] at e
    exact congrFun e.symm i
  have um := unit_mat (mul_eq_one_comm.mp nm)
  apply (mmap_unit (gg _ g) um).mul_right_cancel
  rw [mul_assoc, gi, ← Matrix.map_mul, nm, mmap_one]
end

lemma st_pick [PeriodMonodromy] (hb : Realizes ρ X b) (hd : X.DRAdmissible (.id _)) :
    ∃ H : Sq ι (BSt p), IsUnit H ∧
      ∀ᶠ g in 𝓝 1, (ρ g).map (scal _) * H.map (gg _ g) = H := by
  obtain ⟨K, ho, hk⟩ := hd.potSt (open_id p) continuous_id
  have ho' : IsOpen (Set.range K.subtype) := by
    change IsOpen (K.subtype.range : Set (Gp p))
    rwa [Subgroup.range_subtype]
  change (X.comp K.subtype).Admissible (BSt.rep K.subtype) at hk
  let := fixedUnram.finite ho'
  obtain ⟨H, hu, h⟩ := hk.matrix' (BSt.regular ho') b
  refine ⟨H, hu, Filter.eventually_of_mem (ho.mem_nhds K.one_mem) fun g hg => ?_⟩
  have e := h ⟨g, hg⟩
  change Matrix.map (LinearMap.toMatrix b b (X.ρ g)) _ * _=_ at e
  rw [hb g] at e
  exact e

variable [FF.Theory] [FF.Theta] [PeriodRealization] [FF.WittData] [FF.Divisors]

public theorem general [Sen.TateH0] [PeriodMonodromy] (hb : Realizes ρ X b)
    (hd : X.DRAdmissible (.id _)) : ∃ V : Packet (shape p) ι, V.ρ = ρ := by
  obtain ⟨wt, U, N, hu, hs, hg⟩ := split hb hd
  obtain ⟨H, hu', hf⟩ := st_pick hb hd
  let r : Pair p ι ρ := ⟨wt, U, N, hu, hs, hg, H, hu', hf⟩
  exact ⟨r.packet, rfl⟩

end Actual
end OAI.NumberTheory.Langlands.BlochKato.TP.BKF
