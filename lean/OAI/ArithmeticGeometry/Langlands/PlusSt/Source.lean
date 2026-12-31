module

public import OAI.ArithmeticGeometry.Langlands.PlusSt.Splitting
public import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.FrameSource
public import OAI.NumberTheory.Langlands.MonodromyAPI
import OAI.NumberTheory.Langlands.PeriodCoeff
import OAI.ArithmeticGeometry.Langlands.PlusSt.Lift

/-!
# Semistable frame source for lifting
-/

set_option autoImplicit false

namespace OAI.ArithmeticGeometry.Langlands.PlusSt

open NumberTheory.Langlands WeightMonodromy

open Module FF
open scoped TensorProduct Topology

variable [PeriodRings] {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
variable {X : FRep ℚ_[p] (Gp p)}

private theorem pull_iso {X Y : FRep (QpBar p) (Gp p)} (e : X.Iso Y)
    (h : Y.DdRFil (gid p) 1 = ⊥) :
    X.DdRFil (gid p) 1 = ⊥ := by
  obtain ⟨u⟩ := e
  let f := u.toIntertwiningMap
  refine bot_unique fun x hx => ?_
  have hm : PT.map f.toLinearMap LinearMap.id x ∈ Y.DdRFil (gid p) 1 := by
    refine ⟨FRep.map_left_mem_periods f hx.1, ?_⟩
    obtain ⟨z, rfl⟩ := hx.2
    refine ⟨PT.map f.toLinearMap LinearMap.id z, ?_⟩
    simp only [PT.map_map, LinearMap.id_comp, LinearMap.comp_id]
  rw [h, Submodule.mem_bot] at hm
  exact PT.map_injective (f := f.toLinearMap) (g := LinearMap.id)
    u.toLinearEquiv.injective Function.injective_id (hm.trans (map_zero _).symm)

private theorem pull_change (h : (X.baseChange (QpBar p)).DdRFil (gid p) 1 = ⊥) :
    X.DdRFil (gid p) 1 = ⊥ := by
  refine bot_unique fun x hx => ?_
  let b := Free.chooseBasis ℚ_[p] (QpBar p)
  obtain ⟨i⟩ := b.index_nonempty
  have hm := (X.baseChange_mem_DdRFil (gid p) 1 _).mpr
    (TensorBase.tmul_mem_baseChange (b i) hx)
  rw [h, Submodule.mem_bot, map_eq_zero_iff _ (X.baseChangePT _).injective] at hm
  have he := congrArg (TensorBase.coeff (b.coord i)) hm
  rw [Submodule.mem_bot]
  simpa using he

variable [PeriodRingFacts] [PeriodMonodromy]

private theorem smooth_matrix (ha : X.DRAdmissible (gid p)) (b : Basis ι ℚ_[p] X) :
    ∃ Y, Smooth (𝓝 1) (gid p) (X.toMatrix b) Y ∧ IsUnit Y := by
  obtain ⟨H, hH, ha'⟩ := ha.potSt gid_open continuous_id
  have hi : IsOpen (Set.range H.subtype) := by simpa using hH
  have := fixedUnram.finite hi
  obtain ⟨Y, hu, hg⟩ := FRep.Admissible.matrix ha' (BSt.regular hi) b
  exact ⟨Y, Filter.eventually_of_mem (hH.mem_nhds H.one_mem) (fun g h => hg ⟨g,h⟩), hu⟩

variable [Theory] [Theta] [PeriodRealization] [TLaws] [Divisors] [Sen.TateH0]

private theorem frame_matrix (ha : X.DRAdmissible (gid p)) (h : X.DdRFil (gid p) 1 = ⊥)
    (b : Basis ι ℚ_[p] X) :
    ∃ w > 0, Nonempty (Lift.Frame (X.toMatrix b) w) := by
  obtain ⟨c, d, hf⟩ := exists_fitted b ha
  let j (i) := (-d i).toNat
  have hd (i) : d i = -(j i : ℤ) := by
    have : ¬1 ≤ d i := by
      intro hi
      have hm : (c i : PT ..) ∈ X.DdRFil (gid p) 1 :=
        ⟨(c i).property, PT.fil_anti hi (hf.mem i)⟩
      rw [h, Submodule.mem_bot] at hm
      exact c.ne_zero i (Subtype.ext hm)
    unfold j
    omega
  let w := Finset.univ.sup j + 1
  have hj (i) : j i ≤ w := (Finset.le_sup (Finset.mem_univ i)).trans (Nat.le_succ _)
  have hfull := fitted_full hf (n := -w) fun i => by
    rw [hd]; exact neg_le_neg (Int.ofNat_le.mpr (hj i))
  obtain ⟨Y, hy, huy⟩ := smooth_matrix ha b
  obtain ⟨Z, hz⟩ := huy.exists_right_inv
  obtain ⟨U, hu⟩ := hy.regular w fun _ hs => hs.bound ha gid_open gid_filter hfull
  obtain ⟨V, hv⟩ := (hy.inv hz).positive fun _ hs => hs.bound ha gid_open gid_filter (by simpa)
  obtain ⟨P, Q, hPQ, hc, hr⟩ := hy.split hz ha hf
  simp only [hd, neg_neg] at hc hr
  exact ⟨w, Nat.succ_pos _, frame_of_lifts hy hz hu hv hPQ hj hc hr⟩

public theorem frameSource : Lift.FrameSource := by
  intro p hp ι _ _ M _ ha h
  have had : M.qpRep.DRAdmissible (gid p) :=
    (FRep.admissible_baseChange_iff (QpBar p) _ _).mp
      (FRep.Admissible.iso ha M.baseChange_qpRep_iso.symm)
  have hb : M.barRep.DdRFil (gid p) 1 = ⊥ :=
    (ha.DdRFil_bot gid_open _).mpr fun τ i hi => lt_of_lt_of_le (by decide) (h τ i hi)
  have hd := pull_change (pull_iso M.baseChange_qpRep_iso hb)
  rw [← FRep.toMatrix_ofMatrixBasis M.qp]
  exact frame_matrix had hd _

end OAI.ArithmeticGeometry.Langlands.PlusSt
