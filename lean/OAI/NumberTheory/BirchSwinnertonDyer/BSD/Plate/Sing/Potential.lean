module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Primitive
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Zero
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Homotopy

/-!
# Potential for the sum relation
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing

open _root_.Topology Topology Filter

variable {E : Type} [TopologicalSpace E] [AddCommGroup E] [IsTopologicalAddGroup E]
variable {M : Type} [AddCommGroup M]
variable (I : Type) [Fintype I]

local notation "X" => I → E

theorem add_continuous : Continuous (fun x : X => ∑ i, x i) :=
  continuous_finsetSum _ fun i _ => continuous_apply i

private theorem add_tendsto : Tendsto (fun x : X => ∑ i, x i) (𝓝 0) (𝓝 0) := by
  simpa using (add_continuous I).tendsto (0 : X)

variable [OpenLC E] [PathConnectedSpace E]

private theorem potential_exists {b : KCo (𝓝 (0 : E)) M} (c : (KCo _ M).Cycle b)
    (d : (KCo _ M).Deg 1 b) :
    ∃ w : KCo (𝓝 (0 : X)) M, (KCo _ M).Deg 0 w ∧ (KCo _ M).d w =
      (∑ i, kPull (continuous_apply i) ((continuous_apply i).tendsto 0) M b) -
        kPull (add_continuous I) (add_tendsto I) M b := by
  have h := sip_sum ((kι _ M).H (DG.cl _ b c)) (add_continuous I) (add_tendsto I)
    continuous_apply (fun i => (continuous_apply i).tendsto 0) (fun _ => rfl)
  simp_rw [sip_kι, (d.cl c).eq, DG.Hom.H_cl] at h
  rw [← DG.cl_sum, eq_comm, ← sub_eq_zero, ← DG.cl_sub, DG.cl_eq_zero] at h
  obtain ⟨w,hw⟩ := h
  refine ⟨(KCo _ M).part 0 w, DG.deg_part .., ?_⟩
  rw [DG.d_part, zero_add, hw]
  exact (DG.deg_sum (fun _ _ => (kPull ..).deg₀ d)).sub ((kPull ..).deg₀ d)

omit [OpenLC E] in
private theorem invariant {w : X → M} {b : Co E M}
    (h : (Co X M).d (co₀ w) =
      (∑ i, pull (continuous_apply i) M b) - pull (add_continuous I) M b)
    (x : X) (e : Equiv.Perm I) :
    w (x ∘ e) = w x := by
  have f : Continuous (fun y : X => y ∘ e) := continuous_pi fun i => continuous_apply _
  have hc : (Co X M).Cycle (pull f M (co₀ w) - co₀ w) := by
    rw [DG.Cycle, map_sub, sub_eq_zero, DG.Hom.d_apply₀, h, map_sub, map_sum]
    congr 1
    · simp only [pull_pull]
      exact Equiv.sum_comp e (fun i => (pull (continuous_apply i) M b : Co X M))
    · rw [pull_pull, pull_congr _ (add_continuous I) M]
      exact fun y => Equiv.sum_comp e y
  have eq := bAtPt_eq (PathConnectedSpace.joined x 0) (DG.cl _ _ hc)
  rw [bAtPt_cl,bAtPt_cl,map_sub,map_sub,atPt_pull,atPt_pull] at eq
  apply sub_eq_zero.mp; simpa using eq

theorem sum_potential {b : KCo (𝓝 (0 : E)) M} (c : (KCo _ M).Cycle b)
    (d : (KCo _ M).Deg 1 b) :
    ∃ w : X → M, (∀ x (e : Equiv.Perm I), w (x ∘ e) = w x) ∧
      (∀ᶠ x in 𝓝 0, w x = 0) ∧
      (Co X M).d (co₀ w) = (∑ i, pull (continuous_apply i) M b) - pull (add_continuous I) M b := by
  obtain ⟨v,dv,h⟩ := potential_exists I c d
  let w x := atPt x (kι _ M v)
  have eq : co₀ w = kι _ M v :=
    atPt_ext (deg_co₀ _) ((kι _ M).deg₀ dv) fun x => atPt_co₀ x w
  have deq := congrArg (kι _ M) h
  rw [map_sub, map_sum, ← DG.Hom.d_apply₀, ← eq] at deq
  exact ⟨w, invariant I deq, (mem_KSub.mp v.property).mono fun x hx => hx.atPt, deq⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing
