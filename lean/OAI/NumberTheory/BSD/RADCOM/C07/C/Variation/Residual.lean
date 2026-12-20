module
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Variation.Net
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Variation.Separation
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Defs
import OAI.NumberTheory.BSD.RADCOM.Cat.Image

/-!
# Edge residual cuts

The image of the joint kernel in an edge is stable in that node.
Its length will thus be nondecreasing. But the complementary length
is the sum of ranks.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.RankVar.Net

open Sheet
variable {T : Tower} {C : Sheet}
  {I : Type*} {E : Type*} (N : Net T C I E)

def kernel (s : Finset I) (d : HMat ℕ) : C.Cut :=
  joint (N.src.obj d) (fun i => N.f i d) s

def residual (s : Finset I) (e : E) (d : HMat ℕ) : C.Cut :=
  (N.q e d).map (N.kernel s d)

namespace Valid

variable {N} [C.Linear KB] {ℓ : C.LocLen} {σ}
  (h : N.Valid ℓ σ) {d : HMat ℕ}

include h

theorem separate (hd : d ∈ N.D) :
    Separate (N.src.obj d) (fun i => N.f i d) := by
  apply Separate.of_sep (fun i => ((h.f i).on hd).1) (h.r.on hd).2 (h.epi_r hd)
    (fun i => N.sep i d) (fun i => ((h.sep i).on hd).2) (h.on_diag hd)
  intro i j hij
  rw [h.off_diag hd hij, ((h.sep j).on hd).1, ((h.f i).on hd).2]

theorem stable_kernel (s : Finset I) :
    N.src.Stable (N.kernel s) where
  le _ := joint_le ..
  action {u v a} hu hv ha := by
    rw [h.src.dom] at hu hv
    have hm : (N.src.map u v a).map (N.kernel s u) ≤ (N.src.obj v).full :=
      (N.src.tgt_map u v a) ▸ (N.src.map u v a).map_le_full _
    refine le_joint.mpr ⟨hm, fun i hi => ?_⟩
    rw [← Arr.map_eq_bot_iff (by rw [((h.f i).on hv).1]; exact hm),
      ← Arr.map_comp, ← (h.f i).natural hu hv ha, Arr.map_comp]
    have hz : (N.f i u).map (N.kernel s u) = ⊥ :=
      bot_unique (((N.f i u).map_mono ((le_joint.mp le_rfl).2 i hi)).trans (Arr.map_ker _).le)
    rw [hz, Arr.map_bot]

theorem stable_residual (s : Finset I) (e : E) :
    (N.node e).Stable (N.residual s e) where
  le hd := by
    rw [(h.node e).dom] at hd
    rw [← ((h.q e).on hd).2]
    exact Arr.map_le_full ..
  action hu hv ha := by
    rw [(h.node e).dom] at hu hv
    unfold residual
    rw [← Arr.map_comp, (h.q e).natural hu hv ha, Arr.map_comp]
    exact Arr.map_mono _ ((h.stable_kernel s).action (by rwa [h.src.dom])
      (by rwa [h.src.dom]) ha)

theorem sum_residual {s : Finset I} {e : E} (he : ∀ i ∈ s, e ∈ σ i) (hd : d ∈ N.D) :
    ∑ i ∈ s, ℓ.arr (N.f i d) =
      ℓ.obj ((N.node e).obj d) - ℓ (N.residual s e d) :=
  (h.separate hd).sum_epi ℓ (h.src.all (by rwa [h.src.dom])) ((h.q e).on hd) (h.epi_q hd e)
    (fun i hi => h.factor (he i hi) hd)

theorem rankSum_le [Fintype I] (hd : d ∈ N.D) :
    N.rankSum ℓ d ≤ ℓ.obj (N.src.obj d) :=
  (h.separate hd).sum_le ℓ (h.src.all (by rwa [h.src.dom])) _

end Valid
end OAI.NumberTheory.BSD.RADCOM.RankVar.Net
