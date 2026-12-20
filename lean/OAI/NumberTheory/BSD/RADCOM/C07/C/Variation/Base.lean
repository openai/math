module
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Variation.Net
import OAI.NumberTheory.BSD.RADCOM.C07.C.Variation.Residual
import OAI.NumberTheory.BSD.RADCOM.C07.C.Variation.Scalar
import OAI.NumberTheory.BSD.RADCOM.C07.C.Link.Ray

/-!
# Base case of variation: real directions

For each network map, its rank satisfies the scalar slope bound.
To bound a sum of backward slopes, work at a fixed node: there
the sum of ranks is node length minus a monotone function.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.RankVar.Net.Valid

open Sheet
variable {T : Tower} {C : Sheet} [C.Linear KB] {I : Type*} {E : Type*}
  {N : Net T C I E} {σ} {ℓ : C.LocLen} (h : N.Valid ℓ σ)
  {v d : HMat ℕ}
include h

theorem domain : Pen.Domain N.S N.D := by
  rw [← h.src.supp, ← h.src.dom]
  exact h.src.domain

variable [T.Laws] [Pen.Steps]

theorem sum_diff {s : Finset I} {e : E} (he : ∀ i ∈ s, e ∈ σ i)
    (hv : v ∈ N.D) (hd : d ∈ N.D) (hle : v ≤ d) :
    ∑ i ∈ s, (ℓ.arr (N.f i d) - ℓ.arr (N.f i v)) ≤
      ℓ.obj ((N.node e).obj d) - ℓ.obj ((N.node e).obj v) := by
  rw [Finset.sum_sub_distrib, h.sum_residual he hd, h.sum_residual he hv,
    sub_sub_sub_comm]
  apply sub_le_self _ (sub_nonneg.mpr _)
  exact (h.stable_residual s e).rank_mono (h.node e).toSeparated (h.node e).all
    (by rwa [(h.node e).dom]) (by rwa [(h.node e).dom]) hle

variable [C.Ab]

private theorem image_asc (i : I) (hv : v.Width N.S) (hp : 0 ≤ v) :
    Asc N.D (fun d => ℓ.arr (N.f i d)) v := by
  intro d hd t ht
  have hl : d ≤ d + t • v := le_add_of_nonneg_right (smul_nonneg ht hp)
  have hd' := h.domain.upper hd ((h.domain.width hd).add (hv.rat_smul t)) hl
  have hf : N.src.HomOn N.tgt (N.f i) N.src.dom := by rw [h.src.dom]; exact h.f i
  exact ⟨hd', hf.image_mono h.src.toSeparated h.tgt.toSeparated
    (by rw [h.src.dom,h.tgt.dom]) h.src.all
    (by rwa [h.src.dom]) (by rwa [h.src.dom]) hl⟩

private theorem image_along (i : I) (hv : v.Step) (hon : v.On N.S) :
    Along N.D (fun d => ℓ.arr (N.f i d)) v where
  asc := h.image_asc i (hv.width hon) hv.nonneg
  twice {d} hd {t} ht := by
    have hf : N.src.HomOn N.tgt (N.f i) N.src.dom := by rw [h.src.dom]; exact h.f i
    rw [← two_mul]
    exact hf.image_concave h.src.ex h.tgt.toSeparated
      (by rw [h.src.dom,h.tgt.dom]) h.src.all
      (by rwa [h.src.dom]) (by rw [h.src.supp]; exact hon.rat_smul t) (hv.rat_smul ht.le)

theorem rank_budget [Fintype I] [Fintype E] (hd : d ∈ N.D)
    {u : HMat ℕ} (hu : u.Step) (hu' : u.On N.S)
    (v : E → HMat ℕ) (hv : ∀ e, (v e).Step) (hv' : ∀ e, (v e).On N.S)
    {b : ℚ} (hb : 0 ≤ b) (hs : ∀ i, u ≤ b • ∑ e ∈ σ i, v e)
    {t : ℚ} (ht : 0 < t) :
    N.rankSum ℓ (d + t • u) - N.rankSum ℓ d ≤
      (t : ℝ) * b * ∑ e, (ℓ.obj ((N.node e).obj (d + v e)) - ℓ.obj ((N.node e).obj d)) := by
  classical
  unfold rankSum
  rw [← Finset.sum_sub_distrib]
  have hw (e) := (hv e).width (hv' e)
  refine budget σ (fun i x => ℓ.arr (N.f i x)) u v _ hb hd
    (fun i => h.image_along i hu hu') (fun i e => h.image_along i (hv e) (hv' e))
    (fun i => h.image_asc i (.sub ((HMat.Width.sum (fun e _ => hw e)).rat_smul b)
      (hu.width hu')) (sub_nonneg.mpr (hs i))) ?_ ht
  intro e
  obtain ⟨δ,hpos,hmem⟩ := h.domain.lower_ray hd (hw e)
  refine ⟨δ, ⟨hpos,hmem⟩, (h.sum_diff (e := e) (fun _ hi => (Finset.mem_filter.mp hi).2)
    hmem hd (sub_le_self _ (smul_nonneg hpos.le (hv e).nonneg))).trans ?_⟩
  have hdon : (v e).On (N.node e).supp := by rw [(h.node e).supp]; exact hv' e
  have hc := (h.node e).ex.len_ray_zero (h.node e).all hdon (hv e) (u := d) (t := -δ)
    (by rwa [(h.node e).dom]) (by rwa [(h.node e).dom, neg_smul, ← sub_eq_add_neg])
  rw [neg_smul, ← sub_eq_add_neg, Rat.cast_neg] at hc
  rw [hc, neg_mul, ← sub_eq_add_neg, sub_sub_cancel]

theorem base [Fintype I] [Fintype E] [C.Tensor] (Y : Tests T C)
    (cal : ∀ (F : Pen T C), F.Sound (fun X => ℓ.Local X.full) →
      ∀ d ∈ F.dom, ∀ v : QRow ℕ, v.Cols F.supp → v.Ray .E →
        (F.gram Y ℓ.obj d).quad v.adj =
          ℓ.obj (F.obj (d + v.sq)) - ℓ.obj (F.obj d))
    {x} {row : E → QRow ℕ} {b : ℚ}
    (hx : x ∈ N.S) (hb : 0 < b)
    (hc : ∀ e, (row e).Cols N.S) (hr : ∀ e, (row e).Ray .E)
    (hs : ∀ i, HMat.diagId {x} ≤ b • (∑ e ∈ σ i, (row e).sq)) :
    N.Bound ℓ Y x row b := by
  intro d hd t ht
  have hu : (HMat.diagId {x}).On N.S := by
    rw [← QMat.sq_unitRow]
    exact (QMat.cols_unitRow hx).sq
  convert h.rank_budget hd (.axis x) hu (fun e => (row e).sq)
      (fun e => .sq (hr e)) (fun e => (hc e).sq) hb.le hs ht using 2
  exact Finset.sum_congr rfl fun e _ => cal _ (h.node e).toSound _ (by rwa [(h.node e).dom])
    _ (by rw [(h.node e).supp]; exact hc e) (hr e)

end OAI.NumberTheory.BSD.RADCOM.RankVar.Net.Valid
