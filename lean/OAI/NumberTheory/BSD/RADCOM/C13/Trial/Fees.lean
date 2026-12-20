module
public import OAI.NumberTheory.BSD.RADCOM.C13.Translation
public import OAI.NumberTheory.BSD.RADCOM.Cat.Meets
import OAI.NumberTheory.BSD.RADCOM.Cat.Meets.Tensor
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Tensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor

/-!
# Fee bounds for finite tests: transport and playing an extra spectator
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C13.Trial
open Sheet Translation

variable {W : Coh} {A A' S H : W.C.Ob} {F : ℝ}

lemma cost_map {U V} (h : CostLE A U F)
    {f : W.C.Arr} (on : f :ₒ A ⟶ A') (iso : f.Iso) (eq : (W.η.arr f).map U = V) :
    CostLE A' V F := by
  rw [← eq]
  refine ⟨h.reg.map (h.reg.bundle.of_iso on iso) on, ?_⟩
  rw [Coh.qdeg,h.reg.deg_map_of_iso on iso, ← W.d_iso on iso, ← W.r_iso on iso]
  exact h.le

variable [W.Strict]

lemma cost_pad {U} (h : CostLE A U F) (n : W.Neutral H) (r : W.r H = 1) :
    CostLE (A * H) (U * (W.η.ob H).full) F := by
  refine ⟨h.reg.mul n.bundle.reg_full, ?_⟩
  rw [Coh.qdeg, W.d_mul h.reg.bundle, h.reg.deg_mul_full n.bundle,
    W.r_mul, r, n.eq]
  simpa only [mul_zero, mul_one, zero_add] using! h.le

lemma cost_pad_left {U} (h : CostLE A U F) (n : W.Neutral H) (r : W.r H = 1) :
    CostLE (H * A) ((W.η.ob H).full * U) F := by
  refine ⟨n.bundle.reg_full.mul h.reg, ?_⟩
  rw [Coh.qdeg, W.d_mul n.bundle, h.reg.deg_full_mul n.bundle,
    W.r_mul, r, n.eq]
  simpa only [zero_mul, one_mul, add_zero] using! h.le

variable {ι : Type*}

/-- Paired kernel. -/
def lot (A S : W.C.Ob) (U K : ι → W.G.Cut) : W.G.Cut :=
  meets ((W.η.ob A) * (W.η.ob S)).full
    fun i => (W.η.ob A).cross (W.η.ob S) (U i) (K i)

variable [W.Metric]
    {U V K : ι → W.G.Cut} (hu : ∀ i, U i ≤ (W.η.ob A).full) (hk : ∀ i, K i ≤ (W.η.ob S).full)
include hu hk

private lemma lot_left (H) :
    (W.η.ob H).full * lot A S U K =
      lot (H * A) S (fun i => (W.η.ob H).full * U i) K := by
  rw [lot, lot, W.η.ob_mulT,
    ← Ob.cross_bot_left _ (W.η.ob A * W.η.ob S),
    Ob.cross_meets_right bot_le le_rfl (fun i => Ob.cross_le_full (hu i) (hk i)),
    Ob.cross_bot_left, ← Ob.full_mul, ← mul_assoc]
  refine congrArg (meets _) (funext fun i => ?_)
  rw [← Ob.cross_assoc, Ob.cross_bot_left]

lemma lot_map {f : W.C.Arr} (on : f :ₒ A ⟶ A') (iso : f.Iso)
    (eq : ∀ i, (W.η.arr f).map (U i) = V i)
    (h : CostLE (A * S) (lot A S U K) F) :
    CostLE (A' * S) (lot A' S V K) F := by
  have src := W.η.arr_on on
  have fi := W.η.iso_arrT iso
  have mi := fi.mul (W.η.ob S).iso_id
  refine cost_map h (on.mul ⟨Ob.src_id S, Ob.tgt_id S⟩) (iso.mul S.iso_id) ?_
  rw [W.η.arr_mulT, W.η.arr_idT, lot, lot, mi.mono.map_meets, Arr.map_full,
    mi.epi.im, Arr.tgt_mul, src.tgt, Ob.tgt_id]
  · refine congrArg (meets _) (funext fun i => ?_)
    have h' := fi.epi.map_mul_cross (W.η.ob S).iso_id.epi (U := U i) (V := K i)
    rw [src.src, src.tgt, Ob.src_id, Ob.tgt_id, eq, Ob.map_id, inf_of_le_left (hk i)] at h'
    exact h' (hu i) (hk i)
  · rw [Arr.src_mul, src.src, Ob.src_id]

lemma lot_pad (n : W.Neutral H) (r : W.r H = 1)
    (eq : ∀ i, V i = U i * (W.η.ob H).full)
    (h : CostLE (A * S) (lot A S U K) F) :
    CostLE (A * H * S) (lot (A * H) S V K) F := by
  have h' := cost_pad_left h n r
  rw [← mul_assoc, lot_left hu hk] at h'
  refine lot_map ?_ hk ⟨Ob.src_swap H A,Ob.tgt_swap H A⟩ (Ob.iso_swap H A) ?_ h'
  · intro i
    rw [W.η.ob_mulT]
    exact Cut.mul_le_full le_rfl (hu i)
  · intro i
    rw [W.η.arr_swapT, Ob.map_swap_mul le_rfl (hu i), eq]

end OAI.NumberTheory.BSD.RADCOM.C13.Trial
