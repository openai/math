module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Chorus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Seed.Tensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.TensorLimit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Twist

/-!
# Limiting flags for seed operations
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
open VHS Matrix Filter Topology BSD.Common.TruncPath

variable {L : Latch} {t : Tip L.U} {a : Arc t.base L.one}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

lemma Seed.tensor_limit (s : Seed L t a ι) (r : Seed L t a κ) :
    (s.tensor r).limit = tensorFil s.limit r.limit :=
  s.toSystem.tensor_limit r.toSystem s.cusp r.cusp

lemma Seed.isLimitFil_loc (s : Seed L t a ι) (q : Quill) :
    IsLimitFil s.w (s.MC t.turn) (s.F ∘ t.mark ∘ q.loc) s.limit := by
  obtain ⟨g,x,hf,hx,hg⟩ := s.cusp.isLimitFil
  have h := s.cusp.quasi
  refine ⟨fun z => twist (s.MC t.turn) (q.bend (qexp z)) * g (q.loc z), x, hf, ?_, ?_⟩
  · have hc : Continuous (twist (s.MC t.turn)) := by
      obtain ⟨n,c,hc⟩ := h.poly
      rw [funext hc]
      fun_prop
    simpa only [h.twist_zero,one_mul] using!
      ((hc.tendsto 0).comp q.bend_high).mul (hx.comp q.loc_high)
  · filter_upwards [q.loc_high.eventually hg] with z hz
    rw [← mul_assoc, ← h.twist_add]
    exact hz

lemma Seed.limit_loc (s : Seed L t a ι) (q : Quill) :
    limitFil s.w (s.MC t.turn) (s.F ∘ t.mark ∘ q.loc) = s.limit :=
  (s.isLimitFil_loc q).eq

lemma block_twist {I : Type*} [Fintype I] [DecidableEq I] {J : I → Type*}
    [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] {A : ∀ i, Matrix (J i) (J i) ℂ}
    (hA : ∀ i, Quasi (A i)) (hB : Quasi (blockDiagonal' A)) (z : ℂ) :
    twist (blockDiagonal' A) z = blockDiagonal' fun i => twist (A i) z := by
  apply ext_of_mulVec_single
  intro k
  ext ⟨i,j⟩
  rw [block_vec]
  let L : Matrix (J i) (Sigma J) ℂ := of fun a b => if ⟨i,a⟩ = b then 1 else 0
  have proj (v : Sigma J → ℂ) : L *ᵥ v = fun a => v ⟨i,a⟩ := by
    ext; simp [mulVec,dotProduct,L]
  have he : L * blockDiagonal' A = A i * L := by
    apply ext_of_mulVec_single
    intro k'
    rw [← mulVec_mulVec,← mulVec_mulVec,proj,proj]
    exact funext fun _ => block_vec ..
  have H := congrArg (fun M => M *ᵥ Pi.single k 1) (hB.intertwine (hA i) he z)
  rw [← mulVec_mulVec,← mulVec_mulVec,proj,proj] at H
  exact congrFun H j

lemma Batch.limit_eq (b : Batch L t a) (q : b.J → Quill) :
    limitFil b.w b.monC (b.F ∘ b.points q) = b.limit := by
  choose g x hf hx hg using fun i => (b.seed i).isLimitFil_loc (q i)
  refine IsLimitFil.eq
    ⟨fun z => blockDiagonal' (fun i => g i z), _, block_frames hf, ?_, ?_⟩
  · exact (continuous_id.matrix_blockDiagonal'.tendsto x).comp
      (tendsto_pi_nhds.mpr hx)
  · have h := (b.cusp q).quasi
    rw [b.monC_apply] at h ⊢
    filter_upwards [eventually_all.mpr hg] with z hz
    rw [block_twist (fun i => (b.seed i).cusp.quasi) h z, ← blockDiagonal'_mul]
    exact block_frames hz

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
