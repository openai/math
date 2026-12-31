module

public import OAI.NumberTheory.Langlands.Latch
public import OAI.NumberTheory.Langlands.GradeSplit
import OAI.NumberTheory.Langlands.Grading.GradeMono
import OAI.NumberTheory.Langlands.RelA.Conveys

/-! Grading the board by one coordinate isolates latched cuts per edge. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

variable {D : Ac} [Abel D]
variable {ι κ : Type} [Fintype ι] [LinearOrder ι]

namespace Split

theorem stable_product_graded [Finite κ] {X : D} (S : Split X (ι × κ)) {a}
    (ha : (S.map Prod.snd).Stable a) :
    S.Stable ((S.map Prod.fst).grading.grSub a) := by
  let T := S.map Prod.fst
  let U := S.map Prod.snd
  have hb : T.grading.Blockwise U U := by
    apply Split.grading_blockwise
    intro s t
    apply Mor.ext
    intro x
    rw [Mor.seq_apply,Mor.seq_apply]
    change S.proj (Prod.snd ⁻¹' s) (S.proj (Prod.fst ⁻¹' t) x) =
      S.proj (Prod.fst ⁻¹' t) (S.proj (Prod.snd ⁻¹' s) x)
    rw [proj_proj,proj_proj,Set.inter_comm]
  rw [stable_iff]
  rintro ⟨i,j⟩ x hx
  have h : U.proj {j} (T.proj {i} x) ∈ T.grading.grSub a :=
    hb.grSub ha {j} ((T.grading.stable_grSub a) {i} hx)
  change S.proj (Prod.snd ⁻¹' {j}) (S.proj (Prod.fst ⁻¹' {i}) x) ∈ _ at h
  rwa [proj_proj, show (Prod.snd ⁻¹' {j}) ∩ (Prod.fst ⁻¹' {i}) = {(i,j)} from by
    ext ⟨_,_⟩; simp [and_comm]] at h

end Split

namespace Panel
variable {C : Ac} [Abel C] [Measured C] [Measured D]
variable {Ω : Type} (P : Panel Ω C D) {X : C} (L : Layout X ι)

def bobbin (a : P.Board L) : P.Board L :=
  (P.J.splitMap L.split).grading.grSub a

def comb (x : Sb (P.J X)) : Sb (P.J X) :=
  P.stamp L (P.bobbin L ((P.J.relMap L.pack).flip.push x))

theorem bobbin_dist (a b) :
    dist (P.bobbin L a) (P.bobbin L b) ≤ dist a b := Grading.dist_grSub ..

theorem comb_dist (x y) :
    dist (P.comb L x) (P.comb L y) ≤ dist x y :=
  (RelA.dist_push_right ..).trans ((P.bobbin_dist ..).trans (RelA.dist_push_right ..))

theorem comb_gap (x y) :
    gap (P.comb L x) (P.comb L y) ≤ gap x y :=
  (RelA.gap_push ..).trans ((Grading.gap_grSub ..).trans (RelA.gap_push ..))

theorem comb_stamp (a) :
    dist (P.comb L (P.stamp L a)) (P.stamp L (P.bobbin L a)) ≤ L.defect (len C) :=
  (RelA.dist_push_right ..).trans ((P.bobbin_dist ..).trans
    ((RelA.dist_push_push ..).trans (P.scales_J.defect_eq _).le))

theorem comb_stamp_align {M : Layout X ι} {ε : ℝ} (h : M.Aligns (len C) L ε) (a) :
    dist (P.comb L (P.stamp M a)) (P.stamp M (P.bobbin M a)) ≤
      L.defect (len C) + 3*ε := by
  obtain ⟨R,hr,hd,he,-⟩ := h
  let R' := P.J.relMap R
  have h₁ b : dist (P.stamp M b) (P.stamp L (R'.push b)) ≤ ε := by
    unfold stamp R'
    rw [← RelA.seq_push,← P.exactJ.relMap_seq]
    exact (RelA.dist_push_left ..).trans ((P.scales_J.dist₁_eq ..).le.trans he)
  have h₂ : dist (P.bobbin L (R'.push a)) (R'.push (P.bobbin M a)) ≤ ε := by
    have hb := Grading.dist_push (P.J.splitMap M.split).grading (P.J.splitMap L.split).grading R' a
    rw [(P.J.relMap_blockwise hr).grade] at hb
    exact hb.trans ((P.scales_J.defect_eq _).le.trans hd)
  have h₃ : dist (P.comb L (P.stamp M a)) (P.stamp L (P.bobbin L (R'.push a))) ≤
      ε + L.defect (len C) :=
    (dist_triangle ..).trans (add_le_add ((P.comb_dist ..).trans (h₁ a)) (P.comb_stamp ..))
  rw [show _ + 3*ε = ε + L.defect (len C) + (ε + ε) from by ring]
  exact (dist_triangle ..).trans (add_le_add h₃ ((dist_triangle ..).trans (add_le_add
    ((RelA.dist_push_right ..).trans h₂) ((dist_comm ..).le.trans (h₁ _)))))

variable {L P}
variable [Finite κ]

theorem Latch.comb {M : Layout X (ι × κ)} {ε δ : ℝ} {x y} {e : κ → Equiv.Perm Ω}
    (ha : P.Latch (M.map Prod.snd) e x y δ)
    (hf : M.Refines (len C) L Prod.fst ε) :
    P.Latch M (e ∘ Prod.snd) (P.comb L x) (P.comb L y) (L.defect (len C) + 3*ε + δ) := by
  obtain ⟨a,ha,hx,hy⟩ := ha
  let N := M.map Prod.fst
  let f : ι × κ → Equiv.Perm Ω := e ∘ Prod.snd
  have htw : P.twist M f a = P.twist (M.map Prod.snd) e a :=
    congrArg (fun i : IsoA _ _ => i.hom.push a) (P.splitGate_map M.split Prod.snd e).symm
  have hle : P.twist M f (P.bobbin N a) ≤ P.bobbin N (P.twist M f a) := by
    rintro _ ⟨x,hx,rfl⟩
    exact ((P.splitGate_blockwise M.split f).map Prod.fst).maps.sends
      (A := a) (B := P.twist M f a) (fun _ h => ⟨_,h,rfl⟩) hx
  refine ⟨P.bobbin N a,(P.J.splitMap M.split).stable_product_graded ha,?_,?_⟩
  · exact (dist_triangle ..).trans (add_le_add
      ((dist_comm ..).le.trans (P.comb_stamp_align L (M := N) hf a)) ((P.comb_dist ..).trans hx))
  · apply (gap_mono_left ((P.J.relMap M.pack).push_mono hle) _).trans
    rw [htw]
    exact (gap_triangle ..).trans (add_le_add ((gap_le_rdist ..).trans
      ((dist_comm ..).le.trans (P.comb_stamp_align L (M := N) hf _))) ((P.comb_gap ..).trans hy))

end Panel
end OAI.NumberTheory.Langlands
