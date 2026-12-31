module

public import OAI.NumberTheory.Langlands.Arch.Rect.Section
public import OAI.NumberTheory.Langlands.Arch.Detection
import OAI.NumberTheory.Langlands.Arch.Rect.Nonzero
import OAI.NumberTheory.Langlands.Arch.Boundary.Vanish
import OAI.NumberTheory.Langlands.MGL.BinaryTop

/-!
# Frame test detection and boundary vanishing

A Whittaker functional nonzero on one of the frame test sections is nonzero
already on a section compactly supported in the induction cell.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Arch.Rect

open _root_.MeasureTheory MGL Set _root_.Topology
open scoped Matrix.Norms.Elementwise

attribute [local instance low] archAlgebra LocalFld.finiteDimensional

variable {K : Type} [NontriviallyNormedField K] {m : ℕ}

def front (X : Mat m K) := X.submatrix id Fin.castSucc

def back (X : Mat m K) :=
  column (fun i => ((front X)⁻¹ * X) i (Fin.last m))

abbrev Cell (m : ℕ) (K : Type) [CommRing K] := (lastBlocks m).unipotent K

lemma back_recovers (h : MGL m K) (y : Cell m K) :
    back (h.val * rows y.val) = y.val := by
  have eig := (lastBlocks m).mem_unipotent.mp y.property
  have e (i j : Fin m) :
      y.val.val i.castSucc j.castSucc = (1 : Matrix (Fin m) (Fin m) K) i j := by
    have hj : (lastBlocks m).idx j.castSucc = false := (Blocks.idx_bin_eq_false ..).mpr j.isLt
    rw [eig (by rw [hj]; exact Bool.false_le _)]
    simp [Matrix.one_apply]
  have f : front (h.val * rows y.val) = h.val := by
    ext i j
    simp [front,Matrix.mul_apply,rows,e, Matrix.one_apply]
  have t : h.val⁻¹ * (h.val * rows y.val) = rows y.val := by
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp h.isUnit),
      Matrix.one_mul]
  rw [back,f,t]
  ext i j
  refine Fin.lastCases ?_ (fun a => ?_) i
  · have hl : (lastBlocks m).idx (Fin.last m) = true := (Blocks.idx_bin_eq_true ..).mpr le_rfl
    rw [apply_last_of_mem_mirab (column_mem_mirab _), eig (by rw [hl]; exact Bool.le_true _)]
  · refine Fin.lastCases ?_ (fun b => ?_) j
    · rw [column_apply_last]; rfl
    · rw [column_apply_castSucc, e]

lemma continuous_back {X : Mat m K} (h : (front X).det ≠ 0) :
    ContinuousAt back X := by
  have c : ContinuousAt (fun Y : Mat m K => (front Y)⁻¹) X := by
    refine (continuousAt_matrix_inv _ ?_).comp (f:=front) ?_
    · simpa [Ring.inverse_eq_inv'] using continuousAt_inv₀ h
    · unfold front; fun_prop
  unfold back
  fun_prop

variable [LocalFld K] [IsArch K] [MeasurableSpace K] [BorelSpace K] [HasArchRecur]
    {σ : HilbRep (MGL m K)} {χ : LocalChar K} {Φ : Test m K}

lemma packet_compact (h : Valid Φ) (s : ∀ X ∈ tsupport Φ, (front X).det ≠ 0) (v : σ) :
    HasCompactSupport (fun y : Cell m K => sec σ χ (packetSection σ χ h v) y.val) := by
  have emb : IsClosedEmbedding (fun y : Cell m K => y.val) :=
    (lastBlocks m).isClosed_unipotent.isClosedEmbedding_subtypeVal
  have d := emb.isCompact_preimage (h.compact.image_of_continuousOn
    (fun X hx => (continuous_back (s X hx)).continuousWithinAt))
  refine d.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ d.isClosed)
  intro y hy
  by_contra hz
  have e (r : MGL m K) : Φ ((r⁻¹).val * rows y.val) = 0 := by
    by_contra he
    exact hz ⟨_,subset_closure he,back_recovers _ _⟩
  exact hy (by simp only [sec_packet,send,e,zero_smul,integral_zero,smul_zero])


lemma packet_congr {Ψ : Test m K} (h : Valid Φ) (h' : Valid Ψ) (v : σ) (e : Φ = Ψ) :
    packetSection σ χ h v = packetSection σ χ h' v := by
  cases e; rfl

/-- A continuous operator, correct on tests supported within a fixed compact.
Choose a margin for right translations near the identity. -/
lemma local_operator (v : σ) {C} (c : IsCompact C) (i : C ⊆ locus m K) :
    ∃ L : Test m K →L[ℂ] (lift σ χ).Smooth,
      (∀ (Φ : Test m K), tsupport Φ ⊆ C →
        ∃ h : Valid Φ, L Φ = packetSection σ χ h v) ∧
      ∀ᶠ u in 𝓝 (1 : unip (m+1) K),
        ∀ (Φ : Test m K), tsupport Φ ⊆ C →
          (lift σ χ).sρ u.val (L Φ) = L (pull 1 u.val Φ) := by
  obtain ⟨D,d,d1⟩ := exists_compact_mem_nhds (1 : MGL (m+1) K)
  obtain ⟨R,r,l,s⟩ := saturate d c i
  obtain ⟨β,b,-,e,-⟩ := plateau r isOpen_locus l (Subset.refl _)
  obtain ⟨L,f⟩ := packet_clm σ χ b v
  have msk (k) (hk : k ∈ D) (Φ : Test m K) (hi : tsupport Φ ⊆ C) :
      mask β (pull 1 k Φ) = pull 1 k Φ := by
    ext x
    simp only [mask_apply,pull_apply, inv_one,Units.val_one,Matrix.one_mul]
    by_cases z : Φ (x * k.val) = 0
    · rw [z,mul_zero]
    · rw [e x (s k hk x (hi (subset_closure z))),one_mul]

  have spec (Φ : Test m K) (hi : tsupport Φ ⊆ C) :
      ∃ h : Valid Φ, L Φ = packetSection σ χ h v := by
    have me := msk 1 (mem_of_mem_nhds d1) Φ hi
    rw [pull_one] at me
    have hv : Valid Φ := ⟨c.of_isClosed_subset (isClosed_tsupport _) hi,hi.trans i⟩
    exact ⟨hv,(f _).trans (packet_congr _ _ _ me)⟩
  refine ⟨L, spec, ?_⟩
  filter_upwards [((continuous_subtype_val (p:=(· ∈ unip (m+1) K))).tendsto 1) d1]
    with u hu Φ hi
  obtain ⟨h,he⟩ := spec Φ hi
  have t : zeta m χ u.val = 1 := twist_unip ..
  rw [he,sρ_packet,t,one_smul,f]
  exact packet_congr _ _ _ (msk _ hu Φ hi).symm

public lemma packet_detected {ψ : AddCharacter K} (hψ : ψ ≠ 1)
    {T : (lift σ χ).Smooth →L[ℂ] ℂ} (hT : T ∈ wh ψ (lift σ χ))
    (h : Valid Φ) (v : σ) (hn : T (packetSection σ χ h v) ≠ 0) :
    Detected (lastBlocks m) T := by
  obtain ⟨L,s,t⟩ := local_operator (χ:=χ) v h.compact h.sub
  have w : Boundary.Whittaker (tsupport Φ) ψ (T.comp L) := by
    filter_upwards [t] with u hu f g hf e
    have hg : g = pull 1 u.val f := by
      ext x
      rw [e,pull_apply,inv_one,Units.val_one,Matrix.one_mul]
    change T (L g) = _
    rw [hg, ← hu f hf]
    exact hT u _
  by_contra nd
  have hz : T (L Φ) = 0 := by
    refine w.vanish (Nat.lt_succ_self m) hψ h.compact ?_ (Subset.refl _)
    intro f hf
    obtain ⟨hv,hf'⟩ := s f (hf.trans inter_subset_left)
    change T (L f) = 0
    rw [hf']
    by_contra nz
    exact nd ⟨_,packet_compact hv (fun _ hx => (hf hx).2) v,nz⟩
  obtain ⟨_,he⟩ := s Φ (Subset.refl _)
  exact hn (by rwa [he] at hz)

end OAI.NumberTheory.Langlands.Arch.Rect
