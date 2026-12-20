module

public import OAI.NumberTheory.BSD.RADCOM.C11.World.Compare
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.TransferDefs
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Transfer
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Basic

/-!
# Moving a comparison

* Transfer through an embedding (may also rescale).
* Enlarging the horizontal competition using a retraction.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Deg.Compare

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Set MeasureTheory

variable {L M : Type*} [RankLat L] [RankLat M]
    {d h : Deg L ℝ} {vis : Set L} {β c : ℝ}
    (q : d.Compare h vis β c)
include q

lemma transfer {d' h' : Deg M ℝ} {vis' : Set M} {r : ℝ} {f : L → M}
    (hd : d.Transfer d' r f) (hh : h.Transfer h' r f)
    (hv : vis' ⊆ f '' vis) :
    d'.Compare h' vis' β (r*c) := by
  intro A' T' H' hA hT hH t ε ht ht' hε
  obtain ⟨A,a,rfl⟩ := hd.exists_finReg hA
  obtain ⟨H,g,rfl⟩ := hh.exists_finReg hH
  obtain ⟨T,rfl⟩ := (hd.mem_range_pushF hd.pos).mpr (fun u =>
    image_subset_range f vis (hv (hT.mem u)))
  have b : SimpleOn vis T := by
    have b' := (hd.simpleOn_pushF_iff hd.pos).mp hT
    exact ⟨b'.simple, fun u => (hd.injective hd.pos).mem_set_image.mp (hv (b'.mem u))⟩
  obtain ⟨P,rP,hP⟩ := q a b g ht ht' (div_pos hε hd.pos)
  refine ⟨_,hd.finReg.mpr rP,?_⟩
  simp only [hd.fd a, hd.fd rP, hh.fd g, hd.dist_pushF_sq, smul_eq_mul]
  have u := mul_le_mul_of_nonneg_left hP hd.nonneg
  rw [mul_sub, mul_div_cancel₀ _ hd.pos.ne'] at u
  simpa only [mul_div_assoc, mul_sub, mul_add, mul_left_comm r] using u

lemma transfer_one {d' h' : Deg M ℝ} {vis' : Set M} {f : L → M}
    (hd : d.Transfer d' 1 f) (hh : h.Transfer h' 1 f)
    (hv : vis' ⊆ f '' vis) :
    d'.Compare h' vis' β c := by
  rw [← one_mul c]
  exact q.transfer hd hh hv

lemma retract {h' : Deg L ℝ} {R : L → L}
    (hb : 0 < β)
    (hR : Grade 1 R) (hvis : ∀ x ∈ vis, R x = x)
    (hdeg : ∀ x, h'.Reg x → h.Reg (R x) ∧ h'.deg x ≤ h.deg (R x))
    (hb₁ : h.deg ⊥ = 0) (hb₂ : h'.deg ⊥ = 0)
    (htop : h.deg ⊤ = h'.deg ⊤) :
    d.Compare h' vis β c := by
  intro A T H a b g t ε ht ht' hε
  have rH : h.FinReg (pushF R H) :=
    ⟨g.simple.pushF hR.toPush, fun u => by
      rw [hR.toPush.cut_pushF]
      exact (hdeg _ (g.mem u)).1⟩
  have hT : pushF R T = T :=
    cut_ext fun u => (hR.toPush.cut_pushF ..).trans (hvis _ (b.mem u))
  have hd := hR.toPush.dist_pushF_sq_le H T
  rw [hT, one_mul] at hd
  have he : h'.fd H ≤ h.fd (pushF R H) := by
    refine integral_mono (g.adm_of_bot hb₂).integrable (rH.adm_of_bot hb₁).integrable (fun u => ?_)
    rw [slab, slab, hR.toPush.cut_pushF, htop]
    exact sub_le_sub_right (hdeg _ (g.mem u)).2 _
  obtain ⟨P,rP,hP⟩ := q a b rH ht ht' hε
  refine ⟨P,rP,le_trans ?_ hP⟩
  exact sub_le_sub_right (sub_le_sub_right (sub_le_sub
    (add_le_add_right he _) (div_le_div_of_nonneg_right hd (by positivity))) _) _

end OAI.NumberTheory.BSD.RADCOM.Deg.Compare
