module

public import OAI.ArithmeticGeometry.Langlands.BranchAPI

public import OAI.NumberTheory.Langlands.Cyc.Contact
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.SoloLeg.Leg
import OAI.NumberTheory.Langlands.Cyc.CycloBase
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Hit
import OAI.NumberTheory.Langlands.Witt.BracketTheory

/-! Cyclotomic deformation is the scalar leg of the Flow on a specific root input. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Cyc

open ArithmeticGeometry.Langlands

open ArithmeticIntersections.Mixed

variable {p : ℕ} [Fact p.Prime] {z t : K p}

/-- Root input, giving p - root = B. -/
def thread (z : K p) : AinfC p := p - B z

lemma bracket (d : ℚ) (hd : 0 ≤ d) {x : AinfC p} (hx : x ∈ ideal p (d * Real.log p)) :
    boxBracket p d ∣ x := by
  have hp := (Fact.out : p.Prime).one_lt
  rw [ideal, mul_div_cancel_right₀ _ (Real.log_pos (by exact_mod_cast hp)).ne'] at hx
  rw [boxBracket_eq]
  have e : Depth p (boxTilt p d).val d := by
    rw [Depth, boxTilt_val p hd, Tilt.norm_scale]
  exact (Witt.mem_bracket_iff_dvd_of_scaled _ e ⟨_, mul_inv_cancel₀ e.ne_zero, e.inv⟩ x).mp hx

lemma thread_thick {d : ℚ} (hd : 0 ≤ d) (h : Tall (d * Real.log p) z) :
    Thick d (thread z) :=
  dvd_sub_comm.mpr (bracket d hd h)

lemma thread_root (h : Disk z) : IsRoot (thread z) := by
  rcases eq_or_ne z 0 with rfl | h0
  · exact ⟨1, by decide, thread_thick zero_le_one .zero⟩
  have g : Good z := ⟨h, h0⟩
  obtain ⟨d,hd,hq⟩ := exists_rat_btwn (div_pos g.vpos (logpos p))
  have hd' := Rat.cast_pos.mp hd
  exact ⟨_, hd', thread_thick hd'.le (Tall.mono g.tall ((lt_div_iff₀ (logpos p)).mp hq).le)⟩

lemma thread_base (k : ℤ) :
    Ainf.thetaIterate p (Cp p) (-k) (thread (base p k)) = p := by
  rw [thread, map_sub, map_natCast, sub_eq_self]
  apply zero_dvd_iff.mp
  refine dvd_trans ?_ (map_dvd _ (B_base_assoc p k).symm.dvd)
  rw [zero_dvd_iff, Ainf.thetaIterate, RingHom.comp_apply, zpow_neg]
  exact ((congrArg _ ((Witt.frob ^ k).symm_apply_apply _)).trans (generator_flat p).1)

variable [BoxBranchAPI]
variable (m : SoloLeg) (ι : (⊥ : GField) →+* Cp p)

lemma thread_hits (k : ℤ) (d : ℚ) :
    (m.req p).Hits ι k 1 (thread (base p k)) d := by
  have s : (m.req p).Return ι k 1 := by
    obtain ⟨τ,h⟩ := (BoxBranchAPI.branch (σ ι 1) 0).sheet_represent (-k)
    rw [SoloLeg.hom_ext p τ (σ ι 1)] at h
    exact h.symm
  apply (s.hits_iff (m.legal p ι) (thread_root (good_base p k).1) d).mpr
  rw [Request.error, thread_base]
  simp [SoloLeg.req]
  exact (pRad_pos ..).le

omit [BoxBranchAPI] in
private theorem idem_mem {R : Type} [CommRing R] {e f g u : R} (I : Ideal R)
    (he : IsIdempotentElem e) (hf : 1 - e + e * f ∈ I) (hd : g - u * f ∈ I) :
    1 - e + e * g ∈ I := by
  have : (1 - e + e * u) * (1 - e + e * f) + e * (g - u * f) = 1 - e + e * g := by
    change e * e = e at he
    linear_combination ((u-1)*(f-1)) * he
  exact this ▸ I.add_mem (I.mul_mem_left _ hf) (I.mul_mem_left _ hd)

open AinfOrder

lemma thread_close {d : ℚ} (hd : 0 ≤ d) (hz : Disk z) (ht : Disk t)
    (h : Contact (d * Real.log p) z t) :
    (m.req p).Close ι (thread z) (thread t) d := by
  rw [(m.legal p ι).close_iff (thread_root hz) (thread_root ht)]
  let e := sheetIdem p ((m.req p).sheet ι)
  have he : IsIdempotentElem e := (BoxBranchAPI.branch (σ ι 1) 0).idem
  let φ := algebraMap (AinfC p) (AinfOrder p (⊥ : GField))
  have tag (x : K p) : (m.req p).letter ι (thread x) = 1 - e + e * φ (B x) := by
    simp [Request.letter, motion, SoloLeg.req, thread, e, φ]
  rw [tag, tag]
  obtain ⟨u,hu⟩ := h.symm
  refine idem_mem (u := φ u.val) _ he slice_first ?_
  rw [← map_mul, ← map_sub]
  exact Ideal.mem_of_dvd _ (map_dvd φ (bracket d hd hu)) slice_second

end OAI.NumberTheory.Langlands.Cyc
