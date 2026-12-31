module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.RootBasic
public import OAI.ArithmeticGeometry.Langlands.BranchAPI

/-!
# Actual points of the motion parameter
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open ArithmeticGeometry.Langlands

open AinfOrder

variable {p : ℕ} [Fact p.Prime] {F : GField}
variable {δ : ℚ} {y : AinfC p}

lemma Thick.phi (hy : Thick δ y) (k : ℤ) :
    Thick ((p : ℚ)^k * δ) (boxPhi p k y) := by
  rw [Thick, ← boxPhi_boxBracket]; exact map_dvd _ hy

lemma exists_sharp (x : Cp p) : ∃ z : Tilt p (Cp p), Tilt.sharp z = x := by
  choose f hf using fun y : Cp p ↦ IsAlgClosed.exists_pow_nat_eq y (Fact.out : p.Prime).pos
  refine ⟨⟨fun n ↦ f^[n] x, ?_⟩, rfl⟩
  intro n
  rw [Function.iterate_succ_apply', hf]

namespace Request

variable [BoxBranchAPI] {r : Request F} {ι : F →+* Cp p} {e : ℕ} {k : ℤ} {h : F.G}

lemma At.motionInfo (hl : r.At ι e) (hy : IsRoot y) :
    BoxMotionInfo (r.sheet ι) r.π e y := by
  obtain ⟨δ,hδ,hy⟩ := hy
  exact (BoxBranchAPI.sheet hl 0).motionInfo hδ hy

lemma Local.boxLetter (hl : r.Local ι) (hy : IsRoot y) : BoxLetter p (r.letter ι y) := by
  obtain ⟨e,hl⟩ := hl
  exact (hl.motionInfo hy).letter

lemma Return.uniform (hw : r.Return ι k h) (hl : r.At ι e) : Uniform (σ ι h) r.π e :=
  (BoxBranchAPI.sheet hl 0).uniform hw

lemma Return.assoc (hw : r.Return ι k h) (hl : r.Local ι) (hy : IsRoot y)
    (eq : (Ainf.thetaIterate p (Cp p) (-k) y : Cp p) = σ ι h r.π) :
    Associated (r.letter ι y) (twig ι k h) := by
  obtain ⟨δ,hδ,hy⟩ := hy
  obtain ⟨e,hl⟩ := hl
  rw [letter, show r.sheet ι = _ from hw]
  exact (BoxBranchAPI.sheet (hw.uniform hl) (-k)).assoc hδ hy eq
omit [BoxBranchAPI] in
private lemma invsymm {R : Type*} [CommRing R] (e : R ≃+* R) : e⁻¹ = e.symm := rfl

omit [BoxBranchAPI] in
private lemma norm_frob {z : unitBall (Tilt p (Cp p))} {d : ℝ}
    (hz : ‖z‖ = pRad p d) (k : ℤ) :
    ‖(AG.pfrobEquiv _ p ^ k) z‖ = pRad p ((p:ℝ)^k * d) := by
  have hp := (Fact.out : p.Prime).pos
  have mul (a : ℝ) (n : ℕ) : pRad p a ^ p ^ n = pRad p ((p:ℝ)^n * a) := by
    rw [pRad,pRad, ← Real.rpow_mul_natCast (by positivity), Nat.cast_pow, neg_mul,mul_comm a]
  rcases k with n | n
  · change ‖(AG.pfrobEquiv _ p ^ (n:ℤ)) z‖ = pRad p ((p:ℝ)^(n:ℤ) * d)
    rw [zpow_natCast,Witt.pfrobEquiv_pow_apply,norm_pow,hz,mul,zpow_natCast]
  · let m := n+1
    change ‖(AG.pfrobEquiv _ p ^ (-(m:ℤ))) z‖ = pRad p ((p:ℝ)^(-(m:ℤ)) * d)
    apply pow_left_inj₀ (norm_nonneg _) (pRad_nonneg p _) (pow_ne_zero m hp.ne') |>.mp
    rw [mul,zpow_neg,zpow_natCast, ← norm_pow, ← Witt.pfrobEquiv_pow_apply,
      invsymm,RingEquiv.apply_symm_apply,hz,zpow_neg,zpow_natCast,
      mul_inv_cancel_left₀ (by positivity)]

lemma Return.actualTeich (hw : r.Return ι k h) (hl : r.At ι e) :
    ∃ w : Tilt p (Cp p), ‖w‖ = pRad p ((p:ℝ)^k / e) ∧
      Thick ((p : ℚ)^k / e) (cpTeich w) ∧ ∀ d, r.Hits ι k h (cpTeich w) d := by
  obtain ⟨z,hz⟩ := exists_sharp (σ ι h r.π)
  have he := (hw.uniform hl).pos
  have hn : ‖z‖ = pRad p (1/e) := by rw [← Tilt.norm_sharp, hz, (hw.uniform hl).norm]
  have hz1 : ‖z‖ ≤ 1 := by rw [← pRad_zero p, hn]; exact (pRad_strictAnti p).antitone (by positivity)
  let w : unitBall (Tilt p (Cp p)) := (AG.pfrobEquiv _ p ^ k) ⟨z,hz1⟩
  have hwn : ‖w.val‖ = pRad p ((p:ℝ)^k / e) := by
    rw [div_eq_mul_one_div]; exact norm_frob (z := ⟨z,hz1⟩) hn k
  have hp := (Fact.out : p.Prime).pos
  have hd : 0 < (p:ℚ)^k / e := by positivity
  have ht := thick_cpTeich (z := w.val) hd.le (by push_cast; exact hwn.le)
  refine ⟨_,hwn,ht,fun d ↦ slice_assoc (hw.assoc ⟨e,hl⟩ (ht.isRoot hd) ?_)⟩
  change (Ainf.theta p (Cp p) ((Witt.frob ^ (-k)) _) : Cp p) = _
  unfold w
  rw [cpTeich_coe,Witt.frob_zpow_teichmuller,zpow_neg,invsymm,
    RingEquiv.symm_apply_apply,Ainf.theta_teichmuller,Tilt.coe_sharpInt]
  exact hz

lemma Return.actual (hw : r.Return ι k h) (hl : r.At ι e) :
    ∃ y, Thick ((p : ℚ)^k / e) y ∧ ∀ d, r.Hits ι k h y d := by
  obtain ⟨_,_,hs,ht⟩ := hw.actualTeich hl
  exact ⟨_,hs,ht⟩

lemma At.actual (hl : r.At ι e) :
    ∃ y, Thick (1/e) y ∧ ∀ d, r.Hits ι 0 r.g y d := by
  simpa only [zpow_zero] using (r.return_self ι).actual hl

end Request
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
