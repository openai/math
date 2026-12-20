module
public import OAI.NumberTheory.HeckeWeil.G.Degenerate
public import OAI.NumberTheory.HeckeWeil.G.Reduction

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

/-! # Stable degeneration -/

open OAI.NumberTheory.HeckeWeil.AR Filter

section
variable {F : Frame} {A B : F} {W : Web F} [Lat W] [Conic W]
variable {D x y : W A}

lemma Touch.ten (h : Touch D x y) (z : W B) :
    Touch (D ⊗ᵍ 0) (x ⊗ᵍ z) (y ⊗ᵍ z) := by
  simpa only [Touch, ← ten_dil, dil_zero, ← ten_cadd, Web.dist_ten_r] using! h

variable [Copies F] [Blocks W]

lemma Clocked.ten (h : Clocked D y) (z : W B) :
    Clocked (D ⊗ᵍ 0) (y ⊗ᵍ z) := by
  intro t ht ε hε
  obtain ⟨M, fin, p, d, hp, e, k⟩ := h t ht ε hε
  refine ⟨M, fin, fun f => p f ⊗ᵍ 0, d, by intros; simp [hp, Lat.shift_ten], ?_, ?_⟩
  · rwa [← ten_dil, dil_zero, Web.dist_ten_r]
  · intro I m f
    obtain ⟨g, gy, gp⟩ := k I m f
    refine ⟨(F.assoc ..)⁻¹ᵍ ≫ᵍ (g ⊠ᵍ F.id B) ≫ᵍ F.assoc .., by simp [gy], ?_⟩
    rw [← Blocks.stack_ten, ← gp]
    have e' := Blocks.stack_ten I (fun i => (anchor (f i) : W A)) (W.o B)
    simp only [anchor, Lat.shift_ten, Web.ten_zero] at e'
    unfold anchor
    rw [← e', Web.act_seq, Web.inv_act, Web.act_seq, Web.act_par, Web.act_id]

end

variable {P : Type} {ν : P → ℝ} {S : Bare ν} {T : Tests S}
variable {s : Finset P} {A : S.F} {D x y : S.X A} {a t : ℝ}

lemma ChargeBound.degenerate (h : ChargeBound T s x a)
    (hc : Clocked D y) (hg : Touch D x y) (ht : 0 ≤ t) :
    ChargeBound T s y (a - S.gain s x (AR.dil t D)) := by
  intro I
  have f := (h.addClock I).swap.fee_degenerate (hc.ten _) (hg.ten _) ht
  rw [← ten_dil, dil_zero, S.gain_ten, S.gain_zero, add_zero] at f
  exact f.swap

lemma reduction_clock (hc : Clocked D y) (hg : Touch D x y) (ht : 0 ≤ t) :
    Reduction T s x y (S.gain s x (dil t D)) := by
  intro _ z _ h
  have f := h.degenerate (hc.ten z) (hg.ten z) ht
  rwa [← ten_dil, dil_zero, S.gain_ten, S.gain_zero_right, add_zero] at f

theorem clockAPI : ClockAPI where
  degen hc hg z a h := ((reduction_clock hc hg (le_refl (0 : ℝ)) z h.swap).mono
    (sub_le_self a (Bare.gain_nonneg ..))).swap

lemma Proto.degenerate {h : HeightFn S} (H : Proto T h)
    (hc : Clocked D y) (hg : Touch D x y) (ht : 0 ≤ t) (s : Finset P) :
    h y + ↑(S.gain s x (dil t D)) ≤ h x := by
  classical
  apply H.transfer
  filter_upwards [eventually_ge_atTop s] with u hu
  exact (reduction_clock hc hg ht).mono (S.gain_subset s hu x _)

end OAI.NumberTheory.HeckeWeil.G
