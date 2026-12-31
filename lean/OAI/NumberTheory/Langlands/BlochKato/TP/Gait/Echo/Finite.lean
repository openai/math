module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.SignedSource
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.Paint
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Deck
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.SeamMass
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.PaletteOK
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Tone
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.TestAPI

/-!
# Subtracting a short seam by a finite-stage Grip kernel
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo

open Analysis.Langlands

open Studio

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {P : Packets K} {e : Seam K} {i j : ℕ}

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
lemma seam_mass {F : Profile K} (hf : ∀ z, F z = e z) :
    e.mass = F.mass ∧ e.flip.mass = F.dual.mass := by
  have hf' : ∀ z, F.dual z = e.flip z := by
    intro z
    rw [Profile.dual_apply, hf, Seam.flip_apply, Real.exp_neg,
      mul_comm, div_eq_mul_inv]
    rfl
  unfold Profile.mass
  rw [funext hf, funext hf']
  exact ⟨rfl, rfl⟩

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
lemma grip_width {x y : Pole K} (h : e.Grip x y) (hx : x ≠ 0) (hy : y ≠ 0)
    (he : 0 ≤ e) (ce : HasCompactSupport e) :
    Pole.width x ≤ e.mass ∧ Pole.width y ≤ e.flip.mass := by
  let F : Profile K := ⟨_, IsSignal.of_continuous e.continuous ce, he⟩
  have hf : ∀ z, F z = e z := fun _ => rfl
  obtain ⟨a, b, ha, hb, rfl, rfl, h⟩ := h
  have t : Tests F a b := by
    refine ⟨ha, hb, fun z w u v => ?_⟩
    rw [Profile.dual_apply, le_div_iff₀ (TimeGroup.scale_pos _), mul_inv_rev, inv_inv, hf,
      mul_comm]
    have g : (w * z⁻¹).scale = Real.exp (-(z * w⁻¹).1.toAdd) := by
      rw [show w*z⁻¹ = (z*w⁻¹)⁻¹ by simp, TimeGroup.scale_inv, Real.exp_neg]
      rfl
    rw [g]
    exact ⟨(le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le v.le)).trans (h z w u v),
      (le_add_of_nonneg_left u.le).trans (h z w u v)⟩
  rw [Pole.width_anchor, Pole.width_anchor]
  rw [(seam_mass hf).1, (seam_mass hf).2]
  exact ⟨t.width_left (fun h => hy (by rw [h, map_zero])),
    t.dual.width_left (fun h => hx (by rw [h, map_zero]))⟩


variable {d : Paint K}

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
private lemma corner_wide {b : ℕ → ℝ} (nd : P.Null d)
    (hw : ∀ k, 0 ≤ (P.bed b).w d k) (ne : i ≠ j) {x y : Pole K}
    (hx : Pole.width x ≤ (P.bed b).w d i) (hy : Pole.width y ≤ (P.bed b).w d j) :
    (P.bed b).Wide (d - mark i x - mark j y) := by
  apply P.hot_of_null _ _ (fun r _ => (nd.sub (P.null_mark _ _)).sub (P.null_mark _ _) r)
  intro k _
  rw [Bed.w_sub, Bed.w_sub, Bed.shift_mark, Bed.shift_mark, Packets.bed_pole, Packets.bed_pole]
  rcases eq_or_ne k i with rfl|ki
  · simpa only [Finsupp.single_eq_of_ne ne, Finsupp.single_eq_same, sub_zero, sub_nonneg]
  rw [Finsupp.single_eq_of_ne ki, sub_zero]
  rcases eq_or_ne k j with rfl|kj
  · simpa only [Finsupp.single_eq_same, sub_nonneg]
  simpa only [Finsupp.single_eq_of_ne kj, sub_zero] using hw k


/-- On sufficiently wide null twists, recognize the seam kernel exactly via saturation. -/
lemma sat_sub_seam {E : Point} {S : Signed P E} {c : Catalog (Profile K) (Pole K)}
    (s : S.OK c) (pos : 0 ≤ S.t.w)
    (deck : P.Deck S.t.w (P.paint S.t.w S.W))
    (ne : i ≠ j) (he : 0 ≤ e) (ce : HasCompactSupport e)
    (nd : P.Null d) (hw : ∀ k, 0 ≤ S.bed.w d k)
    (hi : e.mass ≤ S.bed.w d i) (hj : e.flip.mass ≤ S.bed.w d j) :
    S.bar.sat S.W (d - seam i j e) = S.J i j e.Grip d := by
  have sub : S.bar.sat S.W (d - seam i j e) ≤ S.W d := by
    rw [← s.sat pos nd]
    exact Bar.sat_mono (sub_le_self d (seam_nonneg he))
  refine le_antisymm (S.le_J.mpr ⟨sub, fun x y grip => ?_⟩) (s.J_sat nd ne he)
  rcases eq_or_ne x 0 with rfl|hx
  · rw [map_zero, sub_zero]
    exact sub.trans le_sup_left
  rcases eq_or_ne y 0 with rfl|hy
  · rw [map_zero, sub_zero]
    exact sub.trans le_sup_right
  obtain ⟨wx, wy⟩ := grip_width grip hx hy he ce
  have t := (P.dye_paint _ _).tone (s.source pos).toSeed deck.loom.toAligned.alit
    (mark_nonneg.mpr grip.left)
    (deck.monic (.marks ne.symm grip.right grip.left))
    (deck.grip ne he ce grip.left grip.right grip) (d - seam i j e)
  rw [sub_add_cancel] at t
  rw [← s.sat pos (nd.sub (P.null_mark _ _)), ← s.sat pos (nd.sub (P.null_mark _ _))]
  exact t (corner_wide nd hw ne (wx.trans hi) (wy.trans hj))

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo
