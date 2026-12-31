module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Lintel.Post
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.SeamWard

/-!
# Defect over seam
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y.Lintel

open ED Pad Shape
open Cap hiding Cost

variable {R : Type} [CommRing R] [Algebra K0 R] [IsReduced R]
variable {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
variable [IsOrderedAddMonoid P] [PosSMulMono ℝ P]
variable {A : Chart P} {w : Widths} {B : Budget R (Cost P)}
variable {E : Point} [Module E.R R]
variable [B.toSpectrum.Resonates E] [B.FiniteLength E] [B.Scalar]
variable [SMulCommClass K0 E.R R] [Quartic] [Package] [RadAPI]
variable {M : ℕ} [NeZero M]

theorem get_seam (pack : Pack.Statement) (h : Excellent A w B E)
    (X : Lintel P) (ne : X.x ≠ X.y) (apart : Apart X.p X.a) (unit : A.width X.a = 1)
    (nn : 0 ≤ X.height) {S : Shape B ℝ} (hs : S.Sound E)
    (hv : ∀ I : Band, I.Pos →
      Vertical A w X.x X.y X.p X.a X.height (B.ray I) (S.cone I))
    (hpulse : Vertical A w X.x X.y X.p X.a X.height (B.pulse (J M)) (S.pulse (J M))) :
    SeamWard A w B E M X.x X.y X.p X.a X.height S := by
  unfold SeamWard; dsimp only
  intro z xz yz d l l' sp wx wy H r hH hr x hx cash
  have hM : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  have hf : 0 < (r / M)^2 := by positivity
  have hp : X.Proper A w d := ⟨ne, apart, unit, nn, wx, wy⟩
  obtain ⟨y, hy, t, ht, fit⟩ := play h hp hs hpulse hx
    (max_lt (show (3 : ℝ)/4 < 1 by norm_num) (sub_lt_self 1 hf))
  have hL := front_sound h hp.proper
  have hT := (rear_sound h hp hs).toRegular
  have hl : 0 ≤ poi z l := poi_nonneg.mpr sp.nonneg
  refine ⟨y, hL.pulse_le_budget _ _ _ (hL.mem_slot.mp hy),
    ⟨t, hT.pulse_mono le_rfl (le_max_left _ _) fit⟩, ?_⟩
  rw [show 400 * H * (100 * H * r) = 100 * H * (100 * H * (4 * r)) by ring]
  refine rebate pack h (T := X.rear S) hp.aux_nonneg sp
    (fun s hs' => ⟨_, valid h (hp.widen xz yz _) hs hv hs'⟩)
    hH (by positivity) hy ?_
  have diff : (X.rear S).Discount d (poi z l) X.aux ((r / M)^2) (y - x) 0 :=
    (Discount.of_pulse hT hl hf.le (hT.pulse_mono le_rfl (le_max_right ..) fit)).baseline hT
      hp.aux_nonneg t ht le_rfl
  have c := diff.add hT hp.aux_nonneg hl hf.le cash
  rw [sub_add_cancel, add_zero] at c
  exact c.mono hT hl le_rfl (by rw [mul_div_assoc, mul_pow]; gcongr; norm_num)

end OAI.NumberTheory.Langlands.BlochKato.TP.Y.Lintel
