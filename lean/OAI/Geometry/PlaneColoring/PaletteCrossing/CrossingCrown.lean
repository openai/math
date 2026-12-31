module

public import OAI.Geometry.PlaneColoring.PaletteCrossing.ResidualPairs
import OAI.Geometry.PlaneColoring.Pipes.Score.Naturality
import OAI.Geometry.PlaneColoring.Pipes.Standard

/-! Queen via five rhombus tests using Kings. -/

open OAI.Tactic

noncomputable section
namespace OAI.Geometry.PlaneColoring.PaletteCrossing
open Pipes FiniteModel Regal
open Fan (Mask V D palette)

lemma crossing_test {s : Stage} {f : Symbols s} (q : Query f)
    (l : s.lot = lot2) (ix : s.ix = 0) {d : D} (h : angled d)
    (i : s.Slot) : queenTest f i d := by
  let r : Row := 5 + d.setWidth 32
  have bits : r < 29 ∧ angle r = d ∧ lot r = lot2 ∧
      r ≠ 0 ∧ r ≠ 1 ∧ r ≠ 2 ∧ ¬r < 5 := by
    dsimp only [r]
    unfold angled at h
    revert d; decide +kernel
  rcases bits with ⟨n, e, el, h₀, h₁, h₂, h₅⟩
  simpa only [ite_eq_right h₀, ite_eq_right h₁, ite_eq_right h₂, ite_eq_right h₅, e] using
    q r n (.inr (e.symm ▸ h)) (l.trans el.symm) ix i

lemma phases {t u : ℝ} (lo : t < u) (hi : u < t+3) :
    ∃ d a, angled d ∧ t < a ∧ a < t+1 ∧ twoPhase t a d.j + d.k.toNat = u := by
  rcases lt_trichotomy u (t+1) with h|h|h
  · exact ⟨1, u, by unfold angled; decide, lo, h, by change u + (0 : ℕ) = u; simp⟩
  · refine ⟨8, t+1/2, by unfold angled; decide, by linarith, by linarith, ?_⟩
    change t + (1 : ℕ) = u
    simpa using h.symm
  rcases lt_trichotomy u (t+2) with k|k|k
  · refine ⟨9, u-1, by unfold angled; decide, by linarith, by linarith, ?_⟩
    change u-1 + (1 : ℕ) = u
    simp
  · refine ⟨16, t+1/2, by unfold angled; decide, by linarith, by linarith, ?_⟩
    change t + (2 : ℕ) = u
    simpa using k.symm
  · refine ⟨17, u-2, by unfold angled; decide, by linarith, by linarith, ?_⟩
    change u-2 + (2 : ℕ) = u
    simp

def live (H : Cover) (x : ℂ) (p : Palette) : Prop :=
  (H.M x).card ≤ 4 ∧ H.Live x p

section
variable {H : Cover} [H.Good] [H.HasParity] (s : Score H)

lemma model_triple {p : Plan} {v : V} {q : Mask}
    (h : live H (p.point p.home v) (palette q)) :
    triple (model s p) p.home v q := by
  refine ⟨?_, (model_has ..).mpr h.2.1, ?_⟩
  · exact Nat.not_succ_le_self 4 ∘ (fun n => Nat.le_trans n h.1)
  · rintro a ⟨_, sub⟩ g
    exact ((model_G ..).mp g).not_live (h.2.mono ((Fan.Mask.subset_iff ..).mp sub))

lemma crossing_crown_at (verified : Verified) {x : ℂ} {t u : ℝ} (lo : t < u) (hi : u < t+3)
    (hy : live H (x + dir t) (palette 21)) (hz : live H (x + dir u) (palette 42)) :
    H.Crown x ∧ s.active x t := by
  obtain ⟨d, a, h, ta, ae, ang⟩ := phases lo hi
  let p := plan2 x ta ae
  have ok : d.ok p.lot := by
    change d.ok lot2
    exact ⟨BitVec.lt_trans h.2.1 (by decide), h.2.2⟩
  have angle : p.angle p.home d = u := ang
  have test := crossing_test (tested s p verified) rfl rfl h p.home
  have hx : p.point p.home X = x := MeshFacts.point_root _
  rw [← hx, ← show p.angle p.home 0 = t from angle_x p]
  refine test (residual_off_blockers verified H) (model_triple s ?_) (model_triple s ?_)
  · rw [point_y]; exact hy
  · rw [point_dir p ok, angle]; exact hz
end

lemma orient_gap {a b : Ang} (ne : a ≠ b) (op : a+3 ≠ b) (π : Equiv.Perm Color) :
    ∃ (f : Frame) (t u : ℝ), f.perm = π ∧ f.sgn a = t ∧ f.sgn b = u ∧ t < u ∧ u < t+3 := by
  induction a using QuotientAddGroup.induction_on with | _ t =>
    obtain ⟨u, ⟨l, h⟩, e⟩ : b ∈ ((↑) : ℝ → Ang) '' Set.Ico (t-3) (t-3 + 6) := by
      let : Fact (0 < (6 : ℝ)) := ⟨by norm_num⟩
      rw [AddCircle.coe_image_Ico_eq]
      exact Set.mem_univ _
    subst b
    have ll : t-3 < u := by
      apply lt_of_le_of_ne l
      rintro rfl
      apply op
      have e : t = (t-3)+3 := by ring
      exact calc
        (↑t : Ang) + 3 = ((t-3 : ℝ) : Ang) + 3 + 3 :=
          congrArg (· + 3) ((congrArg (fun s : ℝ => (s : Ang)) e).trans (AddCircle.coe_add ..))
        _ = _ := add_three_add_three _
    rcases lt_or_gt_of_ne (show t ≠ u by rintro rfl; exact ne rfl) with k|k
    · exact ⟨⟨π, false⟩, t, u, rfl, rfl, rfl, k, by linarith⟩
    · exact ⟨⟨π, true⟩, -t, -u, rfl, (AddCircle.coe_neg _).symm, (AddCircle.coe_neg _).symm,
        neg_lt_neg k, by linarith⟩

public theorem crossing_is_crowned (verified : Verified) (H : Cover) [H.Good] [H.HasParity] :
    H.CrossingCrown := by
  constructor
  intro s x a b p ne op card ca cb la lb
  obtain ⟨g, gp, _⟩ := Standard.flag (show p ⊆ p from Finset.Subset.refl _)
    (Finset.Subset.refl (palette 21)) (by rw [card]; decide) (by rw [card]; decide)
  obtain ⟨f, t, u, hf, ht, hu, lo, hi⟩ := orient_gap ne op g.perm
  have pal : f.pal = g.pal := by unfold Frame.pal; rw [hf]
  rw [← pal] at gp
  have gc : f.pal pᶜ = palette 42 := calc
    _ = (f.pal p)ᶜ := by ext; simp [Frame.mem_pal]
    _ = _ := by rw [gp]; decide
  have qa := crossing_crown_at (s.turn f) verified (x := f.pt x) lo hi
  rw [← gp, ← gc, ← ht, ← hu, ← f.pt_add_dir, ← f.pt_add_dir] at qa
  simp only [live, Frame.cover_M, Frame.pal_card, Frame.cover_Live, Frame.cover_Crown,
    Score.turn_active] at qa
  exact qa ⟨ca, la⟩ ⟨cb, lb⟩

end OAI.Geometry.PlaneColoring.PaletteCrossing
