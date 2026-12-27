module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Deck
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorCut

/-!
# Coherence of external products of scores

All results order-theoretic, without boundedness requirements.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory MonoidalCategory

noncomputable section

namespace BSD.P2.H
open SharedCat

variable {A : Arith} {X Y : A.C}

/-- Opposite rectangle (join of the two cylinders). -/
def curtain (U : Cut X) (V : Cut Y) : Cut (X ⊗ Y) :=
  U ⊗ₖ ⊤ ⊔ ⊤ ⊗ₖ V

@[gcongr] theorem curtain_mono {U U' : Cut X} {V V' : Cut Y}
    (hu : U ≤ U') (hv : V ≤ V') : curtain U V ≤ curtain U' V' :=
  sup_le_sup (tensorCut_mono hu le_rfl) (tensorCut_mono le_rfl hv)

theorem size_curtain (U : Cut X) (V : Cut Y) :
    size (curtain U V) = size U * mass Y + mass X * size V - size U * size V := by
  have h := size_inf_add_size_sup (U ⊗ₖ ⊤) (⊤ ⊗ₖ V)
  simpa only [← tensorCut_eq_inf, size_tensorCut, size_cut_top, eq_sub_iff_add_eq',
    curtain] using h

private theorem curtain_iInf_aux {Z : A.C} (f : Cut X → Cut Z)
    (hf : Monotone f) (hc : Continuous f) (ht : f ⊤ = ⊤)
    (hs : ∀ x y, f (x ⊔ y) = f x ⊔ f y) (a b : ℝ)
    (hv : ∀ x, size (f x) = a * size x + b) {ι : Sort*} (U : ι → Cut X) :
    f (⨅ i, U i) = ⨅ i, f (U i) := by
  cases isEmpty_or_nonempty ι
  · simp [ht]
  refine map_iInf_of_inf_of_continuous (fun x y => ?_) hc _
  apply eq_of_le_of_size_le (le_inf (hf inf_le_left) (hf inf_le_right))
  have e := size_inf_add_size_sup (f x) (f y)
  rw [← hs, hv, hv, hv] at e
  rw [hv]
  linarith only [e, congrArg (a * ·) (size_inf_add_size_sup x y)]

theorem curtain_iInf_left {ι : Sort*} (U : ι → Cut X) (V : Cut Y) :
    curtain (⨅ i, U i) V = ⨅ i, curtain (U i) V := by
  refine curtain_iInf_aux _ (fun _ _ h => curtain_mono h le_rfl)
    ((lipschitz_tensorCut_right X ⊤).continuous.sup continuous_const)
    (by simp [curtain]) ?_ (mass Y-size V) (mass X * size V) ?_ U
  · intro x y; unfold curtain; rw [sup_tensorCut]; ac_rfl
  · intro x; rw [size_curtain]; ring

theorem curtain_iInf_right (U : Cut X) {ι : Sort*} (V : ι → Cut Y) :
    curtain U (⨅ i, V i) = ⨅ i, curtain U (V i) := by
  refine curtain_iInf_aux _ (fun _ _ h => curtain_mono le_rfl h)
    (continuous_const.sup (lipschitz_tensorCut_left ⊤ Y).continuous)
    (by simp [curtain]) ?_ (mass X-size U) (size U * mass Y) ?_ V
  · intro x y; unfold curtain; rw [tensorCut_sup]; ac_rfl
  · intro x; rw [size_curtain]; ring

end BSD.P2.H

namespace BSD.P2.Score
open H
variable {A : Arith} {X Y Z : A.C}

section
variable {f : Score (Cut X)} {g : Score (Cut Y)} {k : Score (Cut (X ⊗ Y))}

theorem boxtimes_lower (f : Score (Cut X)) (g : Score (Cut Y)) (a b : ℝ) :
    f.level a ⊗ₖ g.level b ≤ (f ⊠ₛ g).level (a + b) := by
  rw [tensorCut_eq_inf]; exact inf_le_level_add (f := f.leftCy Y) (g := g.rightCy X) le_rfl

theorem boxtimes_upper (f : Score (Cut X)) (g : Score (Cut Y)) (a b : ℝ) :
    (f ⊠ₛ g).level (a + b) ≤ curtain (f.level a) (g.level b) :=
  level_add_le_sup le_rfl

theorem boxtimes_le_iff :
    f ⊠ₛ g ≤ k ↔ ∀ a b, f.level a ⊗ₖ g.level b ≤ k.level (a + b) := by
  simp only [boxtimes, add_le_iff', level_leftCy, level_rightCy, ← tensorCut_eq_inf]

theorem le_boxtimes_iff :
    k ≤ f ⊠ₛ g ↔ ∀ a b, k.level (a + b) ≤ curtain (f.level a) (g.level b) :=
  le_add_iff'

end

theorem boxtimes_add_add (f f' : Score (Cut X)) (g g' : Score (Cut Y)) :
    (f + f') ⊠ₛ (g + g') = f ⊠ₛ g + f' ⊠ₛ g' := by
  apply le_antisymm
  · rw [boxtimes, add_le_iff]
    intro a b t h
    obtain ⟨c, d, hc, hd, rfl⟩ : ∃ c d, c < a ∧ d < b ∧ t = c + d :=
      ⟨(t + a-b)/2, (t + b-a)/2, by linarith, by linarith, by ring⟩
    rw [level_leftCy, level_rightCy, ← tensorCut_eq_inf]
    apply (tensorCut_mono ((f + f').level_le_strict hc) ((g + g').level_le_strict hd)).trans
    rw [strict_add, strict_add]
    simp only [iSup_tensorCut]
    simp only [tensorCut_iSup, iSup_le_iff]
    intro x x' h₁ y y' h₂
    rw [tensorCut_inf_inf]
    exact (inf_le_inf (boxtimes_lower ..) (boxtimes_lower ..)).trans
      (inf_le_level_add (by linarith))
  · rw [le_boxtimes_iff]
    intro a b
    rw [level_add f, level_add g]
    simp only [curtain_iInf_left]
    simp only [curtain_iInf_right, le_iInf_iff]
    intro x x' h₁ y y' h₂
    exact (level_add_le_sup (show (x + y) + (x' + y') ≤ a + b by linarith)).trans
      (sup_le ((boxtimes_upper ..).trans (curtain_mono le_sup_left le_sup_left))
        ((boxtimes_upper ..).trans (curtain_mono le_sup_right le_sup_right)))

variable (f : Score (Cut X)) (g : Score (Cut Y)) (h : Score (Cut Z))

@[simp] theorem scale_boxtimes (a : ℝ) :
    (f ⊠ₛ g).scale a = f.scale a ⊠ₛ g.scale a := by simp [boxtimes]

theorem slideIso_tensor {X' Y' : A.C} (e : X ≅ X') (d : Y ≅ Y') :
    (e ⊗ᵢ d) ▶ₛ (f ⊠ₛ g) = (e ▶ₛ f) ⊠ₛ (d ▶ₛ g) := by
  rw [boxtimes, boxtimes, slideIso_add]
  congr 1
  all_goals
    apply ext; intro x; simp only [level_slideIso, level_leftCy, level_rightCy, tensorIso_hom,
      pushCut_tensor, pushCut_top_of_epi]

theorem slideIso_whiskerLeft {Y' : A.C} (d : Y ≅ Y') :
    (X ◁ᵢ d) ▶ₛ (f ⊠ₛ g) = f ⊠ₛ (d ▶ₛ g) := by
  rw [show X ◁ᵢ d = Iso.refl X ⊗ᵢ d by ext; simp, slideIso_tensor, slideIso_refl]

theorem slideIso_whiskerRight {X' : A.C} (e : X ≅ X') :
    (e ▷ᵢ Y) ▶ₛ (f ⊠ₛ g) = (e ▶ₛ f) ⊠ₛ g := by
  rw [show e ▷ᵢ Y = e ⊗ᵢ Iso.refl Y by ext; simp, slideIso_tensor, slideIso_refl]

theorem slideIso_braiding : β_ X Y ▶ₛ (f ⊠ₛ g) = g ⊠ₛ f := by
  rw [boxtimes, boxtimes, slideIso_add, add_comm]
  exact congrArg₂ (· + ·) (ext fun _ => pushCut_braiding ..) (ext fun _ => pushCut_braiding ..)

theorem slideIso_leftUnitor : λ_ X ▶ₛ ((0 : Score (Cut (𝟙_ A.C))) ⊠ₛ f) = f := by
  rw [zero_boxtimes]
  exact ext fun _ => pushCut_leftUnitor _

theorem slideIso_rightUnitor : ρ_ X ▶ₛ (f ⊠ₛ (0 : Score (Cut (𝟙_ A.C)))) = f := by
  rw [boxtimes_zero]
  exact ext fun _ => pushCut_rightUnitor _

private def Assoc : Prop :=
  α_ X Y Z ▶ₛ ((f ⊠ₛ g) ⊠ₛ h) = f ⊠ₛ g ⊠ₛ h

private theorem assoc_add {f f' : Score (Cut X)} {g g' : Score (Cut Y)} {h h' : Score (Cut Z)}
    (u : Assoc f g h) (v : Assoc f' g' h') : Assoc (f + f') (g + g') (h + h') := by
  unfold Assoc at *
  rw [boxtimes_add_add, boxtimes_add_add, slideIso_add, u, v, boxtimes_add_add g,
    boxtimes_add_add]

theorem slideIso_associator :
    α_ X Y Z ▶ₛ ((f ⊠ₛ g) ⊠ₛ h) = f ⊠ₛ g ⊠ₛ h := by
  have hx : Assoc (Y := Y) (Z := Z) f 0 0 := by
    unfold Assoc
    simp
    exact ext fun a => by
      simpa only [tensorCut_top_top] using! pushCut_associator (f.level a) (⊤ : Cut Y) (⊤ : Cut Z)
  have hy : Assoc (X := X) (Z := Z) 0 g 0 := by
    unfold Assoc
    simp
    exact ext fun _ => pushCut_associator ..
  have hz : Assoc (X := X) (Y := Y) 0 0 h := by
    unfold Assoc
    simp
    exact ext fun a => by
      simpa only [tensorCut_top_top] using! pushCut_associator (⊤ : Cut X) (⊤ : Cut Y) (h.level a)
  change Assoc f g h
  simpa using assoc_add (assoc_add hx hy) hz

theorem slideIso_associator_symm :
    (α_ X Y Z).symm ▶ₛ (f ⊠ₛ g ⊠ₛ h) = (f ⊠ₛ g) ⊠ₛ h := by
  rw [← slideIso_associator, slideIso_symm_slideIso]

variable {f g h}

section
variable [Neutral X] [Neutral Y]

theorem hyaline_const (X : A.C) [Neutral X] (c : ℝ) :
    (const (L := Cut X) c).Hyaline := by
  intro a
  rw [level_const]
  split <;> simp

@[simp] theorem hyaline_zero (X : A.C) [Neutral X] :
    (0 : Score (Cut X)).Hyaline := hyaline_const X 0

theorem Hyaline.strict (hf : f.Hyaline) (a : ℝ) : Clear (f.strict a) :=
  clear_iSup fun _ => clear_iSup fun _ => hf _

omit [Neutral X] in
theorem Hyaline.shift (hf : f.Hyaline) (a : ℝ) : (f.shift a).Hyaline := by
  intro b; rw [level_shift]; exact hf _

theorem Hyaline.scale (hf : f.Hyaline) (a : ℝ) : (f.scale a).Hyaline := by
  rcases le_or_gt a 0 with ha | ha
  · rw [scale_of_nonpos _ ha]; exact hyaline_zero _
  · intro b; rw [level_scale _ ha]; exact hf _

variable {k : Score (Cut X)}

theorem Hyaline.add (hf : f.Hyaline) (hk : k.Hyaline) : (f + k).Hyaline :=
  fun _ => clear_iInf fun _ => clear_iInf fun _ => clear_iInf fun _ => (hf _).sup (hk _)

theorem Hyaline.inf (hf : f.Hyaline) (hk : k.Hyaline) : (f⊓k).Hyaline :=
  fun _ => (hf _).inf (hk _)

theorem Hyaline.sup (hf : f.Hyaline) (hk : k.Hyaline) : (f⊔k).Hyaline :=
  fun _ => (hf _).sup (hk _)

theorem Hyaline.slideIso (hf : f.Hyaline) (e : X ≅ Y) : (e ▶ₛ f).Hyaline :=
  fun _ => (hf _).push e.hom

theorem Hyaline.leftCy (hf : f.Hyaline) (Y : A.C) [Neutral Y] :
    (f.leftCy Y).Hyaline :=
  fun _ => (hf _).tensor (clear_top _)

theorem Hyaline.rightCy (hg : g.Hyaline) (X : A.C) [Neutral X] :
    (g.rightCy X).Hyaline :=
  fun _ => (clear_top _).tensor (hg _)

theorem Hyaline.boxtimes (hf : f.Hyaline) (hg : g.Hyaline) : (f ⊠ₛ g).Hyaline :=
  (hf.leftCy _).add (hg.rightCy _)

end
end BSD.P2.Score

namespace BSD.P2.H.BitRack
open Obs
open scoped Score

variable {A : Arith} (D : BitRack A)
variable {α β γ : Type} [FinAlphabet α] [FinAlphabet β] [FinAlphabet γ]

/-- Product of scores on registers. -/
def fuse (f : Score (Cut (D.obj α))) (g : Score (Cut (D.obj β))) :
    Score (Cut (D.obj (α × β))) :=
  D.pair α β ▶ₛ (f ⊠ₛ g)

variable (f : Score (Cut (D.obj α))) (g : Score (Cut (D.obj β)))
variable (h : Score (Cut (D.obj γ)))
open Score

theorem fuse_add (f' : Score (Cut (D.obj α))) (g' : Score (Cut (D.obj β))) :
    D.fuse (f + f') (g + g') = D.fuse f g + D.fuse f' g' := by simp [fuse, boxtimes_add_add]

theorem fuse_nat {α' β' : Type} [FinAlphabet α'] [FinAlphabet β'] (e : α ≃ α') (d : β ≃ β') :
    D.move (e.prodCongr d) ▶ₛ D.fuse f g =
      D.fuse (D.move e ▶ₛ f) (D.move d ▶ₛ g) := by
  unfold fuse; rw [← slideIso_trans, pair_nat, slideIso_trans, slideIso_tensor]

theorem fuse_comm :
    D.move (Equiv.prodComm α β) ▶ₛ D.fuse f g = D.fuse g f := by
  unfold fuse; rw [← slideIso_trans, pair_comm, slideIso_trans, slideIso_braiding]

theorem fuse_assoc :
    D.move (Equiv.prodAssoc α β γ) ▶ₛ D.fuse (D.fuse f g) h = D.fuse f (D.fuse g h) := by
  unfold fuse
  rw [← slideIso_whiskerRight]
  simp only [← slideIso_trans, Iso.trans_assoc, pair_assoc]
  rw [slideIso_trans, slideIso_associator, slideIso_trans, slideIso_whiskerLeft]

theorem fuse_left :
    D.move (Equiv.punitProd α) ▶ₛ D.fuse (α := Unit) 0 f = f := by
  rw [← slideIso_zero D.unit]
  unfold fuse
  rw [← slideIso_whiskerRight]
  simp only [← slideIso_trans, Iso.trans_assoc, pair_left]
  exact slideIso_leftUnitor _

theorem fuse_right :
    D.move (Equiv.prodPUnit α) ▶ₛ D.fuse (β := Unit) f 0 = f := by
  rw [← slideIso_zero D.unit]
  unfold fuse
  rw [← slideIso_whiskerLeft]
  simp only [← slideIso_trans, Iso.trans_assoc, pair_right]
  exact slideIso_rightUnitor _

end BSD.P2.H.BitRack

end
end OAI.NumberTheory.BirchSwinnertonDyer
