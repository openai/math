module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Act
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.PoleBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Deck
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Round
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Distance

/-!
# Action on scores
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open BSD.SharedCat

namespace BSD.P2.H

attribute [-simp] End.one_def End.mul_def

universe u
variable {A : Arith.{u}} {U V W X Y Z X' Y' Z' : A.C}

lemma RIso.isMap (e : RIso X Y) : Score.IsMap e.push :=
  Score.IsMap.of_continuous (fun _ _ => Subobject.push_mono _)
    (isometry_iff_dist_eq.mpr e.dist_push).continuous
    (Subobject.push_bot _) (e.push_top)

/-- Action on scores. -/
def RIso.slide (e : RIso X Y) (F : Score (Cut X)) : Score (Cut Y) :=
  F.map _ e.isMap

scoped infixr:74 " ▷ᵣ " => RIso.slide

namespace RIso

open Score

variable (e : RIso X Y) (F F' : Score (Cut X))

@[simp] lemma level_slide (t : ℝ) : (e ▷ᵣ F).level t = e.push (F.level t) := rfl
@[simp] lemma strict_slide (t : ℝ) : (e ▷ᵣ F).strict t = e.push (F.strict t) := strict_map ..

@[simp] lemma toScore_act (F : SimpleScore (Cut X)) :
    (e ▶ᵣ F).toScore = e ▷ᵣ F.toScore := rfl

lemma slide_map (i : X ≅ Y) : map i ▷ᵣ F = i ▶ₛ F := rfl

lemma slide_trans (g : RIso Y Z) :
    e.trans g ▷ᵣ F = g ▷ᵣ e ▷ᵣ F :=
  Score.ext fun _ => push_trans ..

@[simp] lemma slide_refl : refl X ▷ᵣ F = F := Score.ext fun _ => push_refl _

lemma slide_mul (e g : RIso X X) : (e*g) ▷ᵣ F = e ▷ᵣ g ▷ᵣ F := slide_trans ..

@[simp] lemma slide_one : (1 : RIso X X) ▷ᵣ F = F := slide_refl ..

@[simp] lemma slide_symm_slide : e.symm ▷ᵣ e ▷ᵣ F = F := by rw [← slide_trans]; simp
@[simp] lemma slide_slide_symm (G : Score (Cut Y)) :
    e ▷ᵣ e.symm ▷ᵣ G = G := slide_symm_slide e.symm _

@[simp] lemma slide_inv_slide (e : RIso X X) : e⁻¹ ▷ᵣ e ▷ᵣ F = F := slide_symm_slide ..
@[simp] lemma slide_slide_inv (e : RIso X X) : e ▷ᵣ e⁻¹ ▷ᵣ F = F := slide_slide_symm ..

@[simp] lemma slide_zero : e ▷ᵣ 0 = 0 := Score.map_zero ..
@[simp] lemma slide_const (r : ℝ) : e ▷ᵣ const r = const r := map_const ..
@[simp] lemma slide_shift (r : ℝ) : e ▷ᵣ F.shift r = (e ▷ᵣ F).shift r := map_shift ..
@[simp] lemma slide_scale (r : ℝ) : e ▷ᵣ F.scale r = (e ▷ᵣ F).scale r := map_scale ..

lemma push_inf (S T : Cut X) : e.push (S ⊓ T) = e.push S ⊓ e.push T :=
  Subobject.push_inf ..

lemma push_sup (S T : Cut X) : e.push (S ⊔ T) = e.push S ⊔ e.push T :=
  Subobject.push_sup ..

@[simp] lemma slide_add : e ▷ᵣ (F + F') = e ▷ᵣ F + e ▷ᵣ F' :=
  map_add_of _ _ _ _ e.push_inf e.push_sup
@[simp] lemma slide_inf : e ▷ᵣ (F ⊓ F') = e ▷ᵣ F ⊓ e ▷ᵣ F' := map_inf_of _ _ _ _ e.push_inf
@[simp] lemma slide_sup : e ▷ᵣ (F ⊔ F') = e ▷ᵣ F ⊔ e ▷ᵣ F' := map_sup_of _ _ _ _ e.push_sup

@[gcongr] lemma slide_mono {F F' : Score (Cut X)} (h : F ≤ F') :
    e ▷ᵣ F ≤ e ▷ᵣ F' := fun t => Subobject.push_mono _ (h t)

@[simp] lemma slide_le_slide : e ▷ᵣ F ≤ e ▷ᵣ F' ↔ F ≤ F' :=
  ⟨fun h => by simpa using e.symm.slide_mono h, e.slide_mono⟩

@[simp] lemma slide_inj : e ▷ᵣ F = e ▷ᵣ F' ↔ F = F' := by
  rw [le_antisymm_iff, slide_le_slide, slide_le_slide, ← le_antisymm_iff]

lemma slide_eq (G : Score (Cut Y)) :
    e ▷ᵣ F = G ↔ F = e.symm ▷ᵣ G := by rw [← slide_inj e F, slide_slide_symm]

@[simp] lemma round_slide (a b ε : ℝ) :
    (e ▷ᵣ F).round a b ε = e ▶ᵣ F.round a b ε := by
  rcases le_or_gt ε 0 with h | h
  · simp [round_nonpos _ h]
  apply SimpleScore.ext; intro t
  rw [level_act, level_round_eq _ h, level_round_eq _ h]
  split_ifs
  · exact e.push_top.symm
  · rfl
  · exact (Subobject.push_bot _).symm

lemma slide_tensor_leftCy (e : RIso X X') (g : RIso Y Y') :
    e.tensor g ▷ᵣ F.leftCy Y = (e ▷ᵣ F).leftCy Y' :=
  Score.ext fun t => by simp [push_tensor]

lemma slide_tensor_rightCy (e : RIso X X') (g : RIso Y Y') (G : Score (Cut Y)) :
    e.tensor g ▷ᵣ G.rightCy X = (g ▷ᵣ G).rightCy X' :=
  Score.ext fun t => by simp [push_tensor]

lemma slide_tensor (e : RIso X X') (g : RIso Y Y') (G : Score (Cut Y)) :
    e.tensor g ▷ᵣ (F ⊠ₛ G) = e ▷ᵣ F ⊠ₛ g ▷ᵣ G := by
  simp [boxtimes, slide_tensor_leftCy, slide_tensor_rightCy]

lemma slide_left (g : RIso Y Y') (G : Score (Cut Y)) :
    g.left X ▷ᵣ (F ⊠ₛ G) = F ⊠ₛ g ▷ᵣ G := by simp [left,slide_tensor]

lemma slide_right (e : RIso X X') (G : Score (Cut Y)) :
    e.right Y ▷ᵣ (F ⊠ₛ G) = e ▷ᵣ F ⊠ₛ G := by simp [right,slide_tensor]

lemma conjIso_slide (f : RIso X X) : e.conjIso f ▷ᵣ e ▷ᵣ F = e ▷ᵣ f ▷ᵣ F := by
  simp [conjIso_apply, slide_trans]

@[simp] lemma law_slide : (e ▷ᵣ F).law = F.law := by
  apply ext_real_Ici
  intro a
  rw [law_Ici, level_slide, law_Ici, size_push]

@[simp] lemma pair_slide : (e ▷ᵣ F).pair (e ▷ᵣ F') = F.pair F' := by
  apply ext_real_rect
  intro a b
  rw [pair_rect, pair_rect, level_slide, level_slide, ← push_inf, size_push]

@[simp] lemma trace_slide : (e ▷ᵣ F).trace = F.trace := by simp [trace]
@[simp] lemma inner_slide : (e ▷ᵣ F).inner (e ▷ᵣ F') = F.inner F' := by simp [Score.inner]
@[simp] lemma d₂_slide : (e ▷ᵣ F).d₂ (e ▷ᵣ F') = F.d₂ F' := by simp [d₂]
@[simp] lemma d₁_slide : (e ▷ᵣ F).d₁ (e ▷ᵣ F') = F.d₁ F' := by simp [d₁]

@[simp] lemma l1_slide : (e ▷ᵣ F).L1 ↔ F.L1 := by simp [L1]
@[simp] lemma l2_slide : (e ▷ᵣ F).L2 ↔ F.L2 := by simp [L2]

lemma d₁_slide_eq (G : Score (Cut Y)) :
    (e ▷ᵣ F).d₁ G = F.d₁ (e.symm ▷ᵣ G) := by rw [← d₁_slide e F, slide_slide_symm]

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.L1.slide {F : Score (Cut X)} (h : F.L1) :
    (e ▷ᵣ F).L1 := by simpa

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.L2.slide {F : Score (Cut X)} (h : F.L2) :
    (e ▷ᵣ F).L2 := by simpa

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Bounded.slide {F : Score (Cut X)} (h : F.Bounded) :
    (e ▷ᵣ F).Bounded := h.map _

lemma d₁_conjIso_slide (f : RIso X X) :
    (e.conjIso f ▷ᵣ e ▷ᵣ F).d₁ (e ▷ᵣ F') = (f ▷ᵣ F).d₁ F' := by
  rw [conjIso_slide, d₁_slide]

lemma d₁_inv_slide_self (e : RIso X X) :
    (e⁻¹ ▷ᵣ F).d₁ F = (e ▷ᵣ F).d₁ F := by
  rw [← d₁_slide e (e⁻¹ ▷ᵣ F), slide_slide_inv, F.d₁_comm]

lemma d₁_mul_slide_self (e g : RIso X X) {F : Score (Cut X)} (h : F.L1) :
    ((e*g) ▷ᵣ F).d₁ F ≤ (e ▷ᵣ F).d₁ F + (g ▷ᵣ F).d₁ F := by
  simpa [slide_mul, add_comm] using Score.d₁_triangle (h.slide (e*g)) (h.slide e) h

end RIso
end BSD.P2.H

end OAI.NumberTheory.BirchSwinnertonDyer
