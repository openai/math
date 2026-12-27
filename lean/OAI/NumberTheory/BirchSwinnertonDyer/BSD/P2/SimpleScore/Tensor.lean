module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore.Arith
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorCut

/-!
External product of simple scores on cuts. API partly parallels [Deck](../Deck.lean).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2.SimpleScore
open Set Filter Topology _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory BSD.SharedCat BSD.P2.H MeasureTheory

variable {A : Arith} {X Y Z : A.C}

theorem isMap_pushCut_iso (e : X ≅ Y) : IsMap (pushCut e.hom) :=
  ⟨pushCut_mono _,pushCut_bot _,pushCut_top_of_epi _⟩

theorem isMap_cylL (X Y : A.C) : IsMap (fun U : Cut X => U ⊗ₖ (⊤ : Cut Y)) :=
  ⟨fun _ _ h => tensorCut_mono h le_rfl,bot_tensorCut ..,tensorCut_top_top ..⟩

theorem isMap_cylR (X Y : A.C) : IsMap (fun V : Cut Y => (⊤ : Cut X) ⊗ₖ V) :=
  ⟨fun _ _ h => tensorCut_mono le_rfl h,tensorCut_bot ..,tensorCut_top_top ..⟩

/-- Action by an isomorphism. -/
def slideIso (e : X ≅ Y) (f : SimpleScore (Cut X)) : SimpleScore (Cut Y) :=
  f.map _ (isMap_pushCut_iso e)

scoped infixr:74 " ▶ₐ " => SimpleScore.slideIso

protected def cylL (f : SimpleScore (Cut X)) (Y : A.C) : SimpleScore (Cut (X ⊗ Y)) :=
  f.map _ (isMap_cylL ..)

protected def cylR (X : A.C) (g : SimpleScore (Cut Y)) : SimpleScore (Cut (X ⊗ Y)) :=
  g.map _ (isMap_cylR ..)

open SimpleScore (cylL cylR)

/-- External product. -/
def tensor (f : SimpleScore (Cut X)) (g : SimpleScore (Cut Y)) : SimpleScore (Cut (X ⊗ Y)) :=
  f.cylL Y + g.cylR X

scoped infixr:70 " ⊠ₐ " => SimpleScore.tensor

section
variable (Y : A.C) (f g : SimpleScore (Cut X))

@[simp] theorem level_cylL (a : ℝ) : (cylL f Y).level a = (f.level a) ⊗ₖ ⊤ := rfl

@[simp] theorem strict_cylL (a : ℝ) : (cylL f Y).strict a = (f.strict a) ⊗ₖ ⊤ :=
  strict_map ..

@[simp] theorem cylL_const (c : ℝ) :
    cylL (const c : SimpleScore (Cut X)) Y = const c :=
  map_const ..

@[simp] theorem cylL_zero :
    cylL (0 : SimpleScore (Cut X)) Y = 0 :=
  map_zero ..

@[simp] theorem cylL_scale (c : ℝ) :
    cylL (f.scale c) Y = (cylL f Y).scale c :=
  map_scale ..

@[simp] theorem cylL_add :
    cylL (f + g) Y = (cylL f Y) + (cylL g Y) :=
  map_add_of _ _ _ _ (fun _ _ => inf_tensorCut ..) (fun _ _ => sup_tensorCut ..)

@[simp] theorem cylL_inf :
    cylL (f ⊓ g) Y = (cylL f Y) ⊓ (cylL g Y) :=
  map_inf_of _ _ _ _ (fun _ _ => inf_tensorCut ..)

@[simp] theorem cylL_sup :
    cylL (f ⊔ g) Y = (cylL f Y) ⊔ (cylL g Y) :=
  map_sup_of _ _ _ _ (fun _ _ => sup_tensorCut ..)

end

section
variable (Y : A.C) (f g : SimpleScore (Cut X))

@[simp] theorem level_cylR (a : ℝ) : (cylR Y f).level a = ⊤ ⊗ₖ (f.level a) := rfl

@[simp] theorem strict_cylR (a : ℝ) : (cylR Y f).strict a = ⊤ ⊗ₖ (f.strict a) :=
  strict_map ..

@[simp] theorem cylR_const (c : ℝ) :
    cylR Y (const c : SimpleScore (Cut X)) = const c :=
  map_const ..

@[simp] theorem cylR_zero :
    cylR Y (0 : SimpleScore (Cut X)) = 0 :=
  map_zero ..

@[simp] theorem cylR_scale (c : ℝ) :
    cylR Y (f.scale c) = (cylR Y f).scale c :=
  map_scale ..

@[simp] theorem cylR_add :
    cylR Y (f + g) = (cylR Y f) + (cylR Y g) :=
  map_add_of _ _ _ _ (tensorCut_inf _) (tensorCut_sup _)

@[simp] theorem cylR_inf :
    cylR Y (f ⊓ g) = (cylR Y f) ⊓ (cylR Y g) :=
  map_inf_of _ _ _ _ (tensorCut_inf _)

@[simp] theorem cylR_sup :
    cylR Y (f ⊔ g) = (cylR Y f) ⊔ (cylR Y g) :=
  map_sup_of _ _ _ _ (tensorCut_sup _)

end

section
variable (e : X ≅ Y) (f g : SimpleScore (Cut X))

@[simp] theorem level_slideIso (a : ℝ) : (e ▶ₐ f).level a = pushCut e.hom (f.level a) := rfl

@[simp] theorem strict_slideIso (a : ℝ) : (e ▶ₐ f).strict a = pushCut e.hom (f.strict a) :=
  strict_map ..

@[simp] theorem slideIso_const (c : ℝ) :
    e ▶ₐ (const c : SimpleScore (Cut X)) = const c :=
  map_const ..

@[simp] theorem slideIso_zero :
    e ▶ₐ (0 : SimpleScore (Cut X)) = 0 :=
  map_zero ..

@[simp] theorem slideIso_scale (c : ℝ) :
    e ▶ₐ (f.scale c) = (e ▶ₐ f).scale c :=
  map_scale ..

@[simp] theorem slideIso_add :
    e ▶ₐ (f + g) = (e ▶ₐ f) + (e ▶ₐ g) :=
  map_add_of _ _ _ _ (pushCut_inf _) (pushCut_sup _)

@[simp] theorem slideIso_inf :
    e ▶ₐ (f ⊓ g) = (e ▶ₐ f) ⊓ (e ▶ₐ g) :=
  map_inf_of _ _ _ _ (pushCut_inf _)

@[simp] theorem slideIso_sup :
    e ▶ₐ (f ⊔ g) = (e ▶ₐ f) ⊔ (e ▶ₐ g) :=
  map_sup_of _ _ _ _ (pushCut_sup _)

end

@[simp] theorem slideIso_refl (f : SimpleScore (Cut X)) : Iso.refl X ▶ₐ f = f :=
  ext fun _ => pushCut_id _

theorem slideIso_trans (e : X ≅ Y) (d : Y ≅ Z) (f : SimpleScore (Cut X)) :
    (e ≪≫ d) ▶ₐ f = d ▶ₐ e ▶ₐ f :=
  ext fun _ => pushCut_comp ..

@[simp] theorem slideIso_symm_slideIso (e : X ≅ Y) (f : SimpleScore (Cut X)) :
    e.symm ▶ₐ e ▶ₐ f = f := by rw [← slideIso_trans]; simp

@[simp] theorem slideIso_slideIso_symm (e : X ≅ Y) (g : SimpleScore (Cut Y)) :
    e ▶ₐ e.symm ▶ₐ g = g :=
  slideIso_symm_slideIso e.symm _

theorem slideIso_eq (e : X ≅ Y) (f : SimpleScore (Cut X)) (g : SimpleScore (Cut Y)) :
    e ▶ₐ f = g ↔ f = e.symm ▶ₐ g := by
  constructor <;> rintro rfl <;> simp

@[simp] theorem slideIso_inj (e : X ≅ Y) (f g : SimpleScore (Cut X)) :
    e ▶ₐ f = e ▶ₐ g ↔ f = g := by rw [slideIso_eq, slideIso_symm_slideIso]

theorem slideIso_congr {e d : X ≅ Y} (h : e.hom = d.hom) (f : SimpleScore (Cut X)) :
    e ▶ₐ f = d ▶ₐ f :=
  congrArg (· ▶ₐ f) (Iso.ext h)

@[simp] theorem tensor_zero (f : SimpleScore (Cut X)) (Y : A.C) :
    f ⊠ₐ (0 : SimpleScore (Cut Y)) = f.cylL Y := by simp [tensor]

@[simp] theorem zero_tensor (X : A.C) (g : SimpleScore (Cut Y)) :
    (0 : SimpleScore (Cut X)) ⊠ₐ g = g.cylR X := by simp [tensor]

variable {f f' : SimpleScore (Cut X)} {g g' : SimpleScore (Cut Y)}

section
variable (e : X ≅ Y)

@[simp] theorem slideIso_shift (f : SimpleScore (Cut X)) (r) :
    e ▶ₐ f.shift r = (e ▶ₐ f).shift r := rfl

@[gcongr] theorem slideIso_mono (h : f ≤ f') : e ▶ₐ f ≤ e ▶ₐ f' := map_mono _ _ h

@[simp] theorem slideIso_le_slideIso : e ▶ₐ f ≤ e ▶ₐ f' ↔ f ≤ f' :=
  ⟨fun h => by simpa using slideIso_mono e.symm h,slideIso_mono e⟩

theorem Rational.slideIso (h : f.Rational) : (e ▶ₐ f).Rational := fun t => (h t).push _

@[simp] theorem rational_slideIso : (e ▶ₐ f).Rational ↔ f.Rational :=
  ⟨fun h => by simpa using h.slideIso e.symm,fun h => h.slideIso e⟩

@[simp] theorem trace_slideIso (f : SimpleScore (Cut X)) : (e ▶ₐ f).trace = f.trace :=
  lovasz_congr fun _ => size_pushCut_mono ..

@[simp] theorem d₁_slideIso (f f' : SimpleScore (Cut X)) :
    (e ▶ₐ f).d₁ (e ▶ₐ f') = f.d₁ f' := by simp [d₁_trace_sup,← slideIso_sup]

theorem cost_slideIso (h : f.Rational) : (e ▶ₐ f).cost = f.cost :=
  lovasz_congr fun t => by
    rw [level_slideIso,cutCost,cutCost,(h t).cutDeg_push_iso,size_pushCut_mono,mass_iso e,deg_iso e]

theorem Clear.slideIso (h : f.Clear) : (e ▶ₐ f).Clear :=
  fun t => ⟨h.rational.slideIso e t,((h t).rational.cutDeg_push_iso _).trans (h t).cutDeg_zero⟩

@[simp] theorem clear_slideIso : (e ▶ₐ f).Clear ↔ f.Clear :=
  ⟨fun h => by simpa using h.slideIso e.symm,fun h => h.slideIso e⟩

end

@[gcongr] theorem cylL_mono (h : f ≤ f') : f.cylL Y ≤ f'.cylL Y := map_mono _ _ h

@[gcongr] theorem cylR_mono (h : g ≤ g') : g.cylR X ≤ g'.cylR X := map_mono _ _ h

@[gcongr] theorem tensor_mono (hf : f ≤ f') (hg : g ≤ g') : f ⊠ₐ g ≤ f' ⊠ₐ g' :=
  add_mono (cylL_mono hf) (cylR_mono hg)

section
variable (f g)

@[simp] theorem cylL_shift (r) : (f.shift r).cylL Y = (f.cylL Y).shift r := rfl

@[simp] theorem cylR_shift (r) : (g.shift r).cylR X = (g.cylR X).shift r := rfl

theorem shift_tensor (r) : f.shift r ⊠ₐ g = (f ⊠ₐ g).shift r := by rw [tensor,tensor,cylL_shift,shift_add]

theorem tensor_shift (r) : f ⊠ₐ g.shift r = (f ⊠ₐ g).shift r := by rw [tensor,tensor,cylR_shift,add_shift]

theorem scale_tensor (r) : (f ⊠ₐ g).scale r = f.scale r ⊠ₐ g.scale r := by
  simp [tensor,scale_add]

theorem tensor_const (r) :
    f ⊠ₐ (const r : SimpleScore (Cut Y)) = (f.cylL Y).shift r := by
  rw [tensor,cylR_const,add_const]

theorem const_tensor (r) :
    (const r : SimpleScore (Cut X)) ⊠ₐ g = (g.cylR X).shift r := by
  rw [tensor,cylL_const,const_add]

@[simp] theorem tensor_const_const (r s) :
    (const r : SimpleScore (Cut X)) ⊠ₐ (const s : SimpleScore (Cut Y)) = const (r+s) := by
  rw [tensor,cylL_const,cylR_const,const_add_const]

theorem trace_cylL : (f.cylL Y).trace = mass Y * f.trace := by
  rw [trace, trace, ← lovasz_mul_fn]
  exact lovasz_congr fun _ => by simp [size_tensorCut,mul_comm]

theorem trace_cylR : (g.cylR X).trace = mass X * g.trace := by
  rw [trace, trace, ← lovasz_mul_fn]
  exact lovasz_congr fun _ => by simp [size_tensorCut]

theorem trace_tensor : (f ⊠ₐ g).trace = mass Y * f.trace + mass X * g.trace := by
  rw [tensor,trace_add,trace_cylL,trace_cylR]

end

variable {s t r : ℝ}

theorem level_tensor_le_iff {W} :
    (f ⊠ₐ g).level r ≤ W ↔ ∀ s t, r ≤ s+t → f.level s ⊗ₖ g.level t ≤ W := by
  simp only [tensor,level_add_le_iff,level_cylL,level_cylR,← tensorCut_eq_inf]

theorem le_level_tensor (h : r ≤ s+t) :
    f.level s ⊗ₖ g.level t ≤ (f ⊠ₐ g).level r :=
  level_tensor_le_iff.mp le_rfl _ _ h

theorem tensor_le_iff {k} :
    f ⊠ₐ g ≤ k ↔ ∀ s t, f.level s ⊗ₖ g.level t ≤ k.level (s+t) := by
  simp only [tensor,add_le_iff',level_cylL,level_cylR,← tensorCut_eq_inf]

theorem le_tensor_iff {k} :
    k ≤ f ⊠ₐ g ↔ ∀ s t, k.level (s+t) ≤ f.level s ⊗ₖ ⊤ ⊔ ⊤ ⊗ₖ g.level t := by
  simp only [tensor,le_add_iff',level_cylL,level_cylR]

theorem strict_tensor_le_iff {W} :
    (f ⊠ₐ g).strict r ≤ W ↔ ∀ s t, r < s+t → f.level s ⊗ₖ g.level t ≤ W := by
  simp only [tensor,strict_add_le_iff,level_cylL,level_cylR,← tensorCut_eq_inf]

open scoped Pointwise in
theorem Grid.tensor {s t} (hf : f.Grid s) (hg : g.Grid t) : (f ⊠ₐ g).Grid (s + t) :=
  Grid.add (hf.map _ _) (hg.map _ _)

theorem Rational.cylL (hf : f.Rational) (Y : A.C) : (f.cylL Y).Rational :=
  fun t => (hf t).tensor (rational_top _)

theorem Rational.cylR (hg : g.Rational) (X : A.C) : (g.cylR X).Rational :=
  fun t => (rational_top _).tensor (hg t)

theorem Rational.tensor (hf : f.Rational) (hg : g.Rational) : (f ⊠ₐ g).Rational :=
  (hf.cylL _).add (hg.cylR _)

theorem Clear.cylL [Bundle X] (hf : f.Clear) (Y : A.C) [Neutral Y] : (f.cylL Y).Clear :=
  fun t => (hf t).tensor (clear_top _)

theorem Clear.cylR [Bundle Y] (hg : g.Clear) (X : A.C) [Neutral X] : (g.cylR X).Clear :=
  fun t => (clear_top _).tensor (hg t)

theorem Clear.tensor [Neutral X] [Neutral Y] (hf : f.Clear) (hg : g.Clear) :
    (f ⊠ₐ g).Clear :=
  (hf.cylL _).add (hg.cylR _)

section
variable [Bundle X] [Bundle Y]

theorem sat_tensor_add (hf : f.Rational) (hg : g.Rational) :
    (f ⊠ₐ g).sat (hf.tensor hg) =
      (f.cylL Y).sat (hf.cylL _) + (g.cylR X).sat (hg.cylR _) := by
  refine sat_add_of (hf.cylL _) (hg.cylR _) fun s t => ?_
  rw [level_cylL,level_cylR,(hf s).sat_sup_tensor (hg t),(hf s).sat_tensor_top,
      (hg t).sat_top_tensor]

private theorem size_zero {X : A.C} (h : mass X = 0) (U : Cut X) : size U = 0 :=
  le_antisymm ((size_mono (a := U) le_top).trans (by simp [h])) (size_nonneg _)

theorem cutCost_tensor {U : Cut X} {V : Cut Y} (hU : H.Rational U) (hV : H.Rational V) :
    cutCost (U ⊗ₖ V) = size V * cutCost U + size U * cutCost V := by
  unfold cutCost
  rw [hU.cutDeg_tensor hV,size_tensorCut]
  by_cases hx : mass X = 0
  · rw [size_zero hx U]; ring
  by_cases hy : mass Y = 0
  · rw [size_zero hy V]; ring
  have e : deg (X ⊗ Y) / mass (X ⊗ Y) = deg X / mass X + deg Y / mass Y := by
    rw [deg_tensor,mass_tensor]
    field_simp; ring
  rw [e]
  ring

theorem cost_cylL (hf : f.Rational) : (f.cylL Y).cost = mass Y * f.cost := by
  rw [cost,cost,← lovasz_mul_fn]
  exact lovasz_congr fun s => by simp [cutCost_tensor (hf s) (rational_top Y)]

theorem cost_cylR (hg : g.Rational) : (g.cylR X).cost = mass X * g.cost := by
  rw [cost,cost,← lovasz_mul_fn]
  exact lovasz_congr fun s => by simp [cutCost_tensor (rational_top X) (hg s)]

theorem cost_tensor (hf : f.Rational) (hg : g.Rational) :
    (f ⊠ₐ g).cost = mass Y * f.cost + mass X * g.cost := by
  rw [← cost_cylL hf, ← cost_cylR hg]
  exact cost_add_of (hf.cylL _) (hg.cylR _) (sat_tensor_add hf hg)

end

section
variable (f f' g g')

theorem sup_tensor : (f ⊔ f') ⊠ₐ g = f ⊠ₐ g ⊔ f' ⊠ₐ g := by
  refine le_antisymm (tensor_le_iff.mpr ?_) (sup_le
    (tensor_mono le_sup_left le_rfl) (tensor_mono le_sup_right le_rfl))
  intro s t
  rw [level_sup,level_sup,sup_tensorCut]
  exact sup_le_sup (le_level_tensor le_rfl) (le_level_tensor le_rfl)

theorem tensor_sup : f ⊠ₐ (g ⊔ g') = f ⊠ₐ g ⊔ f ⊠ₐ g' := by
  refine le_antisymm (tensor_le_iff.mpr ?_) (sup_le
    (tensor_mono le_rfl le_sup_left) (tensor_mono le_rfl le_sup_right))
  intro s t
  rw [level_sup,level_sup,tensorCut_sup]
  exact sup_le_sup (le_level_tensor le_rfl) (le_level_tensor le_rfl)

theorem inf_tensor : (f ⊓ f') ⊠ₐ g = f ⊠ₐ g ⊓ f' ⊠ₐ g := by
  refine eq_of_le_of_trace_le (le_inf
    (tensor_mono inf_le_left le_rfl) (tensor_mono inf_le_right le_rfl)) ?_
  have h := trace_modular (f ⊠ₐ g) (f' ⊠ₐ g)
  rw [← sup_tensor] at h
  simp only [trace_tensor] at h ⊢
  linarith [congrArg (mass Y * ·) (trace_modular f f')]

theorem tensor_inf : f ⊠ₐ (g ⊓ g') = f ⊠ₐ g ⊓ f ⊠ₐ g' := by
  refine eq_of_le_of_trace_le (le_inf
    (tensor_mono le_rfl inf_le_left) (tensor_mono le_rfl inf_le_right)) ?_
  have h := trace_modular (f ⊠ₐ g) (f ⊠ₐ g')
  rw [← tensor_sup] at h
  simp only [trace_tensor] at h ⊢
  linarith [congrArg (mass X * ·) (trace_modular g g')]

theorem d₁_tensor_left : (f ⊠ₐ g).d₁ (f ⊠ₐ g') = mass X * g.d₁ g' := by
  simp only [d₁_trace_sup,← tensor_sup,trace_tensor]; ring

theorem d₁_tensor_right : (f ⊠ₐ g).d₁ (f' ⊠ₐ g) = mass Y * f.d₁ f' := by
  simp only [d₁_trace_sup,← sup_tensor,trace_tensor]; ring

theorem d₁_tensor_le :
    (f ⊠ₐ g).d₁ (f' ⊠ₐ g') ≤ mass Y * f.d₁ f' + mass X * g.d₁ g' := by
  simpa only [d₁_tensor_right,d₁_tensor_left] using d₁_triangle (f ⊠ₐ g) (f' ⊠ₐ g) (f' ⊠ₐ g')

theorem d₁_cylL : (f.cylL Y).d₁ (f'.cylL Y) = mass Y * f.d₁ f' := by
  rw [← tensor_zero,← tensor_zero,d₁_tensor_right]

theorem d₁_cylR : (g.cylR X).d₁ (g'.cylR X) = mass X * g.d₁ g' := by
  rw [← zero_tensor,← zero_tensor,d₁_tensor_left]

theorem tensor_add_tensor :
    f ⊠ₐ g + f' ⊠ₐ g' = (f+f') ⊠ₐ (g+g') := by
  symm
  refine eq_of_le_of_trace_le (tensor_le_iff.mpr ?_) ?_
  · intro s t
    let W := (f ⊠ₐ g + f' ⊠ₐ g').level (s+t)
    refine level_add_induction (fun U => U ⊗ₖ (g + g').level t ≤ W)
      (by rw [bot_tensorCut]; exact bot_le)
      (fun _ _ ha hb => by rw [sup_tensorCut]; exact sup_le ha hb)
      (fun a a' ha => ?_)
    refine level_add_induction (fun V => (f.level a ⊓ f'.level a') ⊗ₖ V ≤ W)
      (by rw [tensorCut_bot]; exact bot_le)
      (fun _ _ ha hb => by rw [tensorCut_sup]; exact sup_le ha hb)
      (fun b b' hb => ?_)
    exact le_trans (le_inf
      ((tensorCut_mono inf_le_left inf_le_left).trans (le_level_tensor le_rfl))
      ((tensorCut_mono inf_le_right inf_le_right).trans (le_level_tensor le_rfl)))
      (inf_le_level_add (by linarith))
  · simp only [trace_add,trace_tensor]
    exact le_of_eq (by ring)

end
end BSD.P2.SimpleScore
namespace BSD.P2.SimpleScore
open Set Filter Topology _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory BSD.SharedCat BSD.P2.H MeasureTheory

variable {A : Arith} {X Y Z : A.C}
variable {f f' : SimpleScore (Cut X)} {g g' : SimpleScore (Cut Y)}

section
variable (f g)

theorem slideIso_tensor {X' Y' : A.C} (e : X ≅ X') (d : Y ≅ Y') :
    (e ⊗ᵢ d) ▶ₐ (f ⊠ₐ g) = e ▶ₐ f ⊠ₐ d ▶ₐ g := by
  rw [tensor,tensor,slideIso_add]
  congr 1
  · refine ext fun t => ?_
    simp [pushCut_tensor,pushCut_top_of_epi]
  · refine ext fun t => ?_
    simp [pushCut_tensor,pushCut_top_of_epi]

theorem tensor_comm :
    β_ X Y ▶ₐ (f ⊠ₐ g) = g ⊠ₐ f := by
  rw [tensor,tensor,slideIso_add,add_comm_score]
  congr 1 <;> exact ext fun _ => pushCut_braiding ..

theorem tensor_leftUnit :
    λ_ X ▶ₐ (0 ⊠ₐ f) = f := by rw [zero_tensor]; exact ext fun _ => pushCut_leftUnitor _

theorem tensor_rightUnit :
    ρ_ X ▶ₐ (f ⊠ₐ 0) = f := by rw [tensor_zero]; exact ext fun _ => pushCut_rightUnitor _

theorem tensor_assoc (h : SimpleScore (Cut Z)) :
    α_ X Y Z ▶ₐ ((f ⊠ₐ g) ⊠ₐ h) = f ⊠ₐ g ⊠ₐ h := by
  have split₁ :
      (f ⊠ₐ g) ⊠ₐ h = (f.cylL Y).cylL Z + ((g.cylR X).cylL Z + h.cylR (X ⊗ Y)) := by
    change _ = _ + (g.cylR X ⊠ₐ h)
    rw [← tensor_zero (f.cylL Y), tensor_add_tensor, zero_add]
    rfl
  have split₂ :
      f ⊠ₐ g ⊠ₐ h = f.cylL (Y ⊗ Z) + ((g.cylL Z).cylR X + (h.cylR Y).cylR X) := by
    rw [tensor,tensor,cylR_add]
  rw [split₁,split₂,slideIso_add,slideIso_add]
  refine congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ ?_)
  · refine ext fun t => ?_
    simp [pushCut_associator]
  · exact ext fun _ => pushCut_associator ..
  · refine ext fun t => ?_
    simpa using pushCut_associator (⊤ : Cut X) (⊤ : Cut Y) (h.level t)

end

variable {s : Finset ℝ}

theorem tensor_convolution (f : SimpleScore (Cut X)) (hs : g.Grid s) (t : ℝ) :
    size ((f ⊠ₐ g).level t) = ∑ a ∈ s, size (f.level (t-a)) * g.jump size a := by
  have h := convolution (g.cylR X) (f.cylL Y) size size_inf_add_size_sup (hs.map _ _) t
  rw [size_bot,sub_zero,add_comm_score] at h
  rw [tensor,h]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [slab,level_cylL,level_cylR,strict_cylR,← tensorCut_eq_inf,← tensorCut_eq_inf,
    size_tensorCut,size_tensorCut,jump,mul_sub]

theorem tensor_intersection_convolution (f f' : SimpleScore (Cut X)) (hs : g.Grid s) (t u : ℝ) :
    size ((f ⊠ₐ g).level t ⊓ (f' ⊠ₐ g).level u) =
      ∑ a ∈ s, size (f.level (t-a) ⊓ f'.level (u-a)) * g.jump size a := by
  have h := tensor_convolution (f ⊓ f'.shift (t-u)) hs t
  rw [inf_tensor,shift_tensor,level_inf,level_shift,sub_sub_cancel] at h
  rw [h]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [level_inf,level_shift,show t-a-(t-u) = u-a by ring]

/-- Score with prescribed level on a finite set. -/
theorem exists_level_eq {L : Type*} [Lattice L] [BoundedOrder L] (x : L) (s : Finset ℝ) :
    ∃ f : SimpleScore L, ∀ t ∈ s, f.level t = x := by
  obtain ⟨a,ha⟩ := s.finite_toSet.bddBelow
  obtain ⟨b,hb⟩ := s.finite_toSet.bddAbove
  refine ⟨((ind x).scale (b-a+1)).shift (a-1), fun t ht => ?_⟩
  have h₁ : a ≤ t := ha ht
  have h₂ : t ≤ b := hb ht
  have hp : 0 < b-a+1 := by linarith
  rw [level_shift,level_scale _ hp,level_ind,_root_.ite_eq_right,_root_.ite_eq_left]
  · exact (div_le_iff₀ hp).mpr (by linarith)
  · exact not_le.mpr (div_pos (by linarith) hp)

private theorem cyl_level (U : Cut X) (g : SimpleScore (Cut Y)) (s : Finset ℝ) (t : ℝ) :
    ∃ f : SimpleScore (Cut X), (f ⊠ₐ g).level t = U ⊗ₖ ⊤ ∧
      ∀ a ∈ s, f.level (t-a) = U := by
  obtain ⟨a,ha⟩ := g.exhaustive
  obtain ⟨b,hb⟩ := g.separates
  obtain ⟨f,hf⟩ := exists_level_eq U ((insert a (insert b s)).image (t-·))
  refine ⟨f,le_antisymm ?_ ?_,fun c hc => hf _ (Finset.mem_image_of_mem _ (by simp [hc]))⟩
  · have e := level_add_le_sup (f := f.cylL Y) (g := g.cylR X) (sub_add_cancel t b).le
    rw [level_cylL,level_cylR,hf _ (Finset.mem_image_of_mem _ (by simp)),hb,tensorCut_bot,sup_bot_eq] at e
    exact e
  · have e := le_level_tensor (f := f) (g := g) (sub_add_cancel t a).ge
    rwa [hf _ (Finset.mem_image_of_mem _ (by simp)),ha] at e

theorem tensor_cyl_convolution (U : Cut X) (f : SimpleScore (Cut X)) (hs : g.Grid s) (t : ℝ) :
    size ((U ⊗ₖ ⊤) ⊓ (f ⊠ₐ g).level t) =
      ∑ a ∈ s, size (U ⊓ f.level (t-a)) * g.jump size a := by
  obtain ⟨k,e,h⟩ := cyl_level U g s t
  rw [← e,tensor_intersection_convolution _ _ hs]
  exact Finset.sum_congr rfl fun a ha => by rw [h a ha]

theorem tensor_indep {U : Cut X} {p : ℝ} (h : ∀ a, size (U ⊓ f.level a) = p * size (f.level a))
    (g : SimpleScore (Cut Y)) (t : ℝ) :
    size ((U ⊗ₖ ⊤) ⊓ (f ⊠ₐ g).level t) = p * size ((f ⊠ₐ g).level t) := by
  rw [tensor_cyl_convolution _ _ g.grid_grid,tensor_convolution _ g.grid_grid,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [h,mul_assoc]
end BSD.P2.SimpleScore

end OAI.NumberTheory.BirchSwinnertonDyer
