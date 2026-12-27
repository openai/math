module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.ArcBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blocks.Arith
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Gap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Tensor

/-!
# Comparing with a walk

Metric cost estimate within an arc. This file contains the block and
triangle-inequality arithmetic; later applied on a torsion tensor
`C⊗R` (torsion⊗bundle) with all operators on the right fed into it
via depth reduction, tracking depth-sensitive costs.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory _root_.CategoryTheory CategoryTheory
open BSD.SharedCat BSD.P2 BSD.P2.H BSD.P2.SimpleScore

namespace BSD.FullSha.Arc.Walk

attribute [-simp] End.one_def End.mul_def

section

variable {A : Arith} {R : A.C} [Torsion R]
variable (p : R ⟶ R) (x y z : SimpleScore (Subobject R))

private def test : ℝ :=
  ∫ t, dist ((x.level t).push p) ((y.level t).push p)

private theorem integrable :
    Integrable (fun t ↦ dist ((x.level t).push p) ((y.level t).push p)) :=
  (x.prod y).integrable_level (fun v ↦ dist (v.1.push p) (v.2.push p)) (dist_self _) (dist_self _)

private theorem triangle : test p x z ≤ test p x y + test p y z := by
  unfold test
  rw [← integral_add (integrable ..) (integrable ..)]
  exact integral_mono (integrable ..) ((integrable ..).add (integrable ..)) fun _ ↦ dist_triangle ..

private theorem bound : test p x y ≤ x.d₁ y :=
  integral_mono (integrable ..) (integrable_d₁ ..) fun _ ↦ Torsion.dist_push_le ..

private theorem test_congr (e e' : R ≅ R) (h : e.hom ≫ p = e'.hom ≫ p) :
    test p x (y.move e) = test p x (y.move e') := by
  simp_rw [test, level_move, ← Subobject.push_comp, h]

private theorem tour (T U P Q H : R ≅ R)
    (swap : T.hom ≫ H.hom = H.hom ≫ T.hom)
    (rel : P.hom ≫ H.hom ≫ p = H.hom ≫ Q.hom ≫ p) :
    test p (x.move T) (x.move U) ≤
      (x.move T).d₁ (x.move P) + (x.move U).d₁ (x.move Q) + 2 * x.d₁ (x.move H) := by
  have part (E F K : R ≅ R) : test p (x.move E) (x.move K) ≤
      (x.move E).d₁ (x.move F) + (x.move F).d₁ (x.move K) :=
    (triangle p _ _ _).trans (add_le_add (bound ..) (bound ..))
  have a := triangle p (x.move T) (x.move (H ≪≫ Q)) (x.move U)
  rw [← test_congr _ _ _ (P ≪≫ H) (H ≪≫ Q) (by simpa using rel)] at a
  refine a.trans ((add_le_add (part T (T ≪≫ H) _) (part _ Q _)).trans ?_)
  simp only [move_trans, d₁_move_torsion]
  have e : T ≪≫ H = H ≪≫ T := Iso.ext swap
  rw [← move_trans, e, move_trans, d₁_move_torsion, d₁_comm (x.move H), d₁_comm (x.move Q)]
  exact le_of_eq (by ring)

private theorem exchange (q : R ⟶ R) (I : R ≅ R)
    (swap : p ≫ I.hom = I.hom ≫ q) :
    test q (x.move I) (y.move I) ≤ test p x y := by
  apply integral_mono (integrable ..) (integrable ..)
  intro t
  simp_rw [level_move, ← Subobject.push_comp, ← swap, Subobject.push_comp]
  exact Torsion.dist_push_le ..

variable {x}
variable {ι : Type*} [Fintype ι] {b : Blocks ι (End R)}

omit [Torsion R] in
private theorem same (w : ι → ℝ) (T : R ≅ R)
    (hT : ∀ i, (b.p i).coeHom ≫ T.hom = T.hom ≫ (b.p i).coeHom) :
    (b.score w).move T = b.score w := by
  refine SimpleScore.ext fun t ↦ ?_
  rw [level_move, Blocks.level_score, Blocks.sq_push_sub hT]
  rw [Subobject.image_eq_top_iff.mpr inferInstance, top_inf_eq]

omit [Torsion R] in
private theorem stay (T I : R ≅ R) (hi : x.move I = x)
    (h : T.hom ≫ I.hom = I.hom ≫ T.hom) :
    (x.move T).move I = x.move T := by
  rw [← move_trans, show T ≪≫ I = I ≪≫ T from Iso.ext h, move_trans, hi]

/-- Compare two block-respecting endpoints T and U acting on x. Add block
offsets. It suffices to test on half the blocks by symmetry. Then one can
use intermediate points P,Q and a translation H matching them on the selected
blocks, provided H does not lose much of the augmented score on its own. -/
theorem estimate (w : ι → ℝ) (s : Set ι) (hx : b.Splits x)
    (T U P Q H I : R ≅ R)
    (hT : ∀ i, (b.p i).coeHom ≫ T.hom = T.hom ≫ (b.p i).coeHom)
    (hU : ∀ i, (b.p i).coeHom ≫ U.hom = U.hom ≫ (b.p i).coeHom)
    (hi : x.move I = x)
    (swap : (b.sel s).coeHom ≫ I.hom = I.hom ≫ (b.sel sᶜ).coeHom)
    (hiT : T.hom ≫ I.hom = I.hom ≫ T.hom)
    (hiU : U.hom ≫ I.hom = I.hom ≫ U.hom)
    (sq : T.hom ≫ H.hom = H.hom ≫ T.hom)
    (rel : P.hom ≫ H.hom ≫ (b.sel s).coeHom = H.hom ≫ Q.hom ≫ (b.sel s).coeHom)
    {ε δ : ℝ} (hδ : 0 ≤ δ)
    {y} (hy : y = x + b.score w)
    (hP : (y.move T).d₁ (y.move P) ≤ deg R * ε)
    (hQ : (y.move U).d₁ (y.move Q) ≤ deg R * ε)
    (hH : y.Maps H.hom (y.shift δ)) :
    (x.move T).d₁ (x.move U) ≤ deg R * (4 * ε + 8 * δ) := by
  have both := exchange _ (x.move T) (x.move U) _ I swap
  rw [stay T I hi hiT, stay U I hi hiU] at both
  have t : b.Splits (x.move T) := fun l ↦ (hx l).push hT
  have u : b.Splits (x.move U) := fun l ↦ (hx l).push hU
  have off : test (b.sel s).coeHom (y.move T) (y.move U) =
      test (b.sel s).coeHom (x.move T) (x.move U) := by
    rw [hy, move_add, move_add, same _ T hT, same _ U hU]
    exact t.d₁_add_score_sel u w s
  rw [t.d₁_both u s]
  refine (add_le_add (le_refl (test (b.sel s).coeHom (x.move T) (x.move U))) both).trans ?_
  rw [← off, ← two_mul]
  have loss : y.d₁ (y.move H) ≤ 2 * δ * deg R := by
    rw [d₁_comm, ← subdeg_top, ← size_eq_subdeg]
    exact d₁_le_of_shift hH (trace_move_torsion ..).ge hδ
  linarith only [tour _ y T U P Q H sq rel, hP, hQ, loss]

end

section

variable {C : Type*} [Category* C] [Abelian C] {R : C}
variable {ι : Type*} [Fintype ι] (b : Blocks ι (End R)) (w : ι → ℝ)

private theorem coeff (H : R ⟶ R) (i j : ι) :
    (b.score w).Maps ((b.p j).coeHom ≫ H ≫ (b.p i).coeHom)
      ((b.score w).shift (w j - w i)) := by
  intro t
  rw [level_shift, Blocks.level_score, Blocks.level_score, Subobject.push_comp]
  classical
  rw [b.push_p_sub]
  split
  · rename_i h
    rw [Subobject.push_comp]
    refine (b.push_p_le_sub _).trans (b.sub_mono ?_)
    simp only [Set.singleton_subset_iff, _root_.Set.mem_ofPred_eq] at h ⊢
    linarith
  · simp

/-- Entrywise bounds on drop in a score give a global bound for a score with
block offsets. -/
theorem drop {x : SimpleScore (Subobject R)} {H : R ⟶ R} {δ : ℝ}
    (h : ∀ i j, x.Maps ((b.p j).coeHom ≫ H ≫ (b.p i).coeHom)
      (x.shift (δ - (w j - w i)))) :
    (x + b.score w).Maps H ((x + b.score w).shift δ) := by
  have exp : H = ∑ i, ∑ j, (b.p j).coeHom ≫ H ≫ (b.p i).coeHom := by
    simp_rw [← Preadditive.sum_comp, b.sum_id, Category.id_comp]
    rw [← Preadditive.comp_sum, b.sum_id, Category.comp_id]
  rw [exp]
  intro t
  apply Blocks.mapsTo_sum
  intro i _
  apply Blocks.mapsTo_sum
  intro j _
  have e := (h i j).add (coeff b w H i j)
  have r : ((x + b.score w).shift (δ - (w j - w i))).shift (w j - w i) =
      (x + b.score w).shift δ :=
    SimpleScore.ext fun t ↦ by rw [level_shift, level_shift, level_shift, sub_sub, add_sub_cancel]
  rw [add_shift, shift_add, r] at e
  exact e t

end

end BSD.FullSha.Arc.Walk

open CategoryTheory.MonoidalCategory

namespace BSD.FullSha.Blocks

variable {ι : Type*} [Fintype ι]
variable {A : Arith} {C R : A.C} [Bundle R]
variable {b : Blocks ι (End R)} {f : SimpleScore (Cut R)}

theorem Splits.box (h : b.gen.Splits f)
    (x : SimpleScore (Subobject C)) (hf : f.Rational) :
    (b.whisker C).Splits (x.box f hf) := by
  intro t i
  rw [whisker_p, End.coeHom_coeEnd, ← id_tensorHom]
  have hm : f.Maps (A.η.map (b.p i).coeHom) f := fun t ↦ h t i
  exact Maps.box (hg := hf) (hj := hf) (maps_id.mpr (le_refl x)) hm t

theorem box_offset (b : Blocks ι (End R)) (w : ι → ℝ) :
    (0 : SimpleScore (Subobject C)).box (b.off w) (b.rational_off _) =
      (b.whisker C).score w := by
  rw [box, sat_off]
  exact SimpleScore.ext fun t ↦ by rw [level_zero_boxInt, level_whisker_score]

theorem Splits.box_off (h : b.gen.Splits f)
    (x : SimpleScore (Subobject C)) (hf : f.Rational) (w : ι → ℝ) :
    x.box (f + b.off w) (hf.add (b.rational_off w)) =
      x.box f hf + (b.whisker C).score w := by
  rw [← box_offset, box_add_box, add_zero]
  rw [h.sat_add_off hf w, sat_off]

end BSD.FullSha.Blocks

namespace BSD.FullSha.Arc.Walk

attribute [-simp] End.one_def End.mul_def

variable {k : Knob} {s : Stage k} {A : Arith} {v : Shift A}
variable {C R : A.C} [Bundle R] {κ δ : ℝ}

/-- Tolerance for offset loss in view of the climb profile. -/
@[expose]
def budget (s : Stage k) (v : Shift A) (κ δ : ℝ) (x : SimpleScore (Subobject C)) : Prop :=
  ∀ t, 0 ≤ t → ∀ l,
    (v t).onSub (x.level l) ≤ x.level (l + s.arcRate * t / (8 * κ) + s.arcErr - δ)

variable {x : SimpleScore (Subobject C)}

private theorem budget_of {D : ℝ} (hk : (v D).Kills C)
    (h : ∀ t ∈ Set.Ico 0 D, ∀ l,
      (v t).onSub (x.level l) ≤ x.level (l + s.arcRate * t / (8 * κ) + s.arcErr - δ)) :
    budget s v κ δ x := by
  intro t ht l
  rcases lt_or_ge t D with ht'|ht'
  · exact h t ⟨ht,ht'⟩ l
  refine (Depth.onSub_anti (v.monotone ht') _).trans ((Depth.onSub_le_down _ _).trans ?_)
  rw [(Depth.kills_iff_down _).mp hk]
  exact bot_le

theorem arc_of_budget {f g : SimpleScore (Cut R)}
    (h : ∀ (hf : f.Rational) (hg : g.Rational)
      {D : ℝ} (_ : 0 < D) (_ : D ≤ 2 * κ)
      {C : A.C} [Torsion C] (_ : (v D).Kills C) (x : SimpleScore (Subobject C))
      {δ : ℝ} (_ : 0 ≤ δ) (_ : budget s v κ δ x),
      (x.box f hf).d₁ (x.box g hg) ≤ deg C * (4 * s.arcErr + 8 * δ)) :
    Arc s v κ f g where
  rough hf hg D hD hd C _ hk x := by
    let δ := 2 * s.arcErr + s.arcRate * D / (8 * κ)
    have hκ : 0 < κ := by linarith
    have hr := s.arcRate_pos
    have he := s.arcErr_pos
    have hb : budget s v κ δ x := by
      apply budget_of hk
      intro t ht l
      have hlt := ht.2
      have hs : s.arcRate * t / (8 * κ) ≤ s.arcRate * D / (8 * κ) := by gcongr
      refine (Depth.onSub_le _ _).trans (x.antitone ?_)
      dsimp [δ]; linarith
    refine (h hf hg hD hd hk x (show 0 ≤ δ by unfold δ; positivity) hb).trans_eq ?_
    unfold δ; rw [div_mul_eq_div_div]; ring
  quick hf hg D hD hd C _ hk x hx := by
    have he := s.arcErr_pos
    have hb : budget s v κ (2 * s.arcErr) x := by
      apply budget_of hk
      intro t ht l
      refine (hx t ht l).trans (x.antitone ?_)
      linarith
    refine (h hf hg hD hd hk x ?_ hb).trans_eq ?_
    · positivity
    · ring

private theorem slide_depth (d : Depth A) (X Y : A.C) :
    d.down (X ⊗ Y) = (d.down X).tensor (⊤ : Subobject Y) := by
  rw [← d.push_down_of_epi (β_ Y X).hom, d.down_tensor, ← Subobject.push_top]
  rw [← Subobject.tensor_top_top, Subobject.push_tensor_whiskerLeft,
    Subobject.push_top, Subobject.push_tensor_braiding]
  rfl

open Limits

/-- Functorial entrywise depth condition on an operator on C⊗R. -/
@[expose]
def deep (d : Depth A) (p : C ⊗ R ⟶ C ⊗ R) : Prop :=
  ∀ S : Subobject C, ∃ q : (S : A.C) ⊗ R ⟶ (S : A.C) ⊗ R,
    S.arrow ▷ R ≫ p = q ≫ S.arrow ▷ R ∧
    imageSubobject q ≤ d.down _

omit [Bundle R] in
private theorem deep_cyl {d : Depth A} {p : C ⊗ R ⟶ C ⊗ R} (hp : deep d p)
    (S : Subobject C) :
    (S.tensor ⊤).push p ≤ (d.onSub S).tensor ⊤ := by
  obtain ⟨q,sq,h⟩ := hp S
  have cover : S.tensor ⊤ = Subobject.push (S.arrow ▷ R) ⊤ := by
    conv_rhs =>
      rw [← Subobject.tensor_top_top, Subobject.push_tensor_whiskerRight, Subobject.push_arrow_top]
  rw [cover, ← Subobject.push_comp, sq, Subobject.push_comp, Subobject.push_top]
  refine (Subobject.push_mono _ h).trans ?_
  rw [slide_depth, Subobject.push_tensor_whiskerRight]
  exact le_refl _

variable {ι : Type*} [Fintype ι] {b : Blocks ι (End R)}

/-- Build the drop hypothesis in `estimate`. Combining:
* stationarity of the fixed score `f` under the translating operator;
* blockwise offset losses bounded in terms of entry depths;
* offset losses compensated by climb of the auxiliary score `x` up to a budget.
-/
theorem depth_drop {f : SimpleScore (Cut R)} {hf : f.Rational}
    (w : ι → ℝ) (hs : b.gen.Splits f)
    {H : C ⊗ R ⟶ C ⊗ R}
    (hm : ((0 : SimpleScore (Subobject C)).box f hf).Maps H
      ((0 : SimpleScore (Subobject C)).box f hf))
    (entries : ∀ i j, ∃ t : ℝ, 0 ≤ t ∧
      w j ≤ w i + s.arcRate * t / (8 * κ) + s.arcErr ∧
      deep (v t) ((C ◁ (b.p j).coeHom) ≫ H ≫ (C ◁ (b.p i).coeHom)))
    (hx : budget s v κ δ x) :
    (x.box f hf + (b.whisker C).score w).Maps H
      ((x.box f hf + (b.whisker C).score w).shift δ) := by
  let y := (0 : SimpleScore (Subobject C)).box f hf
  have byp (i) : y.Maps ((b.whisker C).p i).coeHom y :=
    fun l ↦ hs.box 0 hf l i
  apply drop
  intro i j
  rw [box_add, ← shift_add]
  refine Maps.add ?_ ((byp j).comp (hm.comp (byp i)))
  intro l
  rw [level_shift, level_boxInt_zero, level_boxInt_zero]
  obtain ⟨t,ht,hw,hd⟩ := entries i j
  refine (deep_cyl hd _).trans (Subobject.tensor_mono ((hx t ht l).trans (x.antitone ?_)) le_rfl)
  linarith

end BSD.FullSha.Arc.Walk

end OAI.NumberTheory.BirchSwinnertonDyer
