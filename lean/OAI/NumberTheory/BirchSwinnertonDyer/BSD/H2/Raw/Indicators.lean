module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.System
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Carry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Fiber
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Pred.Realize
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Score


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory MonoidalCategory
open _root_.Filter Filter Topology

namespace BSD.H2.Raw

open CAT SharedCat

variable {G : Rig} {A B C : G} {X : Raw G}

section Any

private lemma ind_char (x : X.pt A) :
    IsInd x ↔ 0 ≤ x ∧ x ≤ shift 1 0 ∧ dist 0 x ^ 2 = vol x :=
  ⟨fun h => ⟨h.nonneg, h.le, h.dist_sq⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

@[simp] lemma isInd_act (e : A ≅ B) (x : X.pt A) : IsInd (e ◃ x) ↔ IsInd x := by
  rw [ind_char, ind_char, ← X.act_zero e, ← X.act_shift]
  simp only [act_le_iff, Device.dist_act, vol_act]

@[simp] lemma isInd_ten_zero (B : G) (x : X.pt A) :
    IsInd (x ⊗ₛ (0 : X.pt B)) ↔ IsInd x := by
  rw [ind_char, ind_char, ← X.ten_zero_zero A B, ← X.shift_ten]
  simp only [ten_le_right, Device.dist_ten_right, vol_ten, vol_zero, add_zero]

@[simp] lemma isInd_zero_ten (A : G) (y : X.pt B) :
    IsInd ((0 : X.pt A) ⊗ₛ y) ↔ IsInd y := by
  rw [← isInd_act (β_ _ _), Device.act_braid, isInd_ten_zero]

@[simp] lemma isInd_blk (s : SumFrame A B C) (x : X.pt A) (y : X.pt B) :
    IsInd s⟬x, y⟭ ↔ IsInd x ∧ IsInd y := by
  rw [ind_char, ind_char, ind_char, ← X.blk_zero s, ← X.blk_shift]
  simp only [blk_le_iff, dist_blk_sq, vol_blk]
  constructor
  · rintro ⟨⟨hx, hy⟩, ⟨hx', hy'⟩, h⟩
    obtain ⟨h₁, h₂⟩ := (add_eq_add_iff_eq_and_eq
      (mul_le_mul_of_nonneg_left (dist_sq_le_vol_unit hx hx') (share_pos A B).le)
      (mul_le_mul_of_nonneg_left (dist_sq_le_vol_unit hy hy') (share_pos B A).le)).mp h
    exact ⟨⟨hx, hx', mul_left_cancel₀ (share_pos _ _).ne' h₁⟩,
      hy, hy', mul_left_cancel₀ (share_pos _ _).ne' h₂⟩
  · rintro ⟨⟨hx, hx', ex⟩, ⟨hy, hy', ey⟩⟩
    exact ⟨⟨hx, hy⟩, ⟨hx', hy'⟩, by rw [ex, ey]⟩

def indAct (e : A ≅ B) (x : Inds (X.pt A)) : Inds (X.pt B) :=
  ⟨e ◃ x.val, (isInd_act ..).mpr x.isInd⟩

def indBlk (s : SumFrame A B C) (x : Inds (X.pt A)) (y : Inds (X.pt B)) : Inds (X.pt C) :=
  ⟨s⟬x.val, y.val⟭, (isInd_blk ..).mpr ⟨x.isInd, y.isInd⟩⟩

def indTenZero (B : G) (x : Inds (X.pt A)) : Inds (X.pt (A ⊗ B)) :=
  ⟨x.val ⊗ₛ 0, (isInd_ten_zero ..).mpr x.isInd⟩

def indZeroTen (A : G) (y : Inds (X.pt B)) : Inds (X.pt (A ⊗ B)) :=
  ⟨0 ⊗ₛ y.val, (isInd_zero_ten ..).mpr y.isInd⟩

@[simp] lemma val_indAct (e : A ≅ B) (x : Inds (X.pt A)) :
    (indAct e x).val = e ◃ x.val := rfl

@[simp] lemma val_indBlk (s : SumFrame A B C) (x : Inds (X.pt A)) (y : Inds (X.pt B)) :
    (indBlk s x y).val = s⟬x.val, y.val⟭ := rfl

@[simp] lemma val_indTenZero (B : G) (x : Inds (X.pt A)) :
    (indTenZero B x).val = x.val ⊗ₛ 0 := rfl

@[simp] lemma val_indZeroTen (A : G) (y : Inds (X.pt B)) :
    (indZeroTen A y).val = 0 ⊗ₛ y.val := rfl

def indPred (X : Raw G) : Pred (fun A => Inds (X.pt A)) :=
  X.pred.reindex (𝟭 G) (fun A => show Inds (X.pt A) ↪o X.pt A from
    ⟨⟨Inds.val, Inds.val_injective⟩, Iff.rfl⟩)

lemma indPred_carry (x : Inds (X.pt A)) (f : A ⟶ B) (y : Inds (X.pt B)) :
    X.indPred.carry x f y ↔ Carry x.val f y.val := Iff.rfl

lemma ind_trans (e : A ≅ B) (x : Inds (X.pt A)) :
    X.indPred.Trans x e (indAct e x) :=
  Pred.Trans.reindex (trans e x.val)

lemma ind_split (s : SumFrame A B C) (x : Inds (X.pt A)) (y : Inds (X.pt B)) :
    X.indPred.Split s x y (indBlk s x y) :=
  Pred.Split.reindex (split s x.val y.val)

def fiberPred (X : Raw G) (g : Grade G) : Pred (fun a : Fiber g => Inds (X.pt a.obj)) :=
  X.indPred.reindex (Fiber.ι g) (fun _ => RelEmbedding.refl _)

variable {g : Grade G} {a b c : Fiber g}

lemma fiberPred_carry (x : Inds (X.pt a.obj)) (f : a ⟶ b) (y : Inds (X.pt b.obj)) :
    (X.fiberPred g).carry x f y ↔ Carry x.val f.hom y.val := Iff.rfl

lemma fiber_trans (e : a ≅ b) (x : Inds (X.pt a.obj)) :
    (X.fiberPred g).Trans x e (indAct ((Fiber.ι _).mapIso e) x) :=
  Pred.Trans.reindex (ind_trans _ x)

lemma fiber_split (s : SumFrame a b c) (x : Inds (X.pt a.obj)) (y : Inds (X.pt b.obj)) :
    (X.fiberPred g).Split s x y (indBlk (s.image (Fiber.ι _)) x y) :=
  Pred.Split.reindex (ind_split _ x y)

lemma fiber_sums (X : Raw G) (g : Grade G) : (X.fiberPred g).Sums := by
  intro a b x y
  obtain ⟨_, ⟨s⟩⟩ := Fiber.frame a b
  exact ⟨_, s, _, fiber_split s x y⟩

end Any

variable [X.Geo] [X.Conical]

lemma isInd_grade (s : SumFrame A B C) {z : X.pt C} (hz : IsInd z) :
    IsInd (prj s z) ∧ IsInd (rst s z) := by
  have low : X.blk s 0 0 ≤ z := by simpa using hz.nonneg
  have high : z ≤ X.blk s (shift 1 0) (shift 1 0) := by simpa [blk_shift] using hz.le
  obtain ⟨h₁, h₂⟩ := window s low high
  have hw : IsInd (X.blk s 0 (shift 1 0)) :=
    (isInd_blk ..).mpr ⟨isInd_zero, isInd_top⟩
  have up := hz.sup hw
  have down := hz.inf hw
  rw [h₁, isInd_blk] at up
  rw [h₂, isInd_blk] at down
  exact ⟨up.1, down.2⟩

def indProj (s : SumFrame A B C) (z : Inds (X.pt C)) : Inds (X.pt A) :=
  ⟨_, (isInd_grade s z.isInd).1⟩

def indRestr (s : SumFrame A B C) (z : Inds (X.pt C)) : Inds (X.pt B) :=
  ⟨_, (isInd_grade s z.isInd).2⟩

@[simp] lemma val_indProj (s : SumFrame A B C) (z : Inds (X.pt C)) :
    (indProj s z).val = prj s z.val := rfl

@[simp] lemma val_indRestr (s : SumFrame A B C) (z : Inds (X.pt C)) :
    (indRestr s z).val = rst s z.val := rfl

lemma ind_grade (s : SumFrame A B C) (z : Inds (X.pt C)) :
    X.indPred.Grade s z (indProj s z) (indRestr s z) :=
  Pred.Grade.reindex (grade s z.val)

section Realization
variable (X)

lemma ind_ranked : X.indPred.Ranked (fun {A} x => wt A * size x) where
  bot f y := (X.carry_origin f).right y.nonneg
  top x f := ((X.carry_origin f).shift 1).left x.le
  strictMono {_} _ _ h := mul_lt_mul_of_pos_left (Inds.isSize.strictMono h) (wt_pos _)
  len_bot _ := by simp
  sorts x f y := by
    by_cases hf : f = 0
    · subst f; exact ⟨x, y, ⟨by simp, by simp⟩, rfl⟩
    obtain ⟨_, ⟨s⟩⟩ := (gd_of_ne_zero hf).sum
    let z := indAct (s.shearIso f) (indBlk s x y)
    have h := shear_sorts s x.val f y.val
    exact ⟨indRestr s.swap z, indProj s.swap z, Pred.Sorts.reindex h, wt_vol_sorts h⟩

variable (g : Grade G)

lemma fiber_ranked : (X.fiberPred g).Ranked (fun {a} x => wt a.obj * size x) where
  bot f y := X.ind_ranked.bot f.hom y
  top x f := X.ind_ranked.top x f.hom
  strictMono h := X.ind_ranked.strictMono h
  len_bot _ := X.ind_ranked.len_bot _
  sorts x f y := by
    obtain ⟨k, i, h, h'⟩ := X.ind_ranked.sorts x f.hom y
    exact ⟨k, i, Pred.Sorts.reindex h, h'⟩

def indModel : Pred.Model.{0} (X.fiberPred g) (fun {a} x => wt a.obj * size x) :=
  ((X.fiber_ranked g).realize (X.fiber_sums g)).some

instance : Length.Complete (X.indModel g).C := by
  refine (X.indModel g).complete (fun a => continuous_const.mul continuous_size) ?_
  intro a ε he
  refine ⟨wt a.obj * ε, mul_pos (wt_pos _) he, fun x y h k => ?_⟩
  rw [dist_comm, dist_eq_size_sub h, ← mul_lt_mul_iff_right₀ (wt_pos a.obj), mul_sub]
  exact k

end Realization

lemma fiber_grade {g : Grade G} {a b c : Fiber g} (s : SumFrame a b c) (z : Inds (X.pt c.obj)) :
    (X.fiberPred g).Grade s z (indProj (s.image (Fiber.ι _)) z)
      (indRestr (s.image (Fiber.ι _)) z) :=
  Pred.Grade.reindex (ind_grade _ z)

/-! ### Cylinders -/

@[simp] lemma size_indAct (e : A ≅ B) (x : Inds (X.pt A)) :
    size (indAct e x) = size x := vol_act e x.val

lemma size_indBlk (s : SumFrame A B C) (x : Inds (X.pt A)) (y : Inds (X.pt B)) :
    size (indBlk s x y) = share A B * size x + share B A * size y := vol_blk s x.val y.val

@[simp] lemma size_indTenZero (B : G) (x : Inds (X.pt A)) :
    size (indTenZero B x) = size x := by rw [Inds.size_eq_vol]; simp

@[simp] lemma size_indZeroTen (A : G) (y : Inds (X.pt B)) :
    size (indZeroTen A y) = size y := by rw [Inds.size_eq_vol]; simp

def indRect (x : Inds (X.pt A)) (y : Inds (X.pt B)) : Inds (X.pt (A ⊗ B)) :=
  indTenZero B x ⊓ indZeroTen A y

@[simp] lemma val_indRect (x : Inds (X.pt A)) (y : Inds (X.pt B)) :
    (indRect x y).val = x.val ⊗ₛ 0 ⊓ 0 ⊗ₛ y.val := rfl

@[simp] lemma size_indRect [X.Factor] (x : Inds (X.pt A)) (y : Inds (X.pt B)) :
    size (indRect x y) = size x * size y := by
  rw [indRect, ← Inds.pair_val, val_indTenZero, val_indZeroTen, pair_ten]
  simp

lemma Carry.indRect {A' B' : G}
    {x : Inds (X.pt A)} {f : A ⟶ A'} {x' : Inds (X.pt A')}
    {y : Inds (X.pt B)} {g : B ⟶ B'} {y' : Inds (X.pt B')}
    (hx : Carry x.val f x'.val) (hy : Carry y.val g y'.val) :
    Carry (indRect x y).val (f ⊗ₘ g) (indRect x' y').val :=
  (hx.tensor (X.carry_origin g)).inf ((X.carry_origin f).tensor hy)

/-! ### Levels -/

lemma ramp_act (e : A ≅ B) (n t : ℝ) (x : X.pt A) :
    ramp n t (e ◃ x) = e ◃ ramp n t x := by
  simp only [ramp, act_sup, act_inf, act_shift, act_zero, act_scale]

lemma ramp_blk (s : SumFrame A B C) (n t : ℝ) (x : X.pt A) (y : X.pt B) :
    ramp n t s⟬x, y⟭ = s⟬ramp n t x, ramp n t y⟭ := by
  simp only [ramp, blk_sup, blk_inf, blk_shift, blk_zero, blk_scale]

lemma ramp_ten_zero (B : G) (n t : ℝ) (x : X.pt A) :
    ramp n t (x ⊗ₛ (0 : X.pt B)) = ramp n t x ⊗ₛ 0 := by
  have k := ten_scale n (shift (-t) x) (0 : X.pt B)
  simp [shift_ten] at k
  simp only [ramp, sup_ten, inf_ten, shift_ten, ten_zero_zero, k]

lemma threshold_act (e : A ≅ B) (t : ℝ) (x : X.pt A) :
    threshold t (e ◃ x) = indAct e (threshold t x) := by
  apply Inds.val_injective
  apply tendsto_nhds_unique (tendsto_ramp _ _)
  simp only [ramp_act]
  exact ((X.continuous_act e).tendsto _).comp (tendsto_ramp t x)

lemma threshold_blk (s : SumFrame A B C) (t : ℝ) (x : X.pt A) (y : X.pt B) :
    threshold t s⟬x, y⟭ = indBlk s (threshold t x) (threshold t y) := by
  apply Inds.val_injective
  apply tendsto_nhds_unique (tendsto_ramp _ _)
  simp only [ramp_blk]
  exact ((X.continuous_blk s).tendsto _).comp ((tendsto_ramp t x).prodMk_nhds (tendsto_ramp t y))

lemma threshold_ten_zero (B : G) (t : ℝ) (x : X.pt A) :
    threshold t (x ⊗ₛ (0 : X.pt B)) = indTenZero B (threshold t x) := by
  apply Inds.val_injective
  apply tendsto_nhds_unique (tendsto_ramp _ _)
  simp only [ramp_ten_zero]
  exact ((Device.isometry_ten_right A (0 : X.pt B)).continuous.tendsto _).comp (tendsto_ramp t x)

lemma threshold_zero_ten (A : G) (t : ℝ) (y : X.pt B) :
    threshold t ((0 : X.pt A) ⊗ₛ y) = indZeroTen A (threshold t y) := by
  rw [← Device.act_braid, threshold_act, threshold_ten_zero]
  exact Inds.val_injective (Device.act_braid ..)

lemma Carry.threshold {x : X.pt A} {f : A ⟶ B} {y : X.pt B}
    (h : Carry x f y) (t : ℝ) :
    Carry (threshold t x).val f (threshold t y).val :=
  h.mapSame (fun z => (H2.threshold t z).val)
    (by intros; rw [threshold_act, val_indAct])
    (by intros; rw [threshold_blk, val_indBlk])

variable [X.AllTight]

lemma carry_iff_threshold {x : X.pt A} {f : A ⟶ B} {y : X.pt B} :
    Carry x f y ↔ ∀ t : ℝ, Carry (threshold t x).val f (threshold t y).val := by
  refine ⟨Carry.threshold, fun h _ s => score_injective (P2.Score.ext fun t => ?_)⟩
  rw [level_score, level_score, threshold_act, threshold_blk]
  exact Inds.val_injective (h t s)

private lemma threshold_grade (s : SumFrame A B C) (t : ℝ) (z : X.pt C) :
    prj s (threshold t z).val = (threshold t (prj s z)).val ∧
    rst s (threshold t z).val = (threshold t (rst s z)).val :=
  grade_map s s (fun c => (threshold t c).val) (fun a => (threshold t a).val)
    (fun b => (threshold t b).val)
    (by simp) (by simp) (by simp [threshold_blk]) z

lemma threshold_proj (s : SumFrame A B C) (t : ℝ) (z : X.pt C) :
    threshold t (prj s z) = indProj s (threshold t z) :=
  Inds.val_injective (threshold_grade s t z).1.symm

lemma threshold_restr (s : SumFrame A B C) (t : ℝ) (z : X.pt C) :
    threshold t (rst s z) = indRestr s (threshold t z) :=
  Inds.val_injective (threshold_grade s t z).2.symm

end BSD.H2.Raw

end OAI.NumberTheory.BirchSwinnertonDyer
