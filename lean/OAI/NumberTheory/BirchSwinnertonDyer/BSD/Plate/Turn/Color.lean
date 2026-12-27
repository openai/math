module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Blade.Part
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Tint.Bi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Turn

/-!
# Blue and red covectors

Complex linear (`Blue`) and complex antilinear (`Red`) parts of a
complex-valued covector on a real vector space with complex structure.
Also the dual decomposition of complexified tangent vectors,
then the induced bigrading of the exterior algebra.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Turn

open Complex Module Blade
open scoped ComplexConjugate

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (J : Turn E) (K : Turn F) {l m : Cov E}

/-- A (1,0)-covector. -/
def Blue (l : Cov E) : Prop := ∀ x, l (J.i x) = I * l x

/-- A (0,1)-covector. -/
def Red (l : Cov E) : Prop := ∀ x, l (J.i x) = -I * l x

lemma blue_zero : J.Blue 0 := by intro; simp
lemma red_zero : J.Red 0 := by intro; simp

lemma blue_iff_respects : J.Blue l ↔ J.Respects (std ℂ) l := .rfl

@[simp] lemma neg_blue : (-J).Blue l ↔ J.Red l := by
  simp [Blue,Red, neg_eq_iff_eq_neg]

@[simp] lemma neg_red : (-J).Red l ↔ J.Blue l := by
  simpa only [neg_neg_turn] using (neg_blue (l := l) (-J)).symm

section
variable {J K}

lemma Blue.flip (hl : J.Blue l) : (-J).Red l := (neg_red J).mpr hl
lemma Red.flip (hl : J.Red l) : (-J).Blue l := (neg_blue J).mpr hl

lemma Blue.add (hl : J.Blue l) (hm : J.Blue m) : J.Blue (l+m) := by
  intro; rw [LinearMap.add_apply,LinearMap.add_apply,hl,hm,mul_add]
lemma Blue.smul (hl : J.Blue l) (z : ℂ) : J.Blue (z • l) := by
  intro; rw [LinearMap.smul_apply,LinearMap.smul_apply,hl,mul_smul_comm]
lemma Blue.neg (hl : J.Blue l) : J.Blue (-l) := by simpa using hl.smul (-1)
lemma Blue.sub (hl : J.Blue l) (hm : J.Blue m) : J.Blue (l-m) := by rw [sub_eq_add_neg]; exact hl.add hm.neg

lemma Blue.comp {f : F →ₗ[ℝ] E} (hl : J.Blue l) (hf : K.Respects J f) : K.Blue (l.comp f) :=
  fun x => by rw [LinearMap.comp_apply,hf,hl]; rfl

lemma Blue.bar (hl : J.Blue l) : J.Red (barCov l) := by
  intro; simp [hl _]

lemma Red.add (hl : J.Red l) (hm : J.Red m) : J.Red (l+m) := by
  intro; rw [LinearMap.add_apply,LinearMap.add_apply,hl,hm,mul_add]
lemma Red.smul (hl : J.Red l) (z : ℂ) : J.Red (z • l) := by
  intro; rw [LinearMap.smul_apply,LinearMap.smul_apply,hl,mul_smul_comm]
lemma Red.neg (hl : J.Red l) : J.Red (-l) := by simpa using hl.smul (-1)
lemma Red.sub (hl : J.Red l) (hm : J.Red m) : J.Red (l-m) := by rw [sub_eq_add_neg]; exact hl.add hm.neg

lemma Red.comp {f : F →ₗ[ℝ] E} (hl : J.Red l) (hf : K.Respects J f) : K.Red (l.comp f) :=
  fun x => by rw [LinearMap.comp_apply,hf,hl]; rfl

lemma Red.bar (hl : J.Red l) : J.Blue (barCov l) := by
  intro; simp [hl _]

lemma Blue.map_act (hl : J.Blue l) (z x) : l (J.act z x) = z * l x :=
  (((blue_iff_respects J).mp hl).map_act ..).trans (act_std ..)

lemma Red.map_act (hl : J.Red l) (z x) : l (J.act z x) = conj z * l x := by
  simpa using congrArg conj (hl.bar.map_act z x)

end

lemma blue_std [Module ℂ E] [IsScalarTower ℝ ℂ E] (l : E →ₗ[ℂ] ℂ) :
    (std E).Blue (l.restrictScalars ℝ) := respects_std _

lemma blue_std_iff [Module ℂ E] [IsScalarTower ℝ ℂ E] :
    (std E).Blue l ↔ ∃ z : E →ₗ[ℂ] ℂ, l = z.restrictScalars ℝ :=
  respects_std_iff

/-- Space of (1,0)-covectors. -/
def blues : Submodule ℂ (Cov E) where
  carrier := {l | J.Blue l}
  zero_mem' := J.blue_zero
  add_mem' := Blue.add
  smul_mem' z _ hl := Blue.smul hl z

lemma mem_blues : l ∈ J.blues ↔ J.Blue l := .rfl

/-- Projection onto the (1,0)-part. -/
def blue : Cov E →ₗ[ℂ] Cov E :=
  (2:ℂ)⁻¹ • (LinearMap.id - I • pre J.i)

/-- Projection onto the (0,1)-part. -/
def red : Cov E →ₗ[ℂ] Cov E := (-J).blue

lemma blue_apply (l x) : J.blue l x = (l x - I * l (J.i x)) / 2 := by
  rw [div_eq_inv_mul]; rfl

@[simp] lemma blue_neg_turn : (-J).blue = J.red := rfl
@[simp] lemma red_neg_turn : (-J).red = J.blue := by rw [red,neg_neg_turn]

lemma red_apply (l x) : J.red l x = (l x + I * l (J.i x)) / 2 := by
  rw [red,blue_apply,i_neg,map_neg,mul_neg,sub_neg_eq_add]

lemma blue_add_red (l) : J.blue l + J.red l = l := by
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.add_apply,blue_apply,red_apply]; ring

lemma blue_mem (l) : J.Blue (J.blue l) := by
  intro x
  rw [blue_apply,blue_apply,sq,map_neg]
  rw [← mul_div_assoc, mul_sub, ← mul_assoc I I,I_mul_I]; ring

lemma red_mem (l) : J.Red (J.red l) := (neg_blue J).mp ((-J).blue_mem l)

section
variable {J K}

lemma Blue.blue (hl : J.Blue l) : J.blue l = l := by
  refine LinearMap.ext fun x => ?_
  rw [blue_apply,hl,← mul_assoc,I_mul_I]; ring

lemma Red.red (hl : J.Red l) : J.red l = l := hl.flip.blue
lemma Blue.red (hl : J.Blue l) : J.red l = 0 :=
  add_left_cancel (by rw [J.blue_add_red,add_zero,hl.blue])
lemma Red.blue (hl : J.Red l) : J.blue l = 0 := by simpa using hl.flip.red

lemma zero_of_blue_red (hb : J.Blue l) (hr : J.Red l) : l = 0 := hb.blue.symm.trans hr.blue

lemma Respects.blue_comp {f : F →ₗ[ℝ] E} (hf : K.Respects J f) (l) :
    K.blue (l.comp f) = (J.blue l).comp f := by
  refine LinearMap.ext fun x => ?_
  rw [blue_apply,LinearMap.comp_apply,LinearMap.comp_apply,hf,LinearMap.comp_apply,blue_apply]

lemma Respects.red_comp {f : F →ₗ[ℝ] E} (hf : K.Respects J f) (l) :
    K.red (l.comp f) = (J.red l).comp f := hf.neg_both.blue_comp _

end

lemma blue_eq_self : J.blue l = l ↔ J.Blue l :=
  ⟨fun h => h ▸ J.blue_mem _,Blue.blue⟩

lemma red_eq_self : J.red l = l ↔ J.Red l :=
  ⟨fun h => h ▸ J.red_mem _,Red.red⟩

lemma blue_eq_zero : J.blue l = 0 ↔ J.Red l :=
  ⟨fun h => J.red_eq_self.mp (by simpa [h] using J.blue_add_red l), Red.blue⟩

lemma red_eq_zero : J.red l = 0 ↔ J.Blue l :=
  ⟨fun h => J.blue_eq_self.mp (by simpa [h] using J.blue_add_red l), Blue.red⟩

lemma blue_barCov (l) : J.blue (barCov l) = barCov (J.red l) := by
  refine LinearMap.ext fun x => ?_; simp [blue_apply,red_apply,map_ofNat,sub_eq_add_neg]

lemma red_barCov (l) : J.red (barCov l) = barCov (J.blue l) := by simpa using (-J).blue_barCov l

/-! ### Tangent projections -/

/-- Complex tangent vector pure holomorphic. -/
def Plus (u : CVec E) : Prop := ∀ l, J.Red l → u l = 0

/-- Complex tangent vector pure antiholomorphic. -/
def Minus (u : CVec E) : Prop := ∀ l, J.Blue l → u l = 0

@[simp] lemma neg_plus (u) : (-J).Plus u ↔ J.Minus u := by simp [Plus,Minus]
@[simp] lemma neg_minus (u) : (-J).Minus u ↔ J.Plus u := by simp [Plus,Minus]

lemma plus_proj (u : CVec E) : J.Plus (u.comp J.blue) :=
  fun _ hl => by rw [LinearMap.comp_apply,hl.blue,map_zero]

lemma minus_proj (u : CVec E) : J.Minus (u.comp J.red) :=
  fun _ hl => by rw [LinearMap.comp_apply,hl.red,map_zero]

variable {J} in
lemma Plus.blue {u} (h : J.Plus u) (l) : u (J.blue l) = u l := by
  simpa [h _ (J.red_mem l)] using congrArg u (J.blue_add_red l)

variable {J} in
lemma Minus.red {u} (h : J.Minus u) (l) : u (J.red l) = u l :=
  ((neg_plus J u).mpr h).blue l

lemma vec_split (u : CVec E) : u.comp J.blue + u.comp J.red = u :=
  LinearMap.ext fun l => by simpa using congrArg u (J.blue_add_red l)

/-- (1,0)-part of a real vector viewed as complex vector. -/
def plus : E →ₗ[ℝ] CVec E where
  toFun v := (vec v).comp J.blue
  map_add' _ _ := by rw [map_add]; rfl
  map_smul' _ _ := by rw [map_smul]; rfl

/-- (0,1)-part of a real vector viewed as complex vector. -/
def minus : E →ₗ[ℝ] CVec E := (-J).plus

@[simp] lemma plus_apply (v l) : J.plus v l = J.blue l v := rfl
@[simp] lemma minus_apply (v l) : J.minus v l = J.red l v := rfl

lemma plus_mem (v) : J.Plus (J.plus v) := J.plus_proj (vec v)
lemma minus_mem (v) : J.Minus (J.minus v) := J.minus_proj (vec v)

lemma plus_add_minus (v) : J.plus v + J.minus v = vec v := J.vec_split _

lemma plus_act (z v) : J.plus (J.act z v) = z • J.plus v :=
  LinearMap.ext fun _ => (J.blue_mem _).map_act ..

lemma minus_act (z v) : J.minus (J.act z v) = conj z • J.minus v :=
  LinearMap.ext fun _ => (J.red_mem _).map_act ..

lemma plus_i (v) : J.plus (J.i v) = I • J.plus v := by simpa using J.plus_act I v
lemma minus_i (v) : J.minus (J.i v) = -I • J.minus v := by simpa using J.minus_act I v

lemma plus_eq (v) : J.plus v = (2:ℂ)⁻¹ • (vec v - I • vec (J.i v)) :=
  LinearMap.ext fun _ => by simp [blue_apply,div_eq_inv_mul]

lemma minus_eq (v) : J.minus v = (2:ℂ)⁻¹ • (vec v + I • vec (J.i v)) :=
  LinearMap.ext fun _ => by simp [red_apply,div_eq_inv_mul,mul_add]

variable {J K} in
lemma Respects.plus_pre {f : F →ₗ[ℝ] E} (hf : K.Respects J f) (v) :
    (K.plus v).comp (pre f) = J.plus (f v) :=
  LinearMap.ext fun _ => LinearMap.congr_fun (hf.blue_comp _) v

variable {J K} in
lemma Respects.minus_pre {f : F →ₗ[ℝ] E} (hf : K.Respects J f) (v) :
    (K.minus v).comp (pre f) = J.minus (f v) := hf.neg_both.plus_pre _

/-! ### Complex bidegrees -/

lemma exists_left : ∃ t : Tint (Blade E),
    (∀ l, J.Blue l → t.Deg 1 (of l)) ∧ (∀ l, J.Red l → t.Deg 0 (of l)) := by
  let f := LinearMap.id + J.blue
  have b l (hl : J.Blue l) : f l = (2:ℂ) • l := by simp [f,hl.blue, two_smul]
  have r l (hl : J.Red l) : f l = l := by simp [f,hl.blue]
  obtain ⟨t,h⟩ := Blade.exists_tint f (fun l =>
    ⟨_,_,((add_comm _ _).trans (J.blue_add_red l)).symm,r _ (J.red_mem _),b _ (J.blue_mem _)⟩)
  exact ⟨t,fun l hl => by simp [h,b l hl],fun l hl => by simp [h,r l hl]⟩

/-- Grading by holomorphic degree. -/
def leftTint : Tint (Blade E) := J.exists_left.choose

/-- Grading by antiholomorphic degree. -/
def rightTint : Tint (Blade E) := (-J).leftTint

/-- Projection to holomorphic degree `p`. See also `J.leftTint`. -/
abbrev left (p : ℤ) : Blade E →ₗ[ℂ] Blade E := J.leftTint.part p

/-- Projection to antiholomorphic degree `q`. See also `J.rightTint`. -/
abbrev right (q : ℤ) : Blade E →ₗ[ℂ] Blade E := J.rightTint.part q

/-- Homogeneous in holomorphic degree. -/
abbrev Left (p : ℤ) (a : Blade E) : Prop := J.leftTint.Deg p a

/-- Homogeneous in antiholomorphic degree. -/
abbrev Right (q : ℤ) (a : Blade E) : Prop := J.rightTint.Deg q a

/-- Concentrated in holomorphic degrees ≥ `p`. -/
abbrev High (p : ℤ) (a : Blade E) : Prop := J.leftTint.High p a

section
variable {J}

lemma Blue.left (hl : J.Blue l) : J.Left 1 (of l) := J.exists_left.choose_spec.1 l hl
lemma Red.left (hl : J.Red l) : J.Left 0 (of l) := J.exists_left.choose_spec.2 l hl
lemma Blue.right (hl : J.Blue l) : J.Right 0 (of l) := hl.flip.left
lemma Red.right (hl : J.Red l) : J.Right 1 (of l) := hl.flip.left

end

/-- Blade induction using `Blue` and `Red` covectors. -/
@[elab_as_elim]
lemma color_induction {P : Blade E → Prop}
    (scalar : ∀ z : ℂ, P (z • 1))
    (add : ∀ a b, P a → P b → P (a+b))
    (blue : ∀ l, J.Blue l → ∀ a, P a → P (of l * a))
    (red : ∀ l, J.Red l → ∀ a, P a → P (of l * a))
    (a) : P a := by
  refine Blade.induction scalar add (fun l x hx => ?_) a
  rw [← J.blue_add_red l,map_add,add_mul]
  exact add _ _ (blue _ (J.blue_mem l) x hx) (red _ (J.red_mem l) x hx)

/-- Compatibility with total degree. See `Tint.Bi` API. -/
lemma bi : Tint.Bi total J.leftTint J.rightTint := by
  constructor
  intro P both add a
  induction a using J.color_induction generalizing P with
  | scalar =>
    exact both 0 0 _ (J.leftTint.deg_one.smul _)
      (J.rightTint.deg_one.smul _) (deg_one.smul _)
  | add a b p q => exact add _ _ (p both add) (q both add)
  | blue l hl a ih | red l hl a ih =>
    refine ih (P := fun x => P (of l * x)) ?_ ?_
    · intro i j x hi hj ht
      exact both _ _ _ (hl.left.mul hi) (hl.right.mul hj)
        (((deg_of l).mul ht).congr (by omega))
    · intro x y p q
      rw [mul_add]
      exact add _ _ p q

/-- Bihomogeneous. -/
abbrev Both (p q : ℤ) (a : Blade E) : Prop := J.bi.Both p q a

variable {J} in
lemma Blue.both (hl : J.Blue l) : J.Both 1 0 (of l) := ⟨hl.left,hl.right⟩

variable {J} in
lemma Red.both (hl : J.Red l) : J.Both 0 1 (of l) := ⟨hl.left,hl.right⟩

variable {p q : ℤ} {a : Blade E}

lemma neg_leftTint : (-J).leftTint = J.rightTint := rfl
lemma neg_rightTint : (-J).rightTint = J.leftTint := by rw [rightTint,neg_neg_turn]

@[simp] lemma left_neg_turn (p) : (-J).left p = J.right p := rfl
@[simp] lemma right_neg_turn (p) : (-J).right p = J.left p := by rw [right,neg_rightTint]

@[simp] lemma neg_left : (-J).Left p a ↔ J.Right p a := .rfl
@[simp] lemma neg_right : (-J).Right p a ↔ J.Left p a := by rw [Right,neg_rightTint]

lemma both_iff : J.Both p q a ↔ J.Left p a ∧ J.Right q a :=
  ⟨fun h => ⟨h.left,h.right⟩,fun h => ⟨h.1,h.2⟩⟩

@[simp] lemma neg_both : (-J).Both p q a ↔ J.Both q p a := by simp [both_iff,and_comm]

lemma left_zero_of (l) : J.left 0 (of l) = of (J.red l) := by
  have h := congrArg (fun k => J.left 0 (of k)) (J.blue_add_red l)
  simp only [map_add,(J.blue_mem l).left.zero_of_ne (by decide : (0:ℤ) ≠ 1),
    (J.red_mem l).left.eq,zero_add] at h
  exact h.symm

lemma right_zero_of (l) : J.right 0 (of l) = of (J.blue l) := by simpa using (-J).left_zero_of l

lemma left_one_of (l) : J.left 1 (of l) = of (J.blue l) := by
  rw [J.bi.left_right_of_total (deg_of l),sub_self,J.right_zero_of]

lemma right_one_of (l) : J.right 1 (of l) = of (J.red l) := by simpa using (-J).left_one_of l

lemma blue_iff_right : J.Blue l ↔ J.Right 0 (of l) := by
  rw [← J.blue_eq_self, Right, Tint.deg_iff, right_zero_of, of_injective.eq_iff]

lemma red_iff_left : J.Red l ↔ J.Left 0 (of l) := by simpa using (-J).blue_iff_right (l := l)

lemma right_zero (a) : J.right 0 a = Blade.map J.blue a := by
  have h : J.rightTint.base = Blade.map J.blue := hom_ext fun _ =>
    (J.right_zero_of _).trans (map_of ..).symm
  exact DFunLike.congr_fun h a

lemma left_zero (a) : J.left 0 a = Blade.map J.red a := by simpa using (-J).right_zero a

lemma left_right (p q a) : J.left p (J.right q a) = J.right q (J.left p a) := J.bi.comm ..
lemma left_part (p n a) : J.left p (part n a) = part n (J.left p a) := J.bi.left_total ..
lemma right_part (q n a) : J.right q (part n a) = part n (J.right q a) := J.bi.right_total ..

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Turn
