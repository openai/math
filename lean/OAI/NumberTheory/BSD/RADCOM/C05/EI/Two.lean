module

public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Unary
public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Defs

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Energy.Two

variable (β : Beta) (R S : Type) [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]

abbrev blocks : Blocks where
  idx := Bool
  κ := Bool.rec β.val 1
  pos := Bool.rec β.pos one_pos
  le := Bool.rec β.le le_rfl

@[simp] lemma κ_false : (blocks β).κ false = β.val := rfl
@[simp] lemma κ_true : (blocks β).κ true = 1 := rfl

abbrev dims : Dims (blocks β) where
  dim := Bool.rec R S
  instFinite := Bool.rec (inferInstanceAs (Fintype R)) (inferInstanceAs (Fintype S))
  instDec := Bool.rec (inferInstanceAs (DecidableEq R)) (inferInstanceAs (DecidableEq S))

abbrev Mix := β.Form R →L[ℝ] (1 : Beta).Form S →L[ℝ] ℝ

variable {β R S}

local notation "J" => Form (dims β R S)
local notation "L₁" => β.Form R
local notation "L₂" => Beta.Form 1 S

/-- Left projection of the joint form. -/
def fst : J →L[ℝ] L₁ :=
  (β.form.toLinearMap.comp (Form.proj (dims β R S) false)).toContinuousLinearMap

/-- Right projection of the joint form. -/
def snd : J →L[ℝ] L₂ :=
  ((1 : Beta).form.toLinearMap.comp (Form.proj (dims β R S) true)).toContinuousLinearMap

lemma fst_apply (x : J) (i) : fst x i = x false := rfl
lemma snd_apply (x : J) (i) : snd x i = x true := rfl

def both (x : L₁) (y : L₂) : J :=
  ⟨Bool.rec (x ()) (y ())⟩

lemma ext {x y : J} (hl : fst x = fst y) (hr : snd x = snd y) : x = y := by
  apply Form.ext
  intro i
  cases i
  · exact congrArg (fun z : L₁ => z ()) hl
  · exact congrArg (fun z : L₂ => z ()) hr

@[simp] lemma fst_both (x : L₁) (y : L₂) : fst (both x y) = x := rfl
@[simp] lemma snd_both (x : L₁) (y : L₂) : snd (both x y) = y := rfl
@[simp] lemma both_fst_snd (x : J) : both (fst x) (snd x) = x := ext rfl rfl
@[simp] lemma fst_one : fst (1 : J) = 1 := rfl
@[simp] lemma snd_one : snd (1 : J) = 1 := rfl

lemma le_iff {x y : J} : x ≤ y ↔ fst x ≤ fst y ∧ snd x ≤ snd y :=
  ⟨fun h => ⟨fun _ => h false, fun _ => h true⟩, fun ⟨hl,hr⟩ => Bool.rec (hl ()) (hr ())⟩

lemma nonneg_iff {x : J} : 0 ≤ x ↔ 0 ≤ fst x ∧ 0 ≤ snd x := le_iff

lemma pd_iff {x : J} : x.PD ↔ (fst x).PD ∧ (snd x).PD :=
  ⟨fun h => ⟨fun _ => h false, fun _ => h true⟩, fun ⟨hl,hr⟩ => Bool.rec (hl ()) (hr ())⟩

variable (S) in
def inl : L₁ →L[ℝ] J :=
  LinearMap.toContinuousLinearMap {
    toFun x := both x 0
    map_add' _ _ := by apply ext <;> simp
    map_smul' _ _ := by apply ext <;> simp
  }

variable (β R) in
def inr : L₂ →L[ℝ] J :=
  LinearMap.toContinuousLinearMap {
    toFun y := both 0 y
    map_add' _ _ := by apply ext <;> simp
    map_smul' _ _ := by apply ext <;> simp
  }

variable (S) in
@[simp] lemma fst_inl (x : L₁) : fst (inl S x) = x := rfl
variable (S) in
@[simp] lemma snd_inl (x : L₁) : snd (inl S x) = 0 := rfl
variable (β R) in
@[simp] lemma fst_inr (y : L₂) : fst (inr β R y) = 0 := rfl
variable (β R) in
@[simp] lemma snd_inr (y : L₂) : snd (inr β R y) = y := rfl

lemma inl_add_inr (x : L₁) (y : L₂) : inl S x + inr β R y = both x y := by
  apply ext <;> simp

lemma inl_fst_add_inr_snd (x : J) : inl S (fst x) + inr β R (snd x) = x := by
  rw [inl_add_inr, both_fst_snd]

lemma dot_split (x y : J) : x.dot y = (fst x).dot (fst y) + (snd x).dot (snd y) := by
  rw [Form.dot_block, Form.dot_block, Form.dot_eq]
  rw [Fintype.sum_bool, add_comm]; rfl

lemma dot_both (x : J) (y : L₁) (z : L₂) :
    x.dot (both y z) = (fst x).dot y + (snd x).dot z :=
  dot_split x _

@[simp] lemma inl_dot (x : L₁) (y : J) : (inl S x).dot y = x.dot (fst y) := by
  rw [dot_split]; simp

@[simp] lemma inr_dot (x : L₂) (y : J) : (inr β R x).dot y = x.dot (snd y) := by
  rw [dot_split]; simp

@[simp] lemma dot_inl (x : J) (y : L₁) : x.dot (inl S y) = (fst x).dot y := by
  rw [dot_split]; simp

@[simp] lemma dot_inr (x : J) (y : L₂) : x.dot (inr β R y) = (snd x).dot y := by
  rw [dot_split]; simp

lemma xy_false (β : Beta) (x y : R → ℝ) :
    Form.xy (dims β R S) false x y = inl S (β.xy x y) := by
  rw [Form.xy_eq]
  apply Form.ext
  rintro (_|_)
  · rw [Form.single_same]
    exact (β.xy_apply x y ()).symm
  · rw [Form.single_of_ne (by intro h; cases h)]; rfl

lemma xy_true (β : Beta) (x y : S → ℝ) :
    Form.xy (dims β R S) true x y = inr β R ((1 : Beta).xy x y) := by
  rw [Form.xy_eq]
  apply Form.ext
  rintro (_|_)
  · rw [Form.single_of_ne (by intro h; cases h)]; rfl
  · rw [Form.single_same]
    exact ((1 : Beta).xy_apply x y ()).symm

lemma sq_false (β : Beta) (x : R → ℝ) :
    Form.sq (dims β R S) false x = inl S (β.sq x) := xy_false β x x

lemma sq_true (β : Beta) (x : S → ℝ) :
    Form.sq (dims β R S) true x = inr β R ((1 : Beta).sq x) := xy_true β x x

section
variable (e : β.Euler R) (f : (1 : Beta).Euler S) (m : Mix β R S)

def euler : Euler (dims β R S) :=
  e.bilinearComp fst fst + f.bilinearComp snd snd +
  m.bilinearComp fst snd + m.flip.bilinearComp snd fst

lemma euler_apply (x y : J) : euler e f m x y =
    e (fst x) (fst y) + f (snd x) (snd y) + m (fst x) (snd y) + m (fst y) (snd x) := rfl

lemma euler_symm (he : e.IsSymm) (hf : f.IsSymm) :
    (euler e f m).IsSymm := by
  intro x y
  rw [euler_apply, euler_apply, he, hf]
  abel

@[simp] lemma euler_ll (x y : L₁) :
    euler e f m (inl S x) (inl S y) = e x y := by simp [euler_apply]
@[simp] lemma euler_lr (x : L₁) (y : L₂) :
    euler e f m (inl S x) (inr β R y) = m x y := by simp [euler_apply]
@[simp] lemma euler_rl (x : L₂) (y : L₁) :
    euler e f m (inr β R x) (inl S y) = m y x := by simp [euler_apply]
@[simp] lemma euler_rr (x y : L₂) :
    euler e f m (inr β R x) (inr β R y) = f x y := by simp [euler_apply]

end

def Mix.simple (a : L₁) (b : L₂) : Mix β R S :=
  ContinuousLinearMap.smulRight
    (LinearMap.toContinuousLinearMap (Form.dot.flip a))
    (LinearMap.toContinuousLinearMap (Form.dot.flip b))

lemma Mix.simple_apply (a x : L₁) (b y : L₂) :
    Mix.simple a b x y = x.dot a * y.dot b := rfl

variable {L : Type*} (d : Deg L (β.Form R)) (g : Deg L ((1 : Beta).Form S))

/-- The joint degree. -/
def degree : Deg L J where
  Reg x := d.Reg x ∧ g.Reg x
  deg x := both (d.deg x) (g.deg x)

lemma deg_degree (x : L) : (degree d g).deg x = both (d.deg x) (g.deg x) := rfl

lemma reg_degree (x : L) : (degree d g).Reg x ↔ d.Reg x ∧ g.Reg x := .rfl

lemma test_inl_val (t : L₁) (x : L) :
    ((degree d g).test (inl S t)).deg x = (d.test t).deg x :=
  inl_dot t _

lemma test_inr_val (t : L₂) (x : L) :
    ((degree d g).test (inr β R t)).deg x = (g.test t).deg x :=
  inr_dot t _

end OAI.NumberTheory.BSD.RADCOM.Energy.Two
