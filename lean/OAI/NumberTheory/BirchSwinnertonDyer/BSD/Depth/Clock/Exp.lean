module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Carry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.PMCat.Forget
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Formal.Exp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Bit.Propagation.Depth


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.P3.Vol BSD.Bound
namespace BSD.Depth.Clock
variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
    [Linear ℝ C] [CostLinear ℝ C]
    {X Y : PropCat C} (x : Clock X)

section
variable {I : Type*} {X : I → PropCat C} {u : I → ℝ} {l : I → Label}
    {x : ∀ i, Clock (X i)} {a b : I → ℝ}

private lemma exp_raw
    (hp : Bit.Propagation u l ε (fun i => (x i).bits))
    (hw : Moderate u (fun i => (x i).face.width))
    (hab : ∀ i, a i < b i)
    (hab' : Moderate u (fun i => (b i - a i)⁻¹))
    (ht : ∀ i, (x i).Touch (a i) (b i)) :
    PMWt u l (fun i => (a i, b i)) (fun _ => 0)
      (fun i => assemble (Formal.Exp (x i).time)) :=
  hp.exp_touch (a := fun i => (x i).face.lo) hab hab' hw (fun i => (ht i).bits)

private lemma expInv_raw
    (hp : Bit.Propagation u l ε (fun i => (x i).bits))
    (hw : Moderate u (fun i => (x i).face.width))
    (hab : ∀ i, a i < b i)
    (hab' : Moderate u (fun i => (b i - a i)⁻¹))
    (ht : ∀ i, (x i).Touch (a i) (b i)) :
    PMWt u l (fun i => ((-b i : ℝ), -a i)) (fun _ => 0)
      (fun i => assemble (Formal.Exp (-(x i).time))) := by
  have t (i : I) : (x i).bits.Touch (-(x i).face.lo) (-(x i).face.width) (-b i) (-a i) := by
    intro n s hs
    obtain ⟨r,hr,h₁,h₂⟩ := (ht i).bits s hs
    exact ⟨r,hr,by constructor <;> linarith⟩
  have e (i : I) : -(x i).time =
      (-(x i).face.lo) • 1 + (-(x i).face.width) • (x i).bits.dtime := by
    rw [time,neg_smul,neg_smul,neg_add]
  simp only [e]
  exact hp.exp_touch (lo := fun i => -b i) (hi := fun i => -a i)
    (fun _ => neg_lt_neg (hab _))
    (hab'.congr fun _ => by congr 1; ring) hw.neg t

end

lemma raw_bound_exp :
    PMBound x.label (x.face.lo,x.face.hi) (assemble (Formal.Exp x.time)) :=
  (exp_raw (x := fun _ => x) x.propagation (.const ..)
    (fun _ => x.face.lo_lt_hi) (.const ..) (fun _ => x.touch)).pmbound ()

/-- Exponential clock twist. -/
def exp : (PMCat.static C).obj X ⟶ (PMCat.static C).obj X :=
  ⟨_,x.raw_bound_exp.isPropagator⟩

lemma delayed_exp : Delayed 0 x.exp :=
  ⟨x.label, _, x.label_a.ge, x.raw_bound_exp⟩

lemma pmwt_exp {I : Type*} {X : I → PropCat C} {u : I → ℝ} {l : I → Label}
    {x : ∀ i, Clock (X i)} {a b : I → ℝ}
    (hp : Bit.Propagation u l ε (fun i => (x i).bits))
    (hw : Moderate u (fun i => (x i).face.width))
    (hab : ∀ i, a i < b i)
    (hab' : Moderate u (fun i => (b i - a i)⁻¹))
    (ht : ∀ i, (x i).Touch (a i) (b i)) :
    PMWt u l (fun i => (a i, b i)) (fun _ => 0) (fun i => (x i).exp.mat) :=
  exp_raw hp hw hab hab' ht

lemma raw_bound_expInv :
    PMBound x.label ((-x.face.hi : ℝ), -x.face.lo) (assemble (Formal.Exp (-x.time))) :=
  (expInv_raw (x := fun _ => x) x.propagation (.const ..)
    (fun _ => x.face.lo_lt_hi) (.const ..) (fun _ => x.touch)).pmbound ()

/-- Inverse Exponential clock twist. -/
def expInv : (PMCat.static C).obj X ⟶ (PMCat.static C).obj X :=
  ⟨_,x.raw_bound_expInv.isPropagator⟩

lemma delayed_expInv : Delayed 0 x.expInv :=
  ⟨x.label, _, x.label_a.ge, x.raw_bound_expInv⟩

lemma pmwt_expInv {I : Type*} {X : I → PropCat C} {u : I → ℝ} {l : I → Label}
    {x : ∀ i, Clock (X i)} {a b : I → ℝ}
    (hp : Bit.Propagation u l ε (fun i => (x i).bits))
    (hw : Moderate u (fun i => (x i).face.width))
    (hab : ∀ i, a i < b i)
    (hab' : Moderate u (fun i => (b i - a i)⁻¹))
    (ht : ∀ i, (x i).Touch (a i) (b i)) :
    PMWt u l (fun i => ((-b i : ℝ), -a i)) (fun _ => 0) (fun i => (x i).expInv.mat) :=
  expInv_raw hp hw hab hab' ht

/-! ### Algebraic exponential rules -/

private lemma crossExp {D : Type*} [Category* D] [Preadditive D] [Linear ℝ D]
    {A B : D} {x : End A} {f : A ⟶ B} {y z : End B} {c : ℝ}
    (h : x.asHom ≫ f + f ≫ z.asHom = f ≫ y.asHom + c • f) (hc : Commute y z) :
    Formal.Exp x ≫ Formal.const f ≫ Formal.Exp z =
      Formal.const f ≫ Formal.Exp y ≫ Formal.Exp (c • (1 : End B)) := by
  let w : End B := (c • 1 + y) - z
  have hw : x.asHom ≫ f = f ≫ w.asHom := by
    have ew : w.asHom = (c • 𝟙 B + y.asHom) - z.asHom := rfl
    rw [ew,Preadditive.comp_sub,Preadditive.comp_add,Linear.comp_smul, Category.comp_id,
      eq_sub_iff_add_eq,h,add_comm]
  have hz : Commute z w :=
    (((Commute.one_right z).smul_right c).add_right hc.symm).sub_right (Commute.refl z)
  have he : Formal.Exp z * Formal.Exp w =
      Formal.Exp (c • (1 : End B)) * Formal.Exp y := by
    rw [← Formal.Exp_add hz, ← Formal.Exp_add ((Commute.one_left y).smul_left c)]
    unfold w
    rw [add_sub_cancel]
  have e : Formal.Exp x ≫ Formal.const f = Formal.const f ≫ Formal.Exp w :=
    Formal.Exp_square hw
  rw [← Category.assoc,e,Category.assoc]
  exact congrArg (Formal.const f ≫ ·) he

open PMCat

lemma series_exp : series x.exp = Formal.Exp x.time := rfl
lemma series_expInv : series x.expInv = Formal.Exp (-x.time) := rfl

@[reassoc (attr := simp)]
lemma exp_expInv : x.exp ≫ x.expInv = 𝟙 _ := by
  apply series_ext
  rw [series_comp,series_exp,series_expInv,series_id]
  exact Formal.Exp_neg_mul_Exp _

@[reassoc (attr := simp)]
lemma expInv_exp : x.expInv ≫ x.exp = 𝟙 _ := by
  apply series_ext
  rw [series_comp,series_expInv,series_exp,series_id]
  exact Formal.Exp_mul_Exp_neg _

instance : IsIso x.exp := ⟨x.expInv,x.exp_expInv,x.expInv_exp⟩

@[simp] lemma head_exp : (PMCat.head C).map x.exp = 𝟙 _ := by
  change Formal.Exp x.time 0 = 𝟙 _
  exact Formal.Exp_apply_zero _

lemma series_exp_const (r : ℝ) :
    series (const X r).exp = Formal.time X r := by
  rw [series_exp,time_const]
  exact Formal.Exp_smul_one _

lemma exp_of_zero (h : x.time = 0) : x.exp = 𝟙 _ := by
  apply series_ext
  rw [series_exp,h,Formal.Exp_zero,series_id]
  rfl

@[simp] lemma exp_const_zero : (const X 0).exp = 𝟙 _ :=
  exp_of_zero _ (by rw [time_const, zero_smul])

lemma exp_of_time {x : Clock X} {f : X ⟶ Y} {y : Clock Y}
    (h : x.time.asHom ≫ f = f ≫ y.time.asHom) :
    x.exp ≫ (PMCat.static C).map f = (PMCat.static C).map f ≫ y.exp := by
  apply series_ext
  rw [series_comp,series_comp,series_exp,series_exp,series_static]
  exact Formal.Exp_square h

lemma exp_square (y : Clock Y) {f : X ⟶ Y} (hxy : x.face = y.face)
    (hf : ∀ n, x.bits.bit n ≫ f = f ≫ y.bits.bit n) :
    x.exp ≫ (PMCat.static C).map f = (PMCat.static C).map f ≫ y.exp :=
  exp_of_time (x.time_square y hxy hf)

lemma Carries.exp {x : Clock X} {f : X ⟶ Y} {y z : Clock Y} {c : ℝ}
    (h : x.Carries f y z c) (hc : y.Sync z) :
    x.exp ≫ (PMCat.static C).map f ≫ z.exp =
      (PMCat.static C).map f ≫ y.exp ≫ (const Y c).exp := by
  apply series_ext
  simp only [series_comp,series_exp,time_const]
  rw [series_static]
  exact crossExp h.time hc.time

lemma Carries.exp_zero {x : Clock X} {f : X ⟶ Y} {y z : Clock Y}
    (h : x.Carries f y z 0) (hc : y.Sync z) :
    x.exp ≫ (PMCat.static C).map f ≫ z.exp =
      (PMCat.static C).map f ≫ y.exp := by
  rw [h.exp hc,exp_const_zero,Category.comp_id]

lemma Tracks.exp {x : Clock X} {f : X ⟶ Y} {y : Clock Y} (h : x.Tracks f y) :
    x.exp ≫ (PMCat.static C).map f = (PMCat.static C).map f ≫ y.exp :=
  exp_of_time h.time

lemma Sync.exp {x y : Clock X} (h : x.Sync y) :
    x.exp ≫ y.exp = y.exp ≫ x.exp := by
  apply series_ext
  simp only [series_comp,series_exp]
  have t : Formal.Exp y.time * Formal.Exp x.time =
      Formal.Exp x.time * Formal.Exp y.time := by
    rw [← Formal.Exp_add h.time.symm,← Formal.Exp_add h.time,add_comm]
  exact t

end BSD.Depth.Clock

end OAI.NumberTheory.BirchSwinnertonDyer
