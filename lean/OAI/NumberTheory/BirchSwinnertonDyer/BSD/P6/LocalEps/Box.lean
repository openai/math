module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Primes
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.Completeness
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Normed.Group.Completion

/-!
# Nonarchimedean completed tensors
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

variable (p : Nat.Primes)

open TensorProduct IsUltrametricDist UniformSpace

namespace BoxBase

variable {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]

inductive In (r : ℝ) : X ⊗[ℤ] Y → Prop where
  | pure (x : X) (y : Y) (h : ‖x‖ * ‖y‖ ≤ r) : In r (x ⊗ₜ y)
  | add {a b} : In r a → In r b → In r (a + b)

lemma In.nonneg {z : X ⊗[ℤ] Y} {r} (h : In r z) : 0 ≤ r := by
  induction h with
  | pure x y h => exact le_trans (by positivity) h
  | add => assumption

lemma In.mono {z : X ⊗[ℤ] Y} {r s} (h : In r z) (hrs : r ≤ s) : In s z := by
  induction h with
  | pure x y h => exact .pure x y (h.trans hrs)
  | add _ _ ih ih' => exact .add ih ih'

lemma In.neg {z : X ⊗[ℤ] Y} {r} (h : In r z) : In r (-z) := by
  induction h with
  | pure x y h =>
    rw [← neg_tmul]
    exact .pure _ _ (by simpa)
  | add _ _ ih ih' =>
    rw [neg_add]
    exact .add ih ih'

def gauge (z : X ⊗[ℤ] Y) : ℝ := sInf {r | In r z}

lemma in_zero : In 0 (0 : X ⊗[ℤ] Y) := by
  simpa using In.pure (r := 0) (0 : X) (0 : Y) (by simp)

lemma in_some (z : X ⊗[ℤ] Y) : {r | In r z}.Nonempty := by
  induction z with
  | tmul x y => exact ⟨_, In.pure x y le_rfl⟩
  | add _ _ i j =>
    obtain ⟨r, hr⟩ := i
    obtain ⟨s, hs⟩ := j
    exact ⟨max r s, In.add (In.mono hr (le_max_left ..)) (In.mono hs (le_max_right ..))⟩

lemma gauge_nonneg (z : X ⊗[ℤ] Y) : 0 ≤ gauge z :=
  le_csInf (in_some z) fun _ => In.nonneg

lemma in_of_lt {z : X ⊗[ℤ] Y} {r} (h : gauge z < r) : In r z := by
  obtain ⟨s, i, hs⟩ := exists_lt_of_csInf_lt (in_some z) h
  exact In.mono i hs.le

lemma In.ge {z : X ⊗[ℤ] Y} {r} (h : In r z) : gauge z ≤ r :=
  csInf_le ⟨0, fun _ => In.nonneg⟩ h

lemma gauge_add (z z' : X ⊗[ℤ] Y) : gauge (z + z') ≤ max (gauge z) (gauge z') :=
  le_of_forall_gt_imp_ge_of_dense fun _ h =>
    ((in_of_lt ((le_max_left ..).trans_lt h)).add (in_of_lt ((le_max_right ..).trans_lt h))).ge

lemma gauge_neg (z : X ⊗[ℤ] Y) : gauge (-z) ≤ gauge z :=
  le_of_forall_gt_imp_ge_of_dense fun _ h => (in_of_lt h).neg.ge

variable (X Y)

structure Spec where
  T : Type
  [group : NormedAddCommGroup T]
  [complete : CompleteSpace T]
  [ultra : IsUltrametricDist T]
  ι : X ⊗[ℤ] Y →+ T
  norm_eq (z) : ‖ι z‖ = gauge z
  dense : DenseRange ι

@[reducible] def grp : SeminormedAddCommGroup (X ⊗[ℤ] Y) :=
  (show AddGroupSeminorm (X ⊗[ℤ] Y) from {
    toFun := gauge
    map_zero' := in_zero.ge.antisymm (gauge_nonneg _)
    add_le' z z' := (gauge_add z z').trans (max_le
      (le_add_of_nonneg_right (gauge_nonneg _)) (le_add_of_nonneg_left (gauge_nonneg _)))
    neg' z := (gauge_neg z).antisymm (by simpa using gauge_neg (-z))
  }).toSeminormedAddCommGroup

private theorem exists_spec : Nonempty (Spec X Y) := by
  let := grp X Y
  let A := X ⊗[ℤ] Y
  let : IsUltrametricDist (Completion A) := by
    apply isUltrametricDist_of_isNonarchimedean_norm
    intro x y
    induction x, y using Completion.induction_on₂ with
    | hp => exact isClosed_le (by fun_prop) (by fun_prop)
    | ih x y =>
      rw [← Completion.coe_add, Completion.norm_coe, Completion.norm_coe, Completion.norm_coe]
      exact gauge_add x y
  exact ⟨{ T := Completion A
           ι := Completion.toCompl
           norm_eq := Completion.norm_coe
           dense := Completion.denseRange_coe }⟩

@[no_expose] def spec : Spec X Y := (exists_spec X Y).some

end BoxBase

/-- Completed additive tensor product with nonarchimedean projective norm. -/
def Box (X Y : Type) [NormedAddCommGroup X] [NormedAddCommGroup Y] : Type :=
  (BoxBase.spec X Y).T

namespace Box

open BoxBase

variable (X Y : Type) [NormedAddCommGroup X] [NormedAddCommGroup Y]
instance : NormedAddCommGroup (Box X Y) := (spec X Y).group
instance : CompleteSpace (Box X Y) := (spec X Y).complete
instance : IsUltrametricDist (Box X Y) := (spec X Y).ultra

variable {X Y}

def incl : X ⊗[ℤ] Y →+ Box X Y := (spec X Y).ι
lemma dense : DenseRange (incl (X := X) (Y := Y)) := (spec X Y).dense
lemma norm_incl (z : X ⊗[ℤ] Y) : ‖incl z‖ = gauge z := (spec X Y).norm_eq z

def tmul (x : X) (y : Y) : Box X Y := incl (x ⊗ₜ y)

lemma tmul_add (x : X) (y z : Y) :
    tmul x (y + z) = tmul x y + tmul x z := by simp [tmul, TensorProduct.tmul_add]
lemma add_tmul (x y : X) (z : Y) :
    tmul (x + y) z = tmul x z + tmul y z := by simp [tmul, TensorProduct.add_tmul]
@[simp] lemma tmul_zero (x : X) : tmul x (0 : Y) = 0 := by simp [tmul]
@[simp] lemma zero_tmul (y : Y) : tmul (0 : X) y = 0 := by simp [tmul]

lemma norm_tmul_le (x : X) (y : Y) : ‖tmul x y‖ ≤ ‖x‖ * ‖y‖ :=
  (norm_incl _).trans_le (In.pure _ _ le_rfl).ge

@[elab_as_elim]
lemma induction {P : Box X Y → Prop} (a : Box X Y)
    (closed : IsClosed {a | P a})
    (tmul : ∀ x y, P (tmul x y))
    (add : ∀ a b, P a → P b → P (a + b)) : P a := by
  refine dense.induction_on a closed fun z => ?_
  induction z with
  | tmul => exact tmul _ _
  | add _ _ i j => rw [map_add]; exact add _ _ i j

variable {D : Type} [NormedAddCommGroup D]

lemma ext_cont {f g : Box X Y → D}
    (cf : Continuous f) (cg : Continuous g)
    (af : ∀ a b, f (a+b) = f a + f b)
    (ag : ∀ a b, g (a+b) = g a + g b)
    (h : ∀ x y, f (tmul x y) = g (tmul x y)) (a) : f a = g a := by
  induction a using induction with
  | closed => exact isClosed_eq cf cg
  | add _ _ i j => rw [af, ag, i, j]
  | tmul => apply h

section

variable [IsUltrametricDist D]

private lemma aux {c : ℝ} (hc : 0 ≤ c)
    (f : X ⊗[ℤ] Y →+ D) (b : ∀ x y, ‖f (x ⊗ₜ y)‖ ≤ c * (‖x‖ * ‖y‖))
    (z : X ⊗[ℤ] Y) : ‖f z‖ ≤ c * gauge z := by
  have hg : gauge z ∈ closure (Set.Ioi (gauge z)) := by simp
  apply (isClosed_le (continuous_const (y := ‖f z‖))
    (continuous_const (y := c) |>.mul continuous_id)).closure_subset
  refine closure_mono ?_ hg
  intro r hr
  change ‖f z‖ ≤ c * r
  have i := in_of_lt hr
  clear hg hr
  induction i with
  | pure x y h => exact (b x y).trans (mul_le_mul_of_nonneg_left h hc)
  | add _ _ i j => rw [map_add]; exact (norm_add_le_max ..).trans (max_le i j)

lemma norm_le {f : Box X Y → D} (cf : Continuous f) (af : ∀ a b, f (a+b) = f a + f b)
    {c : ℝ} (hc : 0 ≤ c) (H : ∀ x y, ‖f (tmul x y)‖ ≤ c * (‖x‖ * ‖y‖))
    (a : Box X Y) : ‖f a‖ ≤ c * ‖a‖ :=
  dense.induction_on a (isClosed_le cf.norm (by fun_prop)) fun z => by
    rw [norm_incl]
    exact aux hc ((AddMonoidHom.mk' f af).comp incl) H z

lemma lift_exists [CompleteSpace D] (f : X → Y → D)
    (l : ∀ x y z, f (x+y) z = f x z + f y z)
    (r : ∀ x y z, f x (y+z) = f x y + f x z)
    {c : ℝ} (hc : 0 ≤ c) (b : ∀ x y, ‖f x y‖ ≤ c * (‖x‖ * ‖y‖)) :
    ∃ g : Box X Y →+ D, Continuous g ∧ ∀ x y, g (tmul x y) = f x y := by
  let f' : X →+ Y →+ D := .mk' (fun x => .mk' (f x) (r x)) (fun x y => by ext; exact l ..)
  let g : X ⊗[ℤ] Y →+ D := TensorProduct.liftAddHom f' (by simp)
  have gg (x y) : g (x ⊗ₜ y) = f x y := TensorProduct.liftAddHom_tmul ..
  let := grp X Y
  have cg : UniformContinuous g := by
    apply LipschitzWith.uniformContinuous (K := ⟨c, hc⟩)
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact aux hc g (by simp only [gg]; exact b) _
  have ui := (show Isometry (incl (X := X) (Y := Y)) from
    Isometry.of_dist_eq fun x y => by rw [dist_eq_norm, dist_eq_norm, ← map_sub]; apply norm_incl
    ).isUniformInducing
  let h := (ui.isDenseInducing dense).extend g
  have ch : Continuous h := (uniformContinuous_uniformly_extend ui dense cg).continuous
  have gh (z) : h (incl z) = g z := uniformly_extend_of_ind ui dense cg z
  refine ⟨.mk' h ?_, ch, fun x y => (gh _).trans (gg x y)⟩
  refine dense.induction_on₂ (isClosed_eq (by fun_prop) (by fun_prop)) fun x y => ?_
  rw [← map_add, gh, gh, gh, map_add]

end

section Module

lemma smul_aux {R : Type} [NormedRing R] [IsUltrametricDist R]
    [Module R X] [IsBoundedSMul R X] (r : R) : ∃ g : Box X Y →+ Box X Y,
    Continuous g ∧ ∀ x y, g (tmul x y) = tmul (r • x) y :=
  lift_exists _ (by intros; rw [smul_add, add_tmul])
    (fun _ _ _ => tmul_add ..) (norm_nonneg r) fun x y => by
      rw [← mul_assoc]
      exact (norm_tmul_le ..).trans (mul_le_mul_of_nonneg_right
        (norm_smul_le ..) (norm_nonneg y))

variable {R : Type} [NormedRing R] [IsUltrametricDist R]
  [Module R X] [IsBoundedSMul R X]

instance : SMul R (Box X Y) := ⟨fun r => (smul_aux r).choose⟩

lemma smul_t (r : R) (x : X) (y : Y) : r • tmul x y = tmul (r • x) y :=
  (smul_aux r).choose_spec.2 ..

lemma tmul_smul_left (r : R) (x : X) (y : Y) : tmul (r • x) y = r • tmul x y :=
  (smul_t ..).symm

lemma cs (r : R) : Continuous (fun a : Box X Y => r • a) :=
  (smul_aux r).choose_spec.1

lemma sa (r : R) (a b : Box X Y) : r • (a+b) = r • a + r • b :=
  map_add (smul_aux r).choose ..


instance : Module R (Box X Y) where
  smul_add := sa
  smul_zero r := map_zero (smul_aux r).choose
  one_smul := ext_cont (cs (1 : R)) continuous_id (sa _) (fun _ _ => rfl)
    (by intros; rw [smul_t, one_smul])
  mul_smul r s := ext_cont (cs _) ((cs r).comp (cs s)) (sa _)
    (fun _ _ => by simp only [sa])
    (by intros; simp only [smul_t, mul_smul])
  add_smul r s := ext_cont (cs _) ((cs r).add (cs s)) (sa _)
    (fun _ _ => by rw [sa, sa, add_add_add_comm])
    (by intros; simp only [smul_t, add_smul, add_tmul])
  zero_smul := ext_cont (cs (0 : R)) continuous_const (sa _) (by simp)
    (by simp [smul_t])

instance : IsBoundedSMul R (Box X Y) :=
  .of_norm_smul_le fun r => norm_le (cs r) (sa r) (norm_nonneg r)
    fun x y => by
      rw [smul_t, ← mul_assoc]
      exact (norm_tmul_le ..).trans (mul_le_mul_of_nonneg_right
        (norm_smul_le ..) (norm_nonneg y))

end Module

instance {R : Type} [NormedField R] [IsUltrametricDist R] [NormedSpace R X] :
    NormedSpace R (Box X Y) := .mk norm_smul_le


section

variable [NormedSpace ℚ_[p] X] [NormedSpace ℚ_[p] Y]

lemma add_smul_Qp {f : X → Y} (add : ∀ x y, f (x+y) = f x + f y)
    (cont : Continuous f) (r : ℚ_[p]) (x : X) : f (r • x) = r • f x := by
  refine (Padic.denseRange_ratCast p).induction_on r
    (isClosed_eq (by fun_prop) (by fun_prop)) fun q => ?_
  exact map_ratCast_smul (.mk' f add : X →+ Y) ℚ_[p] ℚ_[p] q x

lemma tmul_smul_right (x : X) (r : ℚ_[p]) (y : Y) :
    tmul x (r • y) = r • tmul x y :=
  add_smul_Qp p (tmul_add x)
    (AddMonoidHomClass.continuous_of_bound (AddMonoidHom.mk' (tmul (Y := Y) x) (tmul_add x)) ‖x‖ (norm_tmul_le x))
    r y

def mkL : X →L[ℚ_[p]] Y →L[ℚ_[p]] Box X Y :=
  LinearMap.mkContinuous₂
    { toFun := fun x => { toFun := tmul x, map_add' := tmul_add x, map_smul' := tmul_smul_right p x }
      map_add' := fun _ _ => LinearMap.ext fun _ => add_tmul ..
      map_smul' := fun _ _ => LinearMap.ext fun _ => tmul_smul_left .. }
    1 (fun x y => by rw [one_mul]; exact norm_tmul_le x y)

@[simp] lemma mkL_apply (x : X) (y : Y) : mkL p x y = tmul x y := rfl

end

@[ext high]
lemma ext {R : Type} [Semiring R]
    [Module R (Box X Y)] [Module R D] {f g : Box X Y →L[R] D}
    (H : ∀ x y, f (tmul x y) = g (tmul x y)) : f = g :=
  ContinuousLinearMap.ext (ext_cont f.cont g.cont (map_add _) (map_add _) H)

section Lift

variable [NormedSpace ℚ_[p] X] [NormedSpace ℚ_[p] D]
  [IsUltrametricDist D] [CompleteSpace D]

/-- Universal property with bare function. -/
lemma exists_clm (f : X → Y → D)
    (l : ∀ x y z, f (x+y) z = f x z + f y z)
    (r : ∀ x y z, f x (y+z) = f x y + f x z)
    {c : ℝ} (hc : 0 ≤ c) (b : ∀ x y, ‖f x y‖ ≤ c * (‖x‖ * ‖y‖)) :
    ∃ g : Box X Y →L[ℚ_[p]] D, ∀ x y, g (tmul x y) = f x y := by
  obtain ⟨g, co, hg⟩ := lift_exists f l r hc b
  exact ⟨⟨{ g with map_smul' := add_smul_Qp p (map_add g) co }, co⟩, hg⟩

omit [CompleteSpace D] in
lemma op_le (f : Box X Y →L[ℚ_[p]] D) {c : ℝ} (hc : 0 ≤ c)
    (b : ∀ x y, ‖f (tmul x y)‖ ≤ c * (‖x‖ * ‖y‖)) : ‖f‖ ≤ c :=
  f.opNorm_le_bound hc (norm_le f.cont (map_add f) hc b)

variable [NormedSpace ℚ_[p] Y]

lemma exists_lift (f : X →L[ℚ_[p]] Y →L[ℚ_[p]] D) :
    ∃ g : Box X Y →L[ℚ_[p]] D, ∀ x y, g (tmul x y) = f x y :=
  exists_clm p _ (by simp) (by simp) (norm_nonneg f) fun x y => by
    rw [← mul_assoc]
    exact f.le_opNorm₂ ..

@[no_expose]
def lift (f : X →L[ℚ_[p]] Y →L[ℚ_[p]] D) : Box X Y →L[ℚ_[p]] D :=
  (exists_lift p f).choose

@[simp] lemma lift_tmul (f : X →L[ℚ_[p]] Y →L[ℚ_[p]] D) (x y) :
    lift p f (tmul x y) = f x y :=
  (exists_lift p f).choose_spec x y

end Lift

end Box
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
