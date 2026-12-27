module
public import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Tint: grading of an algebra

A nonnegative grading of an algebra over ℂ, encoded by projectors
`part` (orthogonal and summing to the identity).

For the Forms API. Used for total, left and right degree; both
pointwise (`Blade`) and globally (`Stage.Form`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

/-- Nonnegative multiplicative grading. -/
structure Tint (A : Type) [Ring A] [Algebra ℂ A] where
  part (i : ℤ) : A →ₗ[ℂ] A
  part_part (i j a) : part i (part j a) = if i = j then part j a else 0
  fin (a : A) : ∃ s : Finset ℤ, ∑ i ∈ s, part i a = a
  nonneg {i} (hi : i < 0) (a : A) : part i a = 0
  unit_grade : part 0 1 = 1
  mul_grade {i j a b} (ha : part i a = a) (hb : part j b = b) : part (i+j) (a*b) = a*b

namespace Tint

variable {A : Type} [Ring A] [Algebra ℂ A] (t : Tint A)
variable {B : Type} [Ring B] [Algebra ℂ B] (u : Tint B)
variable {ι : Type*} {i j : ℤ} {a b : A}

/-- Homogeneous. -/
def Deg (i : ℤ) (a : A) : Prop := t.part i a = a

lemma deg_iff : t.Deg i a ↔ t.part i a = a := .rfl

@[simp] lemma deg_zero (i) : t.Deg i 0 := map_zero _
lemma deg_one : t.Deg 0 1 := t.unit_grade
@[simp] lemma deg_part (i) (a) : t.Deg i (t.part i a) := by rw [deg_iff,part_part,_root_.ite_eq_left rfl]

section
variable {t}

lemma Deg.eq (h : t.Deg i a) : t.part i a = a := h

lemma Deg.part (h : t.Deg i a) (j) : t.part j a = if j = i then a else 0 := by
  simpa only [h.eq] using t.part_part j i a

lemma Deg.zero_of_ne (h : t.Deg i a) (hne : j ≠ i) : t.part j a = 0 := by rw [h.part,_root_.ite_eq_right hne]

lemma Deg.eq_zero_of_neg (h : t.Deg i a) (hi : i < 0) : a = 0 := h.eq.symm.trans (t.nonneg hi a)

lemma Deg.add (ha : t.Deg i a) (hb : t.Deg i b) : t.Deg i (a+b) := by rw [deg_iff,map_add,ha.eq,hb.eq]
lemma Deg.neg (ha : t.Deg i a) : t.Deg i (-a) := by rw [deg_iff,map_neg,ha.eq]
lemma Deg.sub (ha : t.Deg i a) (hb : t.Deg i b) : t.Deg i (a-b) := by rw [deg_iff,map_sub,ha.eq,hb.eq]
lemma Deg.smul (ha : t.Deg i a) (z : ℂ) : t.Deg i (z • a) := by rw [deg_iff,map_smul,ha.eq]
lemma Deg.mul (ha : t.Deg i a) (hb : t.Deg j b) : t.Deg (i+j) (a*b) := t.mul_grade ha hb

lemma Deg.congr (ha : t.Deg i a) (h : i = j) : t.Deg j a := h ▸ ha

lemma Deg.pow (ha : t.Deg i a) (n : ℕ) : t.Deg (n * i) (a ^ n) := by
  induction n with
  | zero => simpa using t.deg_one
  | succ _ hn => rw [Nat.cast_succ,add_mul,one_mul,pow_succ]; exact hn.mul ha

end

lemma deg_sum {s : Finset ι} {f : ι → A} (h : ∀ k ∈ s, t.Deg i (f k)) :
    t.Deg i (∑ k ∈ s, f k) := by
  rw [deg_iff,map_sum]
  exact Finset.sum_congr rfl fun k hk => (h k hk).eq

lemma part_ext (h : ∀ i, t.part i a = t.part i b) : a = b := by
  obtain ⟨s,e⟩ := t.fin (a-b)
  apply sub_eq_zero.mp
  rw [← e]
  simp [h]

lemma sum_part {s : Finset ℤ} (h : ∀ i ∉ s, t.part i a = 0) :
    ∑ i ∈ s, t.part i a = a := by
  apply t.part_ext
  intro i
  simp only [map_sum,t.part_part,Finset.sum_ite_eq]
  split
  · rfl
  · exact (h i ‹_›).symm

/-- Induct reducing to a homogeneous element. -/
@[elab_as_elim]
lemma induction {P : A → Prop} (deg : ∀ i a, t.Deg i a → P a)
    (add : ∀ a b, P a → P b → P (a+b)) (a) : P a := by
  obtain ⟨s,e⟩ := t.fin a
  rw [← e]
  exact Finset.sum_induction _ _ add (deg _ _ (t.deg_zero 0)) fun i _ => deg i _ (t.deg_part i a)

lemma part_one (i) : t.part i 1 = if i = 0 then 1 else 0 := t.deg_one.part _

lemma map_part_shift {H : Type*} [FunLike H A B] [AddMonoidHomClass H A B]
    (f : H) (k : ℤ) (h : ∀ i x, t.Deg i x → u.Deg (i+k) (f x)) (i) (x) :
    f (t.part i x) = u.part (i+k) (f x) := by
  induction x using t.induction with
  | add _ _ p q => rw [map_add,map_add,p,q,map_add,map_add]
  | deg j x hx =>
    rw [hx.part,(h _ _ hx).part]
    simp [apply_ite f]

lemma map_part {H : Type*} [FunLike H A B] [AddMonoidHomClass H A B]
    (f : H) (h : ∀ i x, t.Deg i x → u.Deg i (f x)) (i) (x) :
    f (t.part i x) = u.part i (f x) := by
  simpa using t.map_part_shift u f 0 (by simpa using h) i x

variable {t} in
lemma Deg.part_mul (ha : t.Deg i a) (k b) : t.part k (a*b) = a * t.part (k-i) b := by
  simpa using (t.map_part_shift t (LinearMap.mulLeft ℂ a) i
    (fun j x hx => (ha.mul hx).congr (add_comm i j)) (k-i) b).symm

variable {t} in
lemma Deg.part_mul_right (ha : t.Deg i a) (k b) : t.part k (b*a) = t.part (k-i) b * a := by
  simpa using (t.map_part_shift t (LinearMap.mulRight ℂ a) i
    (fun _ _ hx => hx.mul ha) (k-i) b).symm

/-! ### Filtration -/

/-- Located in degrees ≥ i. -/
def High (i : ℤ) (a : A) : Prop := ∀ j < i, t.part j a = 0

lemma high_zero (i) : t.High i 0 := fun _ _ => map_zero _
lemma high_of_nonpos (hi : i ≤ 0) (a) : t.High i a :=
  fun _ h => t.nonneg (lt_of_lt_of_le h hi) _

section
variable {t}

lemma Deg.high (ha : t.Deg i a) : t.High i a := fun _ h => ha.zero_of_ne h.ne
lemma High.mono (ha : t.High i a) (h : j ≤ i) : t.High j a :=
  fun _ hj => ha _ (lt_of_lt_of_le hj h)

lemma High.add (ha : t.High i a) (hb : t.High i b) : t.High i (a+b) := fun j h => by
  rw [map_add,ha j h,hb j h,add_zero]

lemma High.neg (ha : t.High i a) : t.High i (-a) := fun j h => by rw [map_neg,ha j h,neg_zero]
lemma High.sub (ha : t.High i a) (hb : t.High i b) : t.High i (a-b) := by
  rw [sub_eq_add_neg]; exact ha.add hb.neg

lemma High.smul (ha : t.High i a) (z : ℂ) : t.High i (z • a) := fun j h => by
  rw [map_smul,ha j h,smul_zero]

lemma High.part (ha : t.High i a) (j) : t.High i (t.part j a) := by
  rcases lt_or_ge j i with h|h
  · rw [ha j h]; exact t.high_zero i
  · exact (t.deg_part j a).high.mono h

lemma High.succ (ha : t.High i a) (h : t.part i a = 0) : t.High (i+1) a := fun j hj => by
  rcases lt_or_ge j i with g|g
  · exact ha j g
  · rwa [show j = i by omega]

lemma High.sub_part (ha : t.High i a) : t.High (i+1) (a - t.part i a) :=
  (ha.sub (ha.part _)).succ (by rw [map_sub,(t.deg_part _ _).eq, sub_self])

lemma High.induction {P : A → Prop} (ha : t.High i a)
    (deg : ∀ j ≥ i, ∀ a, t.Deg j a → P a)
    (add : ∀ a b, P a → P b → P (a+b)) : P a := by
  have h0 := deg i le_rfl _ (t.deg_zero _)
  obtain ⟨s,e⟩ := t.fin a
  rw [← e]
  refine Finset.sum_induction _ _ add h0 (fun j _ => ?_)
  rcases lt_or_ge j i with h|h
  · rwa [ha j h]
  · exact deg j h _ (t.deg_part _ _)

lemma High.mul (ha : t.High i a) (hb : t.High j b) : t.High (i+j) (a*b) := by
  refine ha.induction (P := fun x => t.High (i+j) (x*b)) (fun k hk x hx l hl => ?_) ?_
  · rw [hx.part_mul, hb _ (by omega), mul_zero]
  · intros; rw [add_mul]; exact High.add ‹_› ‹_›

lemma High.mul_right (ha : t.High i a) (b) : t.High i (a*b) := by
  simpa using ha.mul (t.high_of_nonpos le_rfl b)
lemma High.mul_left (ha : t.High i a) (b) : t.High i (b*a) := by
  simpa using (t.high_of_nonpos le_rfl b).mul ha

lemma High.part_mul (ha : t.High i a) (hb : t.High j b) :
    t.part (i+j) (a*b) = t.part i a * t.part j b := by
  have h := ha.sub_part.mul hb _ (show i+j < i+1+j by omega)
  rw [sub_mul,map_sub,(t.deg_part i a).part_mul, show i+j-i = j by omega] at h
  exact sub_eq_zero.mp h

end

lemma high_sum {s : Finset ι} {f : ι → A} (h : ∀ k ∈ s, t.High i (f k)) :
    t.High i (∑ k ∈ s, f k) :=
  Finset.sum_induction _ _ (fun _ _ => High.add) (t.high_zero i) h

lemma part_zero_mul (a b) : t.part 0 (a*b) = t.part 0 a * t.part 0 b :=
  (t.high_of_nonpos le_rfl a).part_mul (t.high_of_nonpos le_rfl b)

/-- The degree-zero projection as an algebra homomorphism. -/
def base : A →ₐ[ℂ] A := AlgHom.ofLinearMap (t.part 0) t.unit_grade (t.part_zero_mul)

lemma base_apply (a) : t.base a = t.part 0 a := rfl

/-! ### Construction by eigenvalues -/

open Module

/-- If generated additively by eigenvectors with eigenvalues
2^i for i nonnegative, get an algebra grading. -/
theorem of_eigen (f : A →ₐ[ℂ] A)
    (h : ∀ P : A → Prop, (∀ i : ℤ, 0 ≤ i → ∀ x, f x = (2:ℂ)^i • x → P x) →
      (∀ x y, P x → P y → P (x+y)) → ∀ x, P x) :
    ∃ t : Tint A, ∀ i x, t.Deg i x ↔ f x = (2:ℂ)^i • x := by
  let V (i : ℤ) := End.eigenspace f.toLinearMap (2^i)
  let W (i : ℤ) := ⨆ j, ⨆ (_ : j ≠ i), V j
  have inj : Function.Injective (fun i : ℤ => (2 : ℂ)^i) := by
    intro i j e
    apply (zpow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective
    simpa using congrArg norm e
  have indep : iSupIndep V := (End.eigenspaces_iSupIndep _).comp inj
  have sub {i j} (e : j ≠ i) : V j ≤ W i := le_iSup₂ (f := fun j (_ : j ≠ i) => V j) j e
  have mem {i x} : x ∈ V i ↔ f x = (2:ℂ)^i • x := End.mem_eigenspace_iff
  have cp (i) : IsCompl (V i) (W i) := by
    refine ⟨indep i, codisjoint_iff_le_sup.mpr (fun x _ => ?_)⟩
    refine h (· ∈ V i ⊔ W i) ?_ (fun _ _ => add_mem) x
    intro j _ y hy
    have v : V j ≤ V i ⊔ W i := by
      obtain rfl|ne := eq_or_ne j i
      · exact le_sup_left
      · exact (sub ne).trans le_sup_right
    exact v (mem.mpr hy)
  let p (i) := (V i).projection (W i) (cp i)
  have eqv {i x} : p i x = x ↔ f x = (2:ℂ)^i • x :=
    (Submodule.projection_eq_self_iff (cp i) x).trans mem
  have of_mem (i) {j x} (hx : x ∈ V j) : p i x = if i = j then x else 0 := by
    obtain rfl|ne := eq_or_ne i j
    · rw [_root_.ite_eq_left rfl]
      exact eqv.mpr (mem.mp hx)
    · rw [_root_.ite_eq_right ne]
      exact (Submodule.projection_apply_eq_zero_iff (cp i)).mpr (sub ne.symm hx)
  refine ⟨{
    part := p
    unit_grade := eqv.mpr (by simp)
    part_part i j a := of_mem i (Submodule.projection_apply_mem (cp j) a)
    fin := ?_
    nonneg := ?_
    mul_grade := ?_
  }, fun _ _ => eqv⟩
  · intro x
    suffices ∃ s : Finset ℤ, ∀ s', s ⊆ s' → ∑ i ∈ s', p i x = x by
      obtain ⟨s,hs⟩ := this
      exact ⟨s,hs s (by rfl)⟩
    refine h (fun x => ∃ s : Finset ℤ, ∀ s', s ⊆ s' → ∑ i ∈ s', p i x = x) ?_ ?_ x
    · intro i _ y hy
      refine ⟨{i}, fun s hs => ?_⟩
      simp [of_mem _ (mem.mpr hy), Finset.singleton_subset_iff.mp hs]
    · rintro y z ⟨s,hs⟩ ⟨w,hw⟩
      refine ⟨s ∪ w, fun s' e => ?_⟩
      simp only [map_add, Finset.sum_add_distrib]
      rw [hs _ (Finset.subset_union_left.trans e), hw _ (Finset.subset_union_right.trans e)]
  · intro i hi
    refine h _ (fun j hj x hx => ?_) (fun _ _ g k => by rw [map_add,g,k,add_zero])
    rw [of_mem i (mem.mpr hx),_root_.ite_eq_right (by omega)]
  · intro i j x y hx hy
    apply eqv.mpr
    rw [map_mul, eqv.mp hx, eqv.mp hy, smul_mul_assoc, mul_smul_comm, smul_smul,
      zpow_add₀ (by norm_num)]

/-! ### Products of uniformly bounded gradings -/

/-- Bound by a finite set. -/
def Bound (s : Finset ℤ) : Prop := ∀ i ∉ s, ∀ a, t.part i a = 0

section
variable {ι' : Type} {R : ι' → Type} [∀ i, Ring (R i)] [∀ i, Algebra ℂ (R i)]
    (c : ∀ i, Tint (R i)) (h : ∃ s : Finset ℤ, ∀ i, (c i).Bound s)

/-- Pointwise grading given a uniform bound. -/
def pi (h : ∃ s : Finset ℤ, ∀ i, (c i).Bound s) : Tint (∀ i, R i) where
  part n := {
    toFun := fun x i => (c i).part n (x i)
    map_add' _ _ := funext fun i => map_add ((c i).part _) _ _
    map_smul' _ _ := funext fun i => map_smul ((c i).part _) _ _
  }
  part_part n m x := by
    funext i
    change (c i).part n ((c i).part m _) = _
    rw [part_part]
    split <;> rfl
  unit_grade := funext fun i => (c i).unit_grade
  mul_grade ha hb := funext fun i => (c i).mul_grade (congrFun ha i) (congrFun hb i)
  nonneg hn _ := funext fun i => (c i).nonneg hn _
  fin x := by
    obtain ⟨s,hs⟩ := h
    refine ⟨s, ?_⟩
    funext i
    rw [Finset.sum_apply]
    exact (c i).sum_part (fun n hn => hs i n hn _)

lemma pi_apply (n) (x) (i) : (pi c h).part n x i = (c i).part n (x i) := rfl

lemma pi_deg (n) (x) : (pi c h).Deg n x ↔ ∀ i, (c i).Deg n (x i) := funext_iff

lemma pi_high (n) (x) : (pi c h).High n x ↔ ∀ i, (c i).High n (x i) :=
  ⟨fun H i m hm => congrFun (H m hm) i,
   fun H m hm => funext fun i => H i m hm⟩

end
end Tint
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
