module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Tint.Bi

/-!
# Mixing functions of a grading

Assembly of linear maps according to degree, in particular the spectral
calculus: `t.mix f` multiplies by `f i` on degree `i`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Tint

variable {A : Type} [Ring A] [Algebra ℂ A] (t : Tint A)
    {B : Type} [Ring B] [Algebra ℂ B] (u : Tint B)
    {i : ℤ} {a : A}

open Function

lemma finite_part (a) : (support (fun i => t.part i a)).Finite := by
  obtain ⟨s,e⟩ := t.fin a
  refine s.finite_toSet.subset (fun i (hi : t.part i a ≠ 0) => ?_)
  by_contra h
  have : i ∉ s := h
  apply hi
  rw [← e]
  simp [part_part,this]

section Collect
variable {V : Type*} [AddCommGroup V] [Module ℂ V] (f : ℤ → A →ₗ[ℂ] V)

lemma exists_collect :
    ∃ g : A →ₗ[ℂ] V, ∀ i a, t.Deg i a → g a = f i a := by
  have fin (a) : HasFiniteSupport (fun i => f i (t.part i a)) :=
    (t.finite_part a).subset fun i (hi : f i (t.part i a) ≠ 0) (h : t.part i a = 0) =>
      hi (by rw [h,map_zero])
  let g : A →ₗ[ℂ] V := {
    toFun := fun a => ∑ᶠ i, f i (t.part i a)
    map_add' := by intros; simp only [map_add]; exact finsum_add_distrib (fin _) (fin _)
    map_smul' := by simp [smul_finsum' _ (fin _)]
  }
  refine ⟨g,fun i a ha => (finsum_eq_single _ i ?_).trans (congrArg (f i) ha.eq)⟩
  intro j ne
  rw [ha.zero_of_ne ne,map_zero]

/-- Collect a linear map by prescribing it in each degree. -/
def collect : A →ₗ[ℂ] V := (t.exists_collect f).choose

lemma collect_deg (ha : t.Deg i a) : t.collect f a = f i a :=
  (t.exists_collect f).choose_spec i a ha

lemma collect_eq {s : Finset ℤ} (h : ∑ i ∈ s, t.part i a = a) :
    t.collect f a = ∑ i ∈ s, f i (t.part i a) := by
  conv_lhs => rw [← h,map_sum]
  exact Finset.sum_congr rfl fun _ _ => t.collect_deg f (t.deg_part ..)

end Collect

section Shift
variable (k : ℤ) (f : A →ₗ[ℂ] B)

/-- Degree-`k` part of a linear map. -/
def shift : A →ₗ[ℂ] B :=
  t.collect fun i => (u.part (i+k)).comp f

lemma shift_deg (ha : t.Deg i a) : t.shift u k f a = u.part (i+k) (f a) :=
  t.collect_deg (fun i => (u.part (i+k)).comp f) ha

lemma deg_shift (ha : t.Deg i a) : u.Deg (i+k) (t.shift u k f a) := by
  rw [t.shift_deg u k f ha]; exact u.deg_part ..

lemma shift_part (i a) : t.shift u k f (t.part i a) = u.part (i+k) (t.shift u k f a) :=
  t.map_part_shift u _ _ (fun _ _ => t.deg_shift u k f) ..

lemma part_shift (i a) : u.part i (t.shift u k f a) = u.part i (f (t.part (i-k) a)) := by
  simpa [t.shift_deg u k f (t.deg_part ..)] using (t.shift_part u k f (i-k) a).symm

lemma shift_eq (h : ∀ i, u.Deg (i+k) (f (t.part i a))) : t.shift u k f a = f a := by
  obtain ⟨s,e⟩ := t.fin a
  rw [← e,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => (t.shift_deg u k f (t.deg_part ..)).trans (h i).eq

lemma shift_sum {s : Finset ℤ} (h : ∑ i ∈ s, t.part i a = a) :
    t.shift u k f a = ∑ i ∈ s, u.part (i+k) (f (t.part i a)) :=
  t.collect_eq (fun i => (u.part (i+k)).comp f) h

end Shift

section Mix
variable (f : ℤ → ℂ)

/-- Scalar spectral multiplier. -/
def mix : A →ₗ[ℂ] A := t.collect (fun i => f i • LinearMap.id)

lemma mix_deg (ha : t.Deg i a) : t.mix f a = f i • a :=
  t.collect_deg (fun i => f i • LinearMap.id) ha

lemma mix_sum {s : Finset ℤ} (h : ∑ i ∈ s, t.part i a = a) :
    t.mix f a = ∑ i ∈ s, f i • t.part i a :=
  t.collect_eq (fun i => f i • LinearMap.id) h

lemma mix_part (i a) : t.mix f (t.part i a) = t.part i (t.mix f a) :=
  t.map_part t _ (fun _ _ ha => by rw [t.mix_deg f ha]; exact ha.smul _) ..

lemma part_mix (i a) : t.part i (t.mix f a) = f i • t.part i a :=
  (t.mix_part ..).symm.trans (t.mix_deg _ (t.deg_part ..))

lemma high_mix (ha : t.High i a) : t.High i (t.mix f a) :=
  fun _ h => by rw [part_mix,ha _ h,smul_zero]

lemma mix_const (c a) : t.mix (fun _ => c) a = c • a :=
  t.part_ext fun i => by rw [part_mix,map_smul]

lemma mix_mix (g a) : t.mix f (t.mix g a) = t.mix (fun i => f i * g i) a :=
  t.part_ext fun i => by rw [part_mix,part_mix,part_mix,smul_smul]

lemma mix_map_shift (g : A →ₗ[ℂ] B) (k)
    (h : ∀ i a, g (t.part i a) = u.part (i+k) (g a)) (a) :
    u.mix f (g a) = g (t.mix (fun i => f (i+k)) a) := by
  induction a using t.induction with
  | add => simp [*]
  | deg i a ha =>
    have hb : u.Deg (i+k) (g a) := by rw [deg_iff,← h,ha.eq]
    rw [u.mix_deg f hb,t.mix_deg _ ha,map_smul]

lemma map_mix (g : A →ₗ[ℂ] B)
    (h : ∀ i a, g (t.part i a) = u.part i (g a)) (a) :
    g (t.mix f a) = u.mix f (g a) := by
  simpa using (t.mix_map_shift u f g 0 (by simpa using h) a).symm

lemma mix_mul_left (ha : t.Deg i a) (b) :
    t.mix f (a*b) = a * t.mix (fun j => f (j+i)) b :=
  t.mix_map_shift t f (LinearMap.mulLeft ℂ a) i
    (t.map_part_shift t _ _ (fun _ _ h => (ha.mul h).congr (add_comm ..))) b

lemma mix_mul_right (ha : t.Deg i a) (b) :
    t.mix f (b*a) = t.mix (fun j => f (j+i)) b * a :=
  t.mix_map_shift t f (LinearMap.mulRight ℂ a) i
    (t.map_part_shift t _ _ (fun _ _ h => h.mul ha)) b

end Mix

/-- Grading derivation. Multiplies by degree. -/
def weight : A →ₗ[ℂ] A := t.mix fun i => i

lemma weight_deg (ha : t.Deg i a) : t.weight a = (i:ℂ) • a := t.mix_deg _ ha

lemma part_weight (i a) : t.part i (t.weight a) = (i:ℂ) • t.part i a := t.part_mix ..

lemma weight_one : t.weight 1 = 0 := by simpa using t.weight_deg t.deg_one

lemma weight_mul (a b) : t.weight (a*b) = t.weight a * b + a * t.weight b := by
  induction a using t.induction with
  | add => simp only [add_mul,map_add, *]; abel
  | deg i a ha =>
    induction b using t.induction with
    | add => simp only [mul_add,map_add, *]; abel
    | deg j b hb =>
      rw [t.weight_deg (ha.mul hb), t.weight_deg ha,t.weight_deg hb,Int.cast_add,
        add_smul,smul_mul_assoc,mul_smul_comm]

lemma deg_iff_weight : t.Deg i a ↔ t.weight a = (i:ℂ) • a := by
  refine ⟨t.weight_deg,fun h => t.part_ext fun j => ?_⟩
  rw [part_part]
  split
  · subst j; rfl
  · have hz : ((i:ℂ)-j) • t.part j a = 0 := by
      rw [sub_smul, ← part_weight,h,map_smul,sub_self]
    have ne : ((i:ℂ)-j) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Ne.symm ‹_›)
    rw [← inv_smul_smul₀ ne (t.part j a),hz,smul_zero]

lemma weight_eq_zero : t.weight a = 0 ↔ t.Deg 0 a := by simp [deg_iff_weight]

/-! ### Tail -/

/-- Truncate to degrees ≥ p. -/
def tail (p : ℤ) : A →ₗ[ℂ] A := t.mix fun i => if p ≤ i then 1 else 0

lemma tail_deg (ha : t.Deg i a) (p) : t.tail p a = if p ≤ i then a else 0 := by
  rw [tail,t.mix_deg _ ha]; split <;> simp

lemma part_tail (p i a) : t.part i (t.tail p a) = if p ≤ i then t.part i a else 0 := by
  rw [tail,part_mix]; split <;> simp

lemma high_tail (p a) : t.High p (t.tail p a) := fun i hi => by rw [part_tail,_root_.ite_eq_right hi.not_ge]

lemma tail_eq_self : t.tail i a = a ↔ t.High i a :=
  ⟨fun h => h ▸ t.high_tail _ _, fun h => t.part_ext fun j => by
    rw [part_tail]; split
    · rfl
    · rw [h _ (by omega)]⟩

lemma tail_tail (p q a) : t.tail p (t.tail q a) = t.tail (max p q) a :=
  t.part_ext fun i => by rw [part_tail,part_tail,part_tail]; split_ifs <;> first | rfl | omega

lemma tail_succ (p a) : t.tail (p+1) a = t.tail p a - t.part p a :=
  t.part_ext fun i => by
    rw [map_sub,part_tail,part_tail,part_part]
    split_ifs <;> first | omega | simp [*]

lemma tail_nonpos (hi : i ≤ 0) (a) : t.tail i a = a :=
  t.tail_eq_self.mpr (t.high_of_nonpos hi a)

lemma map_tail_shift (g : A →ₗ[ℂ] B) (k)
    (h : ∀ i a, g (t.part i a) = u.part (i+k) (g a)) (p a) :
    g (t.tail p a) = u.tail (p+k) (g a) := by
  simpa [tail] using (t.mix_map_shift u (fun i => if p+k ≤ i then 1 else 0) g k h a).symm

lemma map_tail (g : A →ₗ[ℂ] B) (h : ∀ i a, g (t.part i a) = u.part i (g a)) (p a) :
    g (t.tail p a) = u.tail p (g a) :=
  t.map_mix u _ g h a

namespace Bi
variable {t} {l r : Tint A} (b : Bi t l r)
include b

lemma mix_left_total (f i a) : l.mix f (t.part i a) = t.part i (l.mix f a) :=
  (l.map_mix l f (t.part i) (fun _ _ => (b.left_total ..).symm) a).symm

lemma mix_left_right (f i a) : l.mix f (r.part i a) = r.part i (l.mix f a) :=
  (l.map_mix l f (r.part i) (fun _ _ => (b.comm ..).symm) a).symm

lemma mix_comm (f g a) : l.mix f (r.mix g a) = r.mix g (l.mix f a) :=
  r.map_mix r g (l.mix f) (b.mix_left_right f) a

lemma weight_total (a) : t.weight a = l.weight a + r.weight a := by
  induction a using b.induction with
  | add => simp only [map_add, *]; abel
  | both i j a h => rw [t.weight_deg h.degree,l.weight_deg h.left,r.weight_deg h.right,
      Int.cast_add,add_smul]

end Bi

section Pointwise

variable {ι : Type} {R : ι → Type} [∀ i, Ring (R i)] [∀ i, Algebra ℂ (R i)]
    (c : ∀ i, Tint (R i)) (h : ∃ s : Finset ℤ, ∀ i, (c i).Bound s)

lemma pi_mix (f a i) : (pi c h).mix f a i = (c i).mix f (a i) :=
  (pi c h).map_mix (c i) f (LinearMap.proj i) (fun _ _ => rfl) a

lemma pi_weight (a i) : (pi c h).weight a i = (c i).weight (a i) := pi_mix ..
lemma pi_tail (p a i) : (pi c h).tail p a i = (c i).tail p (a i) := pi_mix ..

lemma pi_shift_apply (k) (f : A →ₗ[ℂ] ∀ i, R i) (a i) :
    t.shift (pi c h) k f a i = t.shift (c i) k ((LinearMap.proj i).comp f) a := by
  apply (c i).part_ext
  intro j
  rw [part_shift]
  exact congrFun (t.part_shift (pi c h) k f j a) i

end Pointwise

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Tint
