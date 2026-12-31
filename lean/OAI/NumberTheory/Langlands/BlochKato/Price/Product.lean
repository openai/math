module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Room.Ratios

/-!
# Products of pencils
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price

open scoped Classical
section
variable {k I : Type} [Field k] {s : Set I}

namespace Coeff

def outer (a b : Coeff k) : Coeff k :=
  Finsupp.onFinset ((a.support ×ˢ b.support).image (Function.uncurry Nat.pair))
    (fun n => a n.unpair.1 * b n.unpair.2)
    (by
      intro n h
      obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp h
      exact Finset.mem_image.mpr ⟨n.unpair,Finset.mem_product.mpr
        ⟨Finsupp.mem_support_iff.mpr ha, Finsupp.mem_support_iff.mpr hb⟩,
        Nat.pair_unpair n⟩)

lemma outer_apply (a b : Coeff k) (n) :
    a.outer b n = a n.unpair.1 * b n.unpair.2 := rfl

@[simp] lemma outer_pair (a b : Coeff k) (i j) :
    a.outer b (Nat.pair i j) = a i * b j := by simp [outer_apply]

end Coeff

namespace Pencil

def mul (P Q : Pencil k I) : Pencil k I :=
  ∑ i ∈ P.support ×ˢ Q.support, Finsupp.single (i.1.zip i.2) ((P i.1).outer (Q i.2))

@[simp] lemma mul_zip (P Q : Pencil k I) (m n) :
    P.mul Q (m.zip n) = (P m).outer (Q n) := by
  rw [mul,Finsupp.finsetSum_apply, Finset.sum_eq_single (m,n),Finsupp.single_eq_same]
  · rintro ⟨a,b⟩ _ ne
    exact Finsupp.single_eq_of_ne (by simpa [Mark.zip_eq_zip] using ne.symm)
  · intro h
    rw [Finsupp.single_eq_same]
    ext j
    by_cases hp : P m = 0
    · simp [Coeff.outer_apply, hp]
    · have hq : Q n = 0 := by simpa [hp] using h
      simp [Coeff.outer_apply,hq]

lemma mem_support_mul {P Q : Pencil k I} {z} (h : z ∈ (P.mul Q).support) :
    ∃ m ∈ P.support, ∃ n ∈ Q.support, m.zip n = z := by
  by_contra! g
  apply Finsupp.mem_support_iff.mp h
  rw [mul,Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun i hi => ?_
  obtain ⟨a,b⟩ := Finset.mem_product.mp hi
  exact Finsupp.single_eq_of_ne (g _ a _ b).symm

lemma On.mul {P Q : Pencil k I} (hp : P.On s) (hq : Q.On s) : (P.mul Q).On s := by
  intro z h
  obtain ⟨m,a,n,b,rfl⟩ := mem_support_mul h
  exact (hp m a).zip (hq n b)

lemma outer_mem {P Q : Pencil k I} {v w : Coeff k}
    (hv : v ∈ P.space) (hw : w ∈ Q.space) :
    v.outer w ∈ (P.mul Q).space := by
  obtain ⟨a,ha⟩ := expand hv
  obtain ⟨b,hb⟩ := expand hw
  have e : v.outer w = ∑ m ∈ P.support, ∑ n ∈ Q.support,
      (a m * b n) • P.mul Q (m.zip n) := by
    ext i
    rw [ha,hb]
    simp only [Coeff.outer_apply,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul,
      mul_zip,Finset.sum_mul]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..
  rw [e]
  exact Submodule.sum_mem _ (fun _ _ => Submodule.sum_mem _ fun _ _ =>
    Submodule.smul_mem _ _ (mem_space _ _))

lemma space_mul_mono {P Q R S : Pencil k I}
    (hp : P.space ≤ R.space) (hq : Q.space ≤ S.space) :
    (P.mul Q).space ≤ (R.mul S).space := by
  apply Submodule.span_le.mpr
  rintro _ ⟨z,rfl⟩
  change P.mul Q z ∈ (R.mul S).space
  by_cases h : z ∈ (P.mul Q).support
  · obtain ⟨m,_,n,_,rfl⟩ := mem_support_mul h
    rw [mul_zip]
    exact outer_mem (hp (mem_space _ _)) (hq (mem_space _ _))
  · rw [Finsupp.notMem_support_iff.mp h]
    exact Submodule.zero_mem _

lemma pair_of_vars_mul {P Q : Pencil k I} {i j}
    (h : Nat.pair i j ∈ (P.mul Q).vars) : i ∈ P.vars ∧ j ∈ Q.vars := by
  obtain ⟨z,hz,h⟩ := Finset.mem_biUnion.mp h
  obtain ⟨m,_,n,_,rfl⟩ := mem_support_mul hz
  rw [Finsupp.mem_support_iff,mul_zip,Coeff.outer_pair,mul_ne_zero_iff] at h
  exact ⟨P.subset_vars m (Finsupp.mem_support_iff.mpr h.1),
    Q.subset_vars n (Finsupp.mem_support_iff.mpr h.2)⟩

lemma mul_ne {P Q : Pencil k I} (hp : P ≠ 0) (hq : Q ≠ 0) : P.mul Q ≠ 0 := by
  have entry (R : Pencil k I) (h : R ≠ 0) : ∃ m i, R m i ≠ 0 := by
    by_contra! g
    exact h (Finsupp.ext fun m => Finsupp.ext (g m))
  obtain ⟨m,i,a⟩ := entry P hp
  obtain ⟨n,j,b⟩ := entry Q hq
  intro e
  have t : P.mul Q (m.zip n) (Nat.pair i j) ≠ 0 := by
    rw [mul_zip,Coeff.outer_pair]
    exact mul_ne_zero a b
  rw [e] at t
  exact t rfl

end Pencil

namespace Test

def mul (t u : Test k I) : Test k I :=
  ⟨t.P.mul u.P,t.Q.mul u.Q,Pencil.space_mul_mono t.spans u.spans⟩

lemma On.mul {t u : Test k I} (h : t.On s) (g : u.On s) : (t.mul u).On s :=
  ⟨h.1.mul g.1, h.2.mul g.2⟩

end Test

namespace Pre

variable {O : Type} [CommRing O] [Algebra O k]
  (C : Pre O k s) (P Q : Pencil k I)

lemma ink_mul_pair (i j) :
    C.ink (P.mul Q) (Nat.pair i j) =
      ∑ m ∈ P.support, ∑ n ∈ Q.support, (P m i * Q n j) • C.mark (m.zip n) := by
  simp [Pencil.mul, Finset.sum_product]

lemma note_ink_mul {α : Type} (i j : α → ℕ) :
    C.note (fun a => C.ink (P.mul Q) (Nat.pair (i a) (j a))) =
      C.note (fun a => C.ink P (i a)) * C.note (fun a => C.ink Q (j a)) := by
  have e : C.note (fun b : Mark I × Mark I => C.mark (b.1.zip b.2)) =
      C.note (fun b => C.t (C.mark b.1) (C.mark b.2)) := by simp
  rw [← note_t]
  apply note_lin e
  intro _ _ _ f g h a
  rw [ink_mul_pair,ink_eq,ink_eq,map_sum (C.t),LinearMap.sum_apply]
  simp only [map_sum,map_smul,LinearMap.smul_apply]
  refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl fun n _ => ?_)
  rw [show f _ = _ from h (m,n),smul_smul,mul_comm]

lemma note_column_mul {α : Type} (i j : α → ℕ) (x y : α → C.V) :
    C.note (fun a => C.column (P.mul Q) (C.t (x a) (y a)) (Nat.pair (i a) (j a))) =
      C.note (fun a => C.column P (x a) (i a)) * C.note (fun a => C.column Q (y a) (j a)) := by
  simp only [column_ink,note_t,note_ink_mul]
  exact mul_mul_mul_comm ..

lemma note_column_mul_u {α : Type} (i j : α → ℕ) :
    C.note (fun a => C.column (P.mul Q) C.u (Nat.pair (i a) (j a))) =
      C.note (fun a => C.column P C.u (i a)) * C.note (fun a => C.column Q C.u (j a)) := by
  simpa only [C.t_u_u] using C.note_column_mul P Q i j (fun _ => C.u) (fun _ => C.u)

lemma Deal.product {C : Pre O k s} {P Q R S : Pencil k I} {x y z w}
    (h : C.Deal P x R z) (g : C.Deal Q y S w) :
    C.Deal (P.mul Q) (C.t x y) (R.mul S) (C.t z w) := by
  rw [C.deal_iff] at *
  have e (A B : Pencil k I) (a b) :
      C.note (C.column (A.mul B) (C.t a b)) =
        C.note (fun n : ℕ => C.column A a n.unpair.1) *
          C.note (fun n : ℕ => C.column B b n.unpair.2) := by
    simpa only [Nat.pair_unpair] using C.note_column_mul A B
      (fun n : ℕ => n.unpair.1) (fun n : ℕ => n.unpair.2) (fun _ => a) (fun _ => b)
  rw [e,e]
  exact Doc.mul_mono (note_le_pre h _) (note_le_pre g _)

lemma eval_mul_sum (z) :
    C.eval (P.mul Q) z = ∑ i ∈ P.vars, ∑ j ∈ Q.vars,
      C.t (C.ink (P.mul Q) (Nat.pair i j)) (z (Nat.pair i j)) := by
  let q := P.vars ×ˢ Q.vars
  have hi : Set.InjOn (Function.uncurry Nat.pair) (↑q : Set _) := by
    rintro ⟨i,j⟩ _ ⟨a,b⟩ _ e
    exact Prod.ext (Nat.pair_eq_pair.mp e).1 (Nat.pair_eq_pair.mp e).2
  have h : (P.mul Q).vars ⊆ q.image (Function.uncurry Nat.pair) := by
    intro n
    rw [← Nat.pair_unpair n]
    intro hn
    exact Finset.mem_image.mpr ⟨_,Finset.mem_product.mpr (Pencil.pair_of_vars_mul hn),rfl⟩
  rw [C.eval_ink _ h,Finset.sum_image hi]
  exact Finset.sum_product _ _ _

lemma bill_eval_mul_left (z) :
    C.bill (C.eval (P.mul Q) z) =
      C.bill (C.eval P (fun i => C.eval Q (fun j => z (Nat.pair i j)))) := by
  let t (p : ℕ × ℕ) := z (Nat.pair p.1 p.2)
  have h : C.note (fun p : ℕ × ℕ => C.t (C.ink (P.mul Q) (Nat.pair p.1 p.2)) (t p)) =
      C.note (fun p => C.t (C.ink P p.1) (C.t (C.ink Q p.2) (t p))) := by
    simp only [note_t,note_ink_mul,mul_assoc]
  apply bill_lin h
  intro _ _ _ f g e
  rw [eval_mul_sum]
  conv => rhs; arg 2; rw [C.eval_ink P (Finset.Subset.refl _)]
  simp only [C.eval_ink Q (Finset.Subset.refl _), map_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => e (i,j)

lemma bill_eval_mul_right (z) :
    C.bill (C.eval (P.mul Q) z) =
      C.bill (C.eval Q (fun j => C.eval P (fun i => z (Nat.pair i j)))) := by
  let t (p : ℕ × ℕ) := z (Nat.pair p.1 p.2)
  have h : C.note (fun p : ℕ × ℕ => C.t (C.ink (P.mul Q) (Nat.pair p.1 p.2)) (t p)) =
      C.note (fun p => C.t (C.ink Q p.2) (C.t (C.ink P p.1) (t p))) := by
    simp only [note_t,note_ink_mul]
    rw [mul_assoc,mul_left_comm]
  apply bill_lin h
  intro _ _ _ f g e
  rw [eval_mul_sum,Finset.sum_comm]
  conv => rhs; arg 2; rw [C.eval_ink Q (Finset.Subset.refl _)]
  simp only [C.eval_ink P (Finset.Subset.refl _), map_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => e (i,j)

lemma bill_eval_mul_factor (a b : ℕ → C.V) :
    C.bill (C.eval (P.mul Q) (fun n => C.t (a n.unpair.1) (b n.unpair.2))) =
      C.bill (C.eval P a) * C.bill (C.eval Q b) := by
  rw [← bill_t]
  apply bill_lin (C.note_column_mul P Q
    (α := ℕ × ℕ) Prod.fst Prod.snd (a ∘ Prod.fst) (b ∘ Prod.snd) |>.trans
      (C.note_t _ _).symm)
  intro _ _ _ f g e
  rw [eval_mul_sum,C.eval_column P (Finset.Subset.refl _),
    C.eval_column Q (Finset.Subset.refl _),map_sum C.t,LinearMap.sum_apply]
  simp only [map_sum,Nat.unpair_pair,← column_ink]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => e (i,j)

end Pre

def Pencil.one : Pencil k I := Plain.spot.pencil

lemma Pencil.one_ne : (Pencil.one : Pencil k I) ≠ 0 := by
  intro e
  have h := Plain.pencil_support (Plain.spot : Plain k I)
  unfold Pencil.one at e
  rw [e] at h
  simpa [Plain.spot] using h.symm

def Pencil.power (P : Pencil k I) : ℕ → Pencil k I
  | 0 => .one
  | n+1 => (P.power n).mul P

lemma Pencil.On.power {P : Pencil k I} (hp : P.On s) (n) : (P.power n).On s := by
  induction n with
  | zero => exact Plain.on_spot.pencil
  | succ n ih => exact ih.mul hp

lemma Pencil.power_ne {P : Pencil k I} (hp : P ≠ 0) (n) : P.power n ≠ 0 := by
  induction n with
  | zero => exact Pencil.one_ne
  | succ n ih => exact Pencil.mul_ne ih hp

def Test.power (t : Test k I) (n : ℕ) : Test k I :=
  ⟨t.P.power n,t.Q.power n,by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact Pencil.space_mul_mono ih t.spans⟩

lemma Test.On.power {t : Test k I} (h : t.On s) (n) : (t.power n).On s :=
  ⟨h.1.power n,h.2.power n⟩



end

namespace Room

variable {k I : Type} [NormedField k] [IsUltrametricDist k]
    {s : Set I} (C : Room k s) {t u : Test k I}

lemma ratio_mul (t u : Test k I) (a b : ℕ → C.V) :
    C.ratio (t.mul u) (fun n => C.t (a n.unpair.1) (b n.unpair.2)) =
      C.ratio t a * C.ratio u b := by
  have e (P Q : Pencil k I) :
      C.h (C.eval (P.mul Q) (fun n => C.t (a n.unpair.1) (b n.unpair.2))) =
      C.h (C.eval P a) * C.h (C.eval Q b) := by
    rw [← h_t]
    exact C.h_bill_eq (by rw [Pre.bill_t,Pre.bill_eval_mul_factor])
  simp only [ratio,Test.mul,e]
  exact (div_mul_div_comm ..).symm

lemma profile_mul (ht : t.On s) (hu : u.On s) :
    C.profile (t.mul u) = C.profile t * C.profile u := by
  apply le_antisymm
  · apply C.profile_le_of_eval (ht.mul hu)
      (mul_nonneg (C.profile_nn _) (C.profile_nn _))
    intro z
    change C.h (C.eval (t.P.mul u.P) z) ≤
      C.profile t * C.profile u * C.h (C.eval (t.Q.mul u.Q) z)
    calc
      _ ≤ C.profile t * C.h (C.eval (t.Q.mul u.P) z) := by
        rw [C.h_bill_eq (C.bill_eval_mul_left _ _ _),
          C.h_bill_eq (C.bill_eval_mul_left _ _ _)]
        exact C.eval_le_profile ht _
      _ ≤ _ := by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (C.profile_nn _)
        rw [C.h_bill_eq (C.bill_eval_mul_right _ _ _),
          C.h_bill_eq (C.bill_eval_mul_right _ _ _)]
        exact C.eval_le_profile hu _
  · refine C.profile_mul_le ht (C.profile_nn _) fun a => ?_
    rw [mul_comm]
    refine C.profile_mul_le hu (C.ratio_nn _ _) fun b => ?_
    rw [mul_comm,← C.ratio_mul]
    exact C.ratio_le_profile (ht.mul hu) _

lemma profile_power (ht : t.On s) (n) :
    C.profile (t.power n) = C.profile t ^ n := by
  induction n with
  | zero =>
    change C.profile Plain.spot.test = _
    rw [C.profile_plain Plain.on_spot,Pre.draw_spot,C.h_u,pow_zero]
  | succ n ih =>
    change C.profile ((t.power n).mul t) = _
    rw [C.profile_mul (ht.power n) ht,ih,pow_succ]

end Room

end OAI.NumberTheory.Langlands.BlochKato.Price
