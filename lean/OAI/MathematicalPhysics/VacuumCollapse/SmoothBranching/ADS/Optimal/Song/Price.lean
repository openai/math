module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal.Song.Stairs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound

/-!
# Filtered algebra of cheap bounded operators

At cost order m means ≲ ε^m.

* Cheap: bounded at cost
* Nice: cheap, and commutator with J gains J on both sides at same cost
* Save: gains J on right at cost
* Good: nice, with commutators with R and X saving
* Pure: nice, commutes modulo savings with every good operator

These form filtered algebras. Savings behave like an ideal (one sided for
cheap, two sided for nice). Unlike smoothing gains, cost orders simply add.

Also in this file: symbol squares for the Dirac system; bounds for principal coefficients.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal.Song

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace ComplexConjugate Topology ContDiff Real
open scoped FastInstances FastInstances.Normed FastInstances.Euclidean
open Ultra

@[expose] public section

structure Beat where
  ε : Hy ℝ
  tiny : ε ≺ 1

def Cheap {E : Type} [NormedAddCommGroup E] (w : Beat) (n : ℕ) (x : Hy E) : Prop :=
  ‖(x : E)‖ ≲ (w.ε : ℝ)^n

variable {w : Beat} {n m : ℕ}

/-! ### Generic rates -/

section

variable {E : Type} [NormedAddCommGroup E] {x y : Hy E}

lemma Cheap.bound (h : Cheap w n x) : ‖(x : E)‖ ≲ (w.ε : ℝ)^n := h

lemma cheap_of {a : Hy ℝ} (h : a ≲ (w.ε : ℝ)^n)
    (e : Ev (‖(x:E)‖ ≤ (a:ℝ))) : Cheap w n x :=
  (Bound.of_le (.of_forall (norm_nonneg _)) e).trans h

lemma Cheap.eq (h : Cheap w n x) (e : Ev ((x:E) = y)) : Cheap w n y :=
  cheap_of h (e.mono (by intro _ e; exact le_of_eq (congrArg norm e.symm)))

lemma Cheap.add (h : Cheap w n x) (g : Cheap w n y) : Cheap w n ((x:E)+(y:E)) :=
  cheap_of (Bound.add h g) (.of_forall (norm_add_le ..))

lemma Cheap.sub (h : Cheap w n x) (g : Cheap w n y) : Cheap w n ((x:E)-(y:E)) :=
  cheap_of (Bound.add h g) (.of_forall (norm_sub_le ..))

lemma Cheap.neg (h : Cheap w n x) : Cheap w n (-(x:E)) :=
  cheap_of h (.of_forall (norm_neg _).le)

lemma cheap_zero : Cheap w n (fun [_] => (0 : E)) := by
  simp [Cheap]
  exact Bound.zero

lemma cheap_const (v : E) : Cheap w 0 v := by
  simp [Cheap]
  exact Bound.const _

lemma Cheap.down (h : Cheap w n x) (p : m ≤ n := by omega) : Cheap w m x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le p
  refine h.bound.trans ?_
  have t : w.ε ≲ 1 := w.tiny.bound
  simpa only [pow_add, one_pow, mul_one] using
    (Bound.refl ((w.ε : ℝ)^m)).mul (t.pow k)

lemma cheap_sum {ι : Type} [Fintype ι] {x : Hy (ι → E)}
    (h : ∀ i, Cheap w n (x i)) : Cheap w n (∑ i, x i) :=
  cheap_of (Bound.sum (f := fun i => ‖x i‖) (s := Finset.univ)
    (fun i _ => h i)) (.of_forall (norm_sum_le ..))

end

lemma Cheap.fee {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {x : Hy E} {y : Hy F} (h : Cheap w n x) (k : Cheap w m y) :
    ‖(x:E)‖ * ‖(y:F)‖ ≲ (w.ε : ℝ)^(n+m) := by
  simp only [pow_add]; exact Bound.mul h k

lemma Cheap.mul {E : Type} [NormedRing E] {x y : Hy E}
    (h : Cheap w n x) (k : Cheap w m y) : Cheap w (n+m) ((x:E)*(y:E)) :=
  cheap_of (h.fee k) (.of_forall (norm_mul_le ..))

lemma Cheap.scale {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {c : Hy ℂ} {x : Hy E}
    (h : Cheap w n c) (k : Cheap w m x) : Cheap w (n+m) ((c:ℂ) • (x:E)) :=
  cheap_of (h.fee k) (.of_forall (norm_smul_le ..))

lemma Cheap.smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : Hy E}
    (h : Cheap w n x) (c : ℂ) : Cheap w n (c • (x:E)) :=
  ((cheap_const c).scale h).down

lemma Cheap.star {A : Hy Op} (h : Cheap w n A) : Cheap w n (star (A:Op)) :=
  cheap_of h (.of_forall (norm_star _).le)

lemma Cheap.app {A : Hy Op} {x : Hy H} (h : Cheap w n A) (k : Cheap w m x) :
    Cheap w (n+m) ((A:Op) x) :=
  cheap_of (h.fee k) (.of_forall ((A:Op).le_opNorm x))

lemma Cheap.inner {x y : Hy H} (h : Cheap w n x) (k : Cheap w m y) :
    Cheap w (n+m) ⟪(x:H),(y:H)⟫_ℂ :=
  cheap_of (h.fee k) (.of_forall (norm_inner_le_norm ..))

variable [S3.Peter]

lemma cheapU (t : Hy ℝ) : Cheap w 0 (U t) := by
  simp only [Cheap,pow_zero]
  exact Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall (U_bound _))

/-! ### Inverse frequency algebra -/

def Grad (A B : Op) : Prop := ⁅A,J⁆ = J*B*J

section

variable {A B C D : Op}

lemma Grad.left (h : Grad A B) : A*J = J*(A+B*J) := by
  have e : A*J-J*A = J*B*J := h
  rw [mul_add, ← mul_assoc, ← e, add_sub_cancel]

lemma Grad.right (h : Grad A B) : J*A = (A-J*B)*J := by
  have e : A*J-J*A = J*B*J := h
  rw [sub_mul, ← e, sub_sub_cancel]

section
omit [S3.Peter]
lemma swap_lie (A B : Op) : ⁅A,B⁆ = -⁅B,A⁆ := (neg_sub ..).symm

lemma mul_lie (A B C : Op) : ⁅A*B,C⁆ = A*⁅B,C⁆+⁅A,C⁆*B := by
  simp only [Ring.lie_def,mul_sub,sub_mul,mul_assoc]; abel

lemma add_lie (A B C : Op) : ⁅A+B,C⁆ = ⁅A,C⁆+⁅B,C⁆ := by
  simp only [Ring.lie_def,add_mul,mul_add]; abel

lemma smul_lie (c : ℂ) (A B : Op) : ⁅c • A,B⁆ = c • ⁅A,B⁆ := by
  simp only [Ring.lie_def,smul_mul_assoc,mul_smul_comm,smul_sub]
end

lemma Grad.add (h : Grad A B) (k : Grad C D) : Grad (A+C) (B+D) := by
  unfold Grad at *
  rw [add_lie,h,k,mul_add,add_mul]

lemma Grad.smul (h : Grad A B) (c : ℂ) : Grad (c • A) (c • B) := by
  unfold Grad at *
  rw [smul_lie,h,mul_smul_comm,smul_mul_assoc]

lemma Grad.star (h : Grad A B) : Grad (star A) (-star B) := by
  have e := congrArg Star.star (show A*J-J*A = J*B*J from h)
  rw [star_sub,star_mul,star_mul,star_mul,star_mul,J_star, ← mul_assoc] at e
  rw [Grad, mul_neg, neg_mul, ← e,neg_sub]; rfl

lemma Grad.mul (h : Grad A B) (k : Grad C D) : Grad (A*C) (A*D+B*C) := by
  have l := h.left
  have r := k.right
  unfold Grad at *
  rw [mul_lie,k,h,← mul_assoc,← mul_assoc,l,mul_assoc _ J C,r]
  simp only [mul_add,add_mul,mul_sub,sub_mul,mul_assoc]
  abel

lemma grad_comm (h : A*J = J*A) : Grad A 0 := by
  rw [Grad,Ring.lie_def,h,sub_self,mul_zero,zero_mul]

end

structure Nice (w : Beat) (n : ℕ) (A : Hy Op) : Prop where
  cheap : Cheap w n A
  grad : ∃ D : Hy Op, Cheap w n D ∧ Ev (Grad A D)

def Save (w : Beat) (n : ℕ) (A : Hy Op) : Prop :=
  ∃ D : Hy Op, Cheap w n D ∧ Ev ((A:Op) = (D:Op)*J)

structure Good (w : Beat) (n : ℕ) (A : Hy Op) : Prop where
  nice : Nice w n A
  x (j) : Save w n ⁅(A:Op),X j⁆
  r (i) : Save w n ⁅(A:Op),R i⁆

structure Pure (w : Beat) (n : ℕ) (A : Hy Op) : Prop where
  nice : Nice w n A
  test {m : ℕ} {B : Hy Op} (h : Good w m B) : Save w (n+m) ⁅(A:Op),(B:Op)⁆

variable {A B : Hy Op}

lemma Cheap.nice (h : Cheap w n A) (c : Ev ((A:Op)*J = J*(A:Op))) : Nice w n A :=
  ⟨h,0,cheap_zero,c.mono (by intro _ e; exact grad_comm e)⟩

lemma nice_zero : Nice w n 0 := cheap_zero.nice (.of_forall (by simp))

lemma Nice.add (h : Nice w n A) (k : Nice w n B) : Nice w n ((A:Op)+(B:Op)) := by
  obtain ⟨D,c,d⟩ := h.grad
  obtain ⟨E,b,e⟩ := k.grad
  exact ⟨h.cheap.add k.cheap, (D:Op)+(E:Op), c.add b,
    (d.and e).mono (by intro _ z; exact z.1.add z.2)⟩

lemma Nice.scale {c : Hy ℂ} (h : Nice w n A) (b : Cheap w m c) :
    Nice w (m+n) ((c:ℂ) • (A:Op)) := by
  obtain ⟨D,a,d⟩ := h.grad
  exact ⟨b.scale h.cheap, (c:ℂ) • (D:Op), b.scale a, d.mono (by intro _ q; exact q.smul _)⟩

lemma Nice.mul (h : Nice w n A) (k : Nice w m B) : Nice w (n+m) ((A:Op)*(B:Op)) := by
  obtain ⟨D,c,d⟩ := h.grad
  obtain ⟨E,b,e⟩ := k.grad
  exact ⟨h.cheap.mul k.cheap, (A:Op)*(E:Op)+(D:Op)*(B:Op), (h.cheap.mul b).add (c.mul k.cheap),
    (d.and e).mono (by intro _ z; exact z.1.mul z.2)⟩

lemma Nice.star (h : Nice w n A) : Nice w n (star (A:Op)) := by
  obtain ⟨D,a,d⟩ := h.grad
  exact ⟨h.cheap.star, -Star.star (D:Op), a.star.neg, d.mono (by intro _ q; exact q.star)⟩

lemma Nice.eq (h : Nice w n A) (e : Ev ((A:Op) = B)) : Nice w n B := by
  obtain ⟨D,a,d⟩ := h.grad
  exact ⟨h.cheap.eq e,D,a,(e.and d).mono (by intro _ z; exact z.1 ▸ z.2)⟩

lemma Nice.down (h : Nice w n A) (p : m ≤ n := by omega) : Nice w m A :=
  let ⟨D,a,d⟩ := h.grad
  ⟨h.cheap.down p,D,a.down p,d⟩

lemma Nice.smul (h : Nice w n A) (c : ℂ) : Nice w n (c • (A:Op)) :=
  (h.scale (cheap_const c)).down

lemma Nice.neg (h : Nice w n A) : Nice w n (-(A:Op)) :=
  (h.smul (-1)).eq (.of_forall (neg_one_smul ..))

lemma Nice.sub (h : Nice w n A) (k : Nice w n B) : Nice w n ((A:Op)-(B:Op)) :=
  (h.add k.neg).eq (.of_forall (sub_eq_add_neg ..).symm)

lemma nice_sum {ι : Type} [Fintype ι] {A : Hy (ι → Op)}
    (h : ∀ i, Nice w n (A i)) : Nice w n (∑ i, A i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact nice_zero
  | @insert i _ ne ih => simp only [Finset.sum_insert ne]; exact (h i).add ih

lemma Save.eq (h : Save w n A) (e : Ev ((A:Op) = B)) : Save w n B :=
  let ⟨D,a,d⟩ := h
  ⟨D,a,(e.and d).mono (by intro _ z; dsimp only at *; exact z.1 ▸ z.2)⟩

lemma Save.down (h : Save w n A) (p : m ≤ n := by omega) : Save w m A :=
  let ⟨D,a,d⟩ := h
  ⟨D,a.down p,d⟩

lemma Save.add (h : Save w n A) (k : Save w n B) : Save w n ((A:Op)+(B:Op)) :=
  let ⟨D,a,d⟩ := h
  let ⟨E,b,e⟩ := k
  ⟨(D:Op)+(E:Op),a.add b,(d.and e).mono (by intro _ z; dsimp only at *; rw [z.1,z.2,add_mul])⟩

lemma Save.scale {c : Hy ℂ} (h : Save w n A) (b : Cheap w m c) :
    Save w (m+n) ((c:ℂ) • (A:Op)) :=
  let ⟨D,a,d⟩ := h
  ⟨(c:ℂ) • (D:Op),b.scale a,d.mono (by intro _ z; dsimp only at *; rw [z,smul_mul_assoc])⟩

lemma Cheap.save (h : Cheap w n A) : Save w n ((A:Op)*J) := ⟨A,h,.of_forall rfl⟩
lemma save_zero : Save w n 0 := cheap_zero.save.eq (.of_forall (zero_mul _))

lemma Save.smul (h : Save w n A) (c : ℂ) : Save w n (c • (A:Op)) :=
  (h.scale (cheap_const c)).down

lemma Save.neg (h : Save w n A) : Save w n (-(A:Op)) :=
  (h.smul (-1)).eq (.of_forall (neg_one_smul ..))

lemma Save.sub (h : Save w n A) (k : Save w n B) : Save w n ((A:Op)-(B:Op)) :=
  (h.add k.neg).eq (.of_forall (sub_eq_add_neg ..).symm)

lemma save_sum {ι : Type} [Fintype ι] {A : Hy (ι → Op)}
    (h : ∀ i, Save w n (A i)) : Save w n (∑ i, A i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact save_zero
  | @insert i _ ne ih => simp only [Finset.sum_insert ne]; exact (h i).add ih

lemma Cheap.lsave (h : Cheap w n A) (k : Save w m B) : Save w (n+m) ((A:Op)*(B:Op)) :=
  let ⟨D,a,d⟩ := k
  (h.mul a).save.eq (d.mono (by intro _ z; dsimp only at *; rw [z,mul_assoc]))

lemma Save.mul (h : Save w n A) (k : Nice w m B) : Save w (n+m) ((A:Op)*(B:Op)) :=
  let ⟨D,a,d⟩ := h
  let ⟨E,b,e⟩ := k.grad
  (a.mul (k.cheap.sub (((cheap_const J).mul b).down))).save.eq
    ((d.and e).mono (by intro _ z; dsimp only at *; rw [z.1,mul_assoc,mul_assoc,z.2.right]))

lemma Save.swap (h : Save w n ⁅(A:Op),(B:Op)⁆) : Save w n ⁅(B:Op),(A:Op)⁆ :=
  h.neg.eq (.of_forall (swap_lie ..).symm)

lemma Save.apply {x : Hy H} (h : Save w n A) (k : Cheap w m (J x)) :
    Cheap w (n+m) ((A:Op) x) :=
  let ⟨D,a,d⟩ := h
  (a.app k).eq (d.mono (by intro _ z; dsimp only at *; rw [z,op_mul]))

lemma Save.comm (h : Save w n A) (k : Nice w m B) : Save w (n+m) ⁅(A:Op),(B:Op)⁆ :=
  (h.mul k).sub ((k.cheap.lsave h).down)

lemma niceJ : Nice w 0 J := (cheap_const J).nice (.of_forall rfl)

lemma saveJ : Save w 0 J := (cheap_const 1).save.eq (.of_forall (one_mul _))

lemma Good.eq (h : Good w n A) (e : Ev ((A:Op) = B)) : Good w n B :=
  ⟨h.nice.eq e,
   fun i => (h.x i).eq (e.mono fun t => congrArg (⁅·,X i⁆) t),
   fun i => (h.r i).eq (e.mono fun t => congrArg (⁅·,R i⁆) t)⟩

lemma Good.down (h : Good w n A) (p : m ≤ n := by omega) : Good w m A :=
  ⟨h.nice.down p, fun i => (h.x i).down p, fun i => (h.r i).down p⟩

lemma Good.add (h : Good w n A) (k : Good w n B) : Good w n ((A:Op)+(B:Op)) :=
  ⟨h.nice.add k.nice,
   fun i => ((h.x i).add (k.x i)).eq (.of_forall (add_lie ..).symm),
   fun i => ((h.r i).add (k.r i)).eq (.of_forall (add_lie ..).symm)⟩

lemma Good.scale {c : Hy ℂ} (h : Good w n A) (b : Cheap w m c) :
    Good w (m+n) ((c:ℂ) • (A:Op)) :=
  ⟨h.nice.scale b,
   fun i => ((h.x i).scale b).eq (.of_forall (smul_lie ..).symm),
   fun i => ((h.r i).scale b).eq (.of_forall (smul_lie ..).symm)⟩

lemma save_comm (e : Ev ((A:Op)*(B:Op) = (B:Op)*(A:Op))) : Save w n ⁅(A:Op),(B:Op)⁆ :=
  save_zero.eq (e.mono fun t => (sub_eq_zero.mpr t).symm)

lemma good_zero : Good w n 0 :=
  ⟨nice_zero, fun _ => save_comm (.of_forall (by simp)), fun _ => save_comm (.of_forall (by simp))⟩

lemma Good.mul (h : Good w n A) (k : Good w m B) : Good w (n+m) ((A:Op)*(B:Op)) :=
  ⟨h.nice.mul k.nice,
   fun i => ((h.nice.cheap.lsave (k.x i)).add ((h.x i).mul k.nice)).eq
     (.of_forall (mul_lie ..).symm),
   fun i => ((h.nice.cheap.lsave (k.r i)).add ((h.r i).mul k.nice)).eq
     (.of_forall (mul_lie ..).symm)⟩

lemma Good.smul (h : Good w n A) (c : ℂ) : Good w n (c • (A:Op)) :=
  (h.scale (cheap_const c)).down

lemma Good.neg (h : Good w n A) : Good w n (-(A:Op)) :=
  (h.smul (-1)).eq (.of_forall (neg_one_smul ..))

lemma Good.sub (h : Good w n A) (k : Good w n B) : Good w n ((A:Op)-(B:Op)) :=
  (h.add k.neg).eq (.of_forall (sub_eq_add_neg ..).symm)

lemma good_sum {ι : Type} [Fintype ι] {A : Hy (ι → Op)}
    (h : ∀ i, Good w n (A i)) : Good w n (∑ i, A i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact good_zero
  | @insert i _ ne ih => simp only [Finset.sum_insert ne]; exact (h i).add ih

lemma Pure.eq (h : Pure w n A) (e : Ev ((A:Op) = B)) : Pure w n B :=
  ⟨h.nice.eq e, fun k => (h.test k).eq (e.mono fun t => congrArg (⁅·,_⁆) t)⟩

lemma Pure.down (h : Pure w n A) (p : m ≤ n := by omega) : Pure w m A :=
  ⟨h.nice.down p, fun k => (h.test k).down⟩

lemma Pure.add (h : Pure w n A) (k : Pure w n B) : Pure w n ((A:Op)+(B:Op)) :=
  ⟨h.nice.add k.nice,
   fun g => ((h.test g).add (k.test g)).eq (.of_forall (add_lie ..).symm)⟩

lemma Pure.scale {c : Hy ℂ} (h : Pure w n A) (b : Cheap w m c) :
    Pure w (m+n) ((c:ℂ) • (A:Op)) :=
  ⟨h.nice.scale b, fun g =>
    (((h.test g).scale b).eq (.of_forall (smul_lie ..).symm)).down⟩

lemma pure_zero : Pure w n 0 :=
  ⟨nice_zero, fun _ => save_comm (.of_forall (by simp))⟩

lemma Pure.mul (h : Pure w n A) (k : Pure w m B) : Pure w (n+m) ((A:Op)*(B:Op)) :=
  ⟨h.nice.mul k.nice, fun g =>
    (((h.nice.cheap.lsave (k.test g)).add (((h.test g).mul k.nice).down)).eq
      (.of_forall (mul_lie ..).symm)).down⟩

lemma Pure.smul (h : Pure w n A) (c : ℂ) : Pure w n (c • (A:Op)) :=
  (h.scale (cheap_const c)).down

lemma Pure.neg (h : Pure w n A) : Pure w n (-(A:Op)) :=
  (h.smul (-1)).eq (.of_forall (neg_one_smul ..))

lemma Pure.sub (h : Pure w n A) (k : Pure w n B) : Pure w n ((A:Op)-(B:Op)) :=
  (h.add k.neg).eq (.of_forall (sub_eq_add_neg ..).symm)

lemma pure_sum {ι : Type} [Fintype ι] {A : Hy (ι → Op)}
    (h : ∀ i, Pure w n (A i)) : Pure w n (∑ i, A i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact pure_zero
  | @insert i _ ne ih => simp only [Finset.sum_insert ne]; exact (h i).add ih

lemma pure_one : Pure w 0 1 :=
  ⟨(cheap_const 1).nice (.of_forall (by simp)), fun _ => save_comm (.of_forall (by simp))⟩

lemma pureJ : Pure w 0 J := ⟨niceJ,fun g => saveJ.comm g.nice⟩

lemma pureR (i) : Pure w 0 (R i) :=
  ⟨(cheap_const _).nice (.of_forall (RJ i)), fun g => (g.r i).swap.down⟩

lemma pureX (j) : Pure w 0 (X j) :=
  ⟨⟨cheap_const _,K j,cheap_const _,.of_forall (XJ j)⟩, fun g => (g.x j).swap.down⟩

lemma pureY (j i) : Pure w 0 (Y j i) :=
  let ⟨c,e⟩ := Y_span j i
  (pure_sum (fun k => (pureX k).smul (c k))).eq (.of_forall e.symm)

lemma pureK (j) : Pure w 0 (K j) :=
  ((pureX j).mul pureJ).add (pure_sum fun i => (pureY j i).mul (pureR i))

lemma goodR (i) : Good w 0 (R i) where
  nice := (pureR i).nice
  x j := (cheap_const _).save.eq (.of_forall (RX i j).symm)
  r j := (cheap_const _).save.eq (.of_forall (RR i j).symm)

lemma goodX (j) : Good w 0 (X j) where
  nice := (pureX j).nice
  x k := save_comm (.of_forall (by intro; unfold X; rw [← map_mul,mul_comm,map_mul]))
  r i := (pureX j).test (goodR i)

lemma Pure.good (h : Pure w n A) : Good w n A :=
  ⟨h.nice,fun j => h.test (goodX j),fun i => h.test (goodR i)⟩

lemma good_one : Good w 0 1 := pure_one.good
lemma goodJ : Good w 0 J := pureJ.good

lemma good_matrix (M : Endo) : Good w 0 (matrix M) where
  nice := (cheap_const _).nice (.of_forall (matrix_J M))
  x j := by
    apply save_comm
    apply Ev.of_forall
    refine ((matrix_rep M).mul (ρ_rep (coord j))).eq ((ρ_rep _).mul (matrix_rep M))
      (fun _ _ _ => ?_)
    dsimp only [dbl]; rw [mul_smul_comm, smul_mul_assoc,mul_one,one_mul]
  r i := save_comm (.of_forall (matrix_R M i))

def carry (t : ℝ) (A : Op) := U t * A * U (-t)

lemma carry_R (t i) : carry t (R i) = R i := by
  rw [carry,UR,mul_assoc,U_mul,add_neg_cancel,U_zero,mul_one]

lemma niceU (t : Hy ℝ) : Nice w 0 (U t) := (cheapU t).nice (.of_forall (UJ _))

lemma Nice.carry (h : Nice w n A) (t : Hy ℝ) : Nice w n (carry t A) :=
  (((niceU t).mul h).mul (niceU (- (t:ℝ)))).down

lemma Save.carry (h : Save w n A) (t : Hy ℝ) : Save w n (carry t A) :=
  (((cheapU t).lsave h).mul (niceU (- (t:ℝ)))).down

lemma carry_swap (t A B) : carry t ⁅A,carry (-t) B⁆ = ⁅carry t A,B⁆ := by
  have inv : U t * U (-t) = 1 := by rw [U_mul,add_neg_cancel,U_zero]
  rw [Ring.lie_def,Ring.lie_def, carry, mul_sub, sub_mul,carry,carry, neg_neg]
  simp only [← mul_assoc,inv,one_mul]
  rw [mul_assoc _ (U t),inv,mul_one]

lemma pure_shift (t : Hy ℝ) (j) : Pure w 0 (carry t (X j)) := by
  have c : Cheap w 0 (Complex.ofReal (Real.cos t)) :=
    (cheap_of (a := 1) (by simp only [pow_zero]; exact Bound.refl _)
      (.of_forall (by intro; rw [Complex.norm_real]; exact Real.abs_cos_le_one _)))
  have s : Cheap w 0 (Complex.ofReal (Real.sin t)) :=
    (cheap_of (a := 1) (by simp only [pow_zero]; exact Bound.refl _)
      (.of_forall (by intro; rw [Complex.norm_real]; exact Real.abs_sin_le_one _)))
  exact (((pureX j).scale c).add ((pureK j).scale ((cheap_const (-Complex.I)).mul s))).eq
    (.of_forall (UX _ j).symm)

lemma Good.carry (h : Good w n A) (t : Hy ℝ) : Good w n (carry t A) where
  nice := h.nice.carry t
  x j := ((((pure_shift (-(t:ℝ)) j).test h).swap.carry t).eq
    (.of_forall (carry_swap ..))).down
  r i := by
    refine ((h.r i).carry t).eq (.of_forall ?_)
    intro
    rw [← carry_swap,carry_R]

/-! ### Paying for the multipliers -/

lemma pure_spline {f : Hy C(S3,ℝ)} {M : Hy ℝ}
    (fee : M ≲ (w.ε:ℝ)^n) (pos : Ev (0 ≤ (M:ℝ))) (sp : Ev (Splined f M))
    (small : Cheap w n (ρ f)) : Pure w n (ρ f) := by
  obtain ⟨C,-,tc⟩ := tame ρ ρ_bound J_star J_dense (fun i => ⟨_,XJ i⟩)
  have m : C * (M:ℝ) ≲ (w.ε:ℝ)^n := by simpa only [one_mul] using (Bound.const C).mul fee
  constructor
  · have step : Ev (∃ D, ‖D‖ ≤ C * M ∧ Grad (ρ f) D) := by
      filter_upwards [pos,sp] with _ p s
      exact (tc _ _ p s).1
    obtain ⟨D,h⟩ := ev_exists.mp step
    exact ⟨small,D,cheap_of m ((ev_and.mp h).1),(ev_and.mp h).2⟩
  intro k T good
  choose F c e using (fun i => good.x i)
  let d : Hy ℝ := ‖(T:Op)‖ + ∑ i, ‖(F i:Op)‖
  have kd : d ≲ (w.ε:ℝ)^k :=
    good.nice.cheap.bound.add (Bound.sum (fun i _ => c i))
  have price : C*(M:ℝ)*(d:ℝ) ≲ (w.ε:ℝ)^(n+k) := by
    simp only [pow_add]; exact m.mul kd
  have all : Ev (∀ i, ⁅(T:Op),X i⁆ = (F i:Op) * J) :=
    Filter.eventually_all.mpr e

  have step : Ev (∃ D, ‖D‖ ≤ C*(M:ℝ)*(d:ℝ) ∧ ⁅(T:Op),ρ f⁆ = D*J) := by
    filter_upwards [pos,sp,all] with _ p s eq
    refine (tc _ _ p s).2 T d (le_add_of_nonneg_right (by positivity))
      (fun i => ⟨F i, ?_, eq i⟩)
    exact (Finset.single_le_sum (f := fun i => ‖(F i:Op)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans (le_add_of_nonneg_left (norm_nonneg _))
  obtain ⟨D,h⟩ := ev_exists.mp step
  exact Save.swap ⟨D,cheap_of price ((ev_and.mp h).1),(ev_and.mp h).2⟩

open Action.Height (north)

section

omit [S3.Peter]

lemma table {ι : Type} [Fintype ι] (f : Hy (ι → S3 → ℝ)) (σ : Hy ℝ)
    (h : ∀ i : ι, ∀ q : Hy S3, Ev (q ∈ north) → f i q ≲ σ) :
    ∃ M : Hy ℝ, M ≲ σ ∧ Ev (0 ≤ (M:ℝ)) ∧ Ev (∀ i, ∀ q ∈ north, f i q ≤ M) := by
  choose C pos bound using fun i =>
    uniformizeBound (· ∈ north) (f i) (fun _ => σ) (h i)
  let D := ∑ i, C i
  have d0 : 0 ≤ D := Finset.sum_nonneg fun i _ => (pos i).le
  have le (i) : C i ≤ D := Finset.single_le_sum (f := C) (fun j _ => (pos j).le) (Finset.mem_univ i)
  refine ⟨D * |(σ:ℝ)|, ?_, .of_forall (by intro; positivity), Filter.eventually_all.mpr ?_⟩
  · simpa only [one_mul] using (Bound.const D).mul (Bound.refl σ).abs
  · intro i; filter_upwards [bound i] with _ b q hq
    exact (le_abs_self _).trans ((b q hq).trans (mul_le_mul_of_nonneg_right (le i) (abs_nonneg _)))

structure Tune {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : Beat) (u : Hy (Side E)) (t : Hy ℝ) : Prop where
  stitch : Ev (Stitched 1 {t} u)
  amp : ∃ M : Hy ℝ, M ≲ w.ε ∧ Ev (0 ≤ (M:ℝ)) ∧ Ev (Amp u t M)

lemma Rate.tune {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Hy (Side E)} {a b t : Hy ℝ} {k : ℕ} (r : Rate a b w.ε u)
    (st : Ev (Stitched k (Set.Icc a b) u)) (hk : 1 ≤ k)
    (ht : Ev ((t:ℝ) ∈ Set.Icc a b)) : Tune w u t where
  stitch := by
    filter_upwards [st,ht] with _ s h
    exact ⟨s.smooth,fun W hW l p e => s.seam_dw W (hW.trans hk) l p ((Set.mem_singleton_iff.mp e).symm ▸ h)⟩
  amp := by
    obtain ⟨v,hv⟩ : ∃ v : Finset (List (Fin 4)), ∀ W, W ∈ v ↔ W.length ≤ 12 :=
      ⟨frWords 4 12, fun _ => mem_frWords⟩
    have tab := table (fun (i : ↥v × Bool) q => ‖dw i.1.val u i.2 (t,q)‖)
      w.ε (fun i q hq => r _ ((hv _).mp i.1.2) i.2 (t,q) (ht.and hq))
    obtain ⟨M,c,p,a⟩ := tab
    refine ⟨M,c,p,?_⟩
    filter_upwards [a] with _ h W hW s
    exact h (⟨W,(hv _).mpr hW⟩,s)

end

lemma Tune.scalar {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Hy (Side E)} {t : Hy ℝ} (h : Tune w u t) (L : E →L[ℝ] ℝ) :
    ∃ A : Hy Op, Pure w 1 A ∧ Ev (MRep A (fun s q => L (u s (t,q)) • 1)) := by
  obtain ⟨M,c,p,a⟩ := h.amp
  have ex : Ev (∃ f : C(S3,ℝ), Splined f (‖L‖ * M) ∧
      MRep (ρ f) (fun s q => L (u s (t,q)) • 1)) := by
    filter_upwards [h.stitch,a] with _ st amp
    exact score st le_rfl rfl amp L
  obtain ⟨f,e⟩ := ev_exists.mp ex
  obtain ⟨s,m⟩ := ev_and.mp e
  have fee : ‖L‖ * M ≲ (w.ε:ℝ)^1 := by
    simpa only [one_mul,pow_one] using (Bound.const ‖L‖).mul c
  refine ⟨ρ f,pure_spline fee (p.mono fun b => mul_nonneg (norm_nonneg _) b) s
    (cheap_of fee ?_),m⟩
  filter_upwards [m,p,a] with _ r b amp
  refine r.bound (by positivity) (fun s q hq => ?_)
  have bd := amp [] (by simp) s q hq
  exact (norm_smul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) (by simp)).trans
    ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left bd (norm_nonneg _))))

omit [S3.Peter] in
lemma Tune.inst_rep {u : Hy (Side Endo)} {t : Hy ℝ} (h : Tune w u t) :
    Ev (MRep (instrument u t) (now u t)) :=
  h.stitch.mono fun st => instrument_rep st.smooth _

lemma Tune.inst {u : Hy (Side Endo)} {t : Hy ℝ} (h : Tune w u t) :
    Good w 1 (instrument u t) := by
  have : FiniteDimensional ℝ Endo := Module.Finite.trans ℂ Endo
  suffices ∀ {ι : Type} [Fintype ι] (_b : Module.Basis ι ℝ Endo), Good w 1 (instrument u t)
    from this (Module.finBasis ..)
  intro ι _ b
  let L i := (b.coord i).toContinuousLinearMap
  choose A p e using fun i => h.scalar (L i)
  refine (good_sum (fun i => (p i).good.mul (good_matrix (b i)))).eq ?_
  have m : Ev (∀ i, MRep (A i) (fun s q => L i (u s (t,q)) • 1)) :=
    Filter.eventually_all.mpr e
  filter_upwards [m,h.inst_rep] with _ e r
  refine (mrep_sum fun i => (e i).mul (matrix_rep (b i))).eq r (fun s q _ => ?_)
  simp only [smul_mul_assoc,one_mul]
  exact b.sum_repr (u s (t,q))

def flute (u : Side ℂ) : ℝ → Op :=
  instrument (fun s p => u s p • 1)

omit [S3.Peter] in
lemma flute_rep {u : Side ℂ} (hu : ∀ s, Cm ESU ∞ (u s)) (t) :
    MRep (flute u t) (fun s q => u s (t,q) • 1) :=
  instrument_rep (fun s => (hu s).smul cm_const) t

lemma Tune.flute_pure {u : Hy (Side ℂ)} {t : Hy ℝ} (h : Tune w u t) :
    Pure w 1 (flute u t) := by
  obtain ⟨x,p,r⟩ := h.scalar Complex.reCLM
  obtain ⟨y,q,s⟩ := h.scalar Complex.imCLM
  refine (p.add (q.smul Complex.I)).eq ?_
  filter_upwards [r,s,h.stitch] with _ r s st
  refine (r.add (s.smul _)).eq (flute_rep st.smooth t) (fun b z _ => ?_)
  change (u b (t,z)).re • (1 : Endo) + Complex.I • ((u b (t,z)).im • (1 : Endo)) = _
  rw [← Complex.coe_smul, ← Complex.coe_smul (u b (t,z)).im,
    smul_smul,mul_comm,← add_smul,Complex.re_add_im]

/-! ### Moving operators -/

abbrev Path := ℝ → Op

/-- Action derivative at vectors in the domain of Λ. -/
def Motion (t : ℝ) (F : Path) (A : Op) : Prop :=
  ∀ ⦃y : ℝ → H⦄ ⦃z⦄, y t ∈ Set.range J → HasDerivAt y z t →
    HasDerivAt (fun s => F s (y s)) (A (y t) + F t z) t

section
variable {F G : Path} {A B : Op} {t : ℝ}

lemma Motion.const (A) : Motion t (fun _ => A) 0 := by
  intro y z _ dy
  rw [op_zero,zero_add]
  exact (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t dy

lemma Motion.add (h : Motion t F A) (k : Motion t G B) :
    Motion t (fun s => F s + G s) (A+B) := by
  intro y z hy dy
  simp only [op_add]
  rw [add_add_add_comm]
  exact (h hy dy).add (k hy dy)

lemma Motion.mul (h : Motion t F A) (k : Motion t G B) {D}
    (d : Grad (G t) D) :
    Motion t (fun s => F s * G s) (A*G t + F t*B) := by
  intro y z hy dy
  have mem : G t (y t) ∈ Set.range J := by
    obtain ⟨x,e⟩ := hy
    rw [← e,← op_mul,d.left,op_mul]; exact ⟨_,rfl⟩
  simp only [op_add,op_mul]
  rw [add_assoc,← map_add]
  exact h mem (k hy dy)

end

lemma motion_of_deriv {F : Path} {A t} (h : HasDerivAt F A t) : Motion t F A := by
  let L : Op →L[ℝ] H →L[ℝ] H := ContinuousLinearMap.restrictScalarsL ℂ H H ℝ ℝ
  have h' := L.hasFDerivAt.comp_hasDerivAt _ h
  intro y z _ dy; exact h'.clm_apply dy

structure Moving (w : Beat) (n : ℕ) (t : Hy ℝ) (F : Hy Path) : Prop where
  nice : Nice w n (F t)
  motion : ∃ A : Hy Op, Cheap w n A ∧ Ev (Motion t F A)

variable {t : Hy ℝ} {F G : Hy Path}

lemma Nice.move (h : Nice w n A) (t : Hy ℝ) : Moving w n t (fun _ => A) :=
  ⟨h,0,cheap_zero,.of_forall (by intro; exact Motion.const _)⟩

lemma Moving.down (h : Moving w n t F) (p : m ≤ n := by omega) : Moving w m t F :=
  let ⟨D,c,d⟩ := h.motion
  ⟨h.nice.down p,D,c.down p,d⟩

lemma Moving.add (h : Moving w n t F) (k : Moving w n t G) :
    Moving w n t (fun s => F s + G s) :=
  let ⟨D,c,d⟩ := h.motion
  let ⟨E,b,e⟩ := k.motion
  ⟨h.nice.add k.nice,(D:Op)+(E:Op),c.add b,(d.and e).mono fun z => z.1.add z.2⟩

lemma Moving.mul (h : Moving w n t F) (k : Moving w m t G) :
    Moving w (n+m) t (fun s => F s * G s) := by
  obtain ⟨D,c,d⟩ := h.motion
  obtain ⟨E,b,e⟩ := k.motion
  obtain ⟨Z,_,z⟩ := k.nice.grad
  refine ⟨h.nice.mul k.nice,(D:Op)*G t+F t*(E:Op),
    (c.mul k.nice.cheap).add (h.nice.cheap.mul b),?_⟩
  filter_upwards [d,e,z] with _ p q r
  exact p.mul q r

lemma Moving.eq (h : Moving w n t F) (e : Ev ((F:Path) = G)) : Moving w n t G :=
  let ⟨D,c,d⟩ := h.motion
  ⟨h.nice.eq (e.mono fun p => congrFun p _),D,c,(d.and e).mono fun z => z.2 ▸ z.1⟩

lemma Moving.smul (h : Moving w n t F) (c : ℂ) :
    Moving w n t (fun s => c • F s) :=
  ((((pure_one.nice.smul c).move t).mul h).eq (.of_forall
    (funext fun s => by rw [smul_mul_assoc,one_mul]))).down

lemma Moving.neg (h : Moving w n t F) : Moving w n t (fun s => -F s) :=
  (h.smul (-1)).eq (.of_forall (funext fun _ => neg_one_smul ..))

lemma Moving.sub (h : Moving w n t F) (k : Moving w n t G) :
    Moving w n t (fun s => F s-G s) :=
  (h.add k.neg).eq (.of_forall (funext fun _ => (sub_eq_add_neg ..).symm))

lemma moving_sum {ι : Type} [Fintype ι] {f : Hy (ι → Path)}
    (h : ∀ i, Moving w n t (f i)) : Moving w n t (fun s => ∑ i, f i s) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact nice_zero.move t
  | @insert i _ ne ih => simp only [Finset.sum_insert ne]; exact (h i).add ih

lemma Tune.inst_move {u : Hy (Side Endo)} (h : Tune w u t) :
    Moving w 1 t (instrument u) := by
  obtain ⟨M,c,p,a⟩ := h.amp
  refine ⟨h.inst.nice, instrument (diff 0 u) t, cheap_of (a := M) (by simpa using c) ?_, ?_⟩
  · filter_upwards [h.stitch,a,p] with _ st amp pos
    exact (instrument_rep (diff_smooth st.smooth 0) t).bound pos (amp [0] (by simp))
  · filter_upwards [h.stitch] with _ st
    exact motion_of_deriv (instrument_deriv st.smooth t)

lemma Tune.flute_move {u : Hy (Side ℂ)} (h : Tune w u t) :
    Moving w 1 t (flute u) := by
  let L : ℂ →L[ℝ] Endo :=
    ((ContinuousLinearMap.id ℂ ℂ).smulRight (1 : Endo)).restrictScalars ℝ
  let f : Hy (Side Endo) := fun s p => L (u s p)
  have g : Ev (∀ s, Cm ESU ∞ (f s)) :=
    h.stitch.mono fun st s => cm_const.clm_apply (st.smooth s)
  obtain ⟨M,c,p,a⟩ := h.amp
  refine ⟨h.flute_pure.nice, instrument (diff 0 f) t, cheap_of (a := M) (by simpa using c) ?_, ?_⟩
  · filter_upwards [h.stitch,a,p,g] with _ st amp pos sm
    refine (instrument_rep (diff_smooth sm 0) t).bound pos (fun s q hq => ?_)
    have e : now (diff 0 f) t s q = dw [0] u s (t,q) • 1 :=
      frD_clm _ ((st.smooth s (t,q)).of_le (by simp)) L 0
    rw [e]
    exact (norm_smul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) (by simp)).trans
      (amp _ (by simp) s q hq))
  · filter_upwards [g] with _ sm
    exact motion_of_deriv (instrument_deriv sm t)

lemma travel_deriv {f : ℝ → ℝ} {t c} (df : HasDerivAt f c t)
    {y : ℝ → H} {z} (dy : HasDerivAt y z t) (x) (e : J x = y t) :
    HasDerivAt (fun s => U (f s) (y s))
      (((c:ℂ)*(-Complex.I)) • U (f t) x + U (f t) z) t := by
  refine product_deriv (fun s => U (f s)) y t
    (fun x => (U_cont x).continuousAt.comp df.continuousAt) (fun s => U_bound _) ?_ dy
  rw [← e, mul_smul, show (c:ℂ) = algebraMap ℝ ℂ c from rfl, algebraMap_smul]
  exact (U_deriv x _).scomp t df

lemma carry_motion {f : ℝ → ℝ} {t c} (df : HasDerivAt f c t)
    {A D} (h : Grad (carry (f t) A) D) :
    Motion t (fun s => carry (f s) A) (((c:ℂ)*(-Complex.I)) • D) := by
  intro y z hy dy
  obtain ⟨x,e⟩ := hy
  let V := U (f t)
  let W := U (-f t)
  have VW v : V (W v) = v := by
    unfold V W; rw [← op_mul,U_mul,add_neg_cancel,U_zero,op_one]
  have WV v : W (V v) = v := by
    unfold V W; rw [← op_mul,U_mul,neg_add_cancel,U_zero,op_one]
  let d : ℂ := (c:ℂ) * (-Complex.I)
  let b := -(d • A (W x)) + A (W z)
  let u s := A (U (-f s) (y s))
  have duo : HasDerivAt u b t := by
    have dw : HasDerivAt (fun s => U (-f s) (y s))
        (-d • W x + W z) t := by
      have g := travel_deriv df.neg dy x e
      rw [Complex.ofReal_neg,neg_mul] at g; exact g
    have be : b = A (-d • W x + W z) := by rw [map_add,map_smul,neg_smul]
    rw [be]
    exact (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t dw
  let v := V (A (W x)) + D (y t)
  have jv : J v = V (u t) := by
    have r := DFunLike.congr_fun h.left x
    rw [op_mul,e,op_mul,op_add,op_mul,e] at r
    exact r.symm
  have e2 : J (W v) = u t := by
    unfold W; rw [← op_mul,← UJ,op_mul,jv]; exact WV _
  have iq : d • V (W v) + V b = (d • D) (y t) + carry (f t) A z := by
    rw [VW]
    change _ = d • D (y t) + V (A (W z))
    unfold v b
    rw [map_add,map_neg,map_smul,smul_add]
    abel
  rw [← iq]
  exact travel_deriv df duo _ e2

open Set
omit [S3.Peter] in
lemma cheap_period {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Hy (ℝ → E))
    (h : ∀ s : Hy ℝ, Ev ((s:ℝ) ∈ Icc t (t+π)) →
        ∃ d : Hy E, Ev (HasDerivAt f d s) ∧ Cheap w n d) :
    Cheap w n (f (t+π) - f t) := by
  have diff : Ev (∀ s ∈ Icc (t:ℝ) (t+π), DifferentiableAt ℝ f s) := by
    rw [ev_forall]; intro s
    rw [ev_imp]; intro hs
    obtain ⟨d,e,-⟩ := h s hs
    exact e.mono fun q => q.differentiableAt
  have fee (s : Hy ℝ) (hs : Ev ((s:ℝ) ∈ Icc t (t+π))) : Cheap w n (deriv f s) :=
    let ⟨_,e,c⟩ := h s hs
    c.eq (e.mono fun q => q.deriv.symm)
  obtain ⟨C,_,bd⟩ := uniformizeBound (· ∈ Icc (t:ℝ) (t+π)) (fun s => ‖deriv f s‖)
    (fun _ => (w.ε:ℝ)^n) fee
  have cost : C * |(w.ε:ℝ)^n| * ‖π‖ ≲ (w.ε:ℝ)^n := by
    simpa only [one_mul,mul_one] using
      ((Bound.const C).mul (Bound.refl ((w.ε:ℝ)^n)).abs).mul (Bound.const ‖π‖)
  apply cheap_of cost
  filter_upwards [diff,bd] with _ df h
  have le : (t:ℝ) ≤ t+π := le_add_of_nonneg_right Real.pi_pos.le
  have r := (convex_Icc (𝕜 := ℝ) _ _).norm_image_sub_le_of_norm_deriv_le df
    (fun x hx => (le_abs_self _).trans (h x hx)) (left_mem_Icc.mpr le) (right_mem_Icc.mpr le)
  rw [add_sub_cancel_left] at r; exact r

omit [S3.Peter] in
lemma inner_deriv {t : ℝ} {f g : ℝ → H} {x y} (h : HasDerivAt f x t) (k : HasDerivAt g y t) :
    HasDerivAt (fun s => ⟪f s, g s⟫_ℂ) (⟪x, g t⟫_ℂ + ⟪f t, y⟫_ℂ) t := by
  have bb : IsBoundedBilinearMap ℝ (fun p : H × H => ⟪p.1,p.2⟫_ℂ) := by
    refine ⟨inner_add_left, ?_, inner_add_right, ?_, 1, one_pos, ?_⟩
    · intro c x y; dsimp only; rw [← algebraMap_smul ℂ c x]
      exact inner_smul_real_left (𝕜 := ℂ) x y c
    · intro c x y; dsimp only; rw [← algebraMap_smul ℂ c y]
      exact inner_smul_real_right (𝕜 := ℂ) x y c
    · intro x y; rw [one_mul]; exact norm_inner_le_norm ..
  let L := bb.toContinuousLinearMap
  exact (L.hasFDerivAt.comp_hasDerivAt t h).clm_apply k

end

/-!
## Symbol squares for the Dirac system

`P` is the free Dirac generator divided by Λ; `P²=1` exactly.
For the speed-adjusted generator B the analogue B²−1 has scalar
principal symbol: it is pure at cost one.
-/

variable [S3.Peter]

@[expose] public section

variable (c : Clifford)

def gamma (i) := matrix (c.γ i)

def run (a : Fin 3 → Op) := ∑ i, a i * R i
def P := run (gamma c) - J

lemma gammaJ (i) : gamma c i * J = J * gamma c i := matrix_J _
lemma gammaR (i j) : gamma c i * R j = R j * gamma c i := matrix_R ..

omit [S3.Peter] in
lemma gamma_star (i) : star (gamma c i) = gamma c i :=
  star_eq (matrix_rep _) (matrix_rep _) (fun _ _ _ => c.symm i)

omit [S3.Peter] in
lemma gamma_mul (i j) :
    gamma c i * gamma c j =
      (if i = j then 1 else 0) -
      ∑ k, (Complex.I * (eps3 i j k : ℂ)) • gamma c k := by
  unfold gamma
  rw [← map_mul, c.rule,map_sub,map_smul,map_sum,Finset.smul_sum]
  congr 1
  · split <;> simp
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Complex.coe_smul,map_smul,smul_smul]

lemma PJ : P c * J = J * P c := by
  rw [P,sub_mul,mul_sub,run,Finset.sum_mul,Finset.mul_sum]
  refine congrArg₂ _ (Finset.sum_congr rfl fun i _ => ?_) rfl
  rw [mul_assoc,RJ,← mul_assoc,gammaJ,mul_assoc]

lemma PU (t) : P c * U t = U t * P c := by
  rw [P,sub_mul,mul_sub,run,Finset.sum_mul,Finset.mul_sum,UJ]
  refine congrArg₂ _ (Finset.sum_congr rfl fun i _ => ?_) rfl
  rw [mul_assoc,← UR,← mul_assoc,gamma,matrix_U,mul_assoc]

lemma P_star : star (P c) = P c := by
  rw [P,run,star_sub,J_star,star_sum]
  simp only [star_mul,R_star,gamma_star,← gammaR]

section
omit [S3.Peter]

private lemma eps_swap (i j k) : eps3 i j k = -eps3 j i k :=
  congrFun (cross3_swap ..) k

lemma gamma_sq (i) : gamma c i * gamma c i = 1 := by
  simp [gamma_mul, eps3, cross3_self]

lemma gamma_flip {i j} (ne : i ≠ j) : gamma c j * gamma c i = -(gamma c i * gamma c j) := by
  rw [gamma_mul,gamma_mul,ite_eq_right ne,ite_eq_right ne.symm,zero_sub,zero_sub,neg_neg,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [eps_swap,Complex.ofReal_neg,mul_neg,neg_smul,neg_neg]

lemma gamma_symm (i j) :
    gamma c i * gamma c j + gamma c j * gamma c i = if i = j then 2 else 0 := by
  split
  · subst j; rw [gamma_sq, one_add_one_eq_two]
  · rw [gamma_flip c (by assumption : i ≠ j),add_neg_cancel]

private lemma triple {i j k : Fin 3} (h :
    (i,j,k) = (0,1,2) ∨ (i,j,k) = (1,2,0) ∨ (i,j,k) = (2,0,1)) :
    i ≠ j ∧ ∀ l, eps3 i j l = if l = k then 1 else 0 := by
  simp only [Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    refine ⟨by decide,fun l => ?_⟩ <;>
    fin_cases l <;> simp +decide [eps3,cross3,arr3]

private lemma three (a b d : Op) :
    (a+b+d)*(a+b+d) =
    a*a+b*b+d*d + ((b*d+d*b)+(d*a+a*d)+(a*b+b*a)) := by
  simp only [add_mul,mul_add]; abel

end

private def leg (i) := gamma c i * R i

private lemma leg_mul (i j) : leg c i * leg c j =
    gamma c i * gamma c j * (R i * R j) := by
  rw [leg,leg,mul_assoc,← mul_assoc (R i),← gammaR]
  simp only [mul_assoc]

private lemma legs {i j k : Fin 3} (h :
    (i,j,k) = (0,1,2) ∨ (i,j,k) = (1,2,0) ∨ (i,j,k) = (2,0,1)) :
    leg c i * leg c j + leg c j * leg c i =
      (2 : ℂ) • (leg c k * J) := by
  obtain ⟨ne,e⟩ := triple h
  rw [leg_mul,leg_mul,gamma_flip c ne,neg_mul, ← sub_eq_add_neg, ← mul_sub,
    ← Ring.lie_def,RR,gamma_mul,ite_eq_right ne,zero_sub]
  rw [Fintype.sum_eq_single k,Fintype.sum_eq_single k]
  · rw [e,ite_eq_left rfl,Complex.ofReal_one,mul_one,mul_one,← neg_smul,
      smul_mul_assoc,smul_mul_assoc,mul_smul_comm,smul_smul,
      ← mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,one_mul,leg,mul_assoc]
  all_goals intro l hl; simp [e,hl]

private lemma run_sq :
    run (gamma c) * run (gamma c) = (∑ i, R i * R i) +
      (run (gamma c) * J + run (gamma c) * J) := by
  have d i : leg c i * leg c i = R i * R i := by rw [leg_mul,gamma_sq,one_mul]
  rw [show run (gamma c) = leg c 0 + leg c 1 + leg c 2 from Fin.sum_univ_three _,
    three,d,d,d,
    legs c (Or.inr (Or.inl rfl)),legs c (Or.inr (Or.inr rfl)),legs c (Or.inl rfl),
    ← smul_add,← smul_add,two_smul,← add_mul,← add_mul,Fin.sum_univ_three]

lemma PP : P c * P c = 1 := by
  have e := PJ c
  rw [P,sub_mul,mul_sub, sub_left_inj] at e
  rw [P,sub_mul,mul_sub,mul_sub,run_sq,e, ← partition]; abel

lemma P_twice (x) : P c (P c x) = x := by rw [← op_mul,PP,op_one]

lemma P_norm (x) : ‖P c x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), op_left, P_star, P_twice, inner_self_eq_norm_sq]

lemma elliptic {u : Side Fiber} {I : Set ℝ} (hu : Stitched 0 I u)
    {t} (ht : t ∈ I) (i s) : slice t (freq i u s) ≤ ∑ s, slice t (free c u s) := by
  obtain ⟨j,r⟩ := high_eq hu ht
  let x := high u t
  have v : Rep (P c x) (now (free c u) t) := by
    rw [P,run,op_sub,op_sum]
    unfold x
    simp only [op_mul,r,j]
    exact (rep_sum (fun i => (matrix_rep (c.γ i)).act
      (voice_rep (freq_smooth hu.smooth i) t))).sub (voice_rep hu.smooth t)
  refine ((voice_rep (freq_smooth hu.smooth i) t).slice_le s).trans (le_trans ?_ v.le_slices)
  rw [P_norm, ← r]
  exact ((R i).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) (R_bound _))

variable {w : Beat} {n : ℕ}

lemma goodP : Good w 0 (P c) :=
  (good_sum fun i => (good_matrix (c.γ i)).mul (goodR i)).sub goodJ

def tensor (a : Fin 3 → Op) (i j : Fin 3) :=
  a i*a j + a j*a i

private def error (a : Fin 3 → Op) (i j) :=
  a i * ⁅R i,a j⁆ * R j

private def err (a : Fin 3 → Op) (i j) :=
  error a i j + error a j i - a j*a i*⁅R i,R j⁆

private lemma identity (a : Fin 3 → Op) :
    run a * run a + run a * run a =
      ∑ i, ∑ j, (tensor a i j * R i * R j + err a i j) := by
  have e i j : tensor a i j * R i * R j + err a i j =
      (a i * R i)*(a j * R j) + (a j * R j)*(a i * R i) := by
    unfold tensor err error
    simp only [Ring.lie_def,add_mul,mul_sub,sub_mul,mul_assoc]; abel
  simp only [run, e, Finset.sum_mul,Finset.mul_sum,Finset.sum_add_distrib]
  rw [Finset.sum_comm]

lemma pure_add_save {A B : Hy Op} (p : Pure w n A) (k : Nice w n B)
    (s : Save w n ((B:Op)-(A:Op))) : Pure w n B :=
  let d : Pure w n ((B:Op)-(A:Op)) :=
    ⟨k.sub p.nice, fun g => s.comm g.nice⟩
  (d.add p).eq (.of_forall (sub_add_cancel ..))

variable {a : Hy (Fin 3 → Op)}

lemma run_delta (ha : ∀ i : Fin 3, Good w 1 (a i - gamma c i)) :
    Good w 1 (run a - run (gamma c)) :=
  (good_sum fun i => (ha i).mul (goodR i)).eq
    (.of_forall (by intro; simp only [run,sub_mul,Finset.sum_sub_distrib]))

lemma Nice.delta_mul {A B A' B' : Hy Op}
    (ha : Nice w n ((A:Op)-(A':Op))) (hb : Nice w n ((B:Op)-(B':Op)))
    (a : Nice w 0 A') (b : Nice w 0 B) :
    Nice w n ((A:Op)*(B:Op)-(A':Op)*(B':Op)) :=
  ((ha.mul b).add ((a.mul hb).down)).eq
    (.of_forall (by intro; rw [sub_mul,mul_sub]; abel))

private lemma stripError (ha : ∀ i : Fin 3, Good w 1 (a i - gamma c i))
    (va : ∀ i : Fin 3, Good w 0 (a i)) (i j) :
    Save w 1 (err a i j - err (gamma c) i j) := by
  have d (i j) : Save w 1 (error a i j - error (gamma c) i j) := by
    refine (((va i).nice.cheap.lsave ((ha j).r i).swap).mul (goodR j).nice).eq
      (.of_forall ?_)
    intro
    unfold error
    rw [Ring.lie_def,Ring.lie_def,Ring.lie_def,mul_sub (R i),sub_mul (a j),gammaR,
      sub_self,mul_zero,zero_mul,sub_zero, sub_sub_sub_cancel_right]
  have m := (ha j).nice.delta_mul (ha i).nice (show Nice _ _ (gamma c j) from (good_matrix _).nice)
    (va i).nice
  refine (((d i j).add (d j i)).sub (m.cheap.lsave ((goodR i).r j))).eq (.of_forall ?_)
  intro; rw [sub_mul]; unfold err; abel

private lemma raw_tensor (ha : ∀ i : Fin 3, Good w 1 (a i - gamma c i))
    (p : ∀ i j : Fin 3, Pure w 1 (tensor a i j - tensor (gamma c) i j)) :
    Pure w 1 (run a * run a - run (gamma c) * run (gamma c)) := by
  have g i : Good w 0 (gamma c i) := good_matrix _
  have v i : Good w 0 (a i) :=
    (((ha i).down).add (g i)).eq (.of_forall (sub_add_cancel ..))
  let D : Hy Op := run a * run a - run (gamma c) * run (gamma c)
  have k : Nice w 1 D :=
    (run_delta c ha).nice.delta_mul (run_delta c ha).nice
      (good_sum fun i => (g i).mul (goodR i)).nice
      (good_sum fun i => (v i).mul (goodR i)).nice
  suffices h : Pure w 1 ((D:Op) + (D:Op)) from
    (h.smul 2⁻¹).eq (.of_forall (by intro; rw [← two_smul ℂ, smul_smul,
      inv_mul_cancel₀ (by norm_num : (2:ℂ) ≠ 0),one_smul]))
  refine pure_add_save
    (pure_sum fun i => pure_sum fun j => ((p i j).mul (pureR i)).mul (pureR j))
    (k.add k) ((save_sum fun i => save_sum fun j => stripError c ha v i j).eq (.of_forall ?_))
  intro
  dsimp only [D]
  rw [sub_add_sub_comm,identity,identity]
  simp only [sub_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  abel

lemma dispersion (ha : ∀ i : Fin 3, Good w 1 (a i - gamma c i))
    (p : ∀ i j : Fin 3, Pure w 1 (tensor a i j - tensor (gamma c) i j)) :
    Pure w 1 ((run a - J)*(run a - J) - 1) := by
  have k := (run_delta c ha).nice
  have p₁ : Pure w 1 ((run a - run (gamma c))*J) :=
    ⟨k.mul niceJ, fun g => k.cheap.save.comm g.nice⟩
  have p₂ : Pure w 1 (J*(run a - run (gamma c))) :=
    ⟨niceJ.mul k, fun g => (saveJ.mul k).comm g.nice⟩
  refine (((raw_tensor c ha p).sub p₁).sub p₂).eq (.of_forall ?_)
  intro
  rw [← PP c,P]
  simp only [sub_mul,mul_sub]
  abel

/-! ## Generator, local in time -/

structure Key where
  C : Path
  S : Path
  B : Path

structure KeyOK (w : Beat) (c : Clifford) (f : Hy Key) (t : Hy ℝ) : Prop where
  goodB : Good w 0 ((f:Key).B t)
  pureB : Pure w 1 ((f:Key).B t * (f:Key).B t - 1)
  shift : Pure w 1 ((f:Key).C t - (f:Key).B t)
  movB : Moving w 1 t (fun s => (f:Key).B s - P c)
  movS : Moving w 1 t (fun s => (f:Key).S s - 1)
  sym : Save w 1 (star ((f:Key).C t) * (f:Key).S t - (f:Key).S t * (f:Key).C t)

section

variable (p : Play)

def vr (t) (i) := flute (p.r i) t
def vv (t) (i) := gamma c i + instrument (p.g i) t
def vk (t) (i) := vv c p t i - vr p t i

def key : Key where
  C t := run (vv c p t) - J
  B t := run (vk c p t) - J
  S t := 1 + instrument p.s t

lemma slide (t) : (key c p).C t - (key c p).B t = run (vr p t) := by
  simp only [key, run, vk,sub_mul,Finset.sum_sub_distrib]; abel

variable {c p} {I : Set ℝ} (h : Plays c I p)
include h

omit [S3.Peter] in
lemma vv_rep (t i) : MRep (vv c p t i) (now (p.G c i) t) :=
  (matrix_rep _).add (instrument_rep (h.g i).smooth _)

omit [S3.Peter] in
lemma vk_rep (t i) : MRep (vk c p t i) (now (p.K c i) t) :=
  (vv_rep h _ _).sub (flute_rep (h.r i).smooth t)

variable {t : ℝ} (ht : t ∈ I)
include ht

omit [S3.Peter] in
lemma vk_tensor (i j) :
    tensor (vk c p t) i j - tensor (gamma c) i j = flute (p.e i j) t := by
  have gm : MRep (tensor (gamma c) i j) (fun _ _ => if i=j then 2 else 0) := by
    rw [tensor,gamma_symm]
    by_cases e : i=j
    · simp only [ite_eq_left e, ← one_add_one_eq_two]
      exact mrep_one.add mrep_one
    · simp only [ite_eq_right e]; exact mrep_zero
  refine ((((vk_rep h t i).mul (vk_rep h t j)).add ((vk_rep h t j).mul (vk_rep h t i))).sub gm).eq
    (flute_rep (h.e i j).smooth t) (fun s q hq => ?_)
  dsimp only [now]
  rw [h.square _ _ s (t,q) ⟨ht,hq⟩,add_sub_cancel_left]

lemma vv_sym (i) :
    star (vv c p t i) * (key c p).S t = (key c p).S t * vv c p t i := by
  have r : MRep ((key c p).S t) (now p.S t) :=
    mrep_one.add (instrument_rep h.s.smooth t)
  have e := star_eq r r (fun s q hq => h.herm s (t,q) ⟨ht,hq⟩)
  have z := star_eq (r.mul (vv_rep h t i)) (r.mul (vv_rep h t i))
    (fun s q hq => h.symm i s (t,q) ⟨ht,hq⟩)
  rwa [star_mul,e] at z

lemma drift :
    star ((key c p).C t) * (key c p).S t - (key c p).S t * (key c p).C t =
      (∑ i, ⁅R i,(key c p).S t * vv c p t i - gamma c i⁆) -
      ⁅J, instrument p.s t⁆ := by
  let S := (key c p).S t
  let a := vv c p t
  have e (i) : ⁅R i,S * a i - gamma c i⁆ = star (a i * R i)*S - S*(a i * R i) := by
    rw [Ring.lie_def,mul_sub,sub_mul,gammaR,sub_sub_sub_cancel_right,star_mul,R_star,
      mul_assoc (R i), show star (a i) * S = S * a i from vv_sym h ht i,mul_assoc S]
  have j : ⁅J,instrument p.s t⁆ = star J*S - S*J := by
    rw [Ring.lie_def,J_star]; dsimp only [S,key]
    rw [add_mul,mul_add,one_mul,mul_one,add_sub_add_left_eq_sub]
  change star (run a-J) * S - S * (run a-J) =
    (∑ i, ⁅R i,S * a i - gamma c i⁆) - _
  rw [j]
  simp only [e,run,star_sub,star_sum,mul_sub,sub_mul,Finset.sum_mul,Finset.mul_sum,
    Finset.sum_sub_distrib]
  abel

lemma residual {u : Side Fiber} (hu : Stitched 0 I u) :
    Rep (Complex.I • voice (diff 0 u) t - (key c p).C t (high u t))
        (now (defect c p u) t) := by
  obtain ⟨j,r⟩ := high_eq hu ht
  simp only [key, run,op_sub,op_sum,op_mul,j,r]
  exact ((voice_rep (diff_smooth hu.smooth 0) t).smul Complex.I).sub
    ((rep_sum fun i => (vv_rep h t i).act (voice_rep (freq_smooth hu.smooth i) t)).sub
      (voice_rep hu.smooth t))

end

lemma key_ok {c : Clifford} {p : Hy Play} {l r t : Hy ℝ}
    (h : Tempo c p l r w.ε) (ht : Ev ((t:ℝ) ∈ Set.Icc l r)) : KeyOK w c (key c p) t := by
  have g i : Tune w ((p:Play).g i) t :=
    (h.g i).tune (h.plays.mono fun q => q.g i) (by decide) ht
  have s : Tune w (p:Play).s t :=
    h.s.tune (h.plays.mono fun q => q.s) (by decide) ht
  have v i : Tune w ((p:Play).r i) t :=
    (h.r i).tune (h.plays.mono fun q => q.r i) (by decide) ht
  have a i : Good w 0 (vv c p t i) :=
    (good_matrix _).add (g i).inst.down
  have k i : Good w 0 (vk c p t i) :=
    (a i).sub (v i).flute_pure.good.down
  refine ⟨(good_sum fun i => (k i).mul (goodR i)).sub goodJ,
    dispersion c ?_ ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine ((g i).inst.sub (v i).flute_pure.good).eq (.of_forall ?_)
    intro; unfold vk vv vr; abel
  · intro i j
    have tu : Tune w ((p:Play).e i j) t :=
      (h.e i j).tune (h.plays.mono fun q => q.e i j) (by decide) ht
    exact tu.flute_pure.eq ((h.plays.and ht).mono fun z => (vk_tensor z.1 z.2 i j).symm)
  · exact (pure_sum fun i => (v i).flute_pure.mul (pureR i)).eq
      (.of_forall (slide c p t).symm)
  · refine (moving_sum fun i => ((g i).inst_move.sub (v i).flute_move).mul
      ((pureR i).nice.move _)).eq (.of_forall ?_)
    intro; funext τ
    simp only [key,P,vk,vv,vr,run,sub_mul,add_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    abel
  · exact s.inst_move.eq (.of_forall (funext fun _ => (add_sub_cancel_left ..).symm))
  · have err i : Good w 1 ((key c p).S t * vv c p t i - gamma c i) := by
      refine ((g i).inst.add (s.inst.mul (a i))).eq (.of_forall ?_)
      intro
      simp only [key,vv,add_mul,one_mul]; abel
    exact ((save_sum fun i => ((err i).r i).swap).sub (pureJ.test s.inst)).eq
      ((h.plays.and ht).mono fun z => (drift z.1 z.2).symm)

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal.Song
