module

public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
public import OAI.NumberTheory.Langlands.BlochKato.TP.Cap.Actor
public import OAI.NumberTheory.Langlands.ED.Code.Infinite
import OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Actor

/-!
# Comparing marks under integral dilation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Refine

open ED ED.Torsion ED.Code

variable [Division] [TorsionData] {R : Type} [CommRing R] [Algebra K0 R]

def pull (a : ℚ) (f : P → K0) (x : P) : K0 := f (a * x)

def Runs (x y : Mark R) (a : ℚ) :=
  ∀ d : ℚ, ∃ c : R, ∀ f ∈ unary d,
    x.eval (a^2 * d) (pull a f) = c * y.eval d f

variable {x y z : Mark R}

private def Hits (x : Mark R) (d : ℚ) : Prop :=
  ∀ p : R → Prop,
    (∀ a b, p a → p b → p (a+b)) →
    (∀ c a, p a → p (c*a)) →
    (∀ f ∈ unary d, p (x.eval d f)) → p 1

variable [TorsionLaws]

private lemma Hits.add (hx : x.Regular) {d e} (a : Hits x d) (b : Hits x e) :
    Hits x (d+e) := by
  intro p pa pm g
  apply b p pa pm
  intro f hf
  have := a (fun t => p (t * x.eval e f))
    (fun _ _ i j => by rw [add_mul]; exact pa _ _ i j)
    (fun _ _ i => by rw [mul_assoc]; exact pm _ _ i)
    (fun _ hi => by rw [← hx.mul hi hf]; exact g _ (unary_mul hi hf))
  rwa [one_mul] at this

private lemma hits (hx : Cap.Active x) [Phases] [InfiniteLaws] {d : ℚ} (hd : 0 ≤ d) :
    Hits x d := by
  have zero : Hits x 0 := fun _ _ _ h => hx.regular.one ▸ (h _ unary_one)
  have two : Hits x 2 := by
    obtain ⟨s,t,e⟩ := hx.pair
    intro p pa pm h
    rw [← e]
    exact pa _ _ (pm _ _ (h _ (Edges.col_mem _))) (pm _ _ (h _ (Edges.col_mem _)))
  have even (n : ℕ) : Hits x ((n : ℚ) * 2) := by
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      exact Hits.add hx.regular ih two
  rcases hd.eq_or_lt with rfl|hd
  · exact zero
  obtain ⟨n, hn⟩ := exists_nat_gt d
  obtain ⟨e,he,h⟩ : ∃ e, 0 < e ∧ Hits x (e+d) :=
    ⟨(n:ℚ)*2-d, by linarith, by rw [sub_add_cancel]; exact even _⟩
  intro p pa pm g
  apply h p pa pm
  rw [unary_mul_span he hd]
  intro f hf
  induction hf using Submodule.span_induction with
  | mem _ i =>
    obtain ⟨_,hi,_,hj,rfl⟩ := i
    rw [hx.regular.mul hi hj]
    exact pm _ _ (g _ hj)
  | zero =>
    rw [map_zero]
    simpa using g _ (Submodule.zero_mem _)
  | add _ _ _ _ i j =>
    rw [map_add]; exact pa _ _ i j
  | smul _ _ _ i =>
    rw [map_smul, Algebra.smul_def]; exact pm _ _ i

omit [TorsionLaws] in
private lemma Hits.cancel {d} (h : Hits x d) {a b : R}
    (e : ∀ f ∈ unary d, x.eval d f * a = x.eval d f * b) :
    a = b := by
  simpa using h (fun t => t*a = t*b)
    (fun _ _ i j => by rw [add_mul, add_mul, i, j])
    (fun _ _ i => by rw [mul_assoc, mul_assoc, i]) e

omit [TorsionLaws] in
private lemma Hits.scale {d} (h : Hits x d) (r : (P → K0) → R)
    (e : ∀ f ∈ unary d, ∀ g ∈ unary d, r f * x.eval d g = r g * x.eval d f) :
    ∃ c, ∀ f ∈ unary d, r f = c * x.eval d f := by
  let p := fun t => ∃ c, ∀ f ∈ unary d, r f * t = c * x.eval d f
  suffices p 1 by simpa [p] using this
  apply h p
  · rintro _ _ ⟨a,i⟩ ⟨b,j⟩
    exact ⟨a+b, fun _ hf => by rw [mul_add, add_mul, i _ hf, j _ hf]⟩
  · rintro b t ⟨a,i⟩
    exact ⟨b*a, fun _ hf => by rw [mul_left_comm _ b, mul_assoc, i _ hf]⟩
  · exact fun _ hg => ⟨_, fun _ hf => e _ hf _ hg⟩

variable [Division.Laws]

/-- Binary compensation: `f(x+y)c(qy-x)` is separated. -/
private lemma compensation {q d : ℚ} (hq : q ≠ 0)
    {f c : P → K0} (hf : f ∈ unary d) (hc : c ∈ unary (d/q)) :
    ∃ (ι : Type) (_ : Fintype ι) (A B : ι → P → K0),
      (∀ i, A i ∈ unary (d+d/q)) ∧ (∀ i, B i ∈ unary (d+d*q)) ∧
      (∀ x y, ∑ i, A i x * B i y = f (x+y) * c (q*y-x)) := by
  let r := ![d+d/q,d+d*q]
  let a : Fin 2 → P := ![1,1]
  let b : Fin 2 → P := ![-1,q]
  have hw : d • Width.sq a + (d/q) • Width.sq b = Width.diag r := by
    apply Width.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [a,b,r,Rat.smul_def,Width.diag_val] <;> field_simp <;> ring
  have h := gamma_mul (gamma_of_unary hf a) (gamma_of_unary hc b)
  rw [hw] at h
  let M := fun g : (Fin 2 → P) → K0 => ∃ (ι : Type) (_ : Fintype ι) (A B : ι → P → K0),
    (∀ i, A i ∈ unary (r 0)) ∧ (∀ i, B i ∈ unary (r 1)) ∧
    (∀ x y, ∑ i, A i x * B i y = g ![x,y])
  have e := gamma_diag_induction (motive := M) 1 1 (one_mul _) (one_mul _) r
    (by simpa using h) ?_ ?_
  · simpa [M,dotProduct,Fin.sum_univ_two,a,b,r,sub_eq_neg_add] using e
  · intro g hg k
    refine ⟨Unit,inferInstance,fun _ => k • g 0,fun _ => g 1,
      fun _ => Submodule.smul_mem _ _ (hg 0),fun _ => hg 1,?_⟩
    simp [mul_assoc]
  · rintro _ _ ⟨ι,_,A,B,hA,hB,e⟩ ⟨κ,_,C,D,hC,hD,f⟩
    refine ⟨ι⊕κ,inferInstance,Sum.elim A C,Sum.elim B D,
      Sum.rec hA hC,Sum.rec hB hD,?_⟩
    simp [Fintype.sum_sum_type,e,f]

omit [Division.Laws] [TorsionLaws] in
private lemma cross (h : Cap.Sniff x y z)
    {ι κ : Type} [Fintype ι] [Fintype κ] {a b d : ℚ}
    {A B : ι → P → K0} {C D : κ → P → K0} {f g : P → K0}
    (hA : ∀ i, A i ∈ unary a) (hB : ∀ i, B i ∈ unary b)
    (hC : ∀ i, C i ∈ unary a) (hD : ∀ i, D i ∈ unary b)
    (hf : f ∈ unary d) (hg : g ∈ unary d)
    (e : ∀ s t, (∑ i, A i s * B i t) * g (s+t) = (∑ i, C i s * D i t) * f (s+t)) :
    (∑ i, x.eval a (A i) * y.eval b (B i)) * z.eval d g =
    (∑ i, x.eval a (C i) * y.eval b (D i)) * z.eval d f := by
  have := h (A := Sum.elim A C) (B := Sum.elim B D)
    (C := Sum.elim (fun _ => g) (fun _ => -f))
    (Sum.rec hA hC) (Sum.rec hB hD)
    (Sum.rec (fun _ => hg) (fun _ => Submodule.neg_mem _ hf))
    (by simp [Fintype.sum_sum_type, ← Finset.sum_mul, e])
  simpa [Fintype.sum_sum_type, ← Finset.sum_mul, ← sub_eq_add_neg, sub_eq_zero] using this

omit [Division.Laws] in
private lemma alongLine (hx : x.Regular) {q d : ℚ} (hq : q ≠ 0)
    {r : R} (hr : ∀ f ∈ unary (d+d/q),
      x.eval ((q-1)^2*(d+d/q)) (pull (q-1) f) = r * y.eval (d+d/q) f)
    {ι : Type} [Fintype ι] {A B : ι → P → K0} {f c}
    (hf : f ∈ unary d) (hc : c ∈ unary (d/q))
    (hA : ∀ i, A i ∈ unary (d+d/q)) (hB : ∀ i, B i ∈ unary (d+d*q))
    (e : ∀ s t, ∑ i, A i s * B i t = f (s+t) * c (q*t-s)) :
    x.eval (d/q) c * x.eval (q^2*d) (pull q f) =
    r * ∑ i, y.eval (d+d/q) (A i) * x.eval (d+d*q) (B i) := by
  have he : c * pull q f = ∑ i, pull (q-1) (A i) * B i := by
    funext p
    simp only [Pi.mul_apply,Finset.sum_apply,pull,e,Rat.cast_sub,Rat.cast_one]
    rw [show ((q:P)-1)*p + p = q*p by ring, show q*p-(q-1)*p = p by ring, mul_comm]
  have hw : d/q + q^2*d = (q-1)^2*(d+d/q) + (d+d*q) := by field_simp; ring
  have h' : pull q f ∈ unary (q^2*d) := unary_scale hf q
  rw [← hx.mul hc h', hw, he, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have ha : pull (q-1) (A i) ∈ unary ((q-1)^2*(d+d/q)) := unary_scale (hA i) (q-1)
  rw [hx.mul ha (hB i), hr _ (hA i), mul_assoc]

variable [Phases] [InfiniteLaws]

lemma runs_step {q : ℚ} (hq : 0 < q) (hx : Cap.Active x) (hz : Cap.Active z)
    (hs : Cap.Sniff y x z) (h : Runs x y (q-1)) : Runs x z q := by
  intro d
  rcases lt_or_ge d 0 with hd|hd
  · refine ⟨0, ?_⟩
    rw [unary_neg hd]
    simp [show pull q 0 = 0 from rfl]
  obtain ⟨r,hr⟩ := h (d+d/q)
  refine (hits hz hd).scale (fun f => x.eval _ (pull q f)) ?_
  intro f hf g hg
  refine (hits hx (div_nonneg hd hq.le)).cancel ?_
  intro c hc
  obtain ⟨_,_,_,_,hA,hB,e⟩ := compensation hq.ne' hf hc
  obtain ⟨_,_,_,_,hC,hD,e'⟩ := compensation hq.ne' hg hc
  have i := cross hs hA hB hC hD hf hg (fun s t => by rw [e,e']; ring)
  rw [← mul_assoc, alongLine hx.regular hq.ne' hr hf hc hA hB e,
    ← mul_assoc (x.eval (d/q) c), alongLine hx.regular hq.ne' hr hg hc hC hD e',
    mul_assoc, i, ← mul_assoc]

lemma runs_nat {V : Type} [AddCommGroup V] (m : V → Mark R)
    (hm : ∀ u, Cap.Active (m u))
    (hs : ∀ u v, Cap.Sniff (m u) (m v) (m (u+v)))
    (u : V) (n : ℕ) (hn : 0 < n) : Runs (m u) (m (n • u)) n := by
  induction n, hn using Nat.le_induction with
  | base =>
    intro d
    exact ⟨1, fun f _ => by simp [show pull 1 f = f by ext; simp [pull]]⟩
  | succ n _ ih =>
    rw [succ_nsmul]
    exact runs_step (by positivity) (hm _) (hm _) (hs _ _) (by simpa)

end OAI.NumberTheory.Langlands.BlochKato.TP.Refine
