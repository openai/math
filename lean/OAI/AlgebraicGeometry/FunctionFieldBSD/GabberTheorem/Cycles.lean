module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.TB

/-!
# A cyclic trick for patching multiples of bundles, part I

A `Factor` via another bundle is a pair of homs both ways whose two
products are multiplication by a chosen scalar. (So we get an
isomorphism when the scalar is 1.)

`Flows A r` on a cyclically indexed family of bundles A asks for
homs of degree 1 whose circuit products are the scalar r. Given two
commuting flows, say L, R, the difference of their scalars then has
a factorization: L-R forward, Lⁿ⁻¹+...+Rⁿ⁻¹ backward one step.

Two sources: any family of factorizations through a fixed bundle gives
a flow; and on cyclic convolution products (next file), the flows in
the two factors commute.
-/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry Scheme TB Matrix
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Gabber
variable {X : Scheme.{0}}
variable {i j : Type} [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]

variable {k : Type} [Fintype k] [DecidableEq k]

def Factor (A : X.TB i) (B : X.TB j) (r : X.R0) : Prop :=
  ∃ F G, A.Hom B F ∧ B.Hom A G ∧ G * F = r • 1 ∧ F * G = r • 1

variable {A : X.TB i} {B : X.TB j} {C : X.TB k} {r : X.R0}

lemma Factor.symm (h : Factor A B r) : Factor B A r :=
  let ⟨f,g,F,G,l,s⟩ := h
  ⟨g,f,G,F,s,l⟩

lemma Factor.mul (h : Factor A B r) {c} (hc : X.v1 c = X.v0 c) :
    Factor A B (c*r) := by
  obtain ⟨f,g,F,G,l,s⟩ := h
  exact ⟨_,_,F.smul_reg hc,G, by rw [Matrix.mul_smul,l,smul_smul],
    by rw [Matrix.smul_mul,s,smul_smul]⟩

lemma Factor.trans (h : Factor A B r) (e : B.Isomorphic C) : Factor A C r := by
  obtain ⟨f,g,F,G,l,s⟩ := h
  obtain ⟨u,i⟩ := e
  obtain ⟨v,j,l',s'⟩ := i.exists_inv
  refine ⟨_,_,i.hom.mul F,G.mul j.hom,?_,?_⟩
  · rw [Matrix.mul_assoc, ←Matrix.mul_assoc v,l', Matrix.one_mul,l]
  · rw [Matrix.mul_assoc, ←Matrix.mul_assoc f,s,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.one_mul,s']

lemma Factor.one (h : Factor A B 1) : A.Isomorphic B := by
  obtain ⟨f,g,F,_,l,s⟩ := h
  rw [one_smul] at l s
  exact ⟨f,F,.of_inverse g l s⟩

variable {n : ℕ}

section
variable {R : Type*} [Ring R]

def run (f : ZMod n → R) : ℕ → ZMod n → R
  | 0, _ => 1
  | m+1,k => f (k+m) * run f m k

lemma run_succ (f : ZMod n → R) (m : ℕ) (k : ZMod n) :
    run f (m+1) k = run f m (k+1) * f k := by
  induction m with
  | zero => simp [run]
  | succ m ih =>
    rw [run,ih,run,mul_assoc,Nat.cast_add,Nat.cast_one,add_assoc,add_comm 1]

def Slide (f g : ZMod n → R) := ∀ k, f (k+1) * g k = g (k+1) * f k

def sumRun (f g : ZMod n → R) : ℕ → ZMod n → R
  | 0, _ => 1
  | m+1,k => f (k+m) * sumRun f g m k + run g (m+1) k

variable {f g d : ZMod n → R}

lemma Slide.run_comm (s : Slide d g) (m : ℕ) (k : ZMod n) :
    d (k+m) * run g m k = run g m (k+1) * d k := by
  induction m with
  | zero => simp [run]
  | succ m ih =>
    rw [run,run,Nat.cast_add,Nat.cast_one, ←add_assoc, ← mul_assoc,s,mul_assoc,
      ih, ←mul_assoc, add_right_comm _ (m : ZMod n)]

lemma Slide.sumRun_comm (sf : Slide d f) (sg : Slide d g) (m : ℕ) (k : ZMod n) :
    d (k+m) * sumRun f g m k = sumRun f g m (k+1) * d k := by
  induction m with
  | zero => simp [sumRun]
  | succ m ih =>
    rw [sumRun,sumRun,mul_add,sg.run_comm,add_mul,
      Nat.cast_add,Nat.cast_one, ←add_assoc, ← mul_assoc,sf,mul_assoc,
      ih, ←mul_assoc, add_right_comm _ (m : ZMod n)]

lemma Slide.tel (s : Slide f g) (m : ℕ) (k : ZMod n) :
    (f (k+m) - g (k+m)) * sumRun f g m k =
      run f (m+1) k - run g (m+1) k := by
  induction m with
  | zero => simp [sumRun,run]
  | succ m ih =>
    rw [sumRun,mul_add,← mul_assoc]
    rw [run.eq_2 f k (m+1),run.eq_2 g k (m+1),Nat.cast_add,Nat.cast_one,
      ← add_assoc,sub_mul,← s,← mul_sub,mul_assoc,ih,mul_sub,sub_mul]
    rw [← add_sub_assoc,sub_add_cancel]

end

variable {A : ZMod n → X.TB i} {f g : ZMod n → Matrix i i X.R0}

def Flow (A : ZMod n → X.TB i) (r : X.R0) (f : ZMod n → Matrix i i X.R0) :=
  (∀ k, (A k).Hom (A (k+1)) (f k)) ∧ ∀ k, run f n k = r • 1

variable {s : X.R0}

lemma Flow.run_hom (h : Flow A r f) (m : ℕ) (k : ZMod n) :
    (A k).Hom (A (k+m)) (run f m k) := by
  induction m with
  | zero => simpa only [run, Nat.cast_zero, add_zero] using (A k).hom_id
  | succ m ih =>
    rw [Nat.cast_add,Nat.cast_one,← add_assoc]
    exact (h.1 _).mul ih

lemma Flow.sumRun_hom (h : Flow A r f) (t : Flow A s g) (m : ℕ) (k : ZMod n) :
    (A k).Hom (A (k+m)) (sumRun f g m k) := by
  induction m with
  | zero => simpa only [sumRun, Nat.cast_zero, add_zero] using (A k).hom_id
  | succ m ih =>
    refine Hom.add ?_ (t.run_hom (m+1) k)
    rw [Nat.cast_add,Nat.cast_one,← add_assoc]
    exact (h.1 _).mul ih

variable [NeZero n]

lemma Flow.factor (h : Flow A r f) (t : Flow A s g) (c : Slide f g) (k : ZMod n) :
    Factor (A k) (A (k+1)) (r-s) := by
  obtain ⟨m,e⟩ : ∃ m, m+1=n := ⟨n-1,Nat.sub_add_cancel (NeZero.pos n)⟩
  have q : k+1+m=k := by
    rw [add_assoc,add_comm 1,← Nat.cast_add_one, e,ZMod.natCast_self,add_zero]
  refine ⟨_,sumRun f g m (k+1),(h.1 k).sub (t.1 k),by simpa only [q] using h.sumRun_hom t m (k+1),?_,?_⟩
  · rw [mul_sub, ← Slide.sumRun_comm (fun k => rfl) c m k,
      ← Slide.sumRun_comm (fun k => (c k).symm) (fun _ => rfl) m k,
      ←sub_mul,c.tel,e,h.2,t.2,sub_smul]
  · simpa only [q,e,h.2,t.2,sub_smul] using c.tel m (k+1)

def Flows (A : ZMod n → X.TB i) (r : X.R0) := ∃ f, Flow A r f

lemma flows_of_factor (h : ∀ k, Factor (A k) B r) : Flows A (r^n) := by
  choose f g hf hg l d using h
  let z k := g (k+1) * f k
  refine ⟨z,fun k => (hg _).mul (hf k),fun k => ?_⟩
  have step (m : ℕ) :
      run z (m+1) k = r^m • (g (k+↑(m+1:ℕ)) * f k) := by
    induction m with
    | zero => simp [run,z]
    | succ m ih =>
      rw [run,ih,Matrix.mul_smul,pow_succ,←smul_smul]
      dsimp only [z]
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (f _), d,
        Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul]
      push_cast
      rw [add_assoc]
  obtain ⟨m,e⟩ : ∃ m, m+1=n := ⟨n-1,Nat.sub_add_cancel (NeZero.pos n)⟩
  simpa only [e,ZMod.natCast_self,add_zero,l,smul_smul, ← pow_succ] using step m

lemma Flows.mul (h : Flows A r) {c} (hc : X.v1 c = X.v0 c) :
    Flows A (c*r) := by
  obtain ⟨f,h,t⟩ := h
  let w (k : ZMod n) := if k = 0 then c else 1
  have hw k : X.v1 (w k) = X.v0 (w k) := by dsimp [w]; split; exact hc; simp
  let g k := w k • f k
  refine ⟨g,fun k => (h k).smul_reg (hw k),fun k => ?_⟩
  have step (m : ℕ) :
      run g m k = (∏ i ∈ Finset.range m, w (k+i)) • run f m k := by
    induction m with
    | zero => simp [run]
    | succ m ih =>
      rw [run,ih,Matrix.mul_smul,Finset.prod_range_succ,←smul_smul,run]
      dsimp only [g]
      rw [Matrix.smul_mul]
  rw [step,t,smul_smul,Finset.prod_eq_single (-k).val]
  · simp [w]
  · intro i hi ne
    refine ite_eq_right (fun z => ne ?_)
    rw [(neg_eq_of_add_eq_zero_right z), ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)]
  · simp [ZMod.val_lt]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Gabber
