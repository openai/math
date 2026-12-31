module

public import Mathlib.Basic.Real.Basic
public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Kin.Bridge

/-!
Two-index labels (plaids). On each pair of axes we can partially evaluate
real functions of two variables. For certain representations, we can
evaluate their coefficients unarily in a manner compatible on all
axis pairs (`Atlas` here called `Wearing`).

Then we can evaluate their coefficients on the relative variable too,
gaining intertwining, triangle, and commutation laws.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.MUL

namespace Kin

variable {I J L G B : Type} [Ring B]

structure Plate (G B : Type) [Ring B] extends Bridge (G → ℝ) B where
  uniq {u x y} : rel u x → rel u y → x = y

namespace Plate

lemma commute (p : Plate G B) {u v x y} (a : p.rel u x) (b : p.rel v y) :
    Commute x y :=
  p.uniq (p.mul a b) (mul_comm v u ▸ p.mul b a)

def Shows (p : Plate G B) (f : G → Matrix I J ℝ) (M : Matrix I J B) : Prop :=
  ∀ i j, p.rel (fun g => f g i j) (M i j)

lemma shows_one [DecidableEq I] (p : Plate G B) :
    p.Shows (fun _ => (1 : Matrix I I ℝ)) 1 := by
  intro i j
  simp only [Matrix.one_apply]
  split
  · exact p.one
  · exact p.zero

variable {p : Plate G B} {f : G → Matrix I J ℝ} {M : Matrix I J B}

lemma Shows.eq {M' : Matrix I J B} (h : p.Shows f M) (k : p.Shows f M') :
    M = M' :=
  Matrix.ext fun _ _ => p.uniq (h ..) (k ..)

lemma Shows.change {f'} (h : p.Shows f M) (e : ∀ g, f g = f' g) :
    p.Shows f' M :=
  funext e ▸ h

lemma Shows.mul [Fintype J] {f' : G → Matrix J L ℝ} {N}
    (h : p.Shows f M) (k : p.Shows f' N) :
    p.Shows (fun g => f g * f' g) (M * N) := by
  intro i j
  have e : (fun g => (f g * f' g) i j) =
      ∑ l : J, (fun g => f g i l) * (fun g => f' g l j) := by
    ext
    simp [Matrix.mul_apply]
  rw [e]
  exact p.sum _ fun l => p.mul (h i l) (k l j)

end Plate

structure Duet (T : Finset ℕ) (x y : ℕ) : Prop where
  ne : x ≠ y
  left : x ∈ T
  right : y ∈ T

variable {T : Finset ℕ} {x y z : ℕ}

lemma Duet.swap (t : Duet T x y) : Duet T y x := ⟨t.ne.symm,t.right,t.left⟩

structure Plaid (G : Type) (T : Finset ℕ) (B : Type) [Ring B] where
  atPair {x y : ℕ} : Duet T x y → Plate (G × G) B

namespace Plaid

structure Unary (p : Plaid G T B) (x : ℕ) (u : G → ℝ) (a : B) : Prop where
  left {y : ℕ} (t : Duet T x y) : (p.atPair t).rel (fun g => u g.1) a
  right {y : ℕ} (t : Duet T y x) : (p.atPair t).rel (fun g => u g.2) a

variable {p : Plaid G T B}

lemma Unary.commute {u v : G → ℝ} {a b} (h : p.Unary x u a) (k : p.Unary y v b)
    (t : Duet T x z) (hy : y ∈ T) : Commute a b := by
  by_cases e : x = y
  · subst y
    exact (p.atPair t).commute (h.left t) (k.left t)
  · have w : Duet T x y := ⟨e,t.left,hy⟩
    exact (p.atPair w).commute (h.left w) (k.right w)

variable [Group G] [Fintype J] [DecidableEq J]

structure Wearing (p : Plaid G T B) (r : G → Matrix J J ℝ) where
  one : r 1 = 1
  mul (g h) : r (g*h) = r g * r h
  up : ℕ → Matrix J J B
  dn : ℕ → Matrix J J B
  forward (i : ℕ) (a b) : p.Unary i (fun g => r g a b) (up i a b)
  back (i : ℕ) (a b) : p.Unary i (fun g => r (g⁻¹) a b) (dn i a b)

namespace Wearing

variable {r : G → Matrix J J ℝ} (w : p.Wearing r)

def along (x y : ℕ) : Matrix J J B := w.up x * w.dn y

lemma left (t : Duet T x y) :
    (p.atPair t).Shows (fun g => r (g.1 / g.2)) (w.along x y) := by
  have a : (p.atPair t).Shows (fun g => r g.1) (w.up x) :=
    fun _ _ => (w.forward ..).left t
  have b : (p.atPair t).Shows (fun g => r (g.2⁻¹)) (w.dn y) :=
    fun _ _ => (w.back ..).right t
  exact (a.mul b).change fun g => by rw [div_eq_mul_inv, w.mul]

lemma right (t : Duet T x y) :
    (p.atPair t).Shows (fun g => r ((g.1 / g.2)⁻¹)) (w.along y x) := by
  have a : (p.atPair t).Shows (fun g => r g.2) (w.up y) :=
    fun _ _ => (w.forward ..).right t
  have b : (p.atPair t).Shows (fun g => r (g.1⁻¹)) (w.dn x) :=
    fun _ _ => (w.back ..).left t
  exact (a.mul b).change fun g => by rw [inv_div, div_eq_mul_inv, w.mul]

lemma flip (t : Duet T x y) : w.along y x * w.along x y = 1 :=
  (((w.right t).mul (w.left t)).change (f' := fun _ => 1)
    fun _ => by rw [← w.mul, inv_mul_cancel, w.one]).eq (p.atPair t).shows_one

lemma triangle (t : Duet T x y) (z) :
    w.along x y * w.along y z = w.along x z := by
  have a : (p.atPair t).Shows (fun g => r (g.2⁻¹)) (w.dn y) :=
    fun _ _ => (w.back ..).right t
  have b : (p.atPair t).Shows (fun g => r g.2) (w.up y) :=
    fun _ _ => (w.forward ..).right t
  have cancel : w.dn y * w.up y = 1 :=
    ((a.mul b).change (f' := fun _ => 1)
      fun _ => by rw [← w.mul, inv_mul_cancel, w.one]).eq (p.atPair t).shows_one
  unfold along
  rw [mul_assoc, ← mul_assoc (w.dn y), cancel, one_mul]

variable [Fintype L] [DecidableEq L] {s : G → Matrix L L ℝ}

lemma commute (v : p.Wearing s) {x' y'} (t : Duet T x y) (t' : Duet T x' y')
    (a b c d) : Commute (w.along x y a b) (v.along x' y' c d) := by
  simp only [along, Matrix.mul_apply]
  exact Commute.sum_left _ _ _ fun _ _ => Commute.sum_right _ _ _ fun _ _ =>
    Commute.mul_left (Commute.mul_right
        ((w.forward ..).commute (v.forward ..) t t'.left)
        ((w.forward ..).commute (v.back ..) t t'.right))
      (Commute.mul_right
        ((w.back ..).commute (v.forward ..) t.swap t'.left)
        ((w.back ..).commute (v.back ..) t.swap t'.right))

lemma braid (v : p.Wearing s) (t : Duet T x y) {C : Matrix J L ℝ}
    (h : ∀ g, r g * C = C * s g)
    {D} (showC : (p.atPair t).Shows (fun _ => C) D) :
    w.along x y * D = D * v.along x y :=
  (((w.left t).mul showC).change fun _ => h _).eq (showC.mul (v.left t))

lemma twist (v : p.Wearing s) {r'} (w' : p.Wearing r')
    (k : L) (h : ∀ g i j, s (g⁻¹) k k * r g i j = r' g i j)
    (t : Duet T x y) (i j) :
    v.along y x k k * w.along x y i j = w'.along x y i j := by
  apply (p.atPair t).uniq ((p.atPair t).mul (v.right t k k) (w.left t i j))
  have eq : (fun g : G × G => s ((g.1/g.2)⁻¹) k k) * (fun g => r (g.1/g.2) i j) =
      fun g => r' (g.1/g.2) i j :=
    funext fun _ => h _ i j
  rw [eq]
  exact w'.left t i j

end Wearing
end Plaid

end Kin
end OAI.NumberTheory.Langlands.BlochKato.TP.MUL
