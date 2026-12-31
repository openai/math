module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.LinearAlgebra.Pi
public import OAI.NumberTheory.Langlands.BlochKato.TP.Ob
import Mathlib.Algebra.Colimit.Module

/-!
Localization at a natural number in modules over an arbitrary ring.
`Inverts p X` and `Localizes p f` are the properties of having p invertible, resp.
of exhibiting a localization. `A.loc p` is a choice of localization for `A : Ob R`.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP
open Function

noncomputable section

def Inverts (p : ℕ) (X : Type) [AddCommGroup X] : Prop :=
  Bijective fun x : X => p • x

variable {R : Type} [Ring R] {p : ℕ}
variable {X Y Z U : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] [AddCommGroup U]

namespace Inverts

lemma injective (h : Inverts p X) : Injective fun x : X => p • x := h.1

lemma surjective (h : Inverts p X) : Surjective fun x : X => p • x := h.2

lemma pow (h : Inverts p X) (n : ℕ) : Inverts (p ^ n) X := by
  induction n with
  | zero => simp only [pow_zero, Inverts, one_smul]
            exact bijective_id
  | succ n ih =>
    simpa [pow_succ, Inverts, mul_smul, Function.comp_def] using Bijective.comp ih h

lemma cancel (h : Inverts p X) (n : ℕ) {x y : X} (e : p ^ n • x = p ^ n • y) : x = y :=
  (h.pow n).injective e

lemma cancel_zero (h : Inverts p X) (n : ℕ) {x : X} (e : p ^ n • x = 0) : x = 0 :=
  h.cancel n (by rwa [smul_zero])

variable (R) in
/-- Multiplication by p as a linear equivalence. -/
def mul (h : Inverts p X) [Module R X] : X ≃ₗ[R] X :=
  .ofBijective (DistribSMul.toLinearMap R X p) h

variable [Module R X]

variable (R) in
@[simp] lemma mul_apply (h : Inverts p X) (x : X) : h.mul R x = p • x := rfl

variable (R) in
@[simp] lemma smul_mul_symm (h : Inverts p X) (x : X) : p • (h.mul R).symm x = x :=
  (h.mul R).apply_symm_apply x

variable (R) in
@[simp] lemma mul_symm_smul (h : Inverts p X) (x : X) : (h.mul R).symm (p • x) = x :=
  (h.mul R).symm_apply_apply x

end Inverts

variable [Module R X] [Module R Y] [Module R Z] [Module R U]

/-- `f` exhibits `Y` as `X[1/p]`. -/
structure Localizes (p : ℕ) (f : X →ₗ[R] Y) : Prop where
  inverts : Inverts p Y
  surj : ∀ y : Y, ∃ n : ℕ, ∃ x : X, p ^ n • y = f x
  ker : ∀ x, f x = 0 → ∃ n : ℕ, p ^ n • x = 0

namespace Localizes

variable {f : X →ₗ[R] Y}

lemma eq_zero_iff (h : Localizes p f) (x : X) :
    f x = 0 ↔ ∃ n : ℕ, p ^ n • x = 0 := by
  refine ⟨h.ker x, ?_⟩
  rintro ⟨n, hn⟩
  apply h.inverts.cancel_zero n
  rw [← map_nsmul, hn, map_zero]

lemma eq_iff (h : Localizes p f) (x x' : X) :
    f x = f x' ↔ ∃ n : ℕ, p ^ n • x = p ^ n • x' := by
  rw [← sub_eq_zero, ← map_sub, h.eq_zero_iff]
  simp only [smul_sub, sub_eq_zero]

lemma injective (h : Localizes p f) (hx : Injective (fun x : X => p • x)) : Injective f := by
  intro x y e
  obtain ⟨n, hxy⟩ := (h.eq_iff ..).mp e
  induction n with
  | zero => simpa using hxy
  | succ n ih =>
    rw [pow_succ', mul_smul, mul_smul] at hxy
    exact ih (hx hxy)

lemma ext (h : Localizes p f) (hz : Inverts p Z) {g g' : Y →ₗ[R] Z}
    (w : ∀ x, g (f x) = g' (f x)) : g = g' := by
  refine LinearMap.ext fun y => ?_
  obtain ⟨n, x, e⟩ := h.surj y
  apply hz.cancel n
  rw [← map_nsmul, ← map_nsmul, e, w]

def frac (h : Localizes p f) (n : ℕ) : X →ₗ[R] Y :=
  ((h.inverts.pow n).mul R).symm.toLinearMap.comp f

@[simp] lemma smul_frac (h : Localizes p f) (n : ℕ) (x : X) :
    p ^ n • h.frac n x = f x :=
  (h.inverts.pow n).smul_mul_symm R (f x)

lemma eq_frac_iff (h : Localizes p f) (y : Y) (n : ℕ) (x : X) :
    y = h.frac n x ↔ p ^ n • y = f x :=
  ⟨fun e => e ▸ h.smul_frac .., fun e => h.inverts.cancel n (by rw [e, smul_frac])⟩

lemma exists_frac (h : Localizes p f) (y : Y) : ∃ n x, y = h.frac n x := by
  simp only [eq_frac_iff]
  exact h.surj y

lemma surj_of_le (p : ℕ) {y : Y} {m n : ℕ} {x : X}
    (h : p ^ m • y = f x) (le : m ≤ n) :
    ∃ x, p ^ n • y = f x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  exact ⟨p ^ k • x, by rw [add_comm, pow_add, mul_smul, h, map_nsmul]⟩

lemma surj₂ (h : Localizes p f) (y y' : Y) :
    ∃ (n : ℕ) (x x' : X), p ^ n • y = f x ∧ p ^ n • y' = f x' := by
  obtain ⟨m, _, h₁⟩ := h.surj y
  obtain ⟨n, _, h₂⟩ := h.surj y'
  obtain ⟨x, hx⟩ := surj_of_le p h₁ (le_max_left m n)
  obtain ⟨x', hx'⟩ := surj_of_le p h₂ (le_max_right m n)
  exact ⟨_, x, x', hx, hx'⟩

lemma exists_frac₂ (h : Localizes p f) (y y' : Y) :
    ∃ (n : ℕ) (x x' : X), y = h.frac n x ∧ y' = h.frac n x' := by
  simp only [eq_frac_iff]
  exact h.surj₂ y y'

lemma exists_lift (h : Localizes p f) (hz : Inverts p Z) (g : X →ₗ[R] Z) :
    ∃ g' : Y →ₗ[R] Z, ∀ x, g' (f x) = g x := by
  have key (y : Y) : ∃ z : Z, ∀ (n : ℕ) x, p ^ n • y = f x → p ^ n • z = g x := by
    obtain ⟨m, x, hx⟩ := h.surj y
    obtain ⟨z, hz'⟩ := (hz.pow m).surjective (g x)
    change p ^ m • z = g x at hz'
    refine ⟨z, fun n x' hx' => hz.cancel m ?_⟩
    have : f (p ^ n • x) = f (p ^ m • x') := by
      rw [map_nsmul, map_nsmul, ← hx, ← hx', smul_comm]
    obtain ⟨k, hk⟩ := (h.eq_iff ..).mp this
    rw [smul_comm, hz', ← map_nsmul, ← map_nsmul]
    apply hz.cancel k
    rw [← map_nsmul, ← map_nsmul, hk]
  choose l w using key
  have add (y y') : l (y + y') = l y + l y' := by
    obtain ⟨n, x, x', hx, hx'⟩ := h.surj₂ y y'
    apply hz.cancel n
    rw [smul_add, w _ n _ hx, w _ n _ hx', ← map_add]
    apply w
    rw [smul_add, hx, hx', map_add]
  have smul (r : R) (y) : l (r • y) = r • l y := by
    obtain ⟨n, x, hx⟩ := h.surj y
    apply hz.cancel n
    rw [smul_comm _ r, w _ n _ hx, ← map_smul]
    apply w
    rw [smul_comm, hx, map_smul]
  refine ⟨⟨⟨l, add⟩, smul⟩, fun x => ?_⟩
  change l (f x) = _
  simpa using w (f x) 0 x (by simp)

def lift (h : Localizes p f) (hz : Inverts p Z) (g : X →ₗ[R] Z) : Y →ₗ[R] Z :=
  (h.exists_lift hz g).choose

@[simp] lemma lift_apply (h : Localizes p f) (hz : Inverts p Z) (g : X →ₗ[R] Z) (x : X) :
    h.lift hz g (f x) = g x :=
  (h.exists_lift hz g).choose_spec x

def equiv (h : Localizes p f) {g : X →ₗ[R] Z} (hg : Localizes p g) : Y ≃ₗ[R] Z :=
  LinearEquiv.ofLinearMap (h.lift hg.inverts g) (hg.lift h.inverts f)
    (hg.ext hg.inverts (by simp))
    (h.ext h.inverts (by simp))

@[simp] lemma equiv_apply (h : Localizes p f) {g : X →ₗ[R] Z} (hg : Localizes p g) (x : X) :
    h.equiv hg (f x) = g x :=
  h.lift_apply hg.inverts ..

@[simp] lemma equiv_symm_apply (h : Localizes p f) {g : X →ₗ[R] Z} (hg : Localizes p g) (x : X) :
    (h.equiv hg).symm (g x) = f x :=
  hg.lift_apply h.inverts ..

lemma comp (h : Localizes p f) (e : Y ≃ₗ[R] Z) :
    Localizes p (e.toLinearMap.comp f) where
  inverts := by
    refine ⟨fun z z' ez => e.symm.injective (h.inverts.injective ?_), fun z => ?_⟩
    · simpa only [map_nsmul] using congrArg e.symm ez
    · obtain ⟨y, hy⟩ := h.inverts.surjective (e.symm z)
      exact ⟨e y, by simpa only [map_nsmul, e.apply_symm_apply] using congrArg e hy⟩
  surj z := by
    obtain ⟨n, x, hx⟩ := h.surj (e.symm z)
    refine ⟨n, x, ?_⟩
    change _ = e (f x)
    rw [← hx, map_nsmul, e.apply_symm_apply]
  ker x hx := h.ker x (e.injective (by rw [map_zero]; exact hx))

end Localizes

variable (R p X) in
open Module.DirectLimit in
theorem exists_localization :
    ∃ (L : Type) (_ : AddCommGroup L) (_ : Module R L) (f : X →ₗ[R] L), Localizes p f := by
  let a (m n : ℕ) (_ : m ≤ n) : X →ₗ[R] X :=
    DistribSMul.toLinearMap R X (p ^ (n - m))
  have : DirectedSystem (fun _ : ℕ => X) (fun _ _ h => a _ _ h) := by
    constructor
    · intro i x
      change p ^ (i - i) • x = x
      simp
    · intro k j i hij hjk x
      change p ^ (k - j) • p ^ (j - i) • x = p ^ (k - i) • x
      rw [← mul_smul, ← pow_add, show (k - j) + (j - i) = k - i by omega]
  let f := of R ℕ (fun _ => X) a
  have compat {m n : ℕ} (h : m ≤ n) (x : X) :
      f n (p ^ (n - m) • x) = f m x :=
    of_f (f := a) (hij := h)
  refine ⟨_, inferInstance, inferInstance, f 0, ⟨?_, ?_, ?_⟩⟩
  · constructor
    · intro y z e
      obtain ⟨i, x, x', rfl, rfl⟩ := exists_of₂ y z
      change p • f i x = p • f i x' at e
      rw [← map_nsmul, ← map_nsmul] at e
      obtain ⟨j, hij, hj⟩ := exists_eq_of_of_eq e
      change p ^ (j - i) • p • x = p ^ (j - i) • p • x' at hj
      change f i x = f i x'
      have h : i ≤ j+1 := by omega
      rw [← compat h, ← compat h x', show j+1-i = j-i+1 by omega, pow_succ,
          mul_smul, mul_smul, hj]
    · intro y
      obtain ⟨i, x, rfl⟩ := exists_of y
      refine ⟨f (i+1) x, ?_⟩
      change p • f (i+1) x = f i x
      simpa using compat (Nat.le_succ i) x
  · intro y
    obtain ⟨i, x, rfl⟩ := exists_of y
    refine ⟨i, x, ?_⟩
    change p ^ i • f i x = _
    rw [← map_nsmul]
    simpa using compat (Nat.zero_le i) x
  · intro x h
    obtain ⟨i, _, hi⟩ := of.zero_exact h
    exact ⟨_, hi⟩

namespace Inverts

omit [Module R X] [Module R Y]

lemma of_equiv (h : Inverts p X) (e : X ≃+ Y) : Inverts p Y := by
  refine ⟨fun _ _ he => e.symm.injective (h.injective ?_), fun y => ?_⟩
  · simpa only [map_nsmul] using congrArg e.symm he
  · obtain ⟨x, hx⟩ := h.surjective (e.symm y)
    exact ⟨e x, by simpa only [map_nsmul, e.apply_symm_apply] using congrArg e hx⟩

lemma prod (h₁ : Inverts p X) (h₂ : Inverts p Y) : Inverts p (X × Y) :=
  h₁.prodMap h₂

lemma pi {ι : Type} {A : ι → Type} [∀ i, AddCommGroup (A i)] (h : ∀ i, Inverts p (A i)) :
    Inverts p (∀ i, A i) := by
  constructor
  · exact fun _ _ e => funext fun i => (h i).injective (congrFun e i)
  · intro a
    choose b hb using fun i => (h i).surjective (a i)
    exact ⟨b, funext hb⟩

end Inverts

namespace Localizes

lemma id (hx : Inverts p X) : Localizes p (LinearMap.id : X →ₗ[R] X) where
  inverts := hx
  surj x := ⟨0, x, by simp⟩
  ker x h := ⟨0, by simpa using h⟩

omit [Module R X] in
lemma _root_.OAI.NumberTheory.Langlands.BlochKato.TP.nkill_of_le {m n : ℕ} {x : X}
    (h : p ^ m • x = 0) (le : m ≤ n) : p ^ n • x = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [add_comm, pow_add, mul_smul, h, smul_zero]

lemma prodMap {f : X →ₗ[R] Y} {g : Z →ₗ[R] U} (h₁ : Localizes p f) (h₂ : Localizes p g) :
    Localizes p (f.prodMap g) where
  inverts := h₁.inverts.prod h₂.inverts
  surj y := by
    obtain ⟨m, _, h⟩ := h₁.surj y.1
    obtain ⟨n, _, h'⟩ := h₂.surj y.2
    obtain ⟨x, hx⟩ := surj_of_le p h (le_max_left m n)
    obtain ⟨x', hx'⟩ := surj_of_le p h' (le_max_right m n)
    exact ⟨max m n, (x, x'), Prod.ext hx hx'⟩
  ker x e := by
    obtain ⟨m, h⟩ := h₁.ker x.1 (congrArg Prod.fst e)
    obtain ⟨n, h'⟩ := h₂.ker x.2 (congrArg Prod.snd e)
    exact ⟨max m n, Prod.ext (nkill_of_le h (le_max_left m n)) (nkill_of_le h' (le_max_right m n))⟩

variable {ι : Type} [Finite ι] {A B : ι → Type}
  [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)]
  [∀ i, Module R (A i)] [∀ i, Module R (B i)]

lemma piMap {f : ∀ i, A i →ₗ[R] B i} (h : ∀ i, Localizes p (f i)) :
    Localizes p (LinearMap.piMap f) where
  inverts := Inverts.pi fun i => (h i).inverts
  surj y := by
    let := Fintype.ofFinite ι
    choose n _ hx using fun i => (h i).surj (y i)
    choose x hx' using fun i => surj_of_le p (hx i) (Finset.le_sup (f := n) (Finset.mem_univ i))
    exact ⟨_, x, funext hx'⟩
  ker x e := by
    let := Fintype.ofFinite ι
    choose n hn using fun i => (h i).ker (x i) (congrFun e i)
    exact ⟨_, funext fun i => nkill_of_le (hn i) (Finset.le_sup (f := n) (Finset.mem_univ i))⟩

lemma exists_frac_pi {f : ∀ i, A i →ₗ[R] B i} (h : ∀ i, Localizes p (f i))
    (y : ∀ i, B i) : ∃ (n : ℕ) (x : ∀ i, A i), ∀ i, y i = (h i).frac n (x i) := by
  obtain ⟨n, x, e⟩ := (piMap h).surj y
  exact ⟨n, x, fun i => ((h i).eq_frac_iff ..).mpr (congrFun e i)⟩

end Localizes

namespace Ob

variable (A : Ob R)

lemma exists_loc (p : ℕ) : ∃ (B : Ob R) (g : A →ₗ[R] B), Localizes p g := by
  obtain ⟨L, _, _, g, hg⟩ := exists_localization R p A
  exact ⟨.of R L, g, hg⟩

/-- Localization inverting `p`, chosen using its universal property. -/
def loc (p : ℕ) : Ob R := (A.exists_loc p).choose

def inc (p : ℕ) : A →ₗ[R] A.loc p :=
  (A.exists_loc p).choose_spec.choose

lemma localizes (p : ℕ) : Localizes p (A.inc p) :=
  (A.exists_loc p).choose_spec.choose_spec

lemma inverts_loc (p : ℕ) : Inverts p (A.loc p) := (A.localizes p).inverts

def frac (p n : ℕ) : A →ₗ[R] A.loc p := (A.localizes p).frac n

@[simp] lemma smul_frac (p n : ℕ) (x : A) : p ^ n • A.frac p n x = A.inc p x :=
  (A.localizes p).smul_frac n x

lemma eq_frac_iff (y : A.loc p) (n : ℕ) (x : A) :
    y = A.frac p n x ↔ p ^ n • y = A.inc p x :=
  (A.localizes p).eq_frac_iff ..

lemma exists_frac (y : A.loc p) : ∃ n x, y = A.frac p n x :=
  (A.localizes p).exists_frac y

lemma exists_frac₂ (y y' : A.loc p) :
    ∃ n x x', y = A.frac p n x ∧ y' = A.frac p n x' :=
  (A.localizes p).exists_frac₂ ..

@[simp] lemma frac_zero (p : ℕ) : A.frac p 0 = A.inc p := by
  apply LinearMap.ext
  intro x
  symm
  rw [eq_frac_iff]
  simp

@[simp] lemma frac_smul (p n : ℕ) (x : A) :
    A.frac p n (p ^ n • x) = A.inc p x := by rw [map_nsmul, smul_frac]

lemma frac_add_smul (p n m : ℕ) (x : A) :
    A.frac p (n+m) (p ^ m • x) = A.frac p n x := by
  symm
  rw [eq_frac_iff, add_comm, pow_add, mul_smul, smul_frac, map_nsmul]

lemma inc_eq_iff (p : ℕ) (x y : A) :
    A.inc p x = A.inc p y ↔ ∃ n : ℕ, p ^ n • x = p ^ n • y :=
  (A.localizes p).eq_iff ..

lemma inc_eq_zero_iff (p : ℕ) (x : A) :
    A.inc p x = 0 ↔ ∃ n : ℕ, p ^ n • x = 0 :=
  (A.localizes p).eq_zero_iff ..

lemma frac_eq_zero_iff (p n : ℕ) (x : A) :
    A.frac p n x = 0 ↔ ∃ m : ℕ, p ^ m • x = 0 := by
  rw [eq_comm, eq_frac_iff, smul_zero, eq_comm, inc_eq_zero_iff]

variable {A} {B C : Ob R}

/-- Localization of a linear map. If its source and target are not already in
`Ob`, supply parameters `(A := .of _ _) (B := .of _ _)`. -/
def Lmap (p : ℕ) (f : A →ₗ[R] B) : A.loc p →ₗ[R] B.loc p :=
  (A.localizes p).lift (B.inverts_loc p) ((B.inc p).comp f)

lemma Lext {f g : A.loc p →ₗ[R] B.loc p} (w : ∀ x, f (A.inc p x) = g (A.inc p x)) : f = g :=
  (A.localizes p).ext (B.inverts_loc p) w

variable (p)

@[simp] lemma Lmap_inc (f : A →ₗ[R] B) (x : A) :
    Lmap p f (A.inc p x) = B.inc p (f x) :=
  (A.localizes p).lift_apply _ _ _

@[simp] lemma Lmap_frac (f : A →ₗ[R] B) (n : ℕ) (x : A) :
    Lmap p f (A.frac p n x) = B.frac p n (f x) := by
  rw [eq_frac_iff, ← map_nsmul, smul_frac, Lmap_inc]

@[simp] lemma Lmap_id : Lmap p (LinearMap.id : A →ₗ[R] A) = .id := Lext (by simp)

lemma Lmap_comp (g : B →ₗ[R] C) (f : A →ₗ[R] B) :
    Lmap p (g.comp f) = (Lmap p g).comp (Lmap p f) := Lext (by simp)

@[simp] lemma Lmap_zero : Lmap p (0 : A →ₗ[R] B) = 0 := Lext (by simp)

lemma Lmap_add (f g : A →ₗ[R] B) : Lmap p (f+g) = Lmap p f + Lmap p g := Lext (by simp)

lemma Lmap_sub (f g : A →ₗ[R] B) : Lmap p (f-g) = Lmap p f - Lmap p g := Lext (by simp)

lemma Lmap_nsmul (n : ℕ) (f : A →ₗ[R] B) : Lmap p (n • f) = n • Lmap p f := Lext (by simp)

def Lequiv (e : A ≃ₗ[R] B) : A.loc p ≃ₗ[R] B.loc p :=
  LinearEquiv.ofLinearMap (Lmap p e) (Lmap p e.symm)
    (Lext <| by simp) (Lext <| by simp)

@[simp] lemma Lequiv_apply (e : A ≃ₗ[R] B) (x : A.loc p) :
    Lequiv p e x = Lmap p e.toLinearMap x := rfl

@[simp] lemma Lequiv_symm (e : A ≃ₗ[R] B) : (Lequiv p e).symm = Lequiv p e.symm := rfl

lemma ker_Lmap {f : A →ₗ[R] B} (y : A.loc p) (hy : Lmap p f y = 0) :
    ∃ n x, y = A.frac p n x ∧ f x = 0 := by
  obtain ⟨n, x, rfl⟩ := A.exists_frac y
  rw [Lmap_frac, frac_eq_zero_iff] at hy
  obtain ⟨m, hm⟩ := hy
  exact ⟨n+m, p ^ m • x, (frac_add_smul ..).symm, by rw [map_nsmul, hm]⟩

lemma Lmap_injective {f : A →ₗ[R] B} (hf : Injective f) : Injective (Lmap p f) := by
  refine (injective_iff_map_eq_zero _).mpr fun y hy => ?_
  obtain ⟨n, x, rfl, hx⟩ := ker_Lmap p y hy
  rw [show x = 0 from hf (by rwa [map_zero]), map_zero]

lemma Lmap_surjective {f : A →ₗ[R] B} (hf : Surjective f) : Surjective (Lmap p f) := by
  intro y
  obtain ⟨n, z, rfl⟩ := B.exists_frac y
  obtain ⟨x, rfl⟩ := hf z
  exact ⟨_, Lmap_frac ..⟩

lemma Lmap_exact {f : A →ₗ[R] B} {g : B →ₗ[R] C} (h : Exact f g) :
    Exact (Lmap p f) (Lmap p g) := by
  intro y
  constructor
  · intro hy
    obtain ⟨n, z, rfl, hz⟩ := ker_Lmap p y hy
    obtain ⟨x, rfl⟩ := (h z).mp hz
    exact ⟨_, Lmap_frac ..⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨n, a, rfl⟩ := A.exists_frac x
    rw [Lmap_frac, Lmap_frac, h.apply_apply_eq_zero, map_zero]

lemma Lmap_SES {f : A →ₗ[R] B} {g : B →ₗ[R] C} (h : SES f g) :
    SES (Lmap p f) (Lmap p g) :=
  ⟨Lmap_injective p h.inj, Lmap_exact p h.ex, Lmap_surjective p h.surj⟩

variable (A B)

def Lprod : (A.prod B).loc p ≃ₗ[R] A.loc p × B.loc p :=
  ((A.prod B).localizes p).equiv ((A.localizes p).prodMap (B.localizes p))

@[simp] lemma Lprod_inc (x : A.prod B) :
    Lprod p A B ((A.prod B).inc p x) = (A.inc p x.1, B.inc p x.2) :=
  Localizes.equiv_apply ((A.prod B).localizes p) ((A.localizes p).prodMap (B.localizes p)) x

@[simp] lemma Lprod_frac (n : ℕ) (x : A.prod B) :
    Lprod p A B ((A.prod B).frac p n x) = (A.frac p n x.1, B.frac p n x.2) := by
  apply ((A.inverts_loc p).prod (B.inverts_loc p)).cancel n
  rw [← map_nsmul, smul_frac, Lprod_inc, Prod.smul_mk, smul_frac, smul_frac]

variable {ι : Type} [Finite ι] (D : ι → Ob R)

def Lpi : (pi D).loc p ≃ₗ[R] (∀ i, (D i).loc p) :=
  ((pi D).localizes p).equiv (Localizes.piMap fun i => (D i).localizes p)

@[simp] lemma Lpi_inc (x : pi D) :
    Lpi p D ((pi D).inc p x) = fun i => (D i).inc p (x i) :=
  Localizes.equiv_apply ((pi D).localizes p) (Localizes.piMap fun i => (D i).localizes p) x

@[simp] lemma Lpi_frac (n : ℕ) (x : pi D) :
    Lpi p D ((pi D).frac p n x) = fun i => (D i).frac p n (x i) := by
  apply (Inverts.pi fun i => (D i).inverts_loc p).cancel n
  rw [← map_nsmul, smul_frac, Lpi_inc]
  ext i; simp

lemma exists_frac_pi (x : ∀ i, (D i).loc p) :
    ∃ (n : ℕ) (a : ∀ i, D i), ∀ i, x i = (D i).frac p n (a i) :=
  Localizes.exists_frac_pi (fun i => (D i).localizes p) x

end Ob
end
end OAI.NumberTheory.Langlands.BlochKato.TP
