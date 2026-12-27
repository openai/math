module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Net.NetCup

/-!
# Nullhomotopies of homogeneous tuple operations

A uniform acyclic-models argument on fibers gives the prism and cup commutativity
homotopies we need. For a δ-compatible operation D in nonnegative simplex-cochain
degrees, killing constants, the homotopy is defined recursively:

    H(a)(v) = [D(s a) - δ H(s a)](v)

using contraction s by prepending a vertex, allowed to depend on v. Thus
H(δ a) = D(a) - δ H(a) since sδa differs from a by δ of a lower term,
already handled by induction.

In particular one can use the first vertex of v (mapped back to the source
fiber); this preserves naturality in relations between fibers, allowing
control both on path components and under the arithmetic action.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Simplex

open Plate

/-- Cochains on length n. -/
abbrev Strand (A X : Type) (n : ℕ) := (Fin n → X) → A

/-- Degree j operation commuting with δ without sign, killing constants. -/
structure Thread (A X Y : Type) [CommRing A] (j : ℕ) where
  D (n : ℕ) : Strand A X (n+1) →+ Strand A Y (j+n+1)
  dD {n} (a) : δ (D n a) = D (n+1) (δ a)
  low (c) : D 0 (fun _ => c) = 0
  foot : Y → X

variable {A X X' Y Y' : Type} [CommRing A] {j n : ℕ}

def addHead (x : X) (a : Strand A X (n+1)) : Strand A X n :=
  fun v => a (Fin.cons x v)

lemma addHead_delta (x : X) (a : Strand A X (n+1)) :
    addHead x (δ a) = a - δ (addHead x a) :=
  funext (δ_cons a x)


namespace Thread

variable (T : Thread A X Y j)

/-- In cochain degree n, the homotopy to length j+n (zero at n=0). -/
def H : (n : ℕ) → Strand A X (n+1) → Strand A Y (j+n)
| 0, _ => 0
| n+1, a => fun v =>
    let b := addHead (T.foot (v 0)) a
    T.D n b v - δ (H n b) v

lemma H_zero (n) : T.H n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext v
    rw [H]
    change T.D n 0 v - δ (T.H n 0) v = _
    rw [map_zero,ih,δ_zero]
    exact sub_zero _

lemma H_sub (n) (a b) : T.H n (a-b) = T.H n a - T.H n b := by
  induction n with
  | zero => simp [H]
  | succ n ih =>
    funext v
    simp only [H, Pi.sub_apply]
    rw [show addHead (T.foot (v 0)) (a-b) =
      addHead (T.foot (v 0)) a - addHead (T.foot (v 0)) b from rfl,
      map_sub, ih, δ_sub]
    exact sub_sub_sub_comm ..

lemma H_delta (n) (a) : T.H (n+1) (δ a) = T.D n a - δ (T.H n a) := by
  induction n with
  | zero =>
    have low (b : Strand A X 0) : T.D 0 (δ b) = 0 :=
      (funext (δ_base b)).symm ▸ T.low _
    funext v
    simp only [H, addHead_delta, map_sub, low, sub_zero, δ_zero, Pi.zero_apply]
  | succ n ih =>
    funext v
    rw [H]
    dsimp only
    rw [addHead_delta,map_sub,H_sub,δ_sub,ih,δ_sub,δ_sq,sub_zero,T.dD]
    exact sub_sub_sub_cancel_right ..

lemma delta_H (n) (a) (ha : δ a = 0) : δ (T.H n a) = T.D n a := by
  symm
  rw [← sub_eq_zero,← T.H_delta,ha,T.H_zero]

lemma D_zero (a) (ha : δ a = 0) : T.D 0 a = 0 := by
  rw [← T.delta_H _ a ha,H,δ_zero]

end Thread

/-- Transforming on arrays of related vertices by a factor. -/
def Splice (R : X → X' → Prop) (c : A) (a : Strand A X n) (a' : Strand A X' n) :=
  ∀ ⦃v v'⦄, (∀ i, R (v i) (v' i)) → a' v' = c * a v

lemma Splice.delta {R : X → X' → Prop} {c : A} {a : Strand A X n} {a'}
    (h : Splice R c a a') : Splice R c (δ a) (δ a') := by
  intro v v' hv
  unfold δ
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [h (v := v ∘ i.succAbove) (v' := v' ∘ i.succAbove) (fun _ => hv _),mul_smul_comm]

lemma Splice.head {R : X → X' → Prop} {c : A} {a : Strand A X (n+1)} {a'}
    (h : Splice R c a a') {x x'} (r : R x x') :
    Splice R c (addHead x a) (addHead x' a') := by
  intro v v' hv
  apply h
  intro i; cases i using Fin.cases <;> simp [r,hv]

namespace Thread

lemma splice_H (T : Thread A X Y j) (T' : Thread A X' Y' j)
    {R : X → X' → Prop} {S : Y → Y' → Prop}
    {c c' : A} (hf : ∀ ⦃y y'⦄, S y y' → R (T.foot y) (T'.foot y'))
    (hD : ∀ n a a', Splice R c a a' → Splice S c' (T.D n a) (T'.D n a'))
    (n) {a a'} (h : Splice R c a a') :
    Splice S c' (T.H n a) (T'.H n a') := by
  induction n with
  | zero => intro v v' hv; exact (mul_zero _).symm
  | succ n ih =>
    intro v v' hv
    have hs := h.head (hf (hv 0))
    simp only [H]
    rw [hD n _ _ hs hv, (ih hs).delta hv, mul_sub]

def diff (f g : Y → X) {n m : ℕ} (e : n = m) : Strand A X n →+ Strand A Y m where
  toFun a v := a (f ∘ v ∘ Fin.cast e) - a (g ∘ v ∘ Fin.cast e)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp; abel

lemma delta_diff (f g : Y → X) {n m : ℕ} (e : n = m) (a : Strand A X n) :
    δ (diff f g e a) = diff f g (congrArg Nat.succ e) (δ a) := by
  subst m
  exact δ_sub (fun v => a (f ∘ v)) (fun v => a (g ∘ v))

/-- Difference of two pullbacks (gives prism). -/
def prism (f g : Y → X) : Thread A X Y 0 where
  D n := diff f g (by omega)
  dD := delta_diff f g _
  low _ := funext fun _ => sub_self _
  foot := f

structure Ties (T : Thread A X Y j) (T' : Thread A X' Y' j)
    (R : X → X' → Prop) (S : Y → Y' → Prop) (c c' : A) : Prop where
  foot ⦃y y'⦄ : S y y' → R (T.foot y) (T'.foot y')
  op (n : ℕ) (a a') : Splice R c a a' → Splice S c' (T.D n a) (T'.D n a')

lemma ties_prism {f g : Y → X} {f' g' : Y' → X'}
    {R : X → X' → Prop} {S : Y → Y' → Prop} {c : A}
    (hf : ∀ ⦃y y'⦄, S y y' → R (f y) (f' y'))
    (hg : ∀ ⦃y y'⦄, S y y' → R (g y) (g' y')) :
    Ties (prism f g) (prism f' g') R S c c := by
  refine ⟨hf,fun n a a' h v v' hv => ?_⟩
  dsimp [prism,diff]
  rw [mul_sub]
  exact congrArg₂ _ (h fun _ => hf (hv _)) (h fun _ => hg (hv _))

variable (b : Strand A X (j+1))

def skewOp (n : ℕ) : Strand A X (n+1) →+ Strand A X (j+n+1) where
  toFun a v := aw AddMonoidHom.mul a b (Nat.add_comm ..) v -
    ((-1:ℤ)^(n*j)) • aw AddMonoidHom.mul b a rfl v
  map_zero' := by ext; simp [aw]
  map_add' := by intros; ext; simp [aw,add_mul,mul_add]; abel

lemma δ_zsmul (a : Strand A X n) (c : ℤ) : δ (c • a) = c • δ a := by
  funext v
  simp only [Pi.smul_apply, δ, Finset.smul_sum]
  simp_rw [smul_comm _ c]

lemma delta_skewOp (hb : δ b = 0) (n) (a) :
    δ (skewOp b n a) = skewOp b (n+1) (δ a) := by
  change δ (aw AddMonoidHom.mul a b (Nat.add_comm ..) - ((-1:ℤ)^(n*j)) • aw AddMonoidHom.mul b a rfl) = _
  rw [δ_sub, δ_zsmul]
  funext v
  rw [Pi.sub_apply,δ_aw,Pi.smul_apply,δ_aw,hb]
  simp [aw, skewOp, Nat.succ_mul, pow_add, mul_assoc]

/-- Cup commutator with a cocycle (gives cup commutativity). -/
def skew (hb : δ b = 0) : Thread A X X j where
  D := skewOp b
  dD := delta_skewOp b hb _
  low c := by
    funext v
    dsimp [skewOp]
    rw [aw_zero_left,aw_zero_right]
    simp [mul_comm]
  foot := id


lemma ties_skew {b : Strand A X (j+1)} {b' : Strand A X' (j+1)} (hb : δ b = 0) (hb' : δ b' = 0)
    {R : X → X' → Prop} {c d : A} (h : Splice R d b b') :
    Ties (skew b hb) (skew b' hb') R R c (c*d) := by
  refine ⟨fun _ _ r => r,fun n a a' ha v v' hv => ?_⟩
  have sub {m} (j : Fin m → _) : ∀ i, R ((v ∘ j) i) ((v' ∘ j) i) := fun _ => hv _
  dsimp [skew,skewOp,aw]
  rw [ha (sub _),ha (sub _),h (sub _),h (sub _)]
  simp only [zsmul_eq_mul]
  ring

end Thread
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Simplex
