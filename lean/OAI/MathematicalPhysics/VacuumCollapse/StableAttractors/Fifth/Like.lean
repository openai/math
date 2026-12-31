module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochCarrier
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHSum
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcNeglExtras

/-!
# Equality in powers

Small convenience API for negligible equivalence at the carrier
scale K (`x ≈ₖ y` or `Like x y`).

Does not assume moderate inputs.
Notation/`calc`: `open scoped Fifth.Like`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth

set_option autoImplicit false

open Ep

/-- Equality up to negligible. -/
def Like {E : Type*} [SeminormedAddCommGroup E] (x y : ℋ E) := K.Negl (x - y)

namespace Like

scoped infix:50 " ≈ₖ " => Like

variable {E : Type*} [SeminormedAddCommGroup E] {x x' y y' z : ℋ E}

theorem negl (h : x ≈ₖ y) : K.Negl (x - y) := h

theorem refl : x ≈ₖ x :=
  Scale.Negl.zero.congr (Ev.all (sub_self x).symm)

theorem symm (h : x ≈ₖ y) : y ≈ₖ x :=
  h.negl.neg.congr (Ev.all (neg_sub ..))

theorem trans (h : x ≈ₖ y) (h' : y ≈ₖ z) : x ≈ₖ z :=
  (h.negl.add h'.negl).congr (Ev.all (sub_add_sub_cancel ..))

scoped instance : Trans (@Like E _) Like Like := ⟨trans⟩

theorem cong (h : x ≈ₖ y) (h₁ : Ev (x = x')) (h₂ : Ev (y = y')) : x' ≈ₖ y' :=
  h.negl.congr ((h₁.and h₂).mono (fun e => congrArg₂ _ e.1 e.2))

theorem of_eq (h : Ev (x = y)) : x ≈ₖ y :=
  refl.cong (Ev.all rfl) h

theorem of_negl (hx : K.Negl x) (hy : K.Negl y) : x ≈ₖ y :=
  hx.sub hy

theorem zero (hx : K.Negl x) : x ≈ₖ 0 := .of_negl hx .zero

theorem bd {b : ℝ} (h : x ≈ₖ y) (hy : K.Bd b y) : K.Bd b x :=
  ((h.negl b).add hy).congr (Ev.all (sub_add_cancel ..))

theorem vanish (h : x ≈ₖ y) (hy : K.Negl y) : K.Negl x :=
  fun b => h.bd (hy b)

theorem add (h : x ≈ₖ x') (h' : y ≈ₖ y') : (x+y) ≈ₖ (x'+y') :=
  (h.negl.add h'.negl).congr (Ev.all (add_sub_add_comm ..).symm)

theorem sub (h : x ≈ₖ x') (h' : y ≈ₖ y') : (x-y) ≈ₖ (x'-y') :=
  (h.negl.sub h'.negl).congr (Ev.all (sub_sub_sub_comm ..))

theorem smul {A : Type*} [NormedRing A] [Module A E] [IsBoundedSMul A E] {a : ℋ A}
    (h : x ≈ₖ y) (ha : K.Modt a) : (a • x) ≈ₖ (a • y) :=
  ha.smul_negl_sub h.negl

theorem star [StarAddMonoid E] [NormedStarGroup E] (h : x ≈ₖ y) :
    star x ≈ₖ star y := by
  simp only [Like, ← star_sub]
  exact fun b => (h.negl b).mono_left (Ev.all (norm_star _).le)

variable {F : Type*} [SeminormedAddCommGroup F] {p q : ℋ (E × F)}

theorem prod {v w : ℋ F} (h : x ≈ₖ y) (h' : v ≈ₖ w) : (x, v) ≈ₖ (y, w) :=
  fun _ => (h.negl _).prodMk (h'.negl _)

theorem fst (h : p ≈ₖ q) : p.1 ≈ₖ q.1 :=
  fun _ => (h.negl _).fst

theorem snd (h : p ≈ₖ q) : p.2 ≈ₖ q.2 :=
  fun _ => (h.negl _).snd

variable {ι : Type*} {f g : ℋ (ι → E)}

theorem sum (s : Finset ι) (h : ∀ i ∈ s, f i ≈ₖ g i) :
    (∑ i ∈ s, f i) ≈ₖ (∑ i ∈ s, g i) := by
  simp only [Like, ← Finset.sum_sub_distrib]
  exact fun b => .sum s fun i hi => h i hi b

theorem hsum {s : ℋ (Finset ι)} (hs : K.Modt (Nat.cast (R := ℝ) s.card))
    (h : ∀ i : ℋ ι, Ev (i ∈ s) → (f i ≈ₖ g i)) :
    (∑ i ∈ s, f i) ≈ₖ (∑ i ∈ s, g i) := by
  simp only [Like, ← Finset.sum_sub_distrib]
  exact Scale.Negl.hsum hs h

theorem sum_univ [Fintype ι]
    (s : Finset ι) (h : ∀ i ∉ s, K.Negl (f i)) :
    (∑ i, f i) ≈ₖ ∑ i ∈ s, f i := by
  classical
  simp only [Like, ← Finset.sum_sdiff_eq_sub (Finset.subset_univ s)]
  exact fun b => .sum _ fun i hi => h i (Finset.mem_sdiff.mp hi).2 b

theorem isolate {T : ℋ (Finset ι)} (ht : K.Modt (T.card : ℋ ℝ))
    {s : ℋ ι} (hs : Ev (s ∈ T)) (f : ℋ (ι → E))
    (h : ∀ t : ℋ ι, Ev (t ∈ T) → Ev (s ≠ t) → K.Negl (f t)) :
    (∑ t ∈ T, f t) ≈ₖ f s :=
  Scale.Negl.isolated ht (fun t ht hne => h t ht (hne.mono Ne.symm))
    fun hn => (Ev.not_iff.mp hn hs).elim

end Like

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth
