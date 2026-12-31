module

public import Mathlib.Algebra.Group.Hom.Instances
public import OAI.GroupTheory.Langlands.GC.Cx.Complex

/-!
# Pairings of nonnegative complexes
-/

public section

noncomputable section

namespace OAI.GroupTheory.Langlands.GC

section

variable {M N U : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup U]

/-- `(-1)^i` times the argument. -/
@[expose] def sign : ℕ → M →+ M
  | 0 => AddMonoidHom.id _
  | i+1 => -sign i

@[simp] theorem sign_zero (x : M) : sign 0 x = x := rfl

@[simp] theorem sign_succ (i : ℕ) (x : M) : sign (i+1) x = -sign i x := rfl

@[simp] theorem sign_sign (i : ℕ) (x : M) : sign i (sign i x) = x := by
  induction i with
  | zero => rfl
  | succ i ih => rw [sign_succ, sign_succ, map_neg, neg_neg, ih]

theorem map_sign (f : M →+ N) (i) (x) : f (sign i x) = sign i (f x) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [sign_succ, sign_succ, map_neg, ih]

/-- Bundle a biadditive map. -/
@[expose] def biadd (f : M → N → U)
    (hf : ∀ m m' n, f (m+m') n = f m n + f m' n)
    (hg : ∀ m n n', f m (n+n') = f m n + f m n') :
    M →+ N →+ U :=
  AddMonoidHom.mk' (fun m ↦ AddMonoidHom.mk' (f m) (hg m))
    fun m m' ↦ AddMonoidHom.ext fun n ↦ hf m m' n

@[simp] theorem biadd_apply (f : M → N → U) (hf hg m n) :
    biadd f hf hg m n = f m n := rfl

end

namespace Cx

variable {A B C : Cx} {i j k : ℕ}

theorem cls_sign (j) {x} (hx : C.d i x = 0) :
    C.cls (sign j x) = sign j (C.cls x) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [sign_succ, sign_succ, C.cls_neg, ih]
    rw [map_sign, hx, map_zero]

/-- Pairing of complexes. Degree witness avoids casts. -/
structure Pair (A B C : Cx) where
  mul : ∀ {i j k}, i+j=k → A.X i →+ B.X j →+ C.X k
  leibniz : ∀ {i j k} (h : i+j=k) x y, C.d k (mul h x y) =
    mul (i := i+1) (j := j) (k := k+1) (by omega) (A.d i x) y +
      sign i (mul (i := i) (j := j+1) (k := k+1) (by omega) x (B.d j y))

namespace Pair

variable (p : Pair A B C) (h : i+j=k)

theorem cycle {x y} (hx : A.d i x = 0) (hy : B.d j y = 0) :
    C.d _ (p.mul h x y) = 0 := by
  rw [leibniz, hx, hy, AddMonoidHom.map_one₂, map_zero, map_zero, add_zero]

theorem left {x y} (hx : x ∈ A.boundaries i) (hy : B.d j y = 0) :
    C.cls (p.mul h x y) = 0 := by
  cases i with
  | zero =>
    rw [(A.mem_boundaries_zero x).mp hx, AddMonoidHom.map_one₂, cls_zero]

  | succ i =>
    obtain ⟨x,rfl⟩ := hx
    obtain rfl : k = i+j+1 := by omega
    have t := p.leibniz (show i+j=i+j from rfl) x y
    rw [hy, map_zero, map_zero, add_zero] at t
    rw [← t, cls_d]

theorem right {x y} (hx : A.d i x = 0) (hy : y ∈ B.boundaries j) :
    C.cls (p.mul h x y) = 0 := by
  cases j with
  | zero =>
    rw [(B.mem_boundaries_zero y).mp hy, map_zero, cls_zero]
  | succ j =>
    obtain ⟨y,rfl⟩ := hy
    subst k
    have t := congrArg (fun z ↦ sign i z) (p.leibniz (show i+j=i+j from rfl) x y)
    rw [hx, AddMonoidHom.map_one₂, zero_add, sign_sign, ← map_sign] at t
    rw [← t, cls_d]

private theorem exists_mul :
    ∃ φ : A.H i →+ B.H j →+ C.H k,
      ∀ x y, A.d i x = 0 → B.d j y = 0 →
        φ (A.cls x) (B.cls y) = C.cls (p.mul h x y) := by
  have hex (x : A.cycles i) :
      ∃ ψ : B.H j →+ C.H k, ∀ y, B.d j y = 0 → ψ (B.cls y) = C.cls (p.mul h x y) := by
    let f (y) := C.cls (p.mul h x y)
    have ha : ∀ y z, B.d j y = 0 → B.d j z = 0 → f (y+z) = f y + f z := by
      intro y z hy hz
      unfold f
      rw [map_add, C.cls_add (p.cycle h x.2 hy) (p.cycle h x.2 hz)]

    exact ⟨mkLift f ha (fun _ hy ↦ p.right h x.2 hy), fun _ hy ↦ mkLift_cls _ _ _ hy⟩
  choose ψ hψ using hex
  have ha : ∀ x y, ψ (x+y) = ψ x + ψ y := by
    intro x y
    ext z
    obtain ⟨z,hz,rfl⟩ := B.exists_cls z
    rw [hψ _ _ hz, AddMonoidHom.add_apply, hψ _ _ hz, hψ _ _ hz, AddSubgroup.coe_add,
      AddMonoidHom.map_mul₂,
      C.cls_add (p.cycle h x.2 hz) (p.cycle h y.2 hz)]
  let f := AddMonoidHom.mk' ψ ha
  have hb : ∀ x, x.1 ∈ A.boundaries i → f x = 0 := by
    intro x hx
    ext y
    change ψ x y = 0
    obtain ⟨y,hy,rfl⟩ := B.exists_cls y
    rw [hψ _ _ hy, p.left h hx hy]
  refine ⟨lift f hb, fun x y hx hy ↦ ?_⟩
  rw [lift_cls _ _ hx]
  exact hψ _ _ hy

/-- Induced pairing on cohomology. -/
def cup : A.H i →+ B.H j →+ C.H k :=
  (exists_mul p h).choose

theorem cup_cls {x y} (hx : A.d i x = 0) (hy : B.d j y = 0) :
    p.cup h (A.cls x) (B.cls y) = C.cls (p.mul h x y) :=
  (exists_mul p h).choose_spec x y hx hy

end Pair

end Cx
end OAI.GroupTheory.Langlands.GC
