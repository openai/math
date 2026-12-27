module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TwistDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cut

/-!
# Elementary twist operations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open SharedCat
open scoped Classical

variable {I P S : Type*} [AddCommGroup S] [PartialOrder S] [SeamFlip S]

namespace SeamTuple

variable (X Y : SeamTuple I S) (i j : I)

@[simp] theorem mk_apply (s : I → I → S) (d r) : (SeamTuple.mk s d r) i j = s i j := rfl
@[simp] theorem zero_apply : (0 : SeamTuple I S) i j = 0 := rfl
@[simp] theorem add_apply : (X + Y) i j = X i j + Y i j := rfl
@[simp] theorem neg_apply : (-X) i j = -X i j := rfl
@[simp] theorem sub_apply : (X - Y) i j = X i j - Y i j := rfl
@[simp] theorem nsmul_apply (n : ℕ) : (n • X) i j = n • X i j := rfl
@[simp] theorem zsmul_apply (n : ℤ) : (n • X) i j = n • X i j := rfl

theorem le_def : X ≤ Y ↔ ∀ a b, X a b ≤ Y a b := Iff.rfl

def eval : SeamTuple I S →+o S where
  toFun X := X i j
  monotone' := fun _ _ h => h i j
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem sum_apply {K : Type*} (s : Finset K) (x : K → SeamTuple I S) :
    (∑ a ∈ s, x a) i j = ∑ a ∈ s, x a i j := map_sum (eval i j) _ _

theorem pair_apply (s : S) (a b : I) [DecidableEq I] :
    pair i j s a b = if a = b then 0 else if a = i ∧ b = j then s
      else if b = i ∧ a = j then rev s else 0 := by
  unfold pair
  rw [mk_apply]
  split_ifs <;> rfl

@[simp] theorem pair_self (s : S) : pair i i s = 0 := by
  ext a b
  rw [pair_apply, zero_apply]
  split_ifs with h h₁ h₂
  · rfl
  · exact (h (h₁.1.trans h₁.2.symm)).elim
  · exact (h (h₂.2.trans h₂.1.symm)).elim
  · rfl

@[simp] theorem pair_rev (s : S) : pair i j (rev s) = pair j i s := by
  ext a b
  rw [pair_apply, pair_apply]
  by_cases h : a = b
  · simp [h]
  by_cases h₁ : a = i ∧ b = j
  · rcases h₁ with ⟨rfl,rfl⟩
    simp [h]
  by_cases h₂ : b = i ∧ a = j
  · rcases h₂ with ⟨rfl,rfl⟩
    simp [h]
  simp [h, h₁, h₂, mt And.symm h₁, mt And.symm h₂]

variable {i j}

@[simp] theorem pair_left (h : i ≠ j) (s : S) : pair i j s i j = s := by
  simp [pair_apply, h]

@[simp] theorem pair_right (h : i ≠ j) (s : S) : pair i j s j i = rev s := by
  rw [← symm, pair_left h]


theorem pair_outside (s : S) {a b : I} (h : ¬(a = i ∧ b = j)) (h' : ¬(a = j ∧ b = i)) :
    pair i j s a b = 0 := by simp [pair_apply, h, mt And.symm h']

variable (i j)

def pairHom : S →+o SeamTuple I S where
  toFun := pair i j
  map_zero' := by ext; simp [pair_apply]
  map_add' _ _ := by
    ext; rw [add_apply, pair_apply, pair_apply, pair_apply]
    split_ifs <;> simp
  monotone' := by
    intro s t h a b
    rw [pair_apply, pair_apply]
    split_ifs
    · exact le_rfl
    · exact h
    · exact rev.monotone' h
    · exact le_rfl


@[simp] theorem pairHom_apply (x : S) : pairHom i j x = pair i j x := rfl
@[simp] theorem pair_zero : pair i j (0 : S) = (0 : SeamTuple I S) := map_zero (pairHom i j)

@[simp] theorem pair_add (x y : S) :
    pair i j (x + y) = pair i j x + pair i j y :=
  map_add (pairHom i j) x y

@[simp] theorem pair_neg (x : S) :
    pair i j (-x) = -(pair i j x) :=
  map_neg (pairHom i j) x

@[simp] theorem pair_sub (x y : S) :
    pair i j (x - y) = pair i j x - pair i j y :=
  map_sub (pairHom i j) x y

@[simp] theorem pair_sum {K : Type*} (s : Finset K) (x : K → S) :
    pair i j (∑ a ∈ s, x a) = ∑ a ∈ s, pair i j (x a) :=
  map_sum (pairHom i j) _ _

theorem pair_mono : Monotone (pair i j : (S) → SeamTuple I S) :=
  (pairHom i j).monotone'

theorem pair_nonneg {x : S} (h : 0 ≤ x) : 0 ≤ pair i j x :=
  map_nonneg (pairHom i j) h

end SeamTuple


namespace Twist

variable [AddCommGroup P] [PartialOrder P]
variable (D E : Twist I P S) (i j : I)

omit [AddCommGroup P] [PartialOrder P] in
theorem le_def [AddCommGroup P] [PartialOrder P] (D E : Twist I P S) : D ≤ E ↔ (∀ i, D.pole i ≤ E.pole i) ∧
    ∀ i j, D.seam i j ≤ E.seam i j := Iff.rfl

def poleHom : Twist I P S →+o (I → P) where
  toFun := pole
  monotone' := fun _ _ h => h.1
  map_zero' := rfl
  map_add' _ _ := rfl

def seamHom : Twist I P S →+o SeamTuple I S where
  toFun := seam
  monotone' := fun _ _ h => h.2
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem poleHom_apply (x : Twist I P S) : poleHom x = pole x := rfl
omit [PartialOrder P] in
@[simp] theorem pole_zero [PartialOrder P] : pole (0 : Twist I P S) = (0 : I → P) := rfl

@[simp] theorem pole_add (x y : Twist I P S) :
    pole (x + y) = pole x + pole y :=
  map_add (poleHom) x y

@[simp] theorem pole_neg (x : Twist I P S) :
    pole (-x) = -(pole x) :=
  map_neg (poleHom) x

@[simp] theorem pole_sub (x y : Twist I P S) :
    pole (x - y) = pole x - pole y :=
  map_sub (poleHom) x y

@[simp] theorem pole_sum {K : Type*} (s : Finset K) (x : K → Twist I P S) :
    pole (∑ a ∈ s, x a) = ∑ a ∈ s, pole (x a) :=
  map_sum (poleHom) _ _

theorem pole_mono : Monotone (pole : (Twist I P S) → I → P) :=
  (poleHom).monotone'

theorem pole_nonneg {x : Twist I P S} (h : 0 ≤ x) : 0 ≤ pole x :=
  map_nonneg (poleHom) h


@[simp] theorem seamHom_apply (x : Twist I P S) : seamHom x = seam x := rfl
omit [PartialOrder P] in
@[simp] theorem seam_zero [PartialOrder P] : seam (0 : Twist I P S) = (0 : SeamTuple I S) := rfl

@[simp] theorem seam_add (x y : Twist I P S) :
    seam (x + y) = seam x + seam y :=
  map_add (seamHom) x y

@[simp] theorem seam_neg (x : Twist I P S) :
    seam (-x) = -(seam x) :=
  map_neg (seamHom) x

@[simp] theorem seam_sub (x y : Twist I P S) :
    seam (x - y) = seam x - seam y :=
  map_sub (seamHom) x y

@[simp] theorem seam_sum {K : Type*} (s : Finset K) (x : K → Twist I P S) :
    seam (∑ a ∈ s, x a) = ∑ a ∈ s, seam (x a) :=
  map_sum (seamHom) _ _

theorem seam_mono : Monotone (seam : (Twist I P S) → SeamTuple I S) :=
  (seamHom).monotone'

theorem seam_nonneg {x : Twist I P S} (h : 0 ≤ x) : 0 ≤ seam x :=
  map_nonneg (seamHom) h


def rectangleHom : (I → P) →+o Twist I P S where
  toFun := rectangle
  monotone' := fun _ _ h => ⟨h, le_rfl⟩
  map_zero' := rfl
  map_add' _ _ := Twist.ext rfl (add_zero _).symm

@[simp] theorem rectangleHom_apply (x : I → P) : rectangleHom (S := S) x = rectangle (S := S) x := rfl
@[simp] theorem rectangle_zero : rectangle (S := S) (0 : I → P) = (0 : Twist I P S) := map_zero (rectangleHom (S := S))

@[simp] theorem rectangle_add (x y : I → P) :
    rectangle (S := S) (x + y) = rectangle (S := S) x + rectangle (S := S) y :=
  map_add (rectangleHom (S := S)) x y

@[simp] theorem rectangle_neg (x : I → P) :
    rectangle (S := S) (-x) = -(rectangle (S := S) x) :=
  map_neg (rectangleHom (S := S)) x

@[simp] theorem rectangle_sub (x y : I → P) :
    rectangle (S := S) (x - y) = rectangle (S := S) x - rectangle (S := S) y :=
  map_sub (rectangleHom (S := S)) x y

@[simp] theorem rectangle_sum {K : Type*} (s : Finset K) (x : K → I → P) :
    rectangle (S := S) (∑ a ∈ s, x a) = ∑ a ∈ s, rectangle (S := S) (x a) :=
  map_sum (rectangleHom (S := S)) _ _

theorem rectangle_mono : Monotone (rectangle (S := S) : (I → P) → Twist I P S) :=
  (rectangleHom (S := S)).monotone'

theorem rectangle_nonneg {x : I → P} (h : 0 ≤ x) : 0 ≤ rectangle (S := S) x :=
  map_nonneg (rectangleHom (S := S)) h


omit [AddCommGroup P] [PartialOrder P] in
@[simp] theorem pole_rectangle [AddCommGroup P] [PartialOrder P] (p : I → P) :
    (rectangle (S := S) p).pole = p := rfl
omit [AddCommGroup P] [PartialOrder P] in
@[simp] theorem seam_rectangle [AddCommGroup P] [PartialOrder P] (p : I → P) :
    (rectangle (S := S) p).seam = 0 := rfl

theorem pole_unary_apply (p : P) [DecidableEq I] :
    (unary (S := S) i p).pole j = if j = i then p else 0 := by
  unfold unary
  rw [pole_rectangle]
  split_ifs <;> rfl

@[simp] theorem pole_unary_eq (p : P) : (unary (S := S) i p).pole i = p := by
  simp [pole_unary_apply]

@[simp] theorem pole_unary_ne (p : P) {j} (h : j ≠ i) :
    (unary (S := S) i p).pole j = 0 := by simp [pole_unary_apply, h]

omit [PartialOrder P] in
@[simp] theorem seam_unary [PartialOrder P] (i : I) (p : P) : (unary (S := S) i p).seam = 0 := rfl

def unaryHom : P →+o Twist I P S where
  toFun := unary i
  monotone' := by
    intro p q h
    refine ⟨fun j => ?_, le_rfl⟩
    by_cases hj : j = i <;> simp [hj, h]
  map_zero' := by ext <;> simp [pole_unary_apply]
  map_add' _ _ := by
    ext j
    · by_cases hj : j = i <;> simp [hj]
    · simp

@[simp] theorem unaryHom_apply (x : P) : unaryHom (S := S) i x = unary (S := S) i x := rfl
@[simp] theorem unary_zero : unary (S := S) i (0 : P) = (0 : Twist I P S) := map_zero (unaryHom (S := S) i)

@[simp] theorem unary_add (x y : P) :
    unary (S := S) i (x + y) = unary (S := S) i x + unary (S := S) i y :=
  map_add (unaryHom (S := S) i) x y

@[simp] theorem unary_neg (x : P) :
    unary (S := S) i (-x) = -(unary (S := S) i x) :=
  map_neg (unaryHom (S := S) i) x

@[simp] theorem unary_sub (x y : P) :
    unary (S := S) i (x - y) = unary (S := S) i x - unary (S := S) i y :=
  map_sub (unaryHom (S := S) i) x y

@[simp] theorem unary_sum {K : Type*} (s : Finset K) (x : K → P) :
    unary (S := S) i (∑ a ∈ s, x a) = ∑ a ∈ s, unary (S := S) i (x a) :=
  map_sum (unaryHom (S := S) i) _ _

theorem unary_mono : Monotone (unary (S := S) i : (P) → Twist I P S) :=
  (unaryHom (S := S) i).monotone'

theorem unary_nonneg {x : P} (h : 0 ≤ x) : 0 ≤ unary (S := S) i x :=
  map_nonneg (unaryHom (S := S) i) h

omit [PartialOrder P] in
@[simp] theorem pole_pair [PartialOrder P] (i j : I) (s : S) : (pair (P := P) i j s).pole = 0 := rfl
omit [PartialOrder P] in
@[simp] theorem seam_pair [PartialOrder P] (i j : I) (s : S) :
    (pair (P := P) i j s).seam = SeamTuple.pair i j s := rfl

def pairHom : S →+o Twist I P S where
  toFun := pair i j
  monotone' := fun _ _ h => ⟨le_rfl, SeamTuple.pair_mono i j h⟩
  map_zero' := Twist.ext rfl (SeamTuple.pair_zero _ _)
  map_add' _ _ := Twist.ext (add_zero _).symm (SeamTuple.pair_add _ _ _ _)

omit [PartialOrder P] in
@[simp] theorem pair_rev [PartialOrder P] (i j : I) (s : S) :
    pair (P := P) i j (rev s) = pair j i s :=
  Twist.ext rfl (SeamTuple.pair_rev _ _ _)

omit [PartialOrder P] in
@[simp] theorem pair_self [PartialOrder P] (i : I) (s : S) : pair (P := P) i i s = 0 :=
  Twist.ext rfl (SeamTuple.pair_self _ _)

@[simp] theorem pairHom_apply (x : S) : pairHom (P := P) i j x = pair (P := P) i j x := rfl
@[simp] theorem pair_zero : pair (P := P) i j (0 : S) = (0 : Twist I P S) := map_zero (pairHom (P := P) i j)

@[simp] theorem pair_add (x y : S) :
    pair (P := P) i j (x + y) = pair (P := P) i j x + pair (P := P) i j y :=
  map_add (pairHom (P := P) i j) x y

@[simp] theorem pair_neg (x : S) :
    pair (P := P) i j (-x) = -(pair (P := P) i j x) :=
  map_neg (pairHom (P := P) i j) x

@[simp] theorem pair_sub (x y : S) :
    pair (P := P) i j (x - y) = pair (P := P) i j x - pair (P := P) i j y :=
  map_sub (pairHom (P := P) i j) x y

@[simp] theorem pair_sum {K : Type*} (s : Finset K) (x : K → S) :
    pair (P := P) i j (∑ a ∈ s, x a) = ∑ a ∈ s, pair (P := P) i j (x a) :=
  map_sum (pairHom (P := P) i j) _ _

theorem pair_mono : Monotone (pair (P := P) i j : (S) → Twist I P S) :=
  (pairHom (P := P) i j).monotone'

theorem pair_nonneg {x : S} (h : 0 ≤ x) : 0 ≤ pair (P := P) i j x :=
  map_nonneg (pairHom (P := P) i j) h


omit [AddCommGroup P] [PartialOrder P] in
@[simp] theorem rectangle_le_rectangle [AddCommGroup P] [PartialOrder P] (p q : I → P) :
    rectangle (S := S) p ≤ rectangle q ↔ p ≤ q :=
  ⟨fun h => h.1, fun h => ⟨h,le_rfl⟩⟩

@[simp] theorem unary_le_unary (p q : P) :
    unary (S := S) i p ≤ unary i q ↔ p ≤ q :=
  ⟨fun h => by simpa using h.1 i, fun h => unary_mono i h⟩

@[simp] theorem pair_le_pair (h : i ≠ j) (s t : S) :
    pair (P := P) i j s ≤ pair i j t ↔ s ≤ t :=
  ⟨fun hh => by simpa [h] using hh.2 i j, fun h => pair_mono i j h⟩

end Twist

variable [AddCommGroup P] [PartialOrder P]

def unaryCut (i : I) (p : Cut P) : Cut (Twist I P S) :=
  ⟨Twist.unary i p, Twist.unary_nonneg i p.2⟩

def seamCut (i j : I) (s : Cut S) : Cut (Twist I P S) :=
  ⟨Twist.pair i j s, Twist.pair_nonneg i j s.2⟩

def revCut (s : Cut S) : Cut S :=
  ⟨rev s, map_nonneg _ s.2⟩

@[simp] theorem coe_unaryCut (i : I) (p : Cut P) :
    (unaryCut (S := S) i p : Twist I P S) = Twist.unary i p.val := rfl

@[simp] theorem coe_seamCut (i j : I) (s : Cut S) :
    (seamCut (P := P) i j s : Twist I P S) = Twist.pair i j s.val := rfl

@[simp] theorem coe_revCut (s : Cut S) : (revCut s : S) = rev s.val := rfl

@[simp] theorem seamCut_rev (i j : I) (s : Cut S) :
    seamCut (P := P) i j (revCut s) = seamCut j i s :=
  Subtype.ext (Twist.pair_rev _ _ _)

@[simp] theorem revCut_revCut (s : Cut S) :
    revCut (revCut s) = s := Subtype.ext (SeamFlip.rev_rev _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
