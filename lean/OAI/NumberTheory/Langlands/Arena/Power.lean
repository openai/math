module

public import OAI.NumberTheory.Langlands.Arena.Tensor

/-!
# Tensor powers and leg inclusions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

namespace Arena

variable (A : Arena)

/-- Projective tensor power. -/
abbrev pow : ℕ → Arena :=
  Nat.rec scalar (fun n B => Nat.rec A (fun _ _ => A.tensor B) n)

lemma pow_zero : A.pow 0 = scalar := rfl
lemma pow_one : A.pow 1 = A := rfl
lemma pow_succ (n) : A.pow (n+2) = A.tensor (A.pow (n+1)) := rfl

/-- The leg inclusions. -/
def leg : {n : ℕ} → Fin n → A.Hom (A.pow n)
  | 0 => Fin.elim0
  | 1 => fun _ => SHom.id A
  | _+2 => Fin.cases (left A _) (fun i => (right A _).comp (leg i))

lemma leg_single (i : Fin 1) : A.leg i = SHom.id A := rfl

lemma leg_zero (n) : A.leg (0 : Fin (n+2)) = left A _ := rfl

lemma leg_succ {n} (i : Fin (n+1)) :
    A.leg i.succ = (right A _).comp (A.leg i) := rfl

/-- Induction matching our power convention. -/
@[elab_as_elim]
def powRec {P : ℕ → Sort*} (zero : P 0) (one : P 1)
    (succ : ∀ n, P (n+1) → P (n+2)) : ∀ n, P n
  | 0 => zero
  | n+1 => Nat.rec one succ n

variable {A} {B C : Arena} {σ : ℂ →+* ℂ}

lemma height_pow (n) : (A.pow n).gr.height = n * A.gr.height := by
  induction n using powRec with
  | zero => rw [zero_mul]; rfl
  | one => rw [one_mul]; rfl
  | succ n ih => rw [pow_succ,height_tensor,ih]; ring

lemma pow_ext {n} {f g : SHom σ (A.pow n) B}
    (h : ∀ (i : Fin n) x, f (leg A i x) = g (leg A i x)) : f = g := by
  induction n using powRec with
  | zero => exact Subsingleton.elim (α := SHom σ scalar B) _ _
  | one => exact SHom.ext' (h 0)
  | succ n ih =>
    apply tensor_ext (h 0)
    have e : f.comp (right A _) = g.comp (right A _) :=
      ih fun i => h i.succ
    exact DFunLike.congr_fun e

variable [RingHomIsometric σ]

/-- Universal property of the tensor power. -/
def fromPow : {n : ℕ} → (Fin n → SHom σ A B) → SHom σ (A.pow n) B
  | 0, _ => B.ofScalar σ
  | 1, f => f 0
  | _+2, f => merge (f 0) (fromPow (fun i => f i.succ))

@[simp] lemma fromPow_leg {n} (f : Fin n → SHom σ A B) (i : Fin n) (x) :
    fromPow f (A.leg i x) = f i x := by
  induction n using powRec with
  | zero => exact Fin.elim0 i
  | one => obtain rfl : i = 0 := Subsingleton.elim _ _; rfl
  | succ n ih =>
    rw [fromPow]
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [leg_zero,merge_left]
    · rw [leg_succ, SHom.comp_apply,merge_right]; exact ih _ j

/-- A map on each leg. -/
def powMap {n} (f : Fin n → SHom σ A B) : SHom σ (A.pow n) (B.pow n) :=
  fromPow (fun i => (B.leg i).comp (f i))

@[simp] lemma powMap_leg {n} (f : Fin n → SHom σ A B) (i : Fin n) (x) :
    powMap f (A.leg i x) = B.leg i (f i x) := by simp [powMap]

lemma powMap_one (f : Fin 1 → SHom σ A B) : powMap f = f 0 :=
  SHom.ext' fun _ => rfl

lemma powMap_succ {n} (f : Fin (n+2) → SHom σ A B) :
    powMap f = tensMap (f 0) (powMap (fun i => f i.succ)) := by
  apply pow_ext
  intro i x
  rw [powMap_leg]
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [leg_zero,leg_zero,tensMap_left]
  · rw [leg_succ,leg_succ,SHom.comp_apply,SHom.comp_apply,tensMap_right,powMap_leg]


/-- Reindex legs (coalescences allowed). -/
def reindex (A : Arena) {m n} (f : Fin m → Fin n) : (A.pow m).Hom (A.pow n) :=
  fromPow (fun i => A.leg (f i))

@[simp] lemma reindex_leg {m n} (f : Fin m → Fin n) (i : Fin m) (x) :
    A.reindex f (A.leg i x) = A.leg (f i) x :=
  fromPow_leg ..

variable (A) (m n : ℕ)

/-- External product. -/
def join : ((A.pow m).tensor (A.pow n)).Hom (A.pow (m+n)) :=
  merge (A.reindex (m := m) (Fin.castAdd n)) (A.reindex (m := n) (Fin.natAdd m))

lemma join_box (x y) :
    A.join m n (box x y) =
      A.reindex (m := m) (Fin.castAdd n) x * A.reindex (m := n) (Fin.natAdd m) y :=
  merge_box ..

lemma join_left (x) :
    A.join m n (left _ _ x) = A.reindex (m := m) (Fin.castAdd n) x :=
  merge_left ..

lemma join_right (y) :
    A.join m n (right _ _ y) = A.reindex (m := n) (Fin.natAdd m) y :=
  merge_right ..

def apart : (A.pow (m+n)).Hom ((A.pow m).tensor (A.pow n)) :=
  fromPow (Fin.addCases (fun i => (left _ _).comp (A.leg i))
    (fun i => (right _ _).comp (A.leg i)))

lemma apart_leg_left (i : Fin m) (x) :
    A.apart m n (A.leg (i.castAdd n) x) = left _ _ (A.leg i x) := by simp [apart]

lemma apart_leg_right (i : Fin n) (x) :
    A.apart m n (A.leg (i.natAdd m) x) = right _ _ (A.leg i x) := by simp [apart]

lemma apart_left (x) :
    A.apart m n (A.reindex (m := m) (Fin.castAdd n) x) = left _ _ x := by
  have : (A.apart m n).comp (A.reindex (m := m) (Fin.castAdd n)) = left _ _ :=
    pow_ext fun i x => by simp [apart_leg_left]
  exact DFunLike.congr_fun this x

lemma apart_right (x) :
    A.apart m n (A.reindex (m := n) (Fin.natAdd m) x) = right _ _ x := by
  have : (A.apart m n).comp (A.reindex (m := n) (Fin.natAdd m)) = right _ _ :=
    pow_ext fun i x => by simp [apart_leg_right]
  exact DFunLike.congr_fun this x

@[simp] lemma apart_join (x) : A.apart m n (A.join m n x) = x := by
  have : (A.apart m n).comp (A.join m n) = SHom.id _ := by
    apply tensor_ext
    · simp [join_left,apart_left]
    · simp [join_right,apart_right]
  exact DFunLike.congr_fun this x

@[simp] lemma join_apart (x) : A.join m n (A.apart m n x) = x := by
  have : (A.join m n).comp (A.apart m n) = SHom.id _ := by
    apply pow_ext
    intro i x
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [apart_leg_left,join_left]
    · simp [apart_leg_right,join_right]
  exact DFunLike.congr_fun this x

def joinEquiv :
    (A.pow m).tensor (A.pow n) ≃L[ℂ] A.pow (m+n) :=
  ContinuousLinearEquiv.equivOfInverse'
    (A.join m n).L (A.apart m n).L
    (ContinuousLinearMap.ext (A.join_apart m n)) (ContinuousLinearMap.ext (A.apart_join m n))

@[simp] lemma joinEquiv_apply (x) : A.joinEquiv m n x = A.join m n x := rfl

@[simp] lemma joinEquiv_symm_apply (x) : (A.joinEquiv m n).symm x = A.apart m n x := rfl

/-- Dense subalgebra generated by the legs. -/
lemma leg_induction (P : A.pow n → Prop)
    (closed : IsClosed {x | P x})
    (one : P 1)
    (leg : ∀ (i : Fin n) x, P (A.leg i x))
    (add : ∀ x y, P x → P y → P (x+y))
    (smul : ∀ (c : ℂ) x, P x → P (c • x))
    (mul : ∀ x y, P x → P y → P (x*y)) (x) : P x := by
  induction n using powRec with
  | zero =>
    have h : (scalarEquiv x) • (1:A.pow 0) = x := scalar_smul _
    rw [← h]
    exact smul _ _ one
  | one => exact leg 0 x
  | succ n ih =>
    refine tensor_induction A (A.pow (n+1)) (P := P) x closed ?_ add
    intro x y
    rw [← left_right]
    apply mul _ _ (leg 0 x)
    refine ih (P ∘ right _ _) (closed.preimage (map_continuous _)) ?_
      (fun i => leg i.succ) ?_ ?_ ?_ y
    · simp [one]
    · simpa using fun x y => add _ _
    · simpa using fun c x => smul c _
    · simpa using fun x y => mul _ _

end Arena
end OAI.NumberTheory.Langlands
