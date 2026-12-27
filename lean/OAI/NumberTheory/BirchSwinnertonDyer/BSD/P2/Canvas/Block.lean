module
public import Mathlib.LinearAlgebra.Matrix.Rank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CanvasBox
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Canvas.Frame

/-!
# Block diagonal jet matrices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2


namespace Canvas

section

variable {I J K L S D : Type} [Field D]

open Classical in
/-- Repeat a matrix along a spectator type, in given coordinates. -/
def block (e : I ≃ K × S) (f : J ≃ L × S)
    (A : Matrix L K D) : Matrix J I D :=
  .of fun j i => if (e i).2 = (f j).2 then A (f j).1 (e i).1 else 0

variable (e : I ≃ K × S) (f : J ≃ L × S) (A : Matrix L K D)

theorem block_entry (j i) :
    block e f A j i = 0 ∨ block e f A j i = A (f j).1 (e i).1 := by
  rw [block, Matrix.of_apply]; split <;> simp

theorem map_block {D' : Type} [Field D'] {g : D → D'} (hg : g 0 = 0) :
    (block e f A).map g = block e f (A.map g) := by
  ext
  simp [block, apply_ite g, hg]

variable [Fintype I] [Fintype K]

theorem block_mulVec (x : I → D) (j : J) :
    (block e f A).mulVec x j =
      A.mulVec (fun k => x (e.symm (k,(f j).2))) (f j).1 := by
  classical
  let v (k : K) := e.symm (k,(f j).2)
  have hev (k) : e (v k) = (k,(f j).2) := e.apply_symm_apply _
  unfold Matrix.mulVec dotProduct
  refine (Fintype.sum_of_injective v ?_ _ _ ?_ ?_).symm

  · exact fun _ _ h => (Prod.mk.inj (e.symm.injective h)).1
  · intro i hi
    have : (e i).2 ≠ (f j).2 := fun h =>
      hi ⟨(e i).1, e.injective (by rw [hev, ← h])⟩
    dsimp only
    rw [block, Matrix.of_apply, _root_.ite_eq_right this, zero_mul]
  · intro k
    dsimp only
    rw [block, Matrix.of_apply, hev, _root_.ite_eq_left rfl]

theorem block_mulVec_zero (x : I → D) :
    (block e f A).mulVec x = 0 ↔
    ∀ s, A.mulVec (fun k => x (e.symm (k,s))) = 0 := by
  constructor
  · intro h s
    funext l
    have := congrFun h (f.symm (l,s))
    rwa [block_mulVec, f.apply_symm_apply] at this
  · intro h
    funext j; rw [block_mulVec, h]; rfl

theorem block_mul [Fintype L] [Fintype J] {X Y : Type}
    (g : X ≃ Y × S) (B : Matrix Y L D) :
    block f g B * block e f A = block e g (B * A) := by
  classical
  apply Matrix.ext_of_mulVec_single
  intro i
  funext j
  simp only [← Matrix.mulVec_mulVec, block_mulVec, Equiv.apply_symm_apply]

open Module in
theorem rank_block [Finite S] (e : I ≃ K × S) (f : J ≃ L × S) (A : Matrix L K D) :
    (block e f A).rank = Nat.card S * A.rank := by
  let R := (block e f A).mulVecLin.range
  let T := A.mulVecLin.range
  have h (x : R) (s : S) : (fun l => x.1 (f.symm (l,s))) ∈ T := by
    obtain ⟨y,hy⟩ := x.2
    refine ⟨fun k => y (e.symm (k,s)), ?_⟩
    funext l
    rw [← hy, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, block_mulVec,
      f.apply_symm_apply]
  let g : R →ₗ[D] (S → T) := {
    toFun := fun x s => ⟨_,h x s⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  have hi : Function.Injective g := by
    intro x y he
    apply Subtype.ext
    funext j
    obtain ⟨⟨l,s⟩,rfl⟩ := f.symm.surjective j
    exact congrFun (congrArg Subtype.val (congrFun he s)) l
  have hs : Function.Surjective g := by
    intro y
    choose x hx using fun s => (y s).2
    let z (i : I) := x (e i).2 (e i).1
    refine ⟨⟨_,z,rfl⟩, ?_⟩
    funext s
    apply Subtype.ext
    funext l
    change (block e f A).mulVec z (f.symm (l,s)) = (y s).1 l
    rw [block_mulVec, f.apply_symm_apply, ← hx]
    simp [z]
  change finrank D R = Nat.card S * finrank D T
  cases nonempty_fintype S
  rw [(LinearEquiv.ofBijective g ⟨hi,hs⟩).finrank_eq, finrank_pi_fintype]
  simp [Nat.card_eq_fintype_card]

end

variable {ι : Type} [DecidableEq ι]
  (P : ι → Pencil) (a : ι → ℚ) (i : ι) (b : (P i).Point) (n : ℕ)

/-- Consecutive Taylor rows beginning at u. -/
def strip (u m : ℕ) : Matrix (Fin m) ((P i).HMon (degrees P a n i)) Qbar :=
  .of fun j k => PowerSeries.coeff (u+j) ((P i).term b k.1)

omit [DecidableEq ι] in
theorem strip_zero (m) : strip P a i b n 0 m = (P i).taylor b (degrees P a n i) m := by
  ext j k; rw [strip, Matrix.of_apply, zero_add]; rfl

/-- Block diagonal Taylor rows. -/
def matrix (u m : ℕ) : Matrix (Window P a i n m) (Box P a n) Qbar :=
  block (split P a i n) (Equiv.refl _) (strip P a i b n u m)

theorem matrix_entry (u m : ℕ) (j k) :
    matrix P a i b n u m j k = 0 ∨
      matrix P a i b n u m j k =
        PowerSeries.coeff (u+j.1) ((P i).term b (k i).1) :=
  block_entry ..

theorem split_update (m k) :
    (split P a i n).symm (k, ((split P a i n) m).2) = Function.update m i k := by
  apply (split P a i n).injective
  rw [Equiv.apply_symm_apply]
  exact Prod.ext (Function.update_self i k m).symm
    (funext fun j => by
      change m j = Function.update m i k j
      rw [Function.update_of_ne j.2])

variable [Fintype ι]

theorem matrix_mulVec_zero (u m : ℕ) (z : Box P a n → Qbar) :
    (matrix P a i b n u m).mulVec z = 0 ↔
    ∀ y, (strip P a i b n u m).mulVec (fun k => z (Function.update y i k)) = 0 := by
  simp_rw [matrix, block_mulVec_zero, ← split_update]
  refine ⟨fun h y => h _, fun h s => ?_⟩
  let k : (P i).HMon (degrees P a n i) := Classical.ofNonempty
  simpa only [Equiv.apply_symm_apply] using h ((split P a i n).symm (k,s))

theorem vanish_matrix (m z) :
    Vanish P (degrees P a n) i b m z ↔
      (matrix P a i b n 0 m).mulVec z = 0 := by
  rw [matrix_mulVec_zero, strip_zero, vanish_iff]

/-- Vanishing to two depths via the intervening strip. -/
theorem vanish_extend {u v z}
    (h : Vanish P (degrees P a n) i b u z)
    (hs : (matrix P a i b n u (v-u)).mulVec z = 0) :
    Vanish P (degrees P a n) i b v z := by
  rw [matrix_mulVec_zero] at hs
  rw [vanish_iff] at h ⊢
  intro y
  funext j
  by_cases hj : j.val < u
  · exact congrFun (h y) ⟨_,hj⟩
  let k : Fin (v-u) := ⟨j.val-u, by omega⟩
  have he : u + k = j.val := Nat.add_sub_of_le (le_of_not_gt hj)
  have he' : (P i).taylor b (degrees P a n i) v j = strip P a i b n u (v-u) k := by
    funext x; rw [Pencil.taylor, strip, Matrix.of_apply, Matrix.of_apply, he]
  rw [Matrix.mulVec, he']
  exact congrFun (hs y) k

variable {P} {d : ι → ℕ} {i} {b} {r : ℕ} {z z' : Frame P d → Qbar}

omit [Fintype ι] [DecidableEq ι] in
theorem Vanish.mono (h : Vanish P d i b r z) {s} (hs : s ≤ r) :
    Vanish P d i b s z := by
  intro y
  funext j
  exact congrFun (h y) (Fin.castLE hs j)

omit [Fintype ι] [DecidableEq ι] in
theorem vanish_zero : Vanish P d i b 0 z := by
  intro y
  exact Subsingleton.elim _ _

omit [Fintype ι] [DecidableEq ι] in
theorem Vanish.sub (h : Vanish P d i b r z) (h' : Vanish P d i b r z') :
    Vanish P d i b r (z - z') := by
  intro y
  exact (Matrix.mulVec_sub _ _ _).trans (by rw [h y, h' y, sub_self])

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Canvas
