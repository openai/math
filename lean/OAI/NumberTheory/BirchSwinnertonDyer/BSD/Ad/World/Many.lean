module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Dance.Multi

/-! # Many Sky registers

Tensor of many factors and its geometry.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World

open CAT Dance

variable {S : World} {C : Type}
variable {A B : Type} [Finite A] [Nonempty A] [Finite B] [Nonempty B]
variable {I J K : Type}
variable {X Y : I → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
  [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]

namespace Sky

/-- Many factors. -/
def multi [Finite I] (x : ∀ i, S.Sky (X i)) : S.Sky (∀ i, X i) :=
  S.skySystem.multiPi x

/-! ## Naming tokens for the alphabet

To prove coherence for tensor and multi-tensor expressions:
go to tags by `Sky.tag_ext`, simplify using
`tag_perm`, `tag_ten`, `tag_multi` and commutative monoid laws.
-/

/-- State with a labeling (modulo renamings). -/
def tag (x : S.Sky A) (p : C → A) : S.skySystem.Token (input C) :=
  S.skySystem.tagIn x p

theorem tag_ext {x y : S.Sky A}
    (h : x.tag (fun a => a) = y.tag (fun a => a)) : x = y :=
  S.skySystem.tagIn_ext h

theorem tag_perm (e : A ≃ B) (x : S.Sky A) (p : C → B) :
    (e ◂ₛ x).tag p = x.tag (fun c => e.symm (p c)) :=
  S.skySystem.tagIn_put e x p

theorem tag_ten (x : S.Sky A) (y : S.Sky B) (p : C → A × B) :
    (x ⊗ₛ y).tag p = x.tag (fun c => (p c).1) * y.tag (fun c => (p c).2) :=
  S.skySystem.tagIn_ten x y p

theorem tag_unit (p : C → Unit) : S.skyUnit.tag p = 1 :=
  S.skySystem.tagIn_unit p

theorem tag_subsingleton [Subsingleton A] (x : S.Sky A) (p : C → A) :
    x.tag p = 1 := by
  let e : Unit ≃ A := Equiv.ofBijective (fun _ => Classical.arbitrary A)
    ⟨fun _ _ _ => rfl, fun _ => ⟨(),Subsingleton.elim ..⟩⟩
  rw [Subsingleton.elim x (e ◂ₛ S.skyUnit), tag_perm, tag_unit]

theorem tag_multi [Fintype I] (x : ∀ i, S.Sky (X i)) (p : C → ∀ i, X i) :
    (multi x).tag p = ∏ i, (x i).tag (fun c => p c i) :=
  S.skySystem.tagIn_multiPi x p

/-! ## Multi coherence -/

section

variable [Finite I] [Finite J] [Finite K] (x : ∀ i, S.Sky (X i))

theorem multi_empty [IsEmpty I] :
    Equiv.equivPUnit _ ◂ₛ multi x = S.skyUnit :=
  S.skySystem.multiPi_empty x

theorem multi_unique [Unique I] :
    Equiv.piUnique X ◂ₛ multi x = x default :=
  S.skySystem.multiPi_unique x

theorem multi_split (e : J ⊕ K ≃ I) :
    piSplit X e ◂ₛ multi x =
      multi (fun j => x (e (.inl j))) ⊗ₛ multi (fun k => x (e (.inr k))) :=
  S.skySystem.multiPi_split x e

theorem multi_reindex (e : J ≃ I) :
    (Equiv.piCongrLeft X e).symm ◂ₛ multi x = multi (fun j => x (e j)) :=
  S.skySystem.multiPi_reindex x e

theorem multi_perm (e : ∀ i, X i ≃ Y i) :
    Equiv.piCongrRight e ◂ₛ multi x = multi (fun i => e i ◂ₛ x i) :=
  S.skySystem.multiPi_put x e

theorem multi_ten (y : ∀ i, S.Sky (Y i)) :
    Equiv.arrowProdEquivProdArrow I X Y ◂ₛ multi (fun i => x i ⊗ₛ y i) =
      multi x ⊗ₛ multi y :=
  S.skySystem.multiPi_ten x y

theorem multi_curry (x : I × J → S.Sky A) :
    Equiv.curry .. ◂ₛ multi x = multi (fun i => multi (fun j => x (i,j))) :=
  S.skySystem.multiPi_curry x

end

/-! ## Geometry -/

theorem dist_sq_multi [f : Fintype I] (x y : ∀ i, S.Sky (X i)) :
    dist (multi x) (multi y) ^ 2 = ∑ i, dist (x i) (y i) ^ 2 := by
  induction I, f using fintype_split with
  | empty =>
    rw [Subsingleton.elim (multi x) (multi y)]
    simp
  | single =>
    rw [← dist_perm (Equiv.piUnique X), multi_unique, multi_unique, Fintype.sum_unique]
  | split I J K e hj hk =>
    rw [← dist_perm (piSplit X e), multi_split, multi_split, dist_sq_ten,
      ← e.sum_comp, Fintype.sum_sum_type, hj, hk]

theorem len_subsingleton [Subsingleton A] (x : S.Sky A) : x.len = 0 := by
  rw [Subsingleton.elim x (S.beacon A 0), len_beacon, zero_mul]

theorem len_multi [f : Fintype I] (x : ∀ i, S.Sky (X i)) :
    (multi x).len = ∑ i, (x i).len := by
  induction I, f using fintype_split with
  | empty => simp [len_subsingleton]
  | single =>
    rw [← len_perm (Equiv.piUnique X), multi_unique, Fintype.sum_unique]
  | split I J K e hj hk =>
    rw [← len_perm (piSplit X e), multi_split, len_ten,
      ← e.sum_comp, Fintype.sum_sum_type, hj, hk]

theorem isometry_multi [Fintype I] :
    Isometry (fun x : PiLp 2 (fun i => S.Sky (X i)) => multi x.ofLp) :=
  isometry_of_dist_sq (fun _ _ => by rw [dist_sq_multi, pi_dist_sq])

variable [f : Finite I]

theorem multi_inj {x y : ∀ i, S.Sky (X i)} :
    multi x = multi y ↔ x = y := by
  let := Fintype.ofFinite I
  simpa using (isometry_multi (S := S) (X := X)).injective.eq_iff (a := WithLp.toLp 2 x) (b := WithLp.toLp 2 y)

theorem mix_multi (t : ℝ) (x y : ∀ i, S.Sky (X i)) :
    mix t (multi x) (multi y) = multi (fun i => mix t (x i) (y i)) := by
  let := Fintype.ofFinite I
  simpa only [pi_mix] using
    (Isometry.catMix (isometry_multi (S := S) (X := X)) t
      (WithLp.toLp 2 x) (WithLp.toLp 2 y)).symm

@[fun_prop] theorem continuous_multi : Continuous (multi (S := S) (X := X)) := by
  let := Fintype.ofFinite I
  exact isometry_multi.continuous.comp (PiLp.continuous_toLp ..)

theorem shift_multi (x : ∀ i, S.Sky (X i)) (t : ℝ) :
    (multi x).shift t = multi (fun i => (x i).shift t) := by
  induction I, f using finite_split with
  | empty => exact Subsingleton.elim ..
  | single =>
    apply (perm_inj (Equiv.piUnique X)).mp
    rw [perm_shift, multi_unique, multi_unique]
  | split I J K e hj hk =>
    apply (perm_inj (piSplit X e)).mp
    rw [perm_shift, multi_split, multi_split, shift_ten, hj, hk]

end Sky

open Sky

variable (S X)

theorem multi_beacon [f : Finite I] (t : ℝ) :
    multi (fun i => S.beacon (X i) t) = S.beacon _ t := by
  induction I, f using finite_split with
  | empty => exact Subsingleton.elim ..
  | single =>
    apply (perm_inj (Equiv.piUnique X)).mp
    rw [multi_unique, perm_beacon]
  | split I J K e hj hk =>
    apply (perm_inj (piSplit X e)).mp
    rw [multi_split, perm_beacon, hj, hk, ten_beacon]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World
