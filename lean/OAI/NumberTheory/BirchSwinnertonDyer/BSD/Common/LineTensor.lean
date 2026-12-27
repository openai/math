module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
variable {f : R →+* S} {g : R →+* T} {k : R →+* U} {X Y Z : Sch R}

open TensorProduct
namespace LineMod

def Trans.one (i : S →+* T) : Trans i 1 1 where
  linear := { toFun := i, map_add' := i.map_add, map_smul' := i.map_mul }
  spans := by
    change Submodule.span T (Set.range i) = ⊤
    rw [eq_top_iff]; intro x _
    exact (show x • (i 1) = x by simp) ▸
      Submodule.smul_mem _ x (Submodule.subset_span (Set.mem_range_self 1))

variable {M M' : LineMod S} {N N' : LineMod T} {i : S →+* T}

def Trans.tensor (f : Trans i M N) (g : Trans i M' N') :
    Trans i (M * M') (N * N') where
  linear := TensorProduct.map f.linear g.linear
  spans := by
    change Submodule.span T (Set.range (TensorProduct.map f.linear g.linear)) = ⊤
    rw [eq_top_iff]
    rintro x -
    induction x with
    | add _ _ h h' => exact Submodule.add_mem _ h h'
    | tmul x y =>
      induction x using f.ind with
      | zero => simp
      | add _ _ h h' => rw [add_tmul]; exact Submodule.add_mem _ h h'
      | smul _ _ h => rw [← smul_tmul']; exact Submodule.smul_mem _ _ h
      | map x =>
        induction y using g.ind with
        | zero => simp
        | add _ _ h h' => rw [tmul_add]; exact Submodule.add_mem _ h h'
        | smul _ _ h => rw [tmul_smul]; exact Submodule.smul_mem _ _ h
        | map y => exact Submodule.subset_span ⟨_, TensorProduct.map_tmul _ _ x y⟩

def tmul (x : M) (y : M') : (M * M') := x ⊗ₜ[S] y

@[simp] theorem Trans.tensor_tmul (f : Trans i M N) (g : Trans i M' N') (x : M) (y : M') :
    f.tensor g (tmul x y) = tmul (f x) (g y) := TensorProduct.map_tmul ..

theorem tensor_ind {P : (M * M') → Prop} (x : M * M') (zero : P 0)
    (tmul : ∀ x y, P (tmul x y)) (add : ∀ x y, P x → P y → P (x+y)) : P x := by
  obtain ⟨n, u, v, rfl⟩ := TensorProduct.exists_sum_tmul_eq x
  exact Finset.sum_induction _ P add zero (fun i _ => tmul (u i) (v i))

@[instance_reducible] def pow (M : LineMod S) (n : ℕ) : LineMod S :=
  Nat.rec 1 (fun _ p => p * M) n

instance : Pow (LineMod S) ℕ := ⟨pow⟩

def Trans.pow (f : Trans i M N) (n : ℕ) : Trans i (M ^ n) (N ^ n) :=
  Nat.rec (motive := fun n => Trans i (M ^ n) (N ^ n)) (.one i) (fun _ p => p.tensor f) n

end LineMod

namespace LineBundle

@[instance_reducible] def trivial (X : Sch R) : LineBundle X where
  fiber _ := 1
  map i _ _ := .one i
  map_id _ _ := rfl
  map_map _ _ _ _ _ _ _ := rfl

instance : One (LineBundle X) := ⟨trivial X⟩

@[instance_reducible] def tensor (L M : LineBundle X) : LineBundle X where
  fiber x := L.fiber x * M.fiber x
  map i h e := (L.map i h e).tensor (M.map i h e)
  map_id x a := by induction a using LineMod.tensor_ind <;> simp_all
  map_map i h e j h' e' a := by induction a using LineMod.tensor_ind <;> simp_all [map_map]

instance : Mul (LineBundle X) := ⟨tensor⟩

@[instance_reducible] def pow (L : LineBundle X) (n : ℕ) : LineBundle X where
  fiber x := L.fiber x ^ n
  map i h e := (L.map i h e).pow n
  map_id x a := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change ((L.map ..).pow n |>.tensor (L.map ..)) a = a
      induction a using LineMod.tensor_ind <;> simp_all
  map_map i h e j h' e' a := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change ((L.map ..).pow n |>.tensor (L.map ..)) (((L.map ..).pow n |>.tensor (L.map ..)) a) =
        ((L.map ..).pow n |>.tensor (L.map ..)) a
      induction a using LineMod.tensor_ind <;> simp_all [map_map]

instance : Pow (LineBundle X) ℕ := ⟨pow⟩

theorem pow_zero (L : LineBundle X) : L ^ 0 = 1 := rfl
theorem pow_succ (L : LineBundle X) (n : ℕ) : L ^ (n+1) = (L ^ n) * L := rfl

def IsAmpleClosed (L : LineBundle X) : Prop :=
  ∃ n : ℕ, 0 < n ∧ (L ^ n).IsVeryAmpleClosed

end LineBundle
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
