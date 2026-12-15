module

public import OAI.NumberTheory.ABC.Witt.Basic
public import OAI.NumberTheory.Beal.Profile.Shape

@[expose] public section

noncomputable section

open OAI.NumberTheory.Beal.Profile

namespace OAI.NumberTheory.ABC.Witt.W

variable {R T : Type} [CommRing R] [CommRing T]
variable {p : ℕ} [Fact p.Prime] {m n : ℕ}

/-! ## Truncated operations -/

@[simp] lemma trunc_ofFull (h : m ≤ n) (x : WittVector p R) :
    trunc h (ofFull x) = ofFull x := rfl

lemma trunc_surjective (h : m ≤ n) :
    Function.Surjective (trunc (p := p) (R := R) h) := by
  rintro x
  obtain ⟨x,rfl⟩ := ofFull_surjective x
  exact ⟨ofFull x, rfl⟩

@[simp] lemma trunc_teich (h : m ≤ n) (x : R) :
    trunc (p := p) h (teich x) = teich x := rfl

lemma trunc_map (h : m ≤ n) (f : R →+* T) (x : W p n R) :
    trunc h (map f x) = map f (trunc h x) := rfl

lemma trunc_trunc {l : ℕ} (h : l ≤ m) (g : m ≤ n) (x : W p n R) :
    trunc h (trunc g x) = trunc (h.trans g) x := rfl

@[simp] lemma trunc_refl (x : W p n R) :
    trunc le_rfl x = x := rfl

/-- Embedding into the final coordinate of W of length n+1. -/
def final : R →+ W p (n+1) R where
  toFun := single n
  map_zero' := single_zero _
  map_add' x y := by
    ext j
    rw [slot_add_of_starts]
    · rw [slot_single, slot_single, slot_single]; split <;> simp
    · intro k hk
      rw [slot_single, ite_eq_right (by omega)]

@[simp] lemma slot_final (x : R) (j : Fin (n+1)) :
    (final (p := p) x).slot j = if j.val = n then x else 0 := rfl

@[simp] lemma map_final (f : R →+* T) (x : R) :
    map (p := p) (s := n+1) f (final x) = final (f x) := by
  ext
  simp [apply_ite f]

lemma exact_final :
    Function.Exact final (trunc (p := p) (R := R) (n.le_succ)) := by
  intro x
  constructor
  · intro hx
    refine ⟨x.slot (Fin.last n), ?_⟩
    ext j
    rw [slot_final]; split
    · rename_i hj; rw [show Fin.last n = j from Fin.ext hj.symm]
    · let k : Fin n := ⟨j, by omega⟩
      rw [← show (k.castLE n.le_succ) = j from rfl, ← slot_trunc, hx, slot_zero]
  · rintro ⟨x,rfl⟩
    ext
    rw [slot_trunc, slot_final, Fin.val_castLE, ite_eq_right (by omega), slot_zero]

private def ghostFun (x : W p (n+1) R) :=
  ∑ j : Fin (n+1), (p : R) ^ j.val * x.slot j ^ (p ^ (n - j.val))

private lemma ghostFun_ofFull (x : WittVector p R) :
    ghostFun (n := n) (ofFull x) = WittVector.ghostComponent n x := by
  rw [WittVector.ghostComponent_apply, aeval_wittPolynomial, ← Fin.sum_univ_eq_sum_range]
  rfl

/-- The final ghost map. -/
@[no_expose] def ghost : W p (n+1) R →+* R :=
  ofDesc ghostFun (WittVector.ghostComponent _) ghostFun_ofFull

lemma ghost_ofFull (x : WittVector p R) :
    ghost (n := n) (ofFull x) = WittVector.ghostComponent n x :=
  ghostFun_ofFull _

private lemma ghost_def' (x : W p (n+1) R) : ghost x = ghostFun x := rfl

lemma ghost_def (x : W p (n+1) R) :
    ghost x = ∑ j : Fin (n+1), (p : R) ^ j.val * x.slot j ^ (p ^ (n - j.val)) := ghost_def' x

@[simp] lemma ghost_teich (x : R) :
    ghost (n := n) (p := p) (teich x) = x ^ (p ^ n) := by
  change ghost (n := n) (ofFull (WittVector.teichmuller p x)) = _
  rw [ghost_ofFull, WittVector.ghostComponent_teichmuller]

lemma ghost_map (f : R →+* T) (x : W p (n+1) R) :
    ghost (map f x) = f (ghost x) := by
  simp [ghost_def]

lemma ghost_dvd (x : W p (n+1) R) :
    (p : R) ∣ base x ^ (p ^ n) - ghost x := by
  rw [ghost_def, Fin.sum_univ_succ, base_apply, Fin.val_zero, pow_zero,
    Nat.sub_zero, one_mul, sub_add_cancel_left, dvd_neg]
  exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left
    (dvd_pow_self _ (Nat.succ_ne_zero _)) _

instance [Finite R] : Finite (W p n R) := Finite.of_equiv _ slotEquiv.symm

/-! ## Weighted shape -/

variable (p n)

/-- W with the usual positive grading. -/
abbrev shape : Shape where
  X := W p n
  group := by intros; infer_instance
  D := Fin n
  w i := p ^ i.val
  pos i := pow_pos (Fact.out (p := p.Prime)).pos _
  coord := slotEquiv
  map f := (map f).toAddMonoidHom
  scale r := AddMonoidHom.mulLeft (teich r)
  coord_map _ _ _ := rfl
  coord_scale := slot_teich_mul

@[simp] lemma card_shape : Nat.card (shape p n).D = n :=
  Nat.card_fin n

abbrev final_op : Shape.Unary (p^n) 1 .id (shape p (n+1)) where
  f := final
  map_f := map_final
  f_scale c x := by
    rw [pow_one]
    exact (teich_mul_single c n x).symm

lemma reflects_final : (final_op p n).Reflects := by
  intro _
  refine ⟨Fin.last n, ?_, fun x => ite_eq_left rfl⟩
  exact (mul_one _).trans (one_mul _).symm

abbrev ghost_op : Shape.Unary 1 (p^n) (shape p (n+1)) .id where
  f := ghost.toAddMonoidHom
  map_f f x := (ghost_map f x).symm
  f_scale c x := by
    change ghost (teich (c ^ 1) * x) = c ^ (p ^ n) * ghost x
    rw [map_mul, ghost_teich, pow_one]

abbrev mul_op : Shape.Bilin (shape p n) (shape p n) (shape p n) where
  f := AddMonoidHom.mul
  map_f f := map_mul (map f)
  scale_l c := mul_assoc (teich c)
  scale_r c x := mul_left_comm x (teich c)

variable {n}

abbrev trunc_op (h : m ≤ n) : Shape.Unary 1 1 (shape p n) (shape p m) where
  f := (trunc h).toAddMonoidHom
  map_f _ _ := rfl
  f_scale c x := map_mul (trunc h) (teich (c ^ 1)) x

end OAI.NumberTheory.ABC.Witt.W
