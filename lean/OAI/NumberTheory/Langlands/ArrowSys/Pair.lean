module

public import OAI.NumberTheory.Langlands.ArrowSys.System

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArrowSys

open scoped Ac

variable {C : Ac} {P : C → Type _} [∀ X, PartialOrder (P X)] (A : ArrowSys P) {X Y Z : C}

theorem refl (x : P X) : A.arr x (aid X) x := A.arr_id.mpr le_rfl

theorem mono_right {x : P X} {y y' : P Y} {f : Mor X Y}
    (h : A.arr x f y) (e : y ≤ y') : A.arr x f y' := by
  simpa only [Mor.seq_aid] using A.arr_seq h (A.arr_id.mpr e)

theorem anti_left {x x' : P X} {y : P Y} {f : Mor X Y}
    (h : A.arr x f y) (e : x' ≤ x) : A.arr x' f y := by
  simpa only [Mor.aid_seq] using A.arr_seq (A.arr_id.mpr e) h

theorem arr_pair {x : P X} {y : P Y} {z : P Z} {f : Mor Z (bip X Y)} :
    A.arr z f (A.pair x y) ↔ A.arr z (f ≫ₐ bip.fst) x ∧ A.arr z (f ≫ₐ bip.snd) y := by
  refine ⟨fun h => ⟨A.arr_seq h (A.pair_fst ..), A.arr_seq h (A.pair_snd ..)⟩, ?_⟩
  rintro ⟨h, k⟩
  simpa only [Mor.seq_assoc, ← Mor.seq_add, bip.total, Mor.seq_aid] using
    A.arr_add (A.arr_seq h (A.pair_inl x y)) (A.arr_seq k (A.pair_inr x y))

theorem pair_mono {x x' : P X} {y y' : P Y} (h : x ≤ x') (k : y ≤ y') :
    A.pair x y ≤ A.pair x' y' := by
  rw [← A.arr_id, A.arr_pair, Mor.aid_seq, Mor.aid_seq]
  exact ⟨A.mono_right (A.pair_fst ..) h, A.mono_right (A.pair_snd ..) k⟩

theorem pair_arr {x : P X} {y : P Y} {z : P Z} {f : Mor (bip X Y) Z} :
    A.arr (A.pair x y) f z ↔ A.arr x (bip.inl ≫ₐ f) z ∧ A.arr y (bip.inr ≫ₐ f) z := by
  refine ⟨fun h => ⟨A.arr_seq (A.pair_inl ..) h, A.arr_seq (A.pair_inr ..) h⟩, ?_⟩
  rintro ⟨h, k⟩
  simpa only [← Mor.seq_assoc, ← Mor.add_seq, bip.total, Mor.aid_seq] using
    A.arr_add (A.arr_seq (A.pair_fst x y) h) (A.arr_seq (A.pair_snd x y) k)

end OAI.NumberTheory.Langlands.ArrowSys
