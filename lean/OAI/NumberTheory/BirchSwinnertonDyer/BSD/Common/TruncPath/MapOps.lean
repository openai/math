module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Map
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Filtration

/-!
# Elementary functoriality
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {a b c : X} {a' b' c' : Y} {a'' b'' : Z}
  {R : Type*} [CommRing R] {d m n : ℕ}

lemma mapTo_id {f : C(X,X)} (eq : ∀ x, f x = x) (p : P R d a b) :
    mapTo f (eq a) (eq b) p = p := by
  induction p <;> simp_all [send_id]

lemma mapTo_mapTo {f : C(X,Y)} {g : C(Y,Z)} {h : C(X,Z)}
    {ha : f a = a'} {hb : f b = b'} {ha' : g a' = a''} {hb' : g b' = b''}
    {ha'' : h a = a''} {hb'' : h b = b''}
    (eq : ∀ x, g (f x) = h x) (p : P R d a b) :
    mapTo g ha' hb' (mapTo f ha hb p) = mapTo h ha'' hb'' p := by
  induction p <;> simp_all
  congr 1
  exact send_comp eq _

@[simp] lemma aug_mapTo (f : C(X,Y)) (ha : f a = a') (hb : f b = b')
    (p : P R d a b) :
    aug (mapTo f ha hb p) = aug p := by
  induction p <;> simp_all

lemma trunc_mapTo (f : C(X,Y)) (ha : f a = a') (hb : f b = b')
    (h : m ≤ d) (p : P R d a b) :
    trunc h (mapTo f ha hb p) = mapTo f ha hb (trunc h p) := by
  induction p <;> simp_all

lemma length_of_gt (h : d < n) : (length n : Submodule R (P R d a b)) = ⊥ :=
  le_bot_iff.mp ((length_anti h).trans_eq length_end)

lemma length_mapTo (f : C(X,Y)) (ha : f a = a') (hb : f b = b')
    {p : P R d a b} (hp : p ∈ length n) : mapTo f ha hb p ∈ length n := by
  cases n with
  | zero => trivial
  | succ n =>
    by_cases h : n ≤ d
    · rw [mem_length_succ h] at *
      rw [trunc_mapTo, hp, map_zero]
    · rw [length_of_gt (by omega), Submodule.mem_bot] at hp
      simp [hp]

@[simp] lemma aug_trunc (h : m ≤ d) (p : P R d a b) :
    aug (trunc h p) = aug p := by induction p <;> simp_all

lemma trunc_comp (h : m ≤ d) (p : P R d a b) (q : P R d b c) :
    trunc h (comp p q) = comp (trunc h p) (trunc h q) := by
  induction p <;> simp_all
  induction q <;> simp_all

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath
