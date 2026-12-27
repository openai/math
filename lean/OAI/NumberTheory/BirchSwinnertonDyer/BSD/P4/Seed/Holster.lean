module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Scene
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.RawSum

/-!
# The weighted block of windows

The j-th row corresponds to depth start − L j/M. Window actions
with loss L a/M act on the block in degree a (shift by a rows). We
can compose and compare products of equal degree.

This will let us run the powering lemma with no changes to its algebra.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed

open _root_.CategoryTheory CategoryTheory Category Preadditive Limits Log

namespace Holster
variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
variable {N : ℕ}

structure Table (X : Fin N → C) where
  box : C
  put (i) : X i ⟶ box
  out (i) : box ⟶ X i
  same (i) : put i ≫ out i = 𝟙 _
  diff {i j} : i ≠ j → put i ≫ out j = 0
  cover : ∑ i, out i ≫ put i = 𝟙 box

namespace Table

abbrev raw {R : Type*} [Ring R] (X : Fin N → Raw R) : Table X where
  box := Raw.sum X
  put := Raw.sumIncl X
  out := Raw.sumProj X
  same := Raw.sumIncl_proj
  diff := Raw.sumIncl_proj_ne
  cover := Raw.sum_total X

variable {X : Fin N → C} (T : Table X)

lemma test {Z} {f g : T.box ⟶ Z} (h : ∀ i, T.put i ≫ f = T.put i ≫ g) : f = g := by
  rw [← id_comp f, ← id_comp g, ← T.cover]
  simp only [sum_comp,assoc,h]


abbrev map (F : C ⥤ D) [F.Additive] : Table (fun i => F.obj (X i)) where
  box := F.obj T.box
  put i := F.map (T.put i)
  out i := F.map (T.out i)
  same i := by rw [← F.map_comp,T.same,F.map_id]
  diff h := by rw [← F.map_comp,T.diff h,F.map_zero]
  cover := by simp only [← F.map_comp,← F.map_sum,T.cover,F.map_id]


variable (a : ℕ) (x : ∀ i j, X i ⟶ X j)

def column (i : Fin N) : X i ⟶ T.box :=
  if h : i.val + a < N then
    x i ⟨_,h⟩ ≫ T.put _ else 0

def roll : End T.box :=
  show T.box ⟶ T.box from ∑ i, T.out i ≫ T.column a x i

lemma put_roll (i) : T.put i ≫ T.roll a x = T.column a x i := by
  rw [roll,comp_sum,Finset.sum_eq_single i]
  · rw [← assoc,T.same,id_comp]
  · intro _ _ h; rw [← assoc,T.diff (Ne.symm h),zero_comp]
  · simp

lemma land {i j} (e : i.val + a = j.val) :
    T.put i ≫ T.roll a x = x i j ≫ T.put j := by
  have h : i.val + a < N := by omega
  have : (⟨_,h⟩ : Fin N) = j := Fin.ext e
  subst j
  rw [T.put_roll,column,dite_eq_left h]

lemma miss {i} (e : N ≤ i.val + a) : T.put i ≫ T.roll a x = 0 := by
  rw [T.put_roll,column,dite_eq_right (by omega)]

lemma read {i j} (e : i.val + a = j.val) :
    T.put i ≫ T.roll a x ≫ T.out j = x i j := by
  rw [← assoc,T.land a x e,assoc,T.same,comp_id]


lemma map_roll (F : C ⥤ D) [F.Additive] :
    F.map (T.roll a x) = (T.map F).roll a (fun i j => F.map (x i j)) := by
  rw [roll,roll,F.map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [F.map_comp,column,column]
  split
  · rw [F.map_comp]
  · rw [F.map_zero]


lemma van_roll {E : Type*} [Category* E] [Abelian E] {X : Fin N → E}
    (T : Table X) (a : ℕ) {m} (x y : ∀ i j, X i ⟶ X j)
    (h : ∀ i j, i.val + a = j.val → Van m (x i j - y i j)) :
    Van m ((T.roll a x : T.box ⟶ _) - T.roll a y) := by
  intro W k e
  apply T.test
  intro i
  erw [← assoc,comp_sub, T.put_roll,T.put_roll,column,column,comp_zero]
  split
  · rw [← sub_comp]
    rename_i q
    exact Van.post (h i ⟨_,q⟩ rfl) _ k e
  · rw [sub_self,zero_comp]

end Table

variable {B : Wide.Band C} {L U : Fin N → ℝ}

structure Shows (T : Table (fun i => B.B (L i) (U i)))
    (a : ℕ) (f : End B) (w : End T.box) : Prop where
  land {i j : Fin N} : i.val + a = j.val →
    ∃ z, Acts f z ∧ T.put i ≫ w = z ≫ T.put j
  miss {i : Fin N} : N ≤ i.val + a → T.put i ≫ w = 0


namespace Shows

variable {T : Table (fun i => B.B (L i) (U i))}
variable {a b : ℕ} {f g : End B} {w v : End T.box}

lemma roll {x}
    (h : ∀ i j, i.val + a = j.val → Acts f (x i j)) :
    Shows T a f (T.roll a x) where
  land e := ⟨_,h _ _ e,T.land a x e⟩
  miss := T.miss a x


lemma unique (h : Shows T a f w) (k : Shows T a f v) : w = v := by
  apply T.test
  intro i
  by_cases e : i.val + a < N
  · obtain ⟨_,x,s⟩ := h.land (i := i) (j := ⟨_,e⟩) rfl
    obtain ⟨_,y,t⟩ := k.land (i := i) (j := ⟨_,e⟩) rfl
    rw [s,t,x.unique y]
  · rw [h.miss (by omega),k.miss (by omega)]


lemma one : Shows T 0 1 1 where
  land {i j} e := by
    obtain rfl : i = j := Fin.ext e
    exact ⟨_,Acts.id ..,(comp_id _).trans (id_comp _).symm⟩
  miss := by intros; omega


lemma mul (h : Shows T a f w) (l : Shows T b g v) : Shows T (a+b) (f*g) (w*v) where
  land {i k} e := by
    let j : Fin N := ⟨i.val + b,by omega⟩
    have je : j.val + a = k.val := by dsimp [j]; omega
    obtain ⟨_,x,s⟩ := l.land (i := i) (j := j) rfl
    obtain ⟨_,y,t⟩ := h.land je
    exact ⟨_,y.mul x, by rw [End.mul_def, ← assoc,s,assoc,t,assoc]⟩
  miss {i} e := by
    rw [End.mul_def, ← assoc]
    by_cases q : i.val + b < N
    · obtain ⟨_,_,s⟩ := l.land (i := i) (j := ⟨_,q⟩) rfl
      rw [s,assoc,h.miss (by dsimp; omega),comp_zero]
    · rw [l.miss (by omega),zero_comp]

lemma pow (h : Shows T a f w) (n : ℕ) : Shows T (a*n) (f^n) (w^n) := by
  induction n with
  | zero => simpa using (one (T := T))
  | succ n ih => rw [Nat.mul_succ,pow_succ,pow_succ]; exact ih.mul h

lemma commute (h : Shows T a f w) (k : Shows T a g v) (c : Commute f g) :
    Commute w v := by
  apply (h.mul k).unique
  rw [c.eq]
  exact k.mul h

end Shows
end Holster


def NilFil.replicate {S : Type*} [Ring S] {n} (F : NilFil S n) (α : Type*) :
    NilFil (α → S) n where
  small a :=
    { carrier := {x | ∀ i, x i ∈ F.small a}
      zero_mem' := fun _ => (F.small _).zero_mem
      add_mem' h k i := (F.small _).add_mem (h i) (k i)
      neg_mem' h i := (F.small _).neg_mem (h i) }
  any _ _ := F.any _
  mul h k i := F.mul (h i) (k i)
  nil le h := funext (fun i => F.nil le (h i))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed
