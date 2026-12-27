module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Local.Basic

/-!
# Expanding through the cells
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Local.Gel

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits Category Subobject Preadditive

variable {C : Type*} [Category* C] {X W : C}

/-- Orthogonal family of idempotents. -/
structure Dye [Preadditive C] (p : Nat.Primes) (X : C) where
  e : Gel p → (X ⟶ X)
  proj (i j) : e i ≫ e j = if i = j then e j else 0
  total : ∑ i, e i = 𝟙 _

namespace Dye

variable [Preadditive C] {p : Nat.Primes}

def image {D : Type*} [Category* D] [Preadditive D] (d : Dye p X) (F : C ⥤ D) [F.Additive] :
    Dye p (F.obj X) where
  e i := F.map (d.e i)
  proj i j := by
    rw [← F.map_comp,d.proj]
    split
    · rfl
    · rw [F.map_zero]
  total := by rw [← F.map_sum,d.total,F.map_id]

def joint {I : Type*} {Y : I → C} (u : ∀ i, Y i ⟶ X) (d : ∀ i, Dye p (Y i))
    (ext : ∀ f g : X ⟶ X, (∀ i, u i ≫ f = u i ≫ g) → f = g)
    (e : Gel p → (X ⟶ X))
    (sq : ∀ i j, u i ≫ e j = (d i).e j ≫ u i) :
    Dye p X where
  e := e
  proj j k := ext _ _ fun i => by
    rw [← assoc, sq,assoc,sq,← assoc,(d i).proj]
    split
    · exact (sq ..).symm
    · simp
  total := ext _ _ fun i => by
    simp_rw [comp_sum, sq, ← sum_comp, (d i).total,id_comp,comp_id]

def bundle {I : Type*} [Category* I] {Y : I ⥤ C} (d : ∀ i, Dye p (Y.obj i))
    (sq : ∀ j {a b} (f : a ⟶ b), (d a).e j ≫ Y.map f = Y.map f ≫ (d b).e j) : Dye p Y where
  e j := { app := fun i => (d i).e j, naturality := fun _ _ f => (sq _ f).symm }
  proj j k := NatTrans.ext <| funext fun i => by
    change (d i).e _ ≫ _ = _
    rw [(d i).proj]
    split <;> rfl
  total := NatTrans.ext <| funext fun i => by
    rw [NatTrans.app_sum]
    exact (d i).total

end Dye

variable [Abelian C]

/-- Object with compatible shift and a chosen division. -/
structure Emulsion (p : Nat.Primes) (X : C) extends Dye p X where
  x : ℕ → (X ⟶ X)
  zero : x 0 = 𝟙 _
  add (n k) : x (n+k) = x n ≫ x k
  fill : Fill (fun k => imageSubobject (x k))
  commute (i k) : x k ≫ e i = e i ≫ x k
  b : X ⟶ X
  left : x 1 ≫ b = 𝟙 _

namespace Emulsion

attribute [reassoc] Dye.proj commute left

variable {p : Nat.Primes} (D : Emulsion p X)

abbrev q := 𝟙 X - D.b ≫ D.x 1

abbrev K (i) := image (D.e i ≫ D.q)

def π (i) : ℕ → (X ⟶ D.K i)
  | 0 => factorThruImage _
  | k+1 => D.e i ≫ D.b ≫ π i k

lemma test (i j k) : D.e i ≫ D.π j k = if i = j then D.π j k else 0 := by
  cases k with
  | zero =>
    rw [π, ← cancel_mono (image.ι _), assoc, image.fac, D.proj_assoc]
    split <;> simp
  | succ k =>
    rw [π, D.proj_assoc]
    split
    · rfl
    · rw [zero_comp]

lemma x_zero (i) : D.x 1 ≫ D.π i 0 = 0 := by
  rw [π, ← cancel_mono (image.ι _), assoc, image.fac, D.commute_assoc]
  simp [q,comp_sub,D.left_assoc]

lemma x_succ (i k) : D.x 1 ≫ D.π i (k+1) = D.π i k := by
  rw [π,D.commute_assoc,D.left_assoc,test,_root_.ite_eq_left rfl]

lemma shift (i n k) : D.x n ≫ D.π i k = if n ≤ k then D.π i (k-n) else 0 := by
  induction n generalizing k with
  | zero => simp [D.zero]
  | succ n ih =>
    rw [D.add,assoc]
    cases k <;> simp [x_zero,x_succ,ih]

lemma head (v : ∀ i, W ⟶ D.K i) : ∃ f : W ⟶ X, ∀ i, f ≫ D.π i 0 = v i := by
  have h (j i) : image.ι (D.e j ≫ D.q) ≫ D.π i 0 =
      if h : j = i then eqToHom (congrArg D.K h) else 0 := by
    rw [← cancel_epi (factorThruImage _), image.fac_assoc]
    rw [assoc]
    rw [sub_comp,id_comp,assoc,x_zero,comp_zero,sub_zero,test]
    split
    · subst j
      simp [π]
    · simp
  refine ⟨∑ i, v i ≫ image.ι _, fun i => ?_⟩
  simp only [sum_comp,assoc,h]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ e
    rw [_root_.dite_eq_right e,comp_zero]
  · simp

lemma vanishes {f : W ⟶ X} (z : ∀ i, f ≫ D.π i 0 = 0) :
    f = (f ≫ D.b) ≫ D.x 1 := by
  rw [assoc, ← sub_eq_zero, ← comp_id f, assoc, id_comp]
  have h : f ≫ D.q = 0 := by
    rw [← comp_id f, ← D.total, comp_sum, sum_comp]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [assoc, ← image.fac (D.e i ≫ D.q), ← assoc]
    specialize z i
    rw [π] at z
    rw [z,zero_comp]
  exact (comp_sub ..).symm.trans h

lemma low (n : ℕ) (v : ∀ i, ℕ → (W ⟶ D.K i)) :
    ∃ f : W ⟶ X, ∀ i k, k < n → f ≫ D.π i k = v i k := by
  induction n with
  | zero => exact ⟨0,fun _ _ h => by omega⟩
  | succ n ih =>
    obtain ⟨f,h⟩ := ih
    obtain ⟨g,t⟩ := D.head (fun i => v i n - f ≫ D.π i n)
    refine ⟨f + g ≫ D.x n, fun i k l => ?_⟩
    rw [add_comp,assoc,shift]
    rcases (Nat.le_of_lt_succ l).eq_or_lt with rfl | lt
    · simp [t]
    rw [_root_.ite_eq_right (not_le.mpr lt),comp_zero,add_zero,h i k lt]

lemma silent (f : W ⟶ X) (n : ℕ) :
    (∀ i k, k < n → f ≫ D.π i k = 0) ↔ ∃ g : W ⟶ X, f = g ≫ D.x n := by
  refine ⟨?_, ?_⟩
  · induction n generalizing f with
    | zero => exact fun _ => ⟨f,by simp [D.zero]⟩
    | succ n ih =>
      intro z
      have e := D.vanishes fun i => z i 0 (by omega)
      obtain ⟨g,h⟩ := ih (f ≫ D.b) (fun i k l => by
        rw [← x_succ, ← assoc, ← e,z _ _ (by omega)])
      exact ⟨g, by rw [D.add, ← assoc, ← h, ← e]⟩
  · rintro ⟨g,rfl⟩ i k l
    rw [assoc,shift,_root_.ite_eq_right (not_le.mpr l),comp_zero]

lemma agree (f g : W ⟶ X) (n : ℕ) :
    f ≫ (imageSubobject (D.x n)).proj = g ≫ (imageSubobject (D.x n)).proj ↔
      ∀ i k, k < n → f ≫ D.π i k = g ≫ D.π i k := by
  let s := imageSubobject (D.x n)
  constructor
  · intro e i k l
    have h : s.arrow ≫ D.π i k = 0 := by
      unfold s
      rw [← cancel_epi (factorThruImageSubobject _), ← assoc,
        imageSubobject_arrow_comp,shift,_root_.ite_eq_right (not_le.mpr l),comp_zero]
    rw [← cokernel.π_desc _ _ h, ← assoc,e,assoc]
  intro e
  obtain ⟨y,t⟩ := (D.silent (f-g) n).mp fun i k l => by rw [sub_comp,e _ _ l,sub_self]
  have h : D.x n ≫ s.proj = 0 := by
    conv_lhs => lhs; rw [← imageSubobject_arrow_comp (D.x n)]
    rw [assoc,cokernel.condition,comp_zero]
  rw [← sub_eq_zero, ← sub_comp,t,assoc,h,comp_zero]

lemma ext {f g : W ⟶ X} (e : ∀ i k, f ≫ D.π i k = g ≫ D.π i k) : f = g :=
  D.fill.hom_ext fun _ => (D.agree _ _ _).mpr fun _ _ _ => e _ _

lemma lift (v : ∀ i, ℕ → (W ⟶ D.K i)) : ∃ f : W ⟶ X, ∀ i k, f ≫ D.π i k = v i k := by
  choose g h using fun n => D.low n v
  have t {m n} (l : m ≤ n) :
      (g n ≫ (imageSubobject (D.x n)).proj) ≫ quotStep (D.fill.anti l) =
        g m ≫ (imageSubobject (D.x m)).proj := by
    rw [assoc,proj_quotStep,D.agree]
    intro _ _ k
    rw [h _ _ _ (lt_of_lt_of_le k l),h _ _ _ k]
  refine ⟨D.fill.lift _ t, fun i k => ?_⟩
  rw [(D.agree _ _ _).mp (D.fill.lift_proj _ t (k+1)) i k (by omega),h _ _ _ (by omega)]

def limit : IsLimit (Fan.mk X fun s : Gel p × ℕ => D.π s.1 s.2) :=
  Fan.IsLimit.mk _ (fun s => (D.lift (fun i k => s.proj (i,k))).choose)
    (fun s _ => (D.lift (fun i k => s.proj (i,k))).choose_spec ..)
    (fun s _ e => D.ext fun i k =>
      (e (i,k)).trans ((D.lift (fun i k => s.proj (i,k))).choose_spec i k).symm)

lemma silence (f : W ⟶ X) (i) (n : ℕ) :
    (∀ k, k < n → f ≫ D.π i k = 0) ↔ ∃ g : W ⟶ X, f ≫ D.e i = g ≫ D.x n := by
  rw [← silent]
  constructor
  · intro z j k l
    rw [assoc,test]
    split
    · subst j; exact z k l
    · rw [comp_zero]
  intro z k l
  simpa [test] using z i k l

lemma dark (f : W ⟶ X) (i) :
    (∀ k, f ≫ D.π i k = 0) ↔ f ≫ D.e i = 0 := by
  constructor
  · intro z
    refine D.ext fun j k => ?_
    rw [zero_comp,assoc,test]
    split
    · subst j; exact z k
    · rw [comp_zero]
  intro z k
  simpa [test] using congrArg (· ≫ D.π i k) z

end Emulsion
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Local.Gel
