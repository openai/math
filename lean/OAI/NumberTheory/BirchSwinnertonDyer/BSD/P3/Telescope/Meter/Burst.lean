module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Telescope.Control
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Chain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.DelayBasic


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Telescope.Meter

open CategoryTheory SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {C : Type*} [Category* C] [Preadditive C] [FDel C]

/-- `Quick d a` is a good family carrying a certified delay bound
of `a`, with a polynomial-length chain rule in case of positive delay. -/
structure Drive (m : Meter C) where
  Quick {I : Type} {X Y : I → C} : (I → ℝ) → ℝ → (∀ i, X i ⟶ Y i) → Prop
  good {I : Type} {X Y : I → C} {d : I → ℝ} {a : ℝ} {f : ∀ i, X i ⟶ Y i} :
    Quick d a f → m.Good d f
  const {I : Type} (d : I → ℝ) {X Y : C} {f : X ⟶ Y} {a : ℝ} :
    Del a f → Quick d a (fun _ => f)
  add {I : Type} {X Y : I → C} {d : I → ℝ} {a : ℝ} {f g : ∀ i, X i ⟶ Y i} :
    Quick d a f → Quick d a g → Quick d a (fun i => f i + g i)
  comp {I : Type} {X Y Z : I → C} {d : I → ℝ} {a b : ℝ}
      {f : ∀ i, X i ⟶ Y i} {g : ∀ i, Y i ⟶ Z i} :
    Quick d a f → Quick d b g → Quick d (a+b) (fun i => f i ≫ g i)
  empty {I : Type} {X Y : I → C} {d : I → ℝ} {a : ℝ} {f : ∀ i, X i ⟶ Y i} :
    (∀ _ : I, False) → Quick d a f
  pull {I J : Type} {X Y : I → C} {d : I → ℝ} {a : ℝ} {f : ∀ i, X i ⟶ Y i} (r : J → I) :
    Quick d a f → Quick (fun j => d (r j)) a (fun j => f (r j))
  cases {I : Type} {X Y : I → C} {d : I → ℝ} {a : ℝ} {f : ∀ i, X i ⟶ Y i}
      (p : I → Prop) :
    Quick (fun i : Subtype p => d i) a (fun i => f i) →
    Quick (fun i : {i // ¬p i} => d i) a (fun i => f i) →
    Quick d a f
  chain {I : Type} {d : I → ℝ} {n : I → ℕ}
      {X : ∀ i, Fin (n i+1) → C} (F : ∀ i j, X i (src j) ⟶ X i (tgt j)) :
    (∀ i, 0 < n i) → Poly d (fun i => n i) →
    Quick (fun ij : Σ i, Fin (n i) => d ij.1) 1 (fun ij => F ij.1 ij.2) →
    Quick d 0 (fun i => BSD.chain (F i))

namespace Drive
variable {m : Meter C} (D : Drive m)
variable {I : Type} {X Y Z : I → C} {d : I → ℝ} {a : ℝ}
  {f : ∀ i, X i ⟶ Y i} {g : ∀ i, Y i ⟶ Z i}

lemma comp_left (hf : D.Quick d 0 f) (hg : D.Quick d a g) :
    D.Quick d a (fun i => f i ≫ g i) := by
  simpa using D.comp hf hg

lemma comp_right (hf : D.Quick d a f) (hg : D.Quick d 0 g) :
    D.Quick d a (fun i => f i ≫ g i) := by
  simpa using D.comp hf hg

lemma Quick.congr {D : Drive m} {f' : ∀ i, X i ⟶ Y i} (hf : D.Quick d a f)
    (he : ∀ i, f i = f' i) : D.Quick d a f' :=
  funext he ▸ hf

omit [Preadditive C] [FDel C] in
private lemma start_finish {n : ℕ} {S : C} {V : Fin (n+1) → C}
    (u : ∀ j, S ⟶ V j)
    (F : ∀ j, V (src j) ⟶ V (tgt j))
    (hc : ∀ j, u (src j) ≫ F j = u (tgt j)) :
    u fstV ≫ BSD.chain F = u lastV := by
  induction n with
  | zero => rw [chain_nil, Category.comp_id]
  | succ n ih =>
    rw [chain_cons, ← Category.assoc]
    change (u (src fstV) ≫ _) ≫ _ = _
    rw [hc]
    exact ih (V := fun j => V (tgt j)) (fun j => u (tgt j)) (fun j => F (tgt j)) (fun j => hc (tgt j))

/-- A recursion via bursts. -/
lemma through [m.Lawful] {n : I → ℕ} {V : ∀ i, Fin (n i+1) → C}
    (u : ∀ i j, X i ⟶ V i j)
    (hn : Poly d (fun i => n i))
    (h : m.Good d (fun i => u i fstV))
    (step : ∃ F : ∀ ij : Σ i, Fin (n i), V ij.1 (src ij.2) ⟶ V ij.1 (tgt ij.2),
      D.Quick (fun ij => d ij.1) 1 F ∧
      ∀ i j, u i (src j) ≫ F ⟨i,j⟩ = u i (tgt j)) :
    m.Good d (fun i => u i lastV) := by
  obtain ⟨F,hf,e⟩ := step
  apply Good.cases (fun i => 0 < n i)
  · let p := Subtype.val (p := fun i => 0 < n i)
    have b := D.chain (X := fun i => V (p i)) (fun i j => F ⟨_,j⟩)
      Subtype.property (hn.comp p)
      (D.pull (fun ij : Σ i, Fin (n (p i)) => ⟨p ij.1,ij.2⟩) hf)
    exact ((h.pull p).comp (D.good b)).congr (fun i => start_finish _ _ (e _))
  · let p := Subtype.val (p := fun i => ¬0 < n i)
    have e : (fun i => @lastV (n (p i))) = (fun i => fstV) := by
      funext i; exact Fin.ext (Nat.eq_zero_of_not_pos i.2)
    exact Eq.mpr (congrArg (fun j => m.Good (fun i => d (p i)) (fun i => u (p i) (j i))) e)
      (h.pull p)

end Drive
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Telescope.Meter
