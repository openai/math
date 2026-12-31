module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Planar
public import OAI.NumberTheory.Langlands.Price.Rank

/-!
# Echo on high probes → seller readability

We don't lift the sensor on the contact target. It suffices to
factor each rectangle reading through the tagged reading on
sufficiently high probes; we can then lift the **rank inequality**.
For the reverse inequality, cost only a joint rank deficit of the
factors.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera

open CategoryTheory Limits Filter UpperHalfPlane
open LatticeModifications Replay ArithmeticGeometry.Langlands.Slot
open scoped Ac

open Preadditive

section

variable {D : TriCat.{0}} {Q : Price D}
  {K M : Type} {X Y : D} {Z : K → D} {tests : M → Prop}

/-- A comparison criterion after evaluation. -/
def Echo (Q : Price D) (tests : M → Prop) (a : M → (X ⟶ Y))
    (b : M → ∀ i, X ⟶ Z i) (p ε : ℝ) : Prop :=
  Q.Low 0 Y ∧ (∀ i, Q.Low 0 (Z i)) ∧
    ∃ t : ∀ i, Y ⟶ Z i,
      (∀ m, tests m → ∀ i, a m ≫ t i = b m i) ∧
      (∀ (W : D) (h : W ⟶ Y), (∀ i, h ≫ t i = 0) → Q.rk p h ≤ ε)

end

/-- Aperture estimate. -/
def Hifi {C D : TriCat.{0}} (R : Price C) (f : ℝ) (Q : Price D) (p : ℝ)
    {U : Type} (eval : U → C ⥤ D) (s : Finset U) (k : ℝ) : Prop :=
  (∀ u, (eval u).Additive) ∧ 0 < k ∧
    ∀ ⦃X Y⦄ (a : X ⟶ Y) (ε : ℝ), 0 ≤ ε →
      (∀ u ∈ s, Q.Low 0 ((eval u).obj Y) ∧ Q.rk p ((eval u).map a) ≤ ε) →
      R.rk f a ≤ k * ε

lemma Hifi.hears {C D : TriCat.{0}} {R : Price C} {Q : Price D} {f p : ℝ}
    {U : Type} {eval : U → C ⥤ D} {s : Finset U} {k : ℝ}
    (hi : Hifi R f Q p eval s k)
    {M K : Type} {tests : M → Prop} {X Y : C} {Z : K → C}
    {a : M → (X ⟶ Y)} {b : M → ∀ i, X ⟶ Z i} {ε : ℝ} (pos : 0 ≤ ε)
    (e : ∀ u ∈ s, Echo Q tests (fun m => (eval u).map (a m))
      (fun m i => (eval u).map (b m i)) p ε)
    (ι : Type) [Fintype ι] (m : ι → M) (hm : ∀ j, tests (m j))
    (W : C) (g : ι → (W ⟶ X)) :
    let A := ∑ j, g j ≫ a (m j)
    let B i := ∑ j, g j ≫ b (m j) i
    (A = 0 → ∀ i, R.rk f (B i) ≤ 0) ∧ ((∀ i, B i = 0) → R.rk f A ≤ k * ε) := by
  have := hi.1
  intro A B
  have coord {u : U} {i : K} {t : (eval u).obj Y ⟶ (eval u).obj (Z i)}
      (h : ∀ m, tests m → (eval u).map (a m) ≫ t = (eval u).map (b m i)) :
      (eval u).map A ≫ t = (eval u).map (B i) := by
    simp [A, B, sum_comp, h _ (hm _)]
  constructor
  · intro z i
    refine (hi.2.2 _ _ le_rfl fun u hu => ?_).trans (by simp)
    obtain ⟨-,low,t,h,-⟩ := e u hu
    exact ⟨low i, by rw [← coord (fun m hm => h m hm i), z]; simp⟩
  · intro z
    refine hi.2.2 _ _ pos fun u hu => ?_
    obtain ⟨low,-,t,h,b⟩ := e u hu
    exact ⟨low, b _ _ fun i => by rw [coord (fun m hm => h m hm i), z]; simp⟩

variable {G : Sweep.Grid} {X Y : RatSlot} {f : ℝ}
    {P : Partner Y f} {h : Colors Y} {E : Edge G X Y 0} {F : Film E P h}


lemma hears_of_echo {V : X.Act} {pos : Cooled G X V} {W : Rack F.B} {σ : h.Index}
    {tests : (E.S ⟶ E.S) → Prop} {η c : ℝ}
    {D : TriCat.{0}} {Q : Price D} {p : ℝ}
    {U : Type} {eval : U → Y.Act ⥤ D} {s : Finset U} {k : ℝ}
    (hi : Hifi (Y.P I) f Q p eval s k)
    {ε : ℝ} (epos : 0 ≤ ε) (tiny : k * ε ≤ η)
    {K : Type} [Fintype K] {C : K → P.Left}
    (bound : (∑ i, P.rank (C i)) ≤ c)
    (l : (E.S ⟶ E.S) → ∀ i : K, W.J → Mor (F.A σ ⟨_,pos⟩) (C i))
    (e : ∀ u ∈ s, Echo Q tests (fun m => (eval u).map (clause F pos σ m))
      (fun m (i : K × W.J) => (eval u).map
        (P.op.map (l m i.1 i.2) (W.via i.2)).unheart) p ε) :
    Hears F W pos σ tests η c := by
  refine ⟨K, inferInstance, C, l, bound, fun ι _ m hm Z g => ?_⟩
  have h := hi.hears epos e ι m hm Z g
  exact ⟨fun z i j => h.1 z (i,j), fun z => (h.2 fun i => z i.1 i.2).trans tiny⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera
