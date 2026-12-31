module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Track
public import OAI.NumberTheory.Langlands.LatticeModifications.Chain

/-!
# Paths on independent steps

A track is characterized by its endpoints; they are related by one
step in each active color, and equal in each inactive color.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
open LatticeModifications Step

variable {n : ℕ} {E X : Type}

namespace Track

/-- Endpoint relation, given a single-color down-step relation. -/
def Ends (R : ℕ → X → X → Prop) (r : ℕ) (P : Set E) (d : Bool) (x y : E → X) : Prop :=
  (∀ σ : P, if d then R r (x σ) (y σ) else R r (y σ) (x σ)) ∧ ∀ σ ∉ P, x σ = y σ

variable {R : ℕ → X → X → Prop} {r : ℕ} {P : Set E} {d : Bool} {x y : E → X}

lemma Ends.rev (h : Ends R r P d x y) : Ends R r P (!d) y x :=
  ⟨by cases d <;> exact h.1, fun σ hs => (h.2 σ hs).symm⟩

variable {A : Word n E} (t : Track r P d A)

def departed (i : ℕ) (σ : E) : Prop :=
  ∃ e : σ ∈ P, (t.pos ⟨σ, e⟩).val < i

lemma departed_mono {i j σ} (h : i ≤ j) : t.departed i σ → t.departed j σ
  | ⟨e, g⟩ => ⟨e, lt_of_lt_of_le g h⟩

lemma departed_iff (i : ℕ) (σ : P) : t.departed i σ ↔ (t.pos σ).val < i :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨σ.property, h⟩⟩

lemma departed_toggle (i : Fin A.length) (σ : E) :
    (¬ t.departed i σ ∧ t.departed (i.val + 1) σ) ↔ σ = (A.get i).factor := by
  obtain ⟨τ, rfl⟩ := t.pos.surjective i
  rw [t.get]
  change _ ↔ σ = τ.val
  constructor
  · rintro ⟨h, e, g⟩
    have h' : ¬ (t.pos ⟨σ, e⟩).val < (t.pos τ).val := fun ht => h ⟨e, ht⟩
    exact congrArg Subtype.val (t.pos.injective (show t.pos ⟨σ, e⟩ = t.pos τ by omega))
  · rintro rfl; rw [t.departed_iff, t.departed_iff]; omega

lemma path_const (c : Path (Rel R) A) {i j : ℕ} (h : i ≤ j) (σ : E)
    (e : t.departed j σ → t.departed i σ) : c.v i σ = c.v j σ := by
  induction j, h using Nat.le_induction with
  | base => rfl
  | succ j h ih =>
    rw [ih (e ∘ t.departed_mono (Nat.le_succ _))]
    by_cases hj : j < A.length
    · refine (c.edge j hj).inactive σ (fun eq => ?_)
      obtain ⟨n, y⟩ := (t.departed_toggle ⟨j, hj⟩ σ).mpr eq
      exact n (t.departed_mono h (e y))
    · rw [c.v_last _ (by omega), c.v_last _ (by omega)]

lemma path_src (c : Path (Rel R) A) {i σ} (h : ¬ t.departed i σ) :
    c.v i σ = c.src σ := by
  rw [← c.v_zero]
  exact (t.path_const c (Nat.zero_le i) σ (fun e => False.elim (h e))).symm

lemma path_tgt (c : Path (Rel R) A) {i σ} (h : t.departed i σ) :
    c.v i σ = c.tgt σ := by
  rw [← c.v_last (i + A.length) (by omega)]
  exact t.path_const c (by omega) σ fun _ => h

include t in
lemma path_ext {c c' : Path (Rel R) A} (hs : c.src = c'.src) (ht : c.tgt = c'.tgt) :
    c = c' := by
  refine Path.ext fun i => ?_
  funext σ
  by_cases h : t.departed i σ
  · rw [t.path_tgt c h, t.path_tgt c' h, ht]
  · rw [t.path_src c h, t.path_src c' h, hs]

include t in
lemma ends (c : Path (Rel R) A) : Ends R r P d c.src c.tgt := by
  refine ⟨fun σ => ?_, fun σ hn => ?_⟩
  · let i := t.pos σ
    have h : Rel R (A.get i) (c.v i) (c.v (i.val+1)) := c.edge _ i.isLt
    rw [t.get] at h
    have e : ¬ t.departed i σ ∧ t.departed (i.val+1) σ := by
      rw [t.departed_iff, t.departed_iff]; exact ⟨lt_irrefl _, Nat.lt_succ_self _⟩
    rw [← t.path_src c e.1, ← t.path_tgt c e.2]
    exact h.active
  · rw [← c.v_length, t.path_src c (fun ⟨e, _⟩ => hn e)]

open Classical in
def path (h : Ends R r P d x y) : Path (Rel R) A where
  src := x
  tgt := y
  v i σ := if t.departed i σ then y σ else x σ
  v_zero := by funext σ; simp [departed]
  v_last i hi := by
    funext σ
    split
    · rfl
    · rename_i hn
      exact h.2 _ (fun e => hn ⟨e, lt_of_lt_of_le (Fin.isLt _) hi⟩)
  edge := by
    suffices ∀ i : Fin A.length, Rel R (A.get i)
        (fun σ => if t.departed i σ then y σ else x σ)
        (fun σ => if t.departed (i.val+1) σ then y σ else x σ)
      from fun i hi => this ⟨i, hi⟩
    intro i
    constructor
    · obtain ⟨σ, rfl⟩ := t.pos.surjective i
      simpa [t.get σ, t.departed_iff, -List.get_eq_getElem] using h.1 σ
    · intro σ hs
      have e : t.departed i σ ↔ t.departed (i.val+1) σ :=
        ⟨t.departed_mono (Nat.le_succ _), fun h => by
          by_contra hn; exact hs ((t.departed_toggle i σ).mp ⟨hn, h⟩)⟩
      simp only [e]

open CategoryTheory AG

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {S : Space k}

include t in
lemma chain_ext {f g : S ⟶ chain p k A}
    (hs : f ≫ chain.src .. = g ≫ chain.src ..)
    (ht : f ≫ chain.tgt .. = g ≫ chain.tgt ..) :
    f = g :=
  Space.hom_ext fun _ z => t.path_ext (congrArg (·.app z) hs) (congrArg (·.app z) ht)

/-- Map to the chain space, given endpoints. -/
def liftPath (f g : S ⟶ latSpace p k n E)
    (h : ∀ {C} (z : S C), Ends lat.Down r P d (f.app z) (g.app z)) :
    S ⟶ chain p k A where
  app z := t.path (h z)
  naturality φ z := t.path_ext (f.naturality φ z) (g.naturality φ z)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Track
