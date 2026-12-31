module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Push
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.AdicPeel

/-! # Leray ladders for adic systems -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory

variable {ℓ : ℕ} {X Y Z : Spc} {S : Site}

namespace Adic

/--
An exact row used at each stage of a Leray ladder:
```
   A0 ≅ B0
   0 → A1 → B1 → C0 → A2 → B2 → C1 → A3 → ⋯
```
-/
structure Rung (A B C : ℕ → Adic ℓ S Y) where
  enter (j) : (A j).Hom (B j)
  leave (j) : (B (j+1)).Hom (C j)
  delta (j) : (C j).Hom (A (j+2))
  bijective : (enter 0).Bijective
  injective : (enter 1).Injective
  exact_B (j) : Exact (enter (j+1)) (leave j)
  exact_C (j) : Exact (leave j) (delta j)
  exact_A (j) : Exact (delta j) (enter (j+2))

/--
A Leray ladder (in lieu of a spectral sequence).
`node i j` is the result in total degree i+j using rows ≥ i.
Each rung computes this in terms of row i and node (i+1),
using a long exact sequence.
-/
structure Ladder (row : ℕ → ℕ → Adic ℓ S Y) (total : ℕ → Adic ℓ S Y) where
  node : ℕ → ℕ → Adic ℓ S Y
  rung (i) : Rung (row i) (node i) (node (i+1))
  start (j) : (total j).Iso (node 0 j)

end Adic

namespace ProCoeff

variable (S) (f : X ⟶ Y)

open Adic

private theorem rung_ses {K L M : ProCoeff ℓ X}
    {a : K.Hom L} {b : L.Hom M} (s : ProCoeff.SES a b)
    {A C : ℕ → Adic ℓ S Y}
    (z : (K.image S f 0).Vanishes)
    (z' : (K.image S f 1).Vanishes)
    (h : ∀ j, (A j).Iso (L.image S f j))
    (k : ∀ j, (C j).Iso (K.image S f (j+2))) :
    Nonempty (Rung A (M.image S f) C) := by
  choose u hu using h
  choose v hv using k
  exact ⟨{
    enter j := (b.image S f j).comp (u j)
    leave j := (hv j).symm.comp (s.δimage S f (j+1))
    delta j := ((hu _).symm.comp (a.image S f _)).comp (v j)
    bijective := (Adic.Hom.bijective
      ((s.image_exact_middle S f 0).injective z)
      ((s.image_exact_right S f 0).surjective z')).comp (hu 0)
    injective := ((s.image_exact_middle S f 1).injective z').comp (hu 1).injective
    exact_B j := ((s.image_exact_right S f _).pre (hu _).surjective).post
      (hv j).bijective_symm.injective
    exact_C j := ((s.image_exact_left S f _).post
      (hu _).bijective_symm.injective).middle (hv j)
    exact_A j := ((s.image_exact_middle S f _).middle (hu _)).pre (hv j).surjective
  }⟩

private theorem rung_peel (B : ProCoeff ℓ X) {A : ℕ → Adic ℓ S Y}
    (h : ∀ j, (A j).Iso ((B.coh S 0).image f j)) :
    Nonempty (Rung A (B.image S f) (B.peel.image S f)) := by
  apply rung_ses S f B.toPeel.fiberSES
  · exact image_shift_zero S f _
  · exact (B.peel.image_shift_zero S f).iso (B.peel.shift.image_shift S f 0)
  · exact fun j => (h j).trans (B.image_head S f j)
  · exact fun j => (B.peel.image_shift S f j).trans (B.peel.shift.image_shift S f _)

variable (B : ProCoeff ℓ X)

theorem exists_ladder :
    Nonempty (Ladder (fun i => (B.coh S i).image f) (B.image S f)) :=
  ⟨{ node i := (B.tail i).image S f
     rung i := Classical.choice (by
       rw [tail]
       exact rung_peel S f _ fun j => (B.coh_tail S i 0).image f j)
     start j := by rw [tail] }⟩

lemma Descent.ladder {B : ProCoeff ℓ X} {S} (h : B.Descent S) :
    Nonempty (Ladder (fun i => (B.coh S i).image f) ((B.push f).coh S)) := by
  obtain ⟨t⟩ := B.exists_ladder S f
  exact ⟨{ t with start := fun j => Iso.trans ⟨_,h.intoImage f j⟩ (t.start j) }⟩

end ProCoeff

namespace Adic

theorem exists_ladder (A : Adic ℓ S X) (f : X ⟶ Y) (g : Y ⟶ Z) :
    Nonempty (Ladder (fun i => (A.image f i).image g) (A.image (f ≫ g))) := by
  obtain ⟨t⟩ := (A.dp f).exists_ladder S g
  exact ⟨{ t with start := fun j => (A.image_dp f g j).trans (t.start j) }⟩
/-! ## Dévissage -/

variable {A B C : Adic ℓ S X}

lemma Hom.Injective.exact_zero {b : B.Hom C} (h : b.Injective) : Exact (0 : A.Hom B) b := by
  intro n p x
  exact ⟨fun hx => ⟨0,(h n p (hx.trans (map_zero ((b.app n).pt p)).symm)).symm⟩,
    by rintro ⟨y,rfl⟩; exact map_zero ((b.app n).pt p)⟩

lemma Hom.Surjective.exact_zero {a : A.Hom B} (h : a.Surjective) : Exact a (0 : B.Hom C) :=
  fun n p x => ⟨fun _ => h n p x,fun _ => rfl⟩

/-- Closure under taking the center term of an exact sequence of length 5. -/
def FiveClosed (P : Adic ℓ S X → Prop) :=
  ∀ ⦃A B C D E : Adic ℓ S X⦄
    ⦃a : A.Hom B⦄ ⦃b : B.Hom C⦄ ⦃c : C.Hom D⦄ ⦃d : D.Hom E⦄,
    Exact a b → Exact b c → Exact c d → P A → P B → P D → P E → P C

variable {P : Adic ℓ S X → Prop}

lemma FiveClosed.iso (h : FiveClosed P) (e : A.Iso B) (p : P A) : P B := by
  obtain ⟨_,f⟩ := e
  exact h f.injective.exact_zero f.surjective.exact_zero
    A.bijective_id.injective.exact_zero p p p p

namespace Ladder

variable {row : ℕ → ℕ → Adic ℓ S X} {total : ℕ → Adic ℓ S X} (t : Ladder row total)
include t

lemma five_node (h : FiveClosed P) (p : ∀ i j, P (row i j)) (i j) : P (t.node i j) := by
  induction j using Nat.strong_induction_on generalizing i with
  | h j ih =>
    cases j with
    | zero => exact h.iso ⟨_,(t.rung i).bijective⟩ (p ..)
    | succ j =>
      cases j with
      | zero =>
        exact h (t.rung i).injective.exact_zero ((t.rung i).exact_B 0) ((t.rung i).exact_C 0)
          (p i 1) (p i 1) (ih _ (by omega) _) (p i 2)
      | succ j =>
        exact h ((t.rung i).exact_A j) ((t.rung i).exact_B _) ((t.rung i).exact_C _)
          (ih _ (by omega) _) (p ..) (ih _ (by omega) _) (p ..)

lemma five_total (h : FiveClosed P) (p : ∀ i j, P (row i j)) (j) : P (total j) :=
  h.iso (t.start j).symm (t.five_node h p 0 j)

/-- Diagonal dévissage, optionally inside an ambient class P. -/
lemma diagonal_in (h : FiveClosed P) (p : ∀ i j, P (row i j))
    (n : ℕ) (Q : Adic ℓ S X → Prop)
    (step : ∀ ⦃A B C : Adic ℓ S X⦄ ⦃a : A.Hom B⦄ ⦃b : B.Hom C⦄,
      Exact a b → P A → P B → P C → Q A → Q C → Q B)
    (q : ∀ i j, i+j=n → Q (row i j)) :
    Q (total n) := by
  have iso {A B} (e : A.Iso B) (pa : P A) (qa : Q A) : Q B := by
    obtain ⟨_,a⟩ := e
    exact step a.surjective.exact_zero pa (h.iso ⟨_,a⟩ pa) pa qa qa
  have r (i j) (d : i+j=n) : Q (t.node i j) := by
    induction j generalizing i with
    | zero => exact iso ⟨_,(t.rung i).bijective⟩ (p ..) (q _ _ d)
    | succ j ih =>
      exact step ((t.rung i).exact_B j)
        (p ..) (t.five_node h p _ _) (t.five_node h p _ _)
        (q _ _ d) (ih _ (by omega))
  exact iso (t.start n).symm (t.five_node h p _ _) (r 0 n (zero_add _))

lemma diagonal (n : ℕ) (Q : Adic ℓ S X → Prop)
    (step : ∀ ⦃A B C : Adic ℓ S X⦄ ⦃a : A.Hom B⦄ ⦃b : B.Hom C⦄,
      Exact a b → Q A → Q C → Q B)
    (q : ∀ i j, i+j=n → Q (row i j)) :
    Q (total n) :=
  t.diagonal_in (P := fun _ => True) (by intro; intros; trivial)
    (fun _ _ => trivial) n Q (fun _ _ _ _ _ s _ _ _ => step s) q

end Ladder

end Adic

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
