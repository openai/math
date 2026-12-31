module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Chern
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Fall.Components
import Mathlib.Order.KonigLemma

/-! # Specialization by turning a pull around -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

namespace Fall

open CategoryTheory Function NumberTheory.Langlands.AG Space

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y Z W : Spc}

private lemma sequence {A : ℕ → Type*} [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (f : ∀ i, A (i + 1) → A i) :
    ∃ x : ∀ i, A i, ∀ i, f i (x (i + 1)) = x i := by
  let p {i j} (h : i ≤ j) : A j → A i := Nat.leRecOn h (fun d => d ∘ f _) id
  have r (i) : p (le_refl i) = id := Nat.leRecOn_self ..
  have s {i j} (h : i ≤ j) : p (Nat.le_succ_of_le h) = p h ∘ f j := Nat.leRecOn_succ h ..
  have t {i j k} (h : i ≤ j) (l : j ≤ k) : ∀ a, p h (p l a) = p (h.trans l) a := by
    induction l using Nat.leRec with
    | refl => rw [r]; intro; rfl
    | le_succ_of_le l ih =>
      rw [s l, s (h.trans l)]
      exact fun _ => ih _
  obtain ⟨x, h⟩ := exists_seq_forall_proj_of_forall_finite p (by intros; rw [r]; rfl) @t
    (fun _ _ => Set.toFinite _)
  refine ⟨x, fun i => ?_⟩
  have e := h (Nat.le_succ i)
  rw [s le_rfl, r] at e
  exact e

/-- Choose an orientation (compatible system of roots of unity) by
compactness; split geometric point gives finite nonempty choices at each level. -/
lemma wheel_exists (p : etale.Pt X) (hp : p.Split) (inv : (ℓ : p.F) ≠ 0) :
    Nonempty (Mu.Wheel X ℓ) := by
  have ne n : Nonempty (Mu.Basis X (ℓ ^ (n + 1))) := by
    obtain ⟨U, i, oi, ⟨b⟩, q, rfl⟩ :=
      Mu.near_basis (n := ℓ ^ (n + 1)) p (by rw [Nat.cast_pow]; exact pow_ne_zero _ inv)
    obtain ⟨s, -⟩ := hp ⟨_, _, oi, q.x, rfl⟩
    exact ⟨b.pull s⟩
  have fin n : Finite (Mu.Basis X (ℓ ^ (n + 1))) := by
    let m := ℓ ^ (n + 1)
    obtain ⟨b⟩ := ne n
    refine Finite.of_injective (fun a => b.coord p (a.pt p)) ?_
    intro a c h
    have g := (Mu X m).split_eval p hp
    have e : (⟨a.pt, a.mem⟩ : (Mu X m).Γ) = ⟨c.pt, c.mem⟩ := by
      apply g.injective
      change a.pt p = c.pt p
      replace h := congrArg (b.scale p) h
      rwa [b.scale_coord, b.scale_coord] at h
    exact Mu.Basis.ext (congrArg Subtype.val e)
  obtain ⟨x, h⟩ := sequence (A := fun n => Mu.Basis X (ℓ ^ (n + 1)))
    (fun _ b => b.down (pow_dvd_pow _ (Nat.le_succ _)))
  exact ⟨⟨x, h⟩⟩

/-- Cohomology pulls back isomorphically. -/
def Back (ℓ : ℕ) [Fact ℓ.Prime] (i : Y ⟶ X) : Prop :=
  ∀ n, Bijective (pull ℓ i n)

namespace Back

variable {i : Y ⟶ X} (h : Back ℓ i)

def linear (h : Back ℓ i) (n : ℕ) :=
  (LinearEquiv.ofBijective _ (h n)).symm

lemma linear_pull {n} (u) :
    h.linear n (pull ℓ i n u) = u :=
  (LinearEquiv.ofBijective _ (h n)).symm_apply_apply u

def lift (h : Back ℓ i) : (H ℓ Y).Hom (H ℓ X) where
  f n := (h.linear n).toLinearMap
  map_one := by
    change h.linear 0 (H ℓ Y).one = _
    rw [← (pull ℓ i).map_one, linear_pull]
  map_cup := by
    intro m n k e u v
    change h.linear k ((H ℓ Y).cup e u v) =
      (H ℓ X).cup e (h.linear m u) (h.linear n v)
    obtain ⟨a, rfl⟩ := (h m).2 u
    obtain ⟨b, rfl⟩ := (h n).2 v
    rw [← (pull ℓ i).map_cup, linear_pull, linear_pull, linear_pull]

/-- From a good fiber (or any `Back`) across to anything mapping
to the total space, e.g., another fiber. -/
def along (h : Back ℓ i) (j : Z ⟶ X) : (H ℓ Y).Hom (H ℓ Z) :=
  (pull ℓ j).comp h.lift

lemma along_pull (j : Z ⟶ X) {n} (u) :
    h.along j n (pull ℓ i n u) = pull ℓ j n u :=
  congrArg (pull ℓ j n) (h.linear_pull u)

lemma along_nat {j : Z ⟶ X}
    {X' Y' Z' : Spc} {i' : Y' ⟶ X'} {j' : Z' ⟶ X'}
    {a : Y ⟶ Y'} {b : Z ⟶ Z'} (h' : Back ℓ i') (t : X ⟶ X')
    (ha : a ≫ i' = i ≫ t) (hb : b ≫ j' = j ≫ t)
    {n} (u) :
    h.along j n (pull ℓ a n u) = pull ℓ b n (h'.along j' n u) := by
  obtain ⟨x, rfl⟩ := (h' n).2 u
  rw [along_pull, pull_pull, ha, ← pull_pull, along_pull, pull_pull, pull_pull, hb]

end Back

end Fall
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
