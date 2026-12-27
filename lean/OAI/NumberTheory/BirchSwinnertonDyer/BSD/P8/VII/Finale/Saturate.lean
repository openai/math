module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Finale.Ray
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ResidualImage.Words

/-!
# Saturating transvection axes
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Finale

open Function Set ResidualImage

variable {p : ℕ} [Fact p.Prime]
  {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {b : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p}
  {H : Subgroup (V ≃ₗ[ZMod p] V)}
  (h : Tight b H)

private def CommonNeighbor (b : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p)
    (H : Subgroup (V ≃ₗ[ZMod p] V)) :=
  ∀ x y z, x ≠ 0 → y ≠ 0 → z ≠ 0 → ∃ w, Ray H w ∧ b x w ≠ 0 ∧ b y w ≠ 0 ∧ b z w ≠ 0

include h

private lemma closed (cn : CommonNeighbor b H) {x y} (hx : Ray H x) (hy : Ray H y) :
    Ray H (x+y) := by
  by_cases e : x = 0
  · simpa [e]
  by_cases f : y = 0
  · simpa [f]
  by_cases g : x+y = 0
  · exact Or.inl g
  by_cases n : b x y ≠ 0
  · exact h.add_ray hx hy n
  obtain ⟨w,hw,a,c,t⟩ := cn _ _ _ e f g
  have neg : Ray H (-w) := by simpa using hw.smul (-1)
  rw [show x+y = (x+w) + (y + -w) by abel]
  refine h.add_ray (h.add_ray hx hw a) (h.add_ray hy neg (by simpa)) ?_
  rw [show b (x+w) (y+-w) = -b (x+y) w by
    simp [not_not.mp n,h.alt w, ← h.alt.neg y w]
    exact add_comm ..]
  exact neg_ne_zero.mpr t

theorem saturate [Finite V] (Γ : Subgroup (V ≃ₗ[ZMod p] V))
    (v : V) (r : ∀ g : Γ, Ray H (g.val v))
    (span : Submodule.span (ZMod p) (range fun g : Γ => g.val v) = ⊤)
    {d C : ℕ} (hd : 1 ≤ d) (large : Window Γ d C) (gt : 3*C^2 < p) (x) : Ray H x := by
  suffices cn : CommonNeighbor b H from by
    have mem := span.ge (Submodule.mem_top (R := ZMod p) (x := x))
    induction mem using Submodule.span_induction with
    | mem _ hx => obtain ⟨g,rfl⟩ := hx; exact r g
    | zero => exact Or.inl rfl
    | add _ _ _ _ i j => exact closed h cn i j
    | smul c _ _ i => exact i.smul c
  let bad x := {g : Γ | b x (g.val v) = 0}
  have few (y) (ny : y ≠ 0) : p*(bad y).ncard ≤ C^2 * Nat.card Γ := by
    have w : ∃ g ∈ Γ, b y (g v) ≠ 0 := by
      by_contra! a
      have : ⊤ ≤ LinearMap.ker (b y) :=
        span.ge.trans (Submodule.span_le.mpr (by rintro _ ⟨g,rfl⟩; exact a g g.prop))
      exact ny (h.nd.1 y fun x => this Submodule.mem_top)
    have e := large.zeros ((Low.entry (b y) v).mono hd) w
    rwa [Nat.card_eq_fintype_card,ZMod.card] at e
  have : Finite (V ≃ₗ[ZMod p] V) := finite_GL
  intro a u z ha hu hz
  have ne : bad a ∪ bad u ∪ bad z ≠ univ := by
    intro eq
    have c := (ncard_union_le _ (bad z)).trans
      (Nat.add_le_add_right (ncard_union_le (bad a) (bad u)) _)
    rw [eq,ncard_univ] at c
    have m := Nat.mul_le_mul_left p c
    rw [mul_add,mul_add] at m
    linarith [few a ha,few u hu,few z hz,mul_lt_mul_of_pos_right gt (Nat.card_pos (α := Γ))]
  rw [Ne,eq_univ_iff_forall] at ne
  obtain ⟨g,hg⟩ := not_forall.mp ne
  exact ⟨_,r g,fun h => hg (.inl (.inl h)), fun h => hg (.inl (.inr h)),fun h => hg (.inr h)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Finale
