module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pane
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Ring
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Length
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Stone
import OAI.NumberTheory.Langlands.BlochKato.TP.CapLimit

/-!
# Stone cap sections

Use a countable tower of radii.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

open Local Studio

open Function DC

variable {E : Point} {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable (F : Fabric E.R D) (S : List (ℝ →+o D)) (K : Set D) (d : D)

private lemma nat_ext {x y : F.cap S K d}
    (h : ∀ n : ℕ, (F.capEval S K d n (Nat.cast_nonneg n)).f x =
      (F.capEval S K d n (Nat.cast_nonneg n)).f y) : x = y :=
  F.cap_ext_cofinal S K d fun t _ => ⟨_,Nat.cast_nonneg _,Nat.le_ceil t,h _⟩

theorem stone_cap (i : ℤ) (h : ∀ t, 0 ≤ t → E.Stone ((F.slot (panes S K t) d).cycles i)) :
    E.Stone ((F.cap S K d).cycles i) := by
  let X (n : ℕ) := (F.slot (panes S K n) d).cycles i
  let f : (F.cap S K d).cycles i →ₗ[E.R] (∀ n, X n) :=
    LinearMap.pi fun n => (F.capEval S K d n (Nat.cast_nonneg n)).cycles i
  let r {m n : ℕ} (l : m ≤ n) : X n →ₗ[E.R] X m :=
    (F.panesTo S K d (Nat.cast_nonneg m) (Nat.cast_le.mpr l)).map.cycles i
  have st (n : ℕ) : E.Stone (X n) := h _ (Nat.cast_nonneg n)
  have p := Point.Stone.pi st
  refine p.sub (E.equivar_linearMap f) (fun x y e => Subtype.ext <|
    F.nat_ext S K d fun n => congrArg Subtype.val (congrFun e n)) ?_
  have range : Set.range f = ⋂ m, ⋂ n, ⋂ (l : m ≤ n), {a | r l (a n) = a m} := by
    ext a
    simp only [Set.mem_iInter,Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y,rfl⟩ m n l
      exact Subtype.ext (F.capEval_short S K d (Nat.cast_nonneg m) (Nat.cast_le.mpr l) _)
    intro q
    let y := F.capMkNat S K d (fun n => (a n).1)
      (fun l => congrArg Subtype.val (q _ _ l))
    have eq (n : ℕ) : (F.capEval S K d n (Nat.cast_nonneg n)).f y = (a n).1 :=
      by unfold y; erw [capEval_mkNat]
    refine ⟨⟨y,F.nat_ext S K d fun n => ?_, F.nat_ext S K d fun n => ?_⟩,
      funext fun n => Subtype.ext (eq n)⟩
    · rw [← Hom.p_f,eq]
      exact (a n).2.1
    · rw [← Hom.d_f,eq,map_zero]
      exact (a n).2.2
  rw [range]
  exact p.iInter fun m => p.iInter fun n => p.iInter fun l =>
    p.equalizer (st m) (fun _ _ => E.equivar_linearMap (r l) _ _) (fun _ _ => rfl)

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
