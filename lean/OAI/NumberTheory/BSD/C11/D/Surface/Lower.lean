module

public import OAI.NumberTheory.BSD.C11.D.Surface.Mesh
import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.Exact

/-!
# Deterministic lower estimate

Insert one graph condition at a time. Each costs a gap on that graph row.
We bound the join part of the gap via evaluations at its crossings.
This avoids gluing sections on union divisors.
-/

set_option autoImplicit false
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

namespace OAI.NumberTheory.BSD.C11.D.Surface

variable {ι : Type} [Fintype ι]

/-- Changing one vertex. -/
private lemma pairBonus_sub {L : Type*} [RankLat L]
    (r : ι → ℤ) (F F' : ι → L) (i : ι)
    (he : ∀ j, j ≠ i → F j = F' j) :
    pairBonus r F - pairBonus r F' =
      ∑ j, ((r i : ℝ) - r j)^2 * (len (F i ⊓ F j) - len (F' i ⊓ F j)) := by
  let w (a b : ι) := ((r a : ℝ) - r b)^2
  let f (X Y : ι → L) := ∑ a, ∑ b, w a b * len (X a ⊓ Y b)
  have symm (X Y) : f X Y = f Y X := by
    unfold f
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by
      rw [inf_comm]
      congr 1
      unfold w
      ring
  let d := ∑ j, w i j * (len (F i ⊓ F j) - len (F' i ⊓ F j))
  have step (Y) (hY : ∀ j, j ≠ i → F j = Y j) : f F Y - f F' Y = d := by
    unfold f
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hij : j = i
      · subst j; simp [w]
      · rw [hY j hij, mul_sub]
    · intro j _ hij
      rw [he j hij, sub_self]
  change f F F / 2 - f F' F' / 2 = d
  linarith only [step F (by intros; rfl), step F' he, symm F F']

private lemma bonus_sub {L : Type*} [RankLat L]
    (r : ι → ℤ) (u : ι → L → ℝ) (F F' : ι → L) (i : ι)
    (he : ∀ j, j ≠ i → F j = F' j) :
    bonus r u F - bonus r u F' = u i (F i) - u i (F' i) +
      ∑ j, ((r i : ℝ) - r j)^2 * (len (F i ⊓ F j) - len (F' i ⊓ F j)) := by
  rw [bonus, bonus, add_sub_add_comm, pairBonus_sub r F F' i he, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  intro j _ hj
  rw [he j hj, sub_self]

variable {T : Type} [AddCommGroup T] [Sites T] {C : Stage} [C.Full] {V : C.Obj}

namespace Mesh

variable {n : ℤ} {r : ι → ℤ} {h v : Wing T V} {g : ι → Wing T V}
variable (M : Mesh n r h v g) (b : ι → T) (u : ι → V.Cut → ℝ)

private lemma one_graph (F F' : ι → V.Cut) (i : ι) (ht : F i = ⊤)
    (he : ∀ j, j ≠ i → F j = F' j) (hs : Separated (r i) (b i) r b)
    (hi : u i (F' i) + crosses r i * len (F' i) ≤
      len ((M.graph i (b i)).row.thru (F' i)))
    (htop : ∀ J : Finset T, (J.card : ℤ) = crosses r i →
      len ((M.graph i (b i)).row.test J ⊥) ≤ u i ⊤) :
    len (M.zone b F) - len (M.zone b F') ≤ bonus r u F - bonus r u F' := by
  let A := (M.graph i (b i)).row
  let X := (M.graph i (b i)).restr.map (M.zone b F)
  let Y := F' i
  let Z := A.thru Y
  let w (j : ι) := ((r i : ℝ) - r j)^2
  have hk : len (X ⊔ Z) ≤ u i ⊤ + ∑ j, w j * len (Y ⊔ F j) := by
    refine hs.knot_bound A _ ⊤ (fun j => Y ⊔ F j) ?_ le_top _ (by simpa [A, crosses] using htop)
    intro j z e
    rw [Stage.Obj.Hom.map_sup]
    refine sup_le ?_ ((A.map_eval_thru_le _ _).trans le_sup_left)
    have : (A.eval z).map X =
        (M.sheet.eval (b i + r i • z, z)).map (M.zone b F) :=
      (M.graph i (b i)).eval _ _
    rw [this, e]
    exact (M.map_zone_le b F j z).trans le_sup_right
  calc
    _ ≤ len (X ⊔ Z) - len Z := by
      rw [← gap_eq_sup]
      exact M.zone_change b F F' i fun j h' => (he j h').le
    _ ≤ _ := by
      refine le_trans (sub_le_sub hk hi) (le_of_eq ?_)
      rw [bonus_sub r u F F' i he, ht, add_sub_add_comm]
      congr 1
      have : (crosses r i : ℝ) = ∑ j, w j := by simp [crosses,w]
      rw [this, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [top_inf_eq, ← mul_sub]
      congr 1
      change len (Y ⊔ F j) - len Y = len (F j) - len (Y ⊓ F j)
      linarith only [len_val Y (F j)]

/-- Lower estimate for all graphs simultaneously. -/
public theorem lower (F : ι → V.Cut) (B : ℝ)
    (hs : ∀ i, Separated (r i) (b i) r b)
    (hi : ∀ i, u i (F i) + crosses r i * len (F i) ≤
      len ((M.graph i (b i)).row.thru (F i)))
    (htop : ∀ i (J : Finset T), (J.card : ℤ) = crosses r i →
      len ((M.graph i (b i)).row.test J ⊥) ≤ u i ⊤)
    (hB : B + bonus r u (fun _ => ⊤) ≤ M.sheet.W.vol) :
    B + bonus r u F ≤ len (M.zone b F) := by
  classical
  let G (s : Finset ι) (i : ι) := if i ∈ s then F i else ⊤
  suffices ∀ s, B + bonus r u (G s) ≤ len (M.zone b (G s)) by
    simpa [G] using this Finset.univ
  intro s
  induction s using Finset.induction with
  | empty =>
    rw [show G ∅ = (fun _ => ⊤) by simp [G], zone_top]
    exact hB
  | @insert i s his IH =>
    have key := M.one_graph b u (G s) (G (insert i s)) i (by simp [G, his])
      (fun j h => by simp [G, h]) (hs i) (by simpa [G] using hi i) (htop i)
    linarith only [IH, key]

end Mesh
end OAI.NumberTheory.BSD.C11.D.Surface
