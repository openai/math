module

public import OAI.NumberTheory.BSD.C14.Box.PointDefs
public import OAI.NumberTheory.BSD.Central.Point.Good
public import OAI.NumberTheory.BSD.C04.Panel.Rect
public import OAI.NumberTheory.BSD.C14.Dual.PlaceDefs
public import OAI.NumberTheory.BSD.C04.LocalEval.Defs
import OAI.NumberTheory.BSD.C14.Dual.Sat
import OAI.NumberTheory.BSD.C04.LocalEval.PlacePoint
import OAI.NumberTheory.BSD.C14.Box.Point
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Product decomposition from packet tables

Given a finite family of columns on Z, tabulating one cut per label.
Suppose at each point the columns are equal-depth partition packets of
pairwise commuting panels. The product decomposition exists generically
and specializes to give the corresponding decomposition at each point:
the components specialize inside their counterparts, thus equally by
total length. If all entries are rational then so are the components.
Here we extract just the conclusions needed for the recurrence.
-/

public section

namespace OAI.NumberTheory.BSD.C14
open HeckeWeil.AR ShaFiniteness Stage Obj
open scoped HeckeWeil.AR.DualLen

variable {A : AC} [A.Tensor] {I L G R : Type*}
  [Fintype I] [DecidableEq I] [Fintype L] [Nonempty L]
  [Infinite G]
  (Z : A.Bundle) (tab : I → L → Z.DCut)

omit [Nonempty L] in
private theorem span_of_blocks (P : A.Point)
    (b : Blocks Z.DCut (I → L)) (h : ∀ σ i, b.block σ ≤ tab i (σ i))
    (c : Blocks (P.obj Z).DCut (I → L))
    (k : ∀ σ, c.block σ = ⨅ i, P.dspec Z (tab i (σ i))) :
    (⨆ σ, P.dspec Z (b.block σ)) = ⊤ := by
  have f σ : P.dspec Z (b.block σ) ≤ c.block σ := by
    rw [k σ]
    exact le_iInf fun i => P.dspec_mono Z (h σ i)
  have e : ∑ σ, len (P.dspec Z (b.block σ)) = ∑ σ, len (c.block σ) := by
    simp_rw [P.len_dspec, b.mass, c.mass]
    change len (⊤ : Z.DCut) = len (⊤ : (P.obj Z).DCut)
    rw [← P.dspec_top Z, P.len_dspec]
  have eq σ : P.dspec Z (b.block σ) = c.block σ :=
    eq_of_len_eq (f σ) ((Finset.sum_eq_sum_iff_of_le
      (fun τ _ => len_mono (f τ))).mp e σ (Finset.mem_univ _))
  exact (iSup_congr eq).trans c.cover

theorem table_blocks [AC.BarePlace.EvalGap] [A.TorsionComplete]
    (g : L ↪ G) (v : R → A.Place)
    (panels : ∀ (P : A.Point), P.Good v →
      ∃ p : I → Panel (P.obj Z).DCut G,
      (Pairwise fun i j => (p i).Comm (p j)) ∧
      ∀ i x, (p i).pkt (g x) ((p i).width / Fintype.card L) = P.dspec Z (tab i x))
    (ht : ∀ i x, Z.DGood (tab i x)) :
    ∃ b : Blocks Z.DCut (I → L),
      (∀ σ i, b.block σ ≤ tab i (σ i)) ∧
      (∀ σ, Z.DGood (b.block σ)) ∧
      ∀ r t, 0 < t → (⨆ σ, (v r).dspec t Z (b.block σ)) = ⊤ := by
  have point (P : A.Point) (hp : P.Good v) :
      ∃ b : Blocks (P.obj Z).DCut (I → L),
        ∀ σ, b.block σ = ⨅ i, P.dspec Z (tab i (σ i)) := by
    obtain ⟨p, c, h⟩ := panels P hp
    have full i : (∑ _x : L, max ((p i).width / Fintype.card L) 0) = (p i).width := by
      have n : 0 < (Fintype.card L : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      simp [max_eq_left (div_pos (p i).pos n).le, mul_div_cancel₀ _ n.ne']
    refine ⟨Panel.blocksRect c (fun _ => g) (fun i _ => (p i).width / Fintype.card L)
      full, fun σ => ?_⟩
    exact iInf_congr fun i => h i (σ i)
  obtain ⟨b, hb⟩ : ∃ b : Blocks Z.DCut (I → L), ∀ σ, b.block σ = ⨅ i, tab i (σ i) :=
    point _ (A.genPoint_good v)
  have h σ i : b.block σ ≤ tab i (σ i) := by rw [hb]; exact iInf_le _ i
  refine ⟨b, h, fun σ => ?_, fun r t ht => ?_⟩
  · rw [hb]
    exact Z.dgood_iInf (fun _ => ht ..)
  · obtain ⟨c, k⟩ := point _ (AC.Place.point_good v r t ht)
    apply ((v r).dcutK t Z).injective
    rw [map_iSup, map_top]
    exact span_of_blocks Z tab _ b h c k

end OAI.NumberTheory.BSD.C14
