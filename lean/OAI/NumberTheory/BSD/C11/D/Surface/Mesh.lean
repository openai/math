module

public import OAI.NumberTheory.BSD.C11.D.Surface.Core
public import OAI.NumberTheory.BSD.C11.D.Surface.Knots
public import OAI.NumberTheory.BSD.C11.D.Random.Row

import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.Exact

/-!
# Basic lattice calculus on the mesh
-/

public section
set_option autoImplicit false
noncomputable section
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.C11.D.Surface

variable {T ι : Type} [AddCommGroup T] [Fintype ι] {C : Stage} [C.Full] {V : C.Obj}

namespace Separated

/-- Rank bound charging the evaluations at knots, plus a residual bound on
the part vanishing there. -/
lemma knot_bound [Sites T] (A : Row T V) (X D : A.W.Cut)
    {r : ι → ℤ} {b : ι → T} {p : ℤ} {d : T} (hs : Separated p d r b)
    (F : ι → V.Cut) (hm : ∀ i z, d + p • z = b i + r i • z →
      (A.eval z).map X ≤ F i)
    (hD : X ≤ D) (B : ℝ)
    (hb : ∀ J : Finset T, (J.card : ℤ) = ∑ i, (p - r i)^2 →
      len (D ⊓ A.test J ⊥) ≤ B) :
    len X ≤ B + ∑ i, ((p : ℝ) - r i)^2 * len (F i) := by
  classical
  let K i := knots p d (r i) (b i)
  let J := Finset.univ.biUnion K
  have disj : (Finset.univ (α := ι) : Set ι).PairwiseDisjoint K :=
    fun _ _ _ _ hij => hs hij
  have card : (J.card : ℤ) = ∑ i, (p - r i)^2 := by
    simp only [J, Finset.card_biUnion disj, Nat.cast_sum, K, card_knots]
  calc
    _ = len (X ⊓ A.test J ⊥) + gap X (A.test J ⊥) := by rw [gap_eq]; ring
    _ ≤ B + ∑ z ∈ J, gap ((A.eval z).map X) ⊥ :=
      add_le_add ((len_mono (inf_le_inf_right _ hD)).trans (hb J card))
        (A.gap_test_le_sum ..)
    _ ≤ _ := by
      refine add_le_add le_rfl ?_
      rw [Finset.sum_biUnion disj]
      refine Finset.sum_le_sum fun i _ => ?_
      have c : ((K i).card : ℝ) = ((p : ℝ) - r i)^2 := by
        exact_mod_cast card_knots p d (r i) (b i)
      rw [← c, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun z hz => ?_
      rw [gap_eq, inf_bot_eq, len_bot, sub_zero]
      exact len_mono (hm i z (eq_of_knot hz))

end Separated

namespace Mesh

variable {n : ℤ} {r : ι → ℤ} {h v : Wing T V} {g : ι → Wing T V}
variable (M : Mesh n r h v g) (b : ι → T) (F : ι → V.Cut)

/-- Surface constraints on the sampled graphs. -/
def zone : M.sheet.W.Cut :=
  ⨅ i, (M.graph i (b i)).restr.comap ((M.graph i (b i)).row.thru (F i))

lemma le_zone_iff {X : M.sheet.W.Cut} :
    X ≤ M.zone b F ↔ ∀ i z, (M.sheet.eval (b i + r i • z, z)).map X ≤ F i := by
  rw [zone, le_iInf_iff]
  refine forall_congr' fun i => ?_
  rw [← Stage.Obj.Hom.gc, Row.le_thru]
  exact forall_congr' fun z => by rw [Face.eval]

lemma map_zone_le (i z) :
    (M.sheet.eval (b i + r i • z, z)).map (M.zone b F) ≤ F i :=
  (M.le_zone_iff b F).mp le_rfl i z

lemma zone_top : M.zone b (fun _ => ⊤) = ⊤ :=
  top_le_iff.mp ((M.le_zone_iff ..).mpr fun _ _ => le_top)

/-- Changing one constraint costs at most the gap in that graph row. -/
lemma zone_change (F' : ι → V.Cut) (i : ι) (hle : ∀ j, j ≠ i → F j ≤ F' j) :
    len (M.zone b F) - len (M.zone b F') ≤
      gap ((M.graph i (b i)).restr.map (M.zone b F))
        ((M.graph i (b i)).row.thru (F' i)) := by
  rw [Stage.Obj.Hom.gap_map, gap_eq]
  refine sub_le_sub le_rfl (len_mono ?_)
  conv_rhs => unfold zone
  refine le_iInf fun j => ?_
  by_cases hij : j = i
  · subst j; exact inf_le_right
  · refine inf_le_left.trans ?_
    rw [zone]
    refine (iInf_le _ j).trans ?_
    exact Stage.Obj.Hom.comap_mono _ (Row.thru_mono _ (hle j hij))

/-- Stop additionally at a given set of vertical lines. -/
def stop (S : Finset T) : M.sheet.W.Cut :=
  M.zone b F ⊓ ⨅ s ∈ S, (M.ver s).restr.ker

lemma stop_empty : M.stop b F ∅ = M.zone b F := by simp [stop]

lemma stop_le_zone (S) : M.stop b F S ≤ M.zone b F := inf_le_left

lemma stop_hor_le (S : Finset T) (z : T) :
    (M.hor z).restr.map (M.stop b F S) ≤ (M.hor z).row.test S ⊥ := by
  rw [Row.le_test]
  intro s hs
  rw [(M.hor z).eval]
  rw [← (M.ver s).eval]
  have h' : (M.ver s).restr.map (M.stop b F S) ≤ ⊥ :=
    ((M.ver s).restr.gc _ _).mpr <| inf_le_right.trans (iInf₂_le s hs)
  rw [le_bot_iff.mp h', Stage.Obj.Hom.map_bot]

lemma stop_eq_bot (S : Finset T) (hd : ∀ z, (M.hor z).row.test S ⊥ = ⊥) :
    M.stop b F S = ⊥ := by
  apply le_bot_iff.mp
  intro a ha
  refine M.detect a ?_
  rintro ⟨s,z⟩
  have he := M.stop_hor_le b F S z
  rw [hd] at he
  have hm := (M.hor z).eval (M.stop b F S) s
  rw [le_bot_iff.mp he, Stage.Obj.Hom.map_bot] at hm
  exact ((M.sheet.eval (s,z)).gc _ _).mp (le_of_eq hm.symm) ha

/-- The vertical image measuring the cost of one more stop. -/
def wall (S : Finset T) (s : T) : (M.ver s).row.W.Cut :=
  (M.ver s).restr.map (M.stop b F S)

lemma len_wall [DecidableEq T] (S : Finset T) (s : T) :
    len (M.wall b F S s) = len (M.stop b F S) - len (M.stop b F (insert s S)) := by
  rw [wall, Stage.Obj.Hom.len_map, gap_eq]
  have : M.stop b F (insert s S) = M.stop b F S ⊓ (M.ver s).restr.ker := by
    simp only [stop, Finset.iInf_insert]
    ac_rfl
  rw [this]

lemma wall_eval (S : Finset T) (s z : T) :
    ((M.ver s).row.eval z).map (M.wall b F S s) =
      (M.sheet.eval (s,z)).map (M.stop b F S) :=
  (M.ver s).eval ..

lemma wall_at_graph (S : Finset T) (s z : T) (i : ι) (he : s = b i + r i • z) :
    ((M.ver s).row.eval z).map (M.wall b F S s) ≤ F i := by
  subst s
  rw [wall_eval]
  exact (Stage.Obj.Hom.map_mono _ (M.stop_le_zone ..)).trans (M.map_zone_le ..)

/-- Bound the cost of a vertical line, except the gap imposing the
through condition. -/
lemma wall_bound [Sites T] (S : Finset T) (s : T)
    (hs : Separated 0 s r b)
    (Y : V.Cut) (B : ℝ)
    (hb : ∀ J : Finset T, (J.card : ℤ) = ∑ i, (r i)^2 →
      len ((M.ver s).row.thru Y ⊓ (M.ver s).row.test J ⊥) ≤ B) :
    len (M.wall b F S s) ≤
      gap (M.wall b F S s) ((M.ver s).row.thru Y) +
        (B + ∑ i, (r i : ℝ)^2 * len (Y ⊓ F i)) := by
  let A := (M.ver s).row
  have h1 (i : ι) (z : T) (e : s + (0 : ℤ) • z = b i + r i • z) :
      (A.eval z).map (M.wall b F S s ⊓ A.thru Y) ≤ Y ⊓ F i :=
    le_inf (((A.eval z).map_mono inf_le_right).trans (A.map_eval_thru_le Y z))
      (((A.eval z).map_mono inf_le_left).trans
        (M.wall_at_graph b F S s z i (by simpa using e)))
  rw [gap_eq, sub_add_eq_add_sub, le_sub_iff_add_le, add_le_add_iff_left]
  simpa using hs.knot_bound A _ (A.thru Y) (fun i => Y ⊓ F i)
    h1 inf_le_right B (by simpa using hb)

end Mesh
end OAI.NumberTheory.BSD.C11.D.Surface
