module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Splitting
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Wall
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Pad
import OAI.NumberTheory.ExtendedRiemannHypothesis.Label.MaskConvexity
import OAI.NumberTheory.ExtendedRiemannHypothesis.Label.Reveal
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Birth.Ops

/-!
# The binary split

As in the exact split lemma. Fix a lattice pad with efficient alphabets.
Against any context, copy the two pieces out to `A` and `B` (the old holding
cell augmented with a wall on each side).

* Lower bound via the two-share read in the pad group. One direction of the
  binary baseline formula suffices, from the diagonal.
* Upper bound by starting with a diagonal on `A` and revealing the second
  piece, which is already available on the old cell.

This gives a birth by the fresh criterion. All estimates are uniform in
the old cell and in the context.
-/

noncomputable section

open NumberField Real
open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan

open Birth

variable {K : Type} [Field K] {Q h : ℝ} (P : Pad K Q h)
variable {E : Type} (x : E → 𝓞 K) (A B : Cell)

/-! ## The gadget -/

/-- First piece: copy the fresh label itself.
Second piece: use the efficient alphabet. -/
private def gadget : View Plane (E × P.G) :=
  View.copies A.vertices Prod.snd ⊔
    View.copies B.vertices (fun z => P.tag (x z.1 - P.rep z.2))

private lemma gadget_has (wx : ∀ e, WidthLE (x e) h)
    {b : Plane} (hb : b ∈ B.vertices) :
    (gadget P x A B).Has b (fun z => x z.1 - P.rep z.2) :=
  fun _ _ he => P.tag_inj (wx _) (wx _) (he.2 hb)

/-! ## The lower bound -/

/-- To see that gadget price dominates read price, map each read label to
a gadget label. The reduced second piece is forced by the first share. -/
private lemma read_le_gadget (V : View Plane E) (wx : ∀ e, WidthLE (x e) h) :
    V.read (fun e => P.red (x e)) ![A.vertices, B.vertices] ≤
      ((V.comap Prod.fst ⊔ gadget P x A B).comap (fun z => (z.base, z.part 0))).center := by
  have second (z : Shares (Fin 2) (fun e => P.red (x e))) :
      z.part 1 = P.red (x z.base - P.rep (z.part 0)) := by
    rw [map_sub, P.red_rep, eq_sub_iff_add_eq, add_comm]
    simpa only [finsum_eq_sum_of_fintype, Fin.sum_univ_two] using z.sum_part
  intro a z z' he
  refine ⟨he.1.1, fun h => congrArg Shares.part (he.2 h), ?_⟩
  intro i ha
  fin_cases i
  · exact he.1.2.1 ha
  · change z.part 1 = z'.part 1
    rw [second, second]
    exact congrArg P.red (gadget_has P x A B wx ha he.1.2)

/-- Diagonal labels inside the read giving the baseline. -/
private def zeroShares {G : Type} [AddCommGroup G] (g : G) :
    Shares (Fin 2) (fun _ : Unit => (0 : G)) where
  base := ()
  part := ![g, -g]
  sum_part := by simp [finsum_eq_sum_of_fintype, Fin.sum_univ_two]

private lemma diagonal_le_read (G : Type) [AddCommGroup G] :
    View.copies (A ⊔ B).vertices (id : G → G) ≤
      ((⊥ : View Plane Unit).read (fun _ => (0 : G))
        ![A.vertices, B.vertices]).comap zeroShares := by
  classical
  intro a g g' he ha
  rcases Finset.mem_union.mp (A.vertices_sup_subset B ha) with h | h
  · exact he.2.2 0 h
  · exact neg_injective (show -g = -g' from he.2.2 1 h)

/-! ## Numerics -/

/-- Total width error times log alphabets, charging log alphabet slack
only on the width difference from the old cell. -/
private lemma combine (q : 10000 ≤ Q)
    (u a b j : ℝ) (hub : u ≤ b)
    (cost : b - u ≤ 8 * Q ^ 210)
    (defect : a + b - u - j ≤ 9 / Q ^ 190) :
    a * log (Nat.card P.G) + (b - u) * log (Nat.card P.H) ≤
      j * log (Nat.card P.G) + 1 / Q ^ 160 := by
  have q1 : 1 ≤ Q := by linarith
  have q0 : 0 < Q := by linarith
  let g := log (Nat.card P.G)
  have g0 : 0 ≤ g := log_nonneg (by exact_mod_cast (Nat.card_pos (α := P.G)))
  rw [← sub_le_iff_le_add']
  calc
    _ = (a + b - u - j) * g + (b - u) * (log (Nat.card P.H) - g) := by dsimp [g]; ring
    _ ≤ (9 / Q ^ 190) * Q ^ 6 + (8 * Q ^ 210) * (1 / Q ^ 496) := by
      apply add_le_add (mul_le_mul defect P.log_G g0 (by positivity))
      exact (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr P.log_H)
        (sub_nonneg.mpr hub)).trans
          (mul_le_mul_of_nonneg_right cost (by positivity))
    _ = 9 / Q ^ 184 + 8 / Q ^ 286 := by field_simp
    _ ≤ 9 / Q ^ 161 + 8 / Q ^ 161 := by gcongr <;> decide
    _ ≤ 1 / Q ^ 160 := by
      rw [← add_div]
      field_simp
      linarith

/-! ## Price estimates -/

section Price

variable {F : Type} [Field F] [Finite E] [Nonempty E]
  (p : ColdPrice F) (V : View Plane E)

/-- Lower bound by nominal price, via the read cost inequality. -/
private lemma lower (wx : ∀ e, WidthLE (x e) h) :
    (A ⊔ B).width * log (Nat.card P.G) ≤
      p.center (V.comap Prod.fst ⊔ gadget P x A B) - p.center V := by
  let s := ![A.vertices, B.vertices]
  let r (e : E) := P.red (x e)
  calc
    _ = p.center (View.copies (A ⊔ B).vertices (id : P.G → P.G)) := by
      rw [p.center_copies_width, Cell.hull_vertices]
    _ ≤ p.baseline P.G s :=
      (p.center_mono (diagonal_le_read A B P.G)).trans (p.center_comap_le ..)
    _ ≤ p.center (V.read r s) - p.center V :=
      sub_nonneg.mp (p.maskCost_nonneg V r s)
    _ ≤ _ := by
      gcongr
      refine (p.center_mono (read_le_gadget P x A B V wx)).trans ?_
      rw [p.center_center]
      exact p.center_comap_le ..

/-- The diagonal and reveal upper bound. -/
private lemma upper (U : Cell) (ha : U ≤ A) (hb : U ≤ B)
    (hx : V.center.HoldsOn U x) :
    p.center (V.comap Prod.fst ⊔ gadget P x A B) - p.center V ≤
      A.width * log (Nat.card P.G) + (B.width - U.width) * log (Nat.card P.H) := by
  let W := V.prod (View.copies A.vertices (id : P.G → P.G))
  have hw : p.center W = p.center V + A.width * log (Nat.card P.G) := by
    rw [p.center_prod, p.center_copies_width, Cell.hull_vertices]
  have hg : W.center.HoldsOn A Prod.snd :=
    View.holdsOn_vertices_iff.mp (fun a ha =>
      View.Holds.actual fun _ _ hz => hz.1.2 ha)
  have hx' : W.center.HoldsOn U (fun z => x z.1) :=
    hx.pull_center (le_sup_left.trans W.le_center)
  let y (z : E × P.G) := P.tag (x z.1 - P.rep z.2)
  have hy : W.center.HoldsOn U y :=
    hx'.map₂ (hg.subset ha) (fun a g => P.tag (a - P.rep g))
  have reveal := p.center_reveal_width W y U B.vertices hy
  rw [Cell.hull_vertices, sup_eq_right.mpr hb, hw] at reveal
  rw [gadget, ← sup_assoc, sub_le_iff_le_add', ← add_assoc]
  exact reveal

end Price

/-! ## Birth -/

/-- Uniform availability of binary splits beyond a constant depending on
the number field. -/
public theorem binary (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, ∀ Q ≥ C, ∀ v : Plane, v ≠ 0 →
      Binary K Q (wall Q v) (wall Q (-v)) := by
  obtain ⟨C, pads⟩ := pads_exist K
  refine ⟨max 10000 C, ?_⟩
  intro Q hQ v hv S U x h h0 h4 wx hx
  obtain ⟨q, hc⟩ := max_le_iff.mp hQ
  obtain ⟨P⟩ := pads Q hc h0 h4
  let A := U ⊔ wall Q v
  let B := U ⊔ wall Q (-v)
  let G := gadget P x A B
  have nominal : Nominal (.fresh S G) ((A ⊔ B).width * log (Nat.card P.G))
      (1 / Q ^ 160) := by
    apply Nominal.fresh
    intro T f F _ p
    -- Same gadget, now on top of the context T.
    constructor
    · exact lower P (x ∘ f) A B p T.view (fun _ => wx _)
    · apply (upper P (x ∘ f) A B p T.view U le_sup_left le_sup_left
        (hx.pull f.map)).trans
      have q1 : 1 ≤ Q := by linarith
      exact combine P q _ _ _ _ (Cell.width_mono le_sup_left)
        (wall_width q1 (neg_ne_zero.mpr hv) U)
        (wall_defect (zero_lt_one.trans_le q1) hv U)
  let a (z : S.E × P.G) := P.rep z.2
  let b (z : S.E × P.G) := x z.1 - P.rep z.2
  have ha : (S.fresh G).center.HoldsOn A a :=
    View.holdsOn_vertices_iff.mp fun _ ha =>
      View.Holds.actual fun _ _ hz => congrArg P.rep (hz.1.2.1 ha)
  have hb : (S.fresh G).center.HoldsOn B b :=
    View.holdsOn_vertices_iff.mp fun _ hb =>
      View.Holds.actual fun _ _ hz => gadget_has P x A B wx hb hz.1.2
  refine ⟨S.fresh G, .fresh S G, ⟨Hom.surjective_fresh S G, _, nominal⟩,
    (fun z => (a z, b z)), ?_⟩
  intro T f
  exact ⟨fun _ => add_sub_cancel _ _, ha.pull f.map, hb.pull f.map,
    fun _ => P.rep_width _, fun _ => P.sub_width (wx _) _⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan
