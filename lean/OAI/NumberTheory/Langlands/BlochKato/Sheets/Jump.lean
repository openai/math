module

public import OAI.NumberTheory.Langlands.BlochKato.Sheets.Mask

/-!
# Incremental bill bound across a door
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Sheets

open Section _root_.MeasureTheory _root_.Topology Filter
open Transverse
open scoped ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {p : Nat.Primes}
  {m : Mesh} {E : Type} [CompleteLattice E] [Ranked E]
  {P Q : Part E}
  {F : Fam B.D} {R : Radar F} {M : F.Model}

lemma Reach.poly {j : Gap F} {z : PhasePair G p} {d u : Nib B} (r : Reach j z d u)
    {v w : Curve m}
    (l : ∀ s : m.Index,
      d.foot z s.val - v.eval s.val ≤ u.foot z s.val - w.eval s.val) :
    j (polygon p v (base F d)) (polygon p w (base F u)) = 0 := by
  let x (_s : m.Index) := F.triangle p _s.val (w.eval _s.val) (base F u)
  have e (a : Finset m.Index) : j (polygon p v (base F d)) (a.inf x) = 0 := by
    induction a using Finset.induction_on with
    | empty => simp
    | @insert s a _ ih =>
      rw [Finset.inf_insert,j.inf_zero]
      exact ⟨j.zero_trans (j.zero (polygon_le_triangle ..)) (r.hit s.pos (l s)),ih⟩
  refine j.inf_zero.mpr ⟨j.zero ((polygon_le ..).trans (base_mono F r.le)),?_⟩
  simpa [Finset.inf_eq_iInf] using e Finset.univ

namespace Stage.Door.Valid

variable {H} {a c : Stage B p m P} {d : a.Door c} {r} (h : d.Valid H r)
  (g : Glass F E) (b : Nib B)
include h

lemma board_collapse {S} (k : Stencil.Collapse S d.wall.S) :
    g.board d.wall.d b =
      g.bracket S (fun i => base F (d.wall.d.val (k.cell i) + b)) := by
  symm
  exact g.collapse k (x := fun i => base F (d.wall.d.val i + b))
    (fun _ _ l => by dsimp; rw [h.wall.const l]) (fun _ => Quiet.base ..)

lemma wall_board : g.board d.wall.d b = g.board c.d b := by
  rw [h.board_collapse g b d.right]
  simp only [h.new]
  rfl

lemma board_le : g.board a.d b ≤ g.board c.d b := by
  rw [← h.wall_board,h.board_collapse g b d.left]
  exact g.bracket_mono (fun i => base_mono F (add_le_add (h.enlarge i) le_rfl))

variable {z} (hz : z ∈ H) (v : Curve m)
include hz

lemma mask_collapse {S} (k : Stencil.Collapse S d.wall.S) :
    d.wall.mask g b z v = g.bracket S (fun i => d.wall.cell F b z v (k.cell i)) :=
  (g.collapse k (h.wall.cell b z hz v) (fun _ => quiet ..)).symm

lemma mask_shrink : c.mask g b z v ≤ d.wall.mask g b z v := by
  rw [h.mask_collapse g b hz v d.right]
  refine g.bracket_mono (fun i => ?_)
  unfold cell
  rw [h.new]
  refine poly_anti _ (fun s => ?_) _
  rw [depth_eval,depth_eval,diff,h.exact _ hz i]
  exact add_le_add le_rfl (sub_le_sub le_rfl (h.shrink _ hz i s))

lemma mask_reach {j : Gap F}
    (t : ∀ i, Reach j z (a.d.val i + b) (d.wall.d.val (d.left.cell i) + b)) :
    j (a.mask g b z v) (d.wall.mask g b z v) = 0 := by
  rw [h.mask_collapse g b hz v d.left]
  refine g.null j (fun i => (t i).poly (fun s => ?_))
  rw [Nib.add,Nib.add,depth_eval,depth_eval]
  have l := h.reach _ hz i s
  dsimp only [color] at l
  linarith only [l]

lemma charge : d.wall.charge z v = a.charge z v := by
  unfold Stage.charge
  rw [← d.left.move]
  simp only [h.old _ hz]

lemma increment :
    c.tab z v - d.wall.tab z v = c.charge z v - a.charge z v := by
  rw [← h.charge hz]
  unfold tab Stage.charge
  simp only [← d.right.move, ← sub_div, ← Stencil.avg_sub]
  refine congrArg (· / 2) (c.S.avg_congr (fun i => ?_))
  unfold depth diff
  rw [h.exact _ hz]
  exact (h.linear _ hz i).billing (fun s l => h.stop _ hz i s l) _

lemma next {j : Gap F} (f : Clear g j p) (u : c.Valid H)
    (nn : c.Bent z v) (w : d.wall.Bent z v)
    (t : ∀ i, Reach j z (a.d.val i + b) (d.wall.d.val (d.left.cell i) + b))
    {x k : F} (lo : k ≤ x) (l : k ≤ a.mask g b z v)
    (e : j x k ≤ ENNReal.ofReal (a.charge z v)) :
    j x (k ⊓ c.mask g b z v) ≤ ENNReal.ofReal (c.charge z v) := by
  have old := h.wall.cost f hz w b
  have new := u.cost f hz nn b
  rw [← h.wall_board] at new
  have le := j.zero_trans (j.zero l) (h.mask_reach g b hz v t)
  rw [← j.add lo inf_le_left,j.inf]
  refine (add_le_add e (j.mono_left_zero le)).trans ?_
  apply (ENNReal.add_le_add_iff_left (a := ENNReal.ofReal (d.wall.tab z v))
    ENNReal.ofReal_ne_top).mp
  apply le_of_eq
  calc
    _ = ENNReal.ofReal (a.charge z v) + ENNReal.ofReal (c.tab z v) := by
      rw [add_left_comm,← old,
        j.add (mask_le ..) (h.mask_shrink g b hz v), new]
    _ = _ := by
      rw [← ENNReal.ofReal_add (charge_nonneg ..) (tab_nonneg ..),
          ← ENNReal.ofReal_add (tab_nonneg ..) (charge_nonneg ..)]
      congr 1
      linarith only [h.increment hz v]

end Stage.Door.Valid

end OAI.NumberTheory.Langlands.BlochKato.Sheets
