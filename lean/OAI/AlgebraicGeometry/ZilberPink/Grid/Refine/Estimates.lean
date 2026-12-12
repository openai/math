module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Refine.Arrangement
public import OAI.AlgebraicGeometry.ZilberPink.Grid.Refine.Segments

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.GridRefinement
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard PadCalculus ValuedLattice
variable [Nonempty Arena]

variable [M : World] [Arith M] [BandRules M] [Side M]
variable {e : ★ Engine} {b : Base e}

open Matrix OAI.NumberTheory.Transcendence.Groups in
theorem score (K : Band) (X Y U V : b.Orb Unit) :
    gap (band K Y) (band K U) ≤
      gap (band K (canvas X Y 0)) (band K (canvas U V 1)) := by
  let φ := algebraMap (★ ℤ) (★ ℂ)
  let p := pin (★ ℤ) true
  let q : Matrix Unit Bool (★ ℤ) := of fun _ i => if i then 1 else -1
  have qp : q * p = 1 := by ext ⟨⟩ ⟨⟩; simp [p,mul_pin,q]
  have a : Maps (p.map φ) Y (canvas X Y 0) := by
    rw [canvas_zero,show _ = _ from map_pin φ true]
    exact maps_pin (pick X Y) true
  have c : Maps (q.map φ) (canvas U V 1) U := by
    have m : q.map φ * stroke 1 = -eye _ false := by
      ext i j
      cases j <;> simp [mul_apply,stroke,q,eye,pin_apply]
    rw [canvas,maps_play_left (stroke_ne _),m]
    exact (maps_eye (pick U V) false).neg
  have g := push_mono (K.zMap q) (a.band_z K).push_le
  rw [← push_comp,← Band.zMap_mul,qp,Band.zMap_one,push_id] at g
  exact (gap_mono_left g _).trans
    ((gap_anti_right (c.band_z K).push_le _).trans (gap_push ..))

open Set
variable {d : ℕ} {X Y U V : b.Orb Unit} {K : Band}

namespace Segment

theorem box (s : Segment d X Y) {z} (l : Limited (cnorm z)) :
    canvas X Y z ∈ Icc (padSections Bool X) (padSections Bool Y) :=
  canvas_box l ⟨le_rfl,s.le⟩ ⟨s.le,le_rfl⟩

theorem interval (s : Segment d X Y) (w : K.Holds (r e) d) :
    Resolved K (padSections Bool X) (padSections Bool Y) :=
  (s.lo.padSections Bool w).resolved (s.hi.padSections Bool w) (tutti_mono Bool s.le)

omit [Side M] in
theorem point (s : Segment d X Y) (w : K.Holds (r e) d) : gap (band K Y) (band K X) = 1 := by
  rw [((s.lo w).resolved (s.hi w) s.le).gap_eq ⟨s.le,le_rfl⟩ ⟨le_rfl,s.le⟩,
    gap_of_le s.le, s.len]
  ring

theorem high (s : Segment d X Y) (t : Segment d U V) (eq : X = U ∨ Y = V)
    (w : K.Holds (r e) d) :
    1 ≤ gap (band K (canvas X Y 0)) (band K (canvas U V 1)) := by
  refine le_trans ?_ (score ..)
  rcases eq with rfl|rfl
  · exact (s.point w).ge
  exact (t.point w).ge

theorem low (s : Segment d X Y) (t : Segment d U V) (eq : X = U ∨ Y = V)
    {z w} (h : Limited (cnorm z)) (g : Limited (cnorm w)) :
    gap (band K (canvas X Y z)) (band K (canvas U V w)) ≤ 1 := by
  refine (gap_band ..).trans ?_
  have two : (Nat.card Bool : ★ ℝ) = 2 := by simp [Nat.card_eq_fintype_card]
  rcases eq with rfl|rfl
  · refine (gap_anti_right (t.box g).1 _).trans ?_
    rw [gap_of_le (s.box h).1,canvas_ht,ht_tutti,s.len,two]
    exact (by ring : _ = (1:★ ℝ)).le
  · refine (gap_mono_left (s.box h).2 _).trans ?_
    rw [gap_of_le (t.box g).2,canvas_ht,ht_tutti,t.len,two]
    exact (by ring : _ = (1:★ ℝ)).le

end Segment

end OAI.AlgebraicGeometry.ZilberPink.Grid.GridRefinement
