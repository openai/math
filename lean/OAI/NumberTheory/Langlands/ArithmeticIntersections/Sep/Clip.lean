module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Calls
import OAI.NumberTheory.Langlands.LMS.Basic

/-! Clipping and displacement, given upper calls and transposition lower gap. -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Separation

universe u

variable {C : Ac.{u}} [Tensor C] [Rows C] [QLinear C]
    {S : LMS C} {A : Row C}

section Tiled

variable {I J : Type} [Finite I] [Nonempty I] [Finite J] [Nonempty J]

private theorem gate_outer (g : MatIso I I) :
    (A.repsFlat I J).symm.trans ((A.reps J).gate g) =
      (A.gate (g.kronecker (.refl J))).trans (A.repsFlat I J).symm := by
  let d := (A.repsFlat I J).trans
    ((A.gate (g.kronecker (.refl J))).trans (A.repsFlat I J).symm)
  have e : (A.reps J).gate g = d := by
    apply Row.Iso.ext
    apply Row.inc_ext
    intro i
    unfold d
    simp only [Row.Iso.trans_toIsoA, Row.Iso.symm_toIsoA, IsoA.trans_hom, IsoA.symm_hom]
    rw [Row.inc_gate, LMS.inc_tile_gate, Row.gate_refl]
    simp
  rw [e]
  unfold d
  apply Row.Iso.ext
  simp

theorem tiled [RepDescent.{u}] {w : S (A.reps (I × J))}
    (hw : IsScalarBound 0 w)
    (hf : ∀ g : MatIso I I, S.gate (g.kronecker (.refl J)) w = w) :
    ∃ x, IsScalarBound 0 x ∧ S.tile I x = w := by
  let z := S.act (A.repsFlat I J).symm w
  have hb : IsScalarBound 0 z := by
    obtain ⟨M,l,r⟩ := hw
    have h := S.act_mono (A.repsFlat I J).symm l
    have k := S.act_mono (A.repsFlat I J).symm r
    rw [S.act_shift, S.act_zero] at h k
    exact ⟨M,h,k⟩
  have hf' (g : MatIso I I) : S.gate g z = z := by
    unfold z LMS.gate
    rw [← S.act_trans, gate_outer, S.act_trans]
    exact congrArg _ (hf g)
  obtain ⟨x,hx⟩ := RepDescent.fixed hb hf'
  exact ⟨x, (S.scalarBound_rep_iff _).mp (hx.symm ▸ hb),
    by rw [LMS.tile, hx]; exact S.act_act_symm ..⟩

-- Calls for a gate g on chop at repeated center.
variable {x : S (A.reps I)} {H d s : ℝ} (g : MatIso I I)

private def cut (x : S (A.reps I)) (y : S A) (H : ℝ) := chop (S.rep I y) x H

omit [QLinear C] in
private theorem tile_cut (y : S A) :
    S.tile J (cut x y H) = cut (S.tile J x) y H := by
  simp only [cut, chop, S.tile_sup, S.tile_inf, S.tile_shift, S.tile_rep]

private theorem gate_cut (y : S A) :
    S.gate g (cut x y H) = cut (S.gate g x) y H := by
  simp only [cut, chop, S.gate_sup, S.gate_inf, S.gate_shift, S.gate_rep]

private theorem move_cut_sq (hH : 0 ≤ H) (y : S A) :
    dist (cut x y H) (S.gate g (cut x y H)) ^ 2 ≤
      8*H*gap (S.gate g x) x := by
  rw [dist_comm]
  have hr : rk (S.gate g (cut x y H)) = rk (cut x y H) := S.rk_act ..
  rw [gate_cut] at *
  refine (dist_sq_cut (chop_cut _ _ _ hH) (chop_cut _ _ _ hH) (by positivity) hr).trans ?_
  rw [← mul_assoc, show (4:ℝ)*2 = 8 by norm_num]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa using chop_call (S.rep I y) (S.gate g x) x H (le_refl (0 : ℝ))

private theorem lower_cut (y : S A) (hy : Near H d x (S.rep I y)) :
    gap (S.gate g x) x ≤ dist (cut x y H) (S.gate g (cut x y H)) + 2*d := by
  let v := cut x y H
  have h₁ : gap (S.gate g x) (S.gate g v) ≤ d := by
    rw [S.gap_gate]
    exact (chop_loss_lower ..).trans hy.1
  have h₂ : gap v x ≤ d := by
    refine (chop_loss_upper ..).trans ?_
    rw [gap_shift_left, neg_neg]
    exact hy.2
  have h₃ : gap (S.gate g v) v ≤ dist v (S.gate g v) := by
    rw [dist_comm]
    simpa using BTMetric.gap_le_dist (S.gate g v) v
  linarith [gap_triangle (S.gate g x) (S.gate g v) x, gap_triangle (S.gate g v) v x]

private theorem exp_cut {b : ℝ} (hb : 0 < b) (hH : 0 ≤ H) (y : S A)
    (hg : g.symm = g)
    (h : ∀ s ∈ Set.Ioc 0 (2*H), gap (S.gate g x) (shift x s) ≤ b * Real.exp (-s/b)) :
    dist (cut x y H) (S.gate g (cut x y H)) ^ 2 ≤ 4*b^2 := by
  let v := cut x y H
  have m (s : ℝ) (hs : 0 < s) :
      gap (S.gate g v) (shift v s) ≤ b * Real.exp (-s/b) := by
    unfold v
    rw [gate_cut]
    rcases le_total s (2*H) with h'|h'
    · exact (chop_call _ _ _ _ hs.le).trans (h _ ⟨hs,h'⟩)
    · unfold cut
      rw [gap_eq_zero.mpr ((chop_cut _ _ _ hH).trans (shift_mono_right _ h'))]
      positivity
  refine dist_sq_exp hb ?_ m
  intro s hs
  rw [← S.gap_gate g.symm, S.gate_shift, S.gate_symm_gate, hg]
  exact m s hs

end Tiled

/-- If the (unclipped) example on a double grid has the displacement bounds,
obtain an achievement. Here `r` is the scale, `H` the normalized strike for
transposition, `d` its call bound. `b` controls the exponential slot tails. -/
theorem achievement_of_calls [RepDescent.{u}] [BT.AptAPI.{u}]
    {L m : ℕ} {r H γ d b c ε : ℝ} {s : Finset (MatIso (Words L m) (Words L m))}
    (hr : 0 < r) (hH : 0 ≤ H) (he : 0 ≤ ε) (hb : 0 < b) (hc : m * (4*b^2) ≤ r^2*c)
    {w : S (A.reps (Words L m × Words L m))}
    (hw : IsScalarBound 0 w)
    (hf : ∀ g, S.gate (MatIso.kronecker g (.refl (Words L m))) w = w)
    (hl : r * (4 * γ) + 4*d ≤ gap (S.gate (.ofEquiv (Equiv.prodComm ..)) w) w)
    (hk : gap (S.gate (.ofEquiv (Equiv.prodComm ..)) w) (shift w (r*H)) ≤ d)
    (hm : ∀ g ∈ s, 16*(r*H) * gap (S.gate ((MatIso.refl _).kronecker g) w) w ≤ (r*ε)^2)
    (hi : ∀ i : Fin m, ∀ t ∈ Set.Ioc 0 (4*(r*H)),
      gap (S.gate (.ofEquiv (cross (slot L i))) w) (shift w t) ≤ b * Real.exp (-t/b)) :
    Achievement S γ (4*H) c ε s := by
  obtain ⟨x,hx,rfl⟩ := tiled hw hf
  let I := Words L m
  let τ := MatIso.ofEquiv (Equiv.prodComm I I)
  have nx : Near (r*H) d (S.tile I x) (S.gate τ (S.tile I x)) := by
    refine ⟨?_,hk⟩
    rw [← S.gap_gate τ, S.gate_shift]
    unfold τ
    rw [S.switch_twice]
    exact hk
  obtain ⟨y,hy,ny⟩ := exists_rep_near hx nx
  let a := 2*(r*H)
  have ha : 0 ≤ a := by unfold a; positivity
  have ha' : r*(4*H)/2 = a := by unfold a; ring
  refine achievement (x := cut x y a) hr hy ?_ (by rw [ha']; exact le_chop ..)
    (by rw [ha']; exact chop_le _ _ ha)
  constructor
  · have ny' : Near a (2*d) (S.tile I x) (S.rep _ y) := by
      rw [← S.tile_rep I y I]
      simpa only [Near, ← S.tile_shift, S.gap_tile] using ny
    have h := hl.trans (lower_cut τ y ny')
    unfold LMS.switchMove
    rw [tile_cut]
    exact le_of_add_le_add_right ((show 2*(2*d) = 4*d by ring) ▸ h)
  · refine le_trans ?_ hc
    rw [show (m:ℝ) * (4*b^2) = ∑ _ : Fin m, 4*b^2 by simp]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [slotMove_eq, tile_cut]
    apply exp_cut _ hb ha
    · rw [← MatIso.ofEquiv_symm]
      rfl
    · rw [show 2*a = 4*(r*H) by unfold a; ring]
      exact hi i
  · intro g hg
    apply le_of_sq_le_sq _ (by positivity)
    refine (move_cut_sq g ha y).trans ?_
    have h := hm g hg
    rw [S.gate_tile, S.gap_tile] at h
    rw [show 8*a = 16*(r*H) by unfold a; ring]
    exact h

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
