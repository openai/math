module

public import OAI.NumberTheory.BSD.C07.Spin.Braid
public import OAI.NumberTheory.BSD.C07.Spin.Widths
import OAI.NumberTheory.BSD.AG.Widths.Scale
import OAI.NumberTheory.BSD.Cat.Zero

/-!
# Comparison columns

A universal row of sections for the comparison. We isolate the
length hypotheses used to show the injection on actual objects.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.Spin
open AG

namespace Window

open FMat (outer)

/-- Comparison column source width (excluding the x-width). -/
def feed (w : Window) (t : ℚ) : Width := probe t (w.cost t)

def kick (w : Window) (t : ℚ) : Width :=
  w.heat t (w.step t) • outer (w.bridge t (w.step t))

def ray (w : Window) (t u : ℚ) : Width :=
  u • outer (w.spine t)

/-- Universal row of comparison sections. No clear proof needed
in the actual definition. -/
def col (w : Window) (E : Geo) (t : ℚ) : Fin w.m → MarkVal :=
  open Classical in
  if h : Nonempty (Pen E abx (w.kick t) × Pen E abx (w.ray t (w.step t)))
  then h.some.1.col h.some.2 w.m else 0

variable {E : Geo} {w : Window} {t : ℚ}

namespace Clear

theorem addKick (hw : w.Clear t) :
    w.feed t + w.kick t = w.root t + w.ray t (w.step t) :=
  (hw.V_eq hw.step_pos).symm

theorem kick_ray (hw : w.Clear t) :
    w.feed t + w.kick t + w.m • w.ray t (w.step t) = w.D t := by
  rw [hw.addKick, hw.D_eq]
  exact w.V_step_add t

variable [MarkAPI]

private theorem pen_exists (E) {c} {v} (hv : GoodRowIn abx c v) {u : ℚ} (hu : 0 < u) :
    Nonempty (Pen E abx (u • outer v)) :=
  let ⟨s,hs,t,ht,h⟩ := MarkAPI.exists_row_pencil E hv.1 hu
  ⟨hv.outer.qsmul uni_abx.2 u, s, t, hs, ht, h⟩

theorem col_eq (hw : w.Clear t) (E) :
    ∃ P : Pen E abx (w.kick t), ∃ Q : Pen E abx (w.ray t (w.step t)),
      w.col E t = P.col Q w.m := by
  rw [col, dite_eq_left]
  · exact ⟨_,_,rfl⟩
  · exact ⟨(pen_exists E (w.gw_bridge t _) (hw.heat_pos hw.step_pos)).some,
      (pen_exists E (w.gw_spine t) hw.step_pos).some⟩

theorem col_mem (hw : w.Clear t) (E) (i) :
    w.col E t i ∈ marks E (w.D t - w.feed t) := by
  obtain ⟨P,Q,e⟩ := hw.col_eq E
  rw [e, ← hw.kick_ray, add_assoc, add_sub_cancel_left]
  exact P.col_mem Q w.m i

end Clear
end Window

variable {E : Geo} {C : Stage}

/-- Length estimate for a stationary linked module
at a fixed old width, with old volume `X`. -/
def Sound (L : LexMod (widthChart E abx) C) (d : ℚ) (X : ℝ) : Prop :=
  ∃ B : ℝ, ∀ {w : Window} {t}, w.Clear t → ∀ {u}, 0 < u →
    L.Good (w.V t u + d • x.sq) ∧
      (L.eval (w.V t u + d • x.sq)).vol = u * (X + w.ε t * B)

namespace Sound

variable {L : LexMod (widthChart E abx) C} {d t : ℚ} {X : ℝ} {w : Window}

theorem good (h : Sound L d X) (hw : w.Ready d) {i} (hi : i ∈ w.J) :
    L.Good (w.tip d i) := by
  have ht := hw.target hi
  rw [w.tip_eq, ht.D_eq]
  obtain ⟨_,B⟩ := h
  exact (B ht ht.τ_pos).1

open Filter Topology in
theorem tendsto (h : Sound L d X) :
    Tendsto (fun w : Window => w.r * ∑ i : w.J, (L.eval (w.tip d i)).vol)
      Window.U (𝓝 X) := by
  obtain ⟨B,h⟩ := h
  refine (Window.tendsto_target d X B).congr' ((Window.eventually_ready d).mono ?_)
  intro w hw
  dsimp only
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have ht := hw.target i.property
  rw [w.tip_eq, ht.D_eq, (h ht ht.τ_pos).2, mul_assoc]

variable [MarkAPI] [EncodeAPI] [stage.GradeAPI] [C.Strict]

open Filter Topology in
theorem vanish (h : Sound L d X) (ht : w.Clear t) :
    Subsingleton (L.eval (w.root t + d • x.sq)) := by
  obtain ⟨B,h⟩ := h
  apply Obj.vol_eq_zero.mp
  refine le_antisymm ?_ (Obj.vol_nonneg _)
  have htend : Tendsto (fun u : ℚ => 2 * ((u:ℝ) * (X + w.ε t * B))) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((Rat.continuous_coe_real.continuousWithinAt
        (x:=0) (s:=Set.Ioi 0)).tendsto.mul_const (X + w.ε t * B)).const_mul 2
  apply ge_of_tendsto htend
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [← (h ht hu).2, Window.V, add_right_comm]
  exact Pen.vol_le L (Window.Clear.pen_exists E (w.gw_spine t) hu).some _

theorem col_inj (h : Sound L d X) (ht : w.Clear t)
    (v : Fin w.m → L.eval (w.feed t + d • x.sq)) {j} (hj : j = t-d)
    (r : ∑ i, L.act _ (w.tip d j) (w.col E t i) (v i) = 0) : ∀ i, v i = 0 := by
  obtain ⟨P,Q,e⟩ := ht.col_eq E
  apply P.col_inj L Q _ _ _ _ _
  · rw [add_right_comm, ht.addKick, add_right_comm, add_sub_cancel_right]
    exact h.vanish ht
  · rw [add_right_comm (w.feed _), add_right_comm, ht.kick_ray]
    rwa [hj, w.tip_eq, add_sub_cancel, e] at r

end Sound
end OAI.NumberTheory.BSD.Spin
