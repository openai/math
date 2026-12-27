module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Nest
import Mathlib.Tactic.Linarith


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
open CAT
open P2.Count (Scale)
open CategoryTheory MonoidalCategory

namespace Nest

variable {σ : Scale} (W : Nest σ) {A B C : Label σ}

theorem axisRay (D : Direction (W.pt A)) (B) :
    Ray (fun t => D.flow 0 t ⊗ₛ (0 : W.pt B)) D.speed := by
  intro s t hs ht
  rw [Device.dist_ten_right, D.ray 0 hs ht]

def axis (D : Direction (W.pt A)) (B) : Direction (W.pt (A ⊗ B)) :=
  (W.axisRay D B).dir

theorem axis_origin (D : Direction (W.pt A)) (B) {t} (ht : 0 ≤ t) :
    (W.axis D B).flow 0 t = D.flow 0 t ⊗ₛ (0 : W.pt B) := by
  simpa [axis] using (W.axisRay D B).dir_flow ht

theorem axis_tensor (D : Direction (W.pt A)) (x : W.pt A) (y : W.pt B) (t : ℝ) :
    (W.axis D B).flow (x ⊗ₛ y) t = D.flow x t ⊗ₛ y :=
  (D.map₂_flow 0 _ _ (W.continuous_ten A B) (fun _ _ _ _ _ => W.tensor_mix ..) 0 0
    (fun s hs => by rw [tensor_zero, W.axis_origin D B hs]; rfl) x y t).symm


def heat (t : ℝ) (z : W.pt (A ⊗ B)) : W.pt (A ⊗ B) :=
  (W.axis (W.tr A).dir B).flow z t

def cool (t : ℝ) (z : W.pt (A ⊗ B)) : W.pt (A ⊗ B) :=
  (W.axis (W.tr A).rev.dir B).flow z t

def bake (t : ℝ) (z : W.pt (A ⊗ B)) : W.pt (A ⊗ B) :=
  W.cool t (W.heat t z)

variable {t : ℝ}

theorem dist_bake (t : ℝ) (z w : W.pt (A ⊗ B)) :
    dist (W.bake t z) (W.bake t w) ≤ dist z w :=
  (Direction.short ..).trans (Direction.short ..)

theorem heat_tensor (ht : 0 ≤ t) (x : W.pt A) (y : W.pt B) :
    W.heat t (x ⊗ₛ y) = W.move t x ⊗ₛ y := by
  rw [heat, axis_tensor, Splitter.dir_flow _ _ ht, move]

theorem cool_tensor (ht : 0 ≤ t) (x : W.pt A) (y : W.pt B) :
    W.cool t (x ⊗ₛ y) = W.move (-t) x ⊗ₛ y := by
  rw [cool, axis_tensor, Splitter.dir_flow _ _ ht, Splitter.rev_shift, move]

theorem bake_tensor (ht : 0 ≤ t) (x : W.pt A) (y : W.pt B) :
    W.bake t (x ⊗ₛ y) = x ⊗ₛ y := by
  rw [bake, W.heat_tensor ht, W.cool_tensor ht, move_neg_move]

theorem hot_origin (A B) {t} (ht : 0 ≤ t) :
    (W.axis (W.tr A).dir B).flow 0 t = W.c t A ⊗ₛ (0 : W.pt B) := by
  rw [W.axis_origin _ _ ht, W.hot_anchor _ ht]


theorem cold_anchor (A) {t} (ht : 0 ≤ t) :
    (W.tr A).rev.dir.flow 0 t = W.c (-t) A := by
  rw [Splitter.dir_flow _ _ ht, Splitter.rev_shift, tr_origin]

theorem cold_origin (A B) {t} (ht : 0 ≤ t) :
    (W.axis (W.tr A).rev.dir B).flow 0 t = W.c (-t) A ⊗ₛ (0 : W.pt B) := by
  rw [W.axis_origin _ _ ht, W.cold_anchor _ ht]

variable {z w : W.pt (A ⊗ B)}

theorem emits_heat (h : Emits z w) (t : ℝ) :
    Emits (W.heat t z) (W.heat t w) :=
  W.emit_flow _ _ h (fun s hs => by
    rw [W.hot_origin _ _ hs]
    exact Emits.tensor (W.low_c le_rfl) (W.origin_emit _)) t

theorem emits_bake (h : Emits z w) (t : ℝ) :
    Emits (W.bake t z) (W.bake t w) :=
  W.emit_flow _ _ (W.emits_heat h t) (fun s hs => by
    rw [W.cold_origin _ _ hs]
    exact Emits.tensor (W.low_c le_rfl) (W.origin_emit _)) t

theorem emits_heat_left (h : Emits z w) (t : ℝ) :
    Emits (W.heat t z) w :=
  W.emit_flow _ 0 h (fun s hs => by
    rw [W.hot_origin _ _ hs, Direction.zero_flow, ← W.tensor_zero A B]
    exact Emits.tensor (W.anchor_emit_zero hs _) (W.origin_emit _)) t


theorem emits_move_heat (h : Emits z w) (ht : 0 ≤ t) :
    Emits (W.move t z) (W.heat t w) := by
  rw [move, ← Splitter.dir_flow _ _ ht]
  exact W.emit_flow _ _ h (fun s hs => by
    rw [W.hot_origin _ _ hs, W.hot_anchor _ hs, W.c_tensor]
    exact Emits.tensor (W.low_c le_rfl) (W.anchor_emit_zero hs _)) t

theorem emit_inr_axis {f : Label.Map C B} {x : W.pt C}
    (h : Emit x (fun n a => (0,f n a)) z)
    (D : Direction (W.pt A)) (t : ℝ) :
    Emit x (fun n a => (0,f n a)) ((W.axis D B).flow z t) :=
  W.emit_flow 0 _ h (fun s hs => by
    rw [W.axis_origin _ _ hs]
    exact (W.origin_emit f).inr _) t

theorem emit_inr_bake {f : Label.Map C B} {x : W.pt C}
    (h : Emit x (fun n a => (0,f n a)) z) (t : ℝ) :
    Emit x (fun n a => (0,f n a)) (W.bake t z) :=
  W.emit_inr_axis (W.emit_inr_axis (f := f) h _ t) _ t

theorem emit_fst_heat {f : Label.Map A C} {x : W.pt C}
    (h : Emit z (fun n a => f n a.1) x) (ht : 0 ≤ t) :
    Emit (W.heat t z) (fun n a => f n a.1) (W.move t x) := by
  rw [move, ← Splitter.dir_flow _ _ ht]
  exact W.emit_flow _ _ h (fun s hs => by
    rw [W.hot_origin _ _ hs, W.hot_anchor _ hs]
    exact ((W.control le_rfl).emit f).fst _) t


theorem emit_fst_bake {f : Label.Map A C} {x : W.pt C}
    (h : Emit z (fun n a => f n a.1) x) (ht : 0 ≤ t) :
    Emit (W.bake t z) (fun n a => f n a.1) x := by
  have e : (W.tr C).rev.dir.flow (W.move t x) t = x := by
    rw [Splitter.dir_flow _ _ ht, Splitter.rev_shift]
    exact W.move_neg_move ..
  rw [← e]
  exact W.emit_flow _ _ (W.emit_fst_heat (f := f) h ht) (fun s hs => by
    rw [W.cold_origin _ _ hs, W.cold_anchor _ hs]
    exact ((W.control le_rfl).emit f).fst _) t

theorem heat_split {a b} (h : Emits z z) (hz : W.Bounds a b z)
    (ht : 0 ≤ t) (gap : b ≤ t+a) :
    ∃ x y, W.heat t z = x ⊗ₛ y := by
  have f : Emit (W.heat t z) (fun _ p => (p.1,0)) z := by
    have e := W.emit_fst_heat (f := A.identity) (hz.low.emit _) ht
    rw [move_c] at e
    refine e.comp ((hz.high.mono gap).emit (fun _ x => (x,0))) ?_
    exact fun _ _ _ => Prod.ext rfl (add_zero _).symm
  have g : Emit (W.heat t z) (fun _ p => (0,p.2)) z :=
    ((W.emits_heat_left h t).sub f).congr fun n p => Prod.ext (sub_self p.1) (sub_zero p.2)
  exact W.swap (W.swap_of_emit (W.emit_inr_axis (C := A ⊗ B) (f := fun _ p => p.2) g _ t))


open _root_.Filter Filter Topology

/-- The two grades; we define them by the baking limit, to cover the closure too. -/
def Grade (z : W.pt (A ⊗ B)) (x : W.pt A) (y : W.pt B) : Prop :=
  Tendsto (fun t => W.bake t z) atTop (𝓝 (x ⊗ₛ y))

theorem grade_tensor (x : W.pt A) (y : W.pt B) : W.Grade (x ⊗ₛ y) x y :=
  tendsto_const_nhds.congr' ((eventually_ge_atTop 0).mono fun _ h => (W.bake_tensor h x y).symm)

theorem grade_c (A B) (s) : W.Grade (W.c s (A ⊗ B)) (W.c s A) (W.c s B) := by
  rw [W.c_tensor]; exact W.grade_tensor ..

namespace Grade
variable {W} {x x' : W.pt A} {y y' : W.pt B} (h : W.Grade z x y)
include h

theorem tendsto : Tendsto (fun t => W.bake t z) atTop (𝓝 (x ⊗ₛ y)) := h

theorem unique (k : W.Grade z x' y') : x = x' ∧ y = y' :=
  W.ten_injective (tendsto_nhds_unique h k)

theorem short (k : W.Grade w x' y') : dist (x ⊗ₛ y) (x' ⊗ₛ y') ≤ dist z w :=
  le_of_tendsto (h.tendsto.dist k.tendsto) (.of_forall fun t => W.dist_bake t z w)

theorem dist_le (k : W.Grade w x' y') :
    dist x x' ^ 2 + dist y y' ^ 2 ≤ dist z w ^ 2 := by
  rw [← W.dist_tensor]
  exact pow_le_pow_left₀ dist_nonneg (h.short k) _


theorem length : W.length x + W.length y = W.length z := by
  suffices d : W.length z - W.length (x ⊗ₛ y) = 0 by
    rw [← W.length_tensor]
    exact (sub_eq_zero.mp d).symm

  have f (s : ℝ) :
      s * (W.length z - W.length (x ⊗ₛ y)) ≤
        (dist 0 z ^ 2 - dist 0 (x ⊗ₛ y) ^ 2) / 2 := by
    have e := pow_le_pow_left₀ dist_nonneg ((W.grade_c A B s).short h) 2
    have eqn : W.c s (A ⊗ B) = W.move s 0 := (W.tr_origin ..).symm
    rw [← W.c_tensor, eqn, dist_move_sq, dist_move_sq] at e
    linarith only [e]
  by_contra g
  have := f (((dist 0 z ^ 2 - dist 0 (x ⊗ₛ y) ^ 2) / 2 + 1) / (W.length z - W.length (x ⊗ₛ y)))
  rw [div_mul_cancel₀ _ g] at this
  linarith only [this]

theorem mono (k : W.Grade w x' y') (e : Emits z w) :
    Emits x x' ∧ Emits y y' :=
  (W.emits_tensor_iff ..).mp ((W.closed_emit _).mem_of_tendsto
    (h.tendsto.prodMk_nhds k.tendsto) (.of_forall fun t => W.emits_bake e t))

theorem bounds {a b} (hz : W.Bounds a b z) : W.Bounds a b x ∧ W.Bounds a b y :=
  have l := h.mono (W.grade_c ..) hz.low
  have r := (W.grade_c ..).mono h hz.high
  ⟨⟨l.1,r.1⟩,⟨l.2,r.2⟩⟩


theorem emitter (hz : W.Emitter z) : W.Emitter x ∧ W.Emitter y := by
  obtain ⟨a,b,g⟩ := hz.capped.exists_bounds
  have t := h.bounds g
  have e := h.mono h hz.self_emit
  exact ⟨⟨t.1.capped,e.1⟩, ⟨t.2.capped,e.2⟩⟩

theorem fst {v : W.pt C} (f : Label.Map A C) (e : Emit z (fun n a => f n a.1) v) :
    Emit x f v :=
  (Emit.fst_iff x y f v).mp ((W.closed_emit _).mem_of_tendsto
    (h.tendsto.prodMk_nhds tendsto_const_nhds)
    ((eventually_ge_atTop _).mono fun _ ht => W.emit_fst_bake (f := f) e ht))

theorem inr {v : W.pt C} (f : Label.Map C B) (e : Emit v (fun n a => (0,f n a)) z) :
    Emit v f y :=
  (Emit.inr_iff v f x y).mp ((W.closed_emit _).mem_of_tendsto
    (tendsto_const_nhds.prodMk_nhds h.tendsto)
    (.of_forall fun t => W.emit_inr_bake (f := f) e t))

end Grade

theorem grade_of_heat {x : W.pt A} {y : W.pt B} (ht : 0 ≤ t)
    (h : W.heat t z = W.move t x ⊗ₛ y) :
    W.Grade z x y := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop t] with s hs
  symm

  have d := sub_nonneg.mpr hs
  have e : W.heat s z = W.move s x ⊗ₛ y := calc
    _ = W.heat (t + (s-t)) z := by rw [add_sub_cancel]
    _ = W.heat (s-t) (W.heat t z) := Direction.flow_add _ _ ht d
    _ = _ := by rw [h, W.heat_tensor d, move, move, ← Splitter.shift_add,
      sub_add_cancel, move]
  rw [bake, e, W.cool_tensor (ht.trans hs), move_neg_move]

theorem exists_grade_emitter (hz : W.Emitter z) :
    ∃ x y, W.Grade z x y ∧ Emit z (fun _ a => a.1) x ∧ Emit y (fun _ a => (0,a)) z := by
  obtain ⟨a,b,hb⟩ := hz.capped.exists_bounds
  let t := max (b-a) 0
  have ht : 0 ≤ t := le_max_right ..
  obtain ⟨u,y,e⟩ := W.heat_split hz.self_emit hb ht (sub_le_iff_le_add.mp (le_max_left ..))
  let x := W.move (-t) u
  have g : W.heat t z = W.move t x ⊗ₛ y := by rw [e, W.move_move_neg]
  have k := W.grade_of_heat ht g
  obtain ⟨kx,ky⟩ := k.emitter hz
  refine ⟨x,y,k, ?_, ?_⟩
  · rw [← W.emit_move t]
    have h := W.emits_move_heat hz.self_emit ht
    rw [g] at h
    exact h.comp ((W.emitter_move t kx).self_emit.fst y) (fun _ _ _ => rfl)
  · have h := W.emits_heat_left hz.self_emit t
    rw [g] at h
    exact (ky.self_emit.inr _).trans h


end Nest
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
