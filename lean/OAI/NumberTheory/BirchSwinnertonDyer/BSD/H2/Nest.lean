module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Calculus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.Splitter
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.System
import Mathlib.Tactic.Linarith

/-!
# The local hypotheses for entropy

We will apply this to selected states in a bouquet at any site.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
open CAT
open P2.Count (Scale)
open CategoryTheory MonoidalCategory

structure Nest (σ : Scale) extends Therm.{0} σ where
  [cat : ∀ A, CAT0 (pt A)]
  [complete : ∀ A, CompleteSpace (pt A)]
  [zero : ∀ A, Zero (pt A)]
  tr (A) : Splitter (pt A)
  tr_origin (A t) : (tr A).shift t 0 = c t A
  speed_sq (A) : (tr A).speed ^ 2 = A.rate
  dist_tensor {A B} (x x' : pt A) (y y' : pt B) :
    dist (x ⊗ₛ y) (x' ⊗ₛ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2
  tensor_mix {A B} (x x' : pt A) (y y' : pt B) (s : ℝ) :
    mix s x x' ⊗ₛ mix s y y' = mix s (x ⊗ₛ y) (x' ⊗ₛ y')
  swap {A B} {z : pt (A ⊗ B)} :
    Device.Swap z → ∃ x y, z = x ⊗ₛ y

namespace Nest

attribute [instance] cat complete zero
attribute [simp] tr_origin

variable {σ : Scale} (W : Nest σ) {A B C : Label σ}

instance : Nonempty (W.pt A) := ⟨0⟩

@[simp] theorem c_zero (A) : W.c 0 A = 0 := by rw [← tr_origin, Splitter.shift_zero]


@[simp] theorem act_zero (e : A ≅ B) : e ◃ (0 : W.pt A) = 0 := by
  rw [← W.c_zero A, W.act_c, W.c_zero]

@[simp] theorem tensor_zero (A B) : (0 : W.pt A) ⊗ₛ (0 : W.pt B) = 0 := by
  simpa using (W.c_tensor 0 A B).symm

theorem norm_tensor (x : W.pt A) (y : W.pt B) :
    dist 0 (x ⊗ₛ y) ^ 2 = dist 0 x ^ 2 + dist 0 y ^ 2 := by
  simpa using W.dist_tensor 0 x 0 y

theorem act_mix (e : A ≅ B) (s : ℝ) (x y : W.pt A) :
    e ◃ mix s x y = mix s (e ◃ x) (e ◃ y) :=
  map_mix_of_dist _ 1 (by simp) ..

abbrev move (t : ℝ) (x : W.pt A) : W.pt A :=
  (W.tr A).shift t x

@[simp] theorem move_c (s t : ℝ) (A) : W.move s (W.c t A) = W.c (s+t) A := by
  rw [← tr_origin, move, ← Splitter.shift_add, tr_origin]

theorem act_move (e : A ≅ B) (s : ℝ) (x : W.pt A) :
    e ◃ W.move s x = W.move s (e ◃ x) :=
  Splitter.map_shift _ _ _ (W.continuous_act e) (W.act_mix e) 0 (by simp) ..


@[simp] theorem move_neg_move (t : ℝ) (x : W.pt A) :
    W.move (-t) (W.move t x) = x := Splitter.shift_neg_shift ..

@[simp] theorem move_move_neg (t : ℝ) (x : W.pt A) :
    W.move t (W.move (-t) x) = x := Splitter.shift_shift_neg ..

theorem tensor_move (s : ℝ) (x : W.pt A) (y : W.pt B) :
    W.move s x ⊗ₛ W.move s y = W.move s (x ⊗ₛ y) :=
  Splitter.map₂_shift _ _ _ _ (W.continuous_ten A B) (fun _ _ _ _ _ => W.tensor_mix ..)
    0 0 (by simp [← W.c_tensor]) ..

@[simp] theorem emit_move (t : ℝ) (x : W.pt A) (f : Label.Map A B) (y : W.pt B) :
    Emit (W.move t x) f (W.move t y) ↔ Emit x f y := by
  rw [Emit, tensor_move, act_move, ← dist_eq_zero, move, move,
    Splitter.dist_shift_shift, dist_eq_zero]
  rfl

theorem low_move (s t : ℝ) (x : W.pt A) :
    W.Low (s+t) (W.move s x) ↔ W.Low t x := by
  rw [Therm.Low, ← move_c]
  exact emit_move ..

theorem high_move (s t : ℝ) (x : W.pt A) :
    W.High (s+t) (W.move s x) ↔ W.High t x := by
  rw [Therm.High, ← move_c]
  exact emit_move ..

theorem bounds_move (s t u : ℝ) (x : W.pt A) :
    W.Bounds (s+t) (s+u) (W.move s x) ↔ W.Bounds t u x := by
  exact ⟨fun h => ⟨(W.low_move ..).mp h.low, (W.high_move ..).mp h.high⟩,
    fun h => ⟨(W.low_move ..).mpr h.low, (W.high_move ..).mpr h.high⟩⟩

theorem emitter_move (t : ℝ) {x : W.pt A} (h : W.Emitter x) :
    W.Emitter (W.move t x) := by
  obtain ⟨a,b,hb⟩ := h.capped.exists_bounds
  exact ⟨((W.bounds_move ..).mpr hb).capped, (W.emit_move ..).mpr h.self_emit⟩

def length (x : W.pt A) : ℝ := (W.tr A).coord 0 x

@[fun_prop] theorem continuous_length (A) : Continuous (W.length (A := A)) := by
  unfold length
  fun_prop

@[simp] theorem length_zero (A) : W.length (0 : W.pt A) = 0 := by simp [length]

@[simp] theorem length_move (t : ℝ) (x : W.pt A) :
    W.length (W.move t x) = W.length x + t*A.rate := by
  simp only [length, move, Splitter.coord_shift, speed_sq]

@[simp] theorem length_c (t : ℝ) (A) : W.length (W.c t A) = t * A.rate := by
  simpa only [move, tr_origin, length_zero, zero_add] using W.length_move t (0 : W.pt A)

theorem pair_c (x : W.pt A) (t : ℝ) : pair x (W.c t A) = t * W.length x := by
  rw [← tr_origin]; exact Splitter.pair_shift_zero ..


theorem dist_move_sq (s : ℝ) (x y : W.pt A) :
    dist (W.move s x) y ^ 2 = dist x y ^ 2 +
      2*s*(W.length x-W.length y) + s^2*A.rate := by
  rw [dist_comm, move, Splitter.dist_shift_sq, dist_comm, speed_sq, length, length,
    Splitter.coord_sub]

@[simp] theorem norm_act (e : A ≅ B) (x : W.pt A) : dist 0 (e ◃ x) = dist 0 x := by
  simpa using W.dist_act e 0 x

theorem pair_act (e : A ≅ B) (x y : W.pt A) : pair (e ◃ x) (e ◃ y) = pair x y := by
  simp [pair]

theorem pair_tensor (x x' : W.pt A) (y y' : W.pt B) :
    pair (x ⊗ₛ y) (x' ⊗ₛ y') = pair x x' + pair y y' := by
  simp only [pair, norm_tensor, dist_tensor]
  ring

@[simp] theorem length_act (e : A ≅ B) (x : W.pt A) :
    W.length (e ◃ x) = W.length x := by
  simpa [pair_c] using W.pair_act e x (W.c 1 A)

@[simp] theorem length_tensor (x : W.pt A) (y : W.pt B) :
    W.length (x ⊗ₛ y) = W.length x + W.length y := by
  simpa [← W.c_tensor, pair_c] using W.pair_tensor x (W.c 1 A) y (W.c 1 B)

theorem closed_emit (f : Label.Map A B) :
    IsClosed {p : W.pt A × W.pt B | Emit p.1 f p.2} := by
  unfold Emit
  exact isClosed_eq ((W.continuous_act _).comp (W.continuous_ten A B))
    (W.continuous_ten A B)


theorem emit_mix {x x' : W.pt A} {y y' : W.pt B} {f : Label.Map A B}
    (h : Emit x f y) (h' : Emit x' f y') (s : ℝ) :
    Emit (mix s x x') f (mix s y y') := by
  rw [Emit, tensor_mix, act_mix, h, h']

theorem emit_flow (D : Direction (W.pt A)) (E : Direction (W.pt B))
    {x : W.pt A} {y : W.pt B} {f : Label.Map A B}
    (h : Emit x f y)
    (g : ∀ t ≥ 0, Emit (D.flow 0 t) f (E.flow 0 t)) (t : ℝ) :
    Emit (D.flow x t) f (E.flow y t) :=
  Direction.flow_rel D E (r := fun x y => Emit x f y)
    (W.closed_emit f) (fun s _ _ _ _ h h' => W.emit_mix h h' s) 0 0 g h t

theorem hot_anchor (A) {t} (ht : 0 ≤ t) :
    (W.tr A).dir.flow 0 t = W.c t A := by
  rw [Splitter.dir_flow _ _ ht, tr_origin]

theorem origin_emit (f : Label.Map A B) : Emit (0 : W.pt A) f 0 := by
  simp [Emit]

theorem anchor_emit_zero {t} (ht : 0 ≤ t) (f : Label.Map A B) :
    Emit (W.c t A) f 0 := by
  simpa using (W.control ht).emit f

theorem emit_move_left {x : W.pt A} {y : W.pt B} {f : Label.Map A B}
    (h : Emit x f y) {t : ℝ} (ht : 0 ≤ t) :
    Emit (W.move t x) f y := by
  rw [move, ← Splitter.dir_flow _ _ ht]
  exact W.emit_flow _ 0 h (fun s hs => by rw [W.hot_anchor _ hs]; exact W.anchor_emit_zero hs f) t


theorem joint_bounds {x : W.pt A} {y : W.pt B}
    (hx : W.Capped x) (hy : W.Capped y) :
    ∃ a b, W.Bounds a b x ∧ W.Bounds a b y := by
  obtain ⟨a,b,hx⟩ := hx.exists_bounds
  obtain ⟨c,d,hy⟩ := hy.exists_bounds
  exact ⟨min a c, max b d, hx.mono (min_le_left ..) (le_max_left ..),
    hy.mono (min_le_right ..) (le_max_right ..)⟩

theorem bounds_mix {x y : W.pt A} {a b}
    (hx : W.Bounds a b x) (hy : W.Bounds a b y) (s : ℝ) :
    W.Bounds a b (mix s x y) := by
  constructor
  · unfold Therm.Low; simpa using W.emit_mix hx.low hy.low s
  · unfold Therm.High; simpa using W.emit_mix hx.high hy.high s

theorem emitter_mix {x y : W.pt A} (hx : W.Emitter x) (hy : W.Emitter y) (s : ℝ) :
    W.Emitter (mix s x y) := by
  obtain ⟨a,b,hx',hy'⟩ := W.joint_bounds hx.capped hy.capped
  exact ⟨(W.bounds_mix hx' hy' s).capped, W.emit_mix hx.self_emit hy.self_emit s⟩

class Conic (W : Nest σ) : Prop where
  cone : ∀ A, IsCone (W.pt A)

attribute [instance] Conic.cone

variable [Conic W]


theorem act_scale (e : A ≅ B) (t : ℝ) (x : W.pt A) :
    e ◃ scale t x = scale t (e ◃ x) :=
  map_scale_of_mix _ (W.act_zero e) (W.act_mix e) ..

theorem tensor_scale (t : ℝ) (x : W.pt A) (y : W.pt B) :
    scale t x ⊗ₛ scale t y = scale t (x ⊗ₛ y) :=
  map₂_scale _ (W.tensor_zero ..) (fun _ _ _ _ _ => W.tensor_mix ..) ..

theorem scale_c {s : ℝ} (hs : 0 ≤ s) (t A) :
    scale s (W.c t A) = W.c (s*t) A := by
  rw [← tr_origin, Splitter.scale_shift_zero _ hs, tr_origin]

theorem emit_scale {x : W.pt A} {y : W.pt B} {f : Label.Map A B}
    (h : Emit x f y) (s : ℝ) : Emit (scale s x) f (scale s y) := by
  rw [Emit, tensor_scale, act_scale, h]

theorem bounds_scale {x : W.pt A} {a b} (h : W.Bounds a b x) {s : ℝ} (hs : 0 ≤ s) :
    W.Bounds (s*a) (s*b) (scale s x) :=
  ⟨by rw [Therm.Low, ← W.scale_c hs]; exact W.emit_scale h.low s,
   by rw [Therm.High, ← W.scale_c hs]; exact W.emit_scale h.high s⟩

theorem emitter_scale {x : W.pt A} (h : W.Emitter x) (s : ℝ) :
    W.Emitter (scale s x) := by
  obtain ⟨a,b,hb⟩ := h.capped.exists_bounds
  exact ⟨by simpa using (W.bounds_scale hb (le_max_right s 0)).capped,
    W.emit_scale h.self_emit s⟩

end Nest

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
