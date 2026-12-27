module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Spin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Nest
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.Convex
import Mathlib.Tactic.Linarith

/-!
# Selected states constitute a nest

Generic cone, specialization map to local nests.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
open CAT
open P2.Count (Scale)
open CategoryTheory MonoidalCategory

namespace Bouquet
variable {P : Places} {G : Rig} {σ : Scale} {B : Anchored P G σ}
  (Q : Bouquet B) (j : Option P) {A C : Label σ}

def device : Device.{0,0,0} (Label σ) where
  pt A := Q.set j A
  act e x := ⟨B.act e x.1, Q.act e x.2⟩
  ten x y := ⟨B.ten x.1 y.1, Q.ten x.2 y.2⟩
  act_refl x := Subtype.ext (B.act_refl x.1)
  act_trans e f x := Subtype.ext (B.act_trans e f x.1)
  dist_act e x y := B.dist_act e x.1 y.1
  dist_ten_left x y y' := B.dist_ten_left x.1 y.1 y'.1
  dist_ten_right x x' y := B.dist_ten_right x.1 x'.1 y.1
  act_tensor e f x y := Subtype.ext (B.act_tensor e f x.1 y.1)
  act_assoc x y z := Subtype.ext (B.act_assoc x.1 y.1 z.1)
  act_braid x y := Subtype.ext (B.act_braid x.1 y.1)

local instance : MixClosed (Q.set j A) :=
  ⟨by intros; apply Q.mix; assumption; assumption⟩

theorem distTen (x x' : (Q.device j).pt A) (y y' : (Q.device j).pt C) :
    dist (x ⊗ₛ y) (x' ⊗ₛ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 :=
  B.dist_ten_of_centered (Q.centered x.2) (Q.centered x'.2) y.1 y'.1


def nest : Nest σ where
  toDevice := Q.device j
  c t A := ⟨B.c j t A, Q.anchor ..⟩
  coil := (B.coil j).induce (fun _ x => x.1) 1 one_pos
    (fun x y => (one_mul (dist x y)).symm) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
  c_eq {A} h s t := Subtype.ext (dist_eq_zero.mp (by simp [B.dist_c, h]))
  ten_injective {A C x x' y y'} h := by
    have d := Q.distTen j x x' y y'
    rw [h, dist_self] at d
    constructor <;> apply dist_eq_zero.mp <;>
      nlinarith only [d, sq_nonneg (dist x x'), sq_nonneg (dist y y')]
  cat A := inferInstanceAs (CAT0 (Q.set j A))
  complete A := (Q.closed j A).completeSpace_coe
  zero A := ⟨⟨0, Q.zero ..⟩⟩
  tr A := (B.spin j A).restrict (Q.set j A) (fun t _ h => Q.spin h t)
  tr_origin A t := Subtype.ext (B.spin_zero ..)
  speed_sq A := B.speed_sq ..
  dist_tensor := Q.distTen j
  tensor_mix {A C} x x' y y' s := by
    apply Subtype.ext
    change B.ten (CAT.mix (X := Q.set j A) s x x').val (CAT.mix (X := Q.set j C) s y y').val =
      (CAT.mix (X := Q.set j (A ⊗ C)) s _ _).val
    rw [coe_mix, coe_mix, coe_mix]
    exact B.ten_mix ..
  swap {A C z} h := by
    obtain ⟨x,hx,y,hy,eq⟩ := Q.swap z.2 (congrArg (fun t => t.1) h)
    exact ⟨⟨x,hx⟩,⟨y,hy⟩,Subtype.ext eq⟩


variable {j}

instance : (Q.nest none).Conic where
  cone A := by
    refine ⟨fun t x => ⟨CAT.scale t x.1, Q.scale t x.2⟩, ?_⟩
    exact ⟨fun x => Subtype.ext (scale_zero x.1),
      fun x => Subtype.ext (scale_one x.1), fun x => dilations_scale.ray x.1,
      fun ht x y => dilations_scale.dist_eq ht x.1 y.1⟩

/-- Inclusion of selected states. -/
def reveal (x : (Q.nest j).pt A) : B.st j A := x.1

theorem reveal_mem (x : (Q.nest j).pt A) :
    Q.reveal x ∈ Q.set j A := x.2

theorem exists_reveal {x} (hx : x ∈ Q.set j A) : ∃ y, Q.reveal y = x :=
  ⟨⟨x,hx⟩,rfl⟩

@[simp] theorem reveal_dist (x y : (Q.nest j).pt A) :
    dist (Q.reveal x) (Q.reveal y) = dist x y := rfl

@[simp] theorem reveal_inj (x y : (Q.nest j).pt A) :
    Q.reveal x = Q.reveal y ↔ x = y := ⟨Subtype.ext, congrArg _⟩

@[simp] theorem reveal_zero (j A) : Q.reveal (0 : (Q.nest j).pt A) = 0 := rfl

@[simp] theorem reveal_act (x : (Q.nest j).pt A) (e : A ≅ C) :
    Q.reveal (e ◃ x) = B.act e (Q.reveal x) := rfl

@[simp] theorem reveal_tensor (x : (Q.nest j).pt A) (y : (Q.nest j).pt C) :
    Q.reveal (x ⊗ₛ y) = B.ten (Q.reveal x) (Q.reveal y) := rfl


@[simp] theorem reveal_c (j t A) :
    Q.reveal ((Q.nest j).c t A) = B.c j t A := rfl

@[simp] theorem reveal_move (x : (Q.nest j).pt A) (t) :
    Q.reveal ((Q.nest j).move t x) = (B.spin j A).shift t (Q.reveal x) := rfl

@[simp] theorem reveal_emits (x : (Q.nest j).pt A) (f : Label.Map A C) (y : (Q.nest j).pt C) :
    B.emits (Q.reveal x) f (Q.reveal y) ↔ Emit x f y :=
  Q.reveal_inj (Label.S f ◃ (x ⊗ₛ y)) (x ⊗ₛ y)

@[simp] theorem reveal_coord (x : (Q.nest j).pt A) :
    B.coord j (Q.reveal x) = (Q.nest j).length x := by
  simpa only [(Q.nest j).pair_c, B.pair_c, one_mul]
    using (show pair (Q.reveal x) (B.c j 1 A) = pair x ((Q.nest j).c 1 A) from rfl)

@[simp] theorem reveal_mix (t) (x y : (Q.nest j).pt A) :
    Q.reveal (CAT.mix t x y) = CAT.mix t (Q.reveal x) (Q.reveal y) :=
  map_mix_of_dist _ 1 (by simp) ..

@[simp] theorem reveal_scale (t) (x : (Q.nest none).pt A) :
    Q.reveal (CAT.scale t x) = CAT.scale t (Q.reveal x) :=
  map_scale_of_mix _ (Q.reveal_zero ..) Q.reveal_mix ..

/-- Specialization between nests. -/
def reduce (v : P) (x : (Q.nest none).pt A) : (Q.nest (some v)).pt A :=
  ⟨B.R v x.1, Q.spec v x.2⟩

@[simp] theorem reveal_reduce (v : P) (x : (Q.nest none).pt A) :
    Q.reveal (Q.reduce v x) = B.R v (Q.reveal x) := rfl


variable (v : P)

theorem dist_reduce (x y : (Q.nest none).pt A) :
    dist (Q.reduce v x) (Q.reduce v y) ≤ dist x y := B.dist_R v x.1 y.1

@[simp] theorem reduce_zero (A) : Q.reduce v (0 : (Q.nest none).pt A) = 0 :=
  Subtype.ext (B.R_zero ..)

@[simp] theorem norm_reduce (x : (Q.nest none).pt A) :
    dist 0 (Q.reduce v x) = dist 0 x := B.norm_R v x.1

@[simp] theorem reduce_c (t A) :
    Q.reduce v ((Q.nest none).c t A) = (Q.nest (some v)).c t A :=
  Subtype.ext (B.R_c ..)

@[simp] theorem reduce_length (x : (Q.nest none).pt A) :
    (Q.nest (some v)).length (Q.reduce v x) = (Q.nest none).length x := by
  rw [← reveal_coord, reveal_reduce, B.coord_R, reveal_coord]

@[simp] theorem reduce_move (x : (Q.nest none).pt A) (t : ℝ) :
    Q.reduce v ((Q.nest none).move t x) = (Q.nest (some v)).move t (Q.reduce v x) :=
  Subtype.ext (B.R_spin v x.1 t)

theorem reduce_emit {x : (Q.nest none).pt A} {y : (Q.nest none).pt C}
    {f : Label.Map A C} (h : Emit x f y) : Emit (Q.reduce v x) f (Q.reduce v y) :=
  (Q.reveal_emits ..).mp (B.emits_R _ v ((Q.reveal_emits x f y).mpr h))


theorem reduce_bounds {x : (Q.nest none).pt A} {a b} (h : (Q.nest none).Bounds a b x) :
    (Q.nest (some v)).Bounds a b (Q.reduce v x) := by
  constructor
  · rw [Therm.Low, ← reduce_c]
    exact Q.reduce_emit v h.low
  · rw [Therm.High, ← reduce_c]
    exact Q.reduce_emit v h.high

theorem reduce_emitter {x : (Q.nest none).pt A} (h : (Q.nest none).Emitter x) :
    (Q.nest (some v)).Emitter (Q.reduce v x) := by
  obtain ⟨a,b,hb⟩ := h.capped.exists_bounds
  exact ⟨(Q.reduce_bounds v hb).capped, Q.reduce_emit v h.self_emit⟩

end Bouquet
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
