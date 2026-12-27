module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Foundation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.Estimates

/-! Global descent of squared distance. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.Filter Filter

namespace BSD.Ad.Macro

variable {I : Type} {e : Macro I}
variable {X Y Z : I → Type}
variable [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
variable [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]
variable [∀ i, AddCommGroup (Z i)] [∀ i, Finite (Z i)]


variable {p p' : e.Flock X} {q : e.Flock Y}

open World

namespace Flock

@[expose] noncomputable def d2 (p p' : e.Flock X) :=
  e.scale (fun i => dist (p i) (p' i) ^ 2)

lemma d2_comm (p p' : e.Flock X) : p.d2 p' = p'.d2 p :=
  e.scale_congr (Eventually.of_forall fun _ => by rw [dist_comm])

lemma Near.d2_left {r : e.Flock X} (h : p.Near p') (hp : p.Bounded) (hp' : p'.Bounded)
    (hr : r.Bounded) : p.d2 r = p'.d2 r := by
  obtain ⟨a,b,k⟩ := (hp.ten hp').ten hr
  rw [← sub_eq_zero, ← abs_nonpos_iff]
  calc
    _ ≤ (2*(b-a)) • (p.gap p' + p'.gap p) := by
      rw [gap_scale,gap_scale,d2,d2]
      dscale
      filter_upwards [k] with i ki
      obtain ⟨ki,kr⟩ := Sky.caps_ten.mp ki
      obtain ⟨kp,kp'⟩ := Sky.caps_ten.mp ki
      exact kp.change_sq kp' kr
    _ = 0 := by rw [h.fwd,h.bwd,add_zero,smul_zero]

end Flock

namespace Obj.Internal

variable {x x' : e.Obj X}

lemma Rep.d2 (h : x.Rep p) (k : x'.Rep p') :
    x.d2 x' = e.scale (fun i => dist (p i) (p' i) ^ 2) :=
  calc
    _ = x.flock.d2 x'.flock := d2_flock ..
    _ = p.d2 x'.flock := (Rep.near h).d2_left
      (rep_flock _).valid.bounded h.valid.bounded (rep_flock _).valid.bounded
    _ = p.d2 p' := by
      rw [Flock.d2_comm,Flock.d2_comm p]
      exact (Rep.near k).d2_left (rep_flock _).valid.bounded k.valid.bounded h.valid.bounded

variable (x x') (y : e.Obj Y)

lemma d2_nonneg : 0 ≤ x.d2 x' := by
  rw [d2_flock]
  dscale
  exact Eventually.of_forall fun _ => sq_nonneg _

lemma d2_self : x.d2 x = 0 := by
  simp [d2_flock]

lemma d2_comm : x.d2 x' = x'.d2 x := by
  rw [d2_flock,d2_flock]
  exact Flock.d2_comm ..

lemma d2_shift_left (t : ℝ) :
    (x.shift t).d2 x' = x.d2 x' + (2*t) • (x.len - x'.len) + t^2 • e.span X := by
  rw [d2_comm, d2_comm x, Rep.d2 (rep_flock x') (Rep.shift (rep_flock x) _),
    d2_flock,len_flock,len_flock,span]
  dscale
  exact Eventually.of_forall fun _ => Sky.dist_shift_sq ..

lemma d2_tensor (y' : e.Obj Y) :
    (x.tensor y).d2 (x'.tensor y') = x.d2 x' + y.d2 y' := by
  rw [Rep.d2 (Rep.tensor (rep_flock x) (rep_flock y)) (Rep.tensor (rep_flock x') (rep_flock y')),
    d2_flock,d2_flock]
  dscale
  exact Eventually.of_forall fun _ => Sky.dist_sq_ten ..

lemma d2_quad (u v : e.Obj X) :
    x.d2 x' + u.d2 v ≤ x.d2 u + x'.d2 u + x.d2 v + x'.d2 v := by
  rw [add_right_comm _ (x.d2 v), d2_comm x' u, d2_comm x v]
  simp only [d2_flock]
  dscale
  exact Eventually.of_forall fun _ =>
    (le_add_of_nonneg_right (mul_nonneg (by norm_num) (sq_nonneg _))).trans (CAT.quad_strong ..)

lemma d2_triangle (u : e.Obj X) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a*b) • x.d2 x' ≤ a • x.d2 u + b • u.d2 x' := by
  rw [mul_comm,d2_comm x u]
  simp only [d2_flock]
  dscale
  refine Eventually.of_forall fun i => sub_nonneg.mp ?_
  rw [show a = 1 - b by linarith]
  exact (sq_nonneg _).trans (CAT.dist_mix_sq_le ⟨hb,by linarith⟩ ..)

end Obj.Internal
end BSD.Ad.Macro

end OAI.NumberTheory.BirchSwinnertonDyer
