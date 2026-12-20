module

public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Wave

/-!
# Scaling packets at each endpoint (logarithmic scale)
-/

@[expose] public section

noncomputable section

open scoped Quaternion

namespace OAI.NumberTheory.BSD.RADCOM.C09

namespace Wave

def biscale (x y : ℝ) (u : Wave) : Wave where
  q := Real.exp ((x+y)/2) • u.q
  b := Real.exp ((x+y)/2) * u.b
  left := u.left + (x-y)
  right := u.right + (x-y)
  amp := by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_left_comm]
    exact mul_le_mul_of_nonneg_left u.amp (Real.exp_pos _).le
  len := by linarith [u.len]

variable (w : Wave) (x y : ℝ)

@[simp] lemma q_biscale : (w.biscale x y).q = Real.exp ((x+y)/2) • w.q := rfl

@[simp] lemma b_biscale : (w.biscale x y).b = Real.exp ((x+y)/2) * w.b := rfl

@[simp] lemma left_biscale : (w.biscale x y).left = w.left + (x-y) := rfl

@[simp] lemma right_biscale : (w.biscale x y).right = w.right + (x-y) := rfl

@[simp] lemma L_biscale : (w.biscale x y).L = w.L := by simp [L]

@[simp] lemma δ_biscale : (w.biscale x y).δ = Real.exp ((x+y)/2) * w.δ := by
  simp [δ, mul_div_assoc]

lemma biscale_eq (G : QGroup) :
    w.biscale x y = (w.rt (Z.tau (x-y) : Z G)).scale (Real.exp y) := by
  have h : Real.exp ((x+y)/2) = Real.exp y * Real.exp ((x-y)/2) := by
    rw [← Real.exp_add]; ring_nf
  apply Wave.ext
  · rw [q_biscale, q_scale, q_rt, max_eq_right (Real.exp_pos _).le,
      h, mul_smul, Z.s, mul_smul_comm]
    simp
  · simp [max_eq_right (Real.exp_pos _).le, h, mul_assoc]
  · simp
  · simp

lemma star_biscale :
    star (w.biscale x y) = (star w).biscale y x := by
  apply Wave.ext <;> simp [add_comm x y] <;> ring


@[simp] lemma mass_biscale :
    (w.biscale x y).mass = Real.exp y * w.mass := by
  rw [w.biscale_eq x y ⊤, mass_scale, mass_rt, max_eq_right (Real.exp_pos _).le]

@[simp] lemma comass_biscale :
    (w.biscale x y).comass = Real.exp x * w.comass := by
  rw [← mass_star, star_biscale, mass_biscale, mass_star]

lemma biscale_add_add (x' y' : ℝ) :
    w.biscale (x+x') (y+y') = (w.biscale x y).biscale x' y' := by
  have h : Real.exp ((x+x'+(y+y'))/2) = Real.exp ((x'+y')/2) * Real.exp ((x+y)/2) := by
    rw [← Real.exp_add]; ring_nf
  apply Wave.ext <;> simp [h, mul_assoc, mul_smul] <;> ring

@[simp] lemma biscale_zero_zero : w.biscale 0 0 = w := by apply Wave.ext <;> simp

lemma biscale_self :
    w.biscale x x = w.scale (Real.exp x) := by
  apply Wave.ext <;> simp [max_eq_right (Real.exp_pos _).le, add_self_div_two]

@[simp] lemma scale_one : w.scale 1 = w := by apply Wave.ext <;> simp

end Wave

namespace Packet

def biscale (x y : ℝ) : Packet → Packet := fold (fun w => (w.biscale x y).packet)

@[simp] lemma biscale_zero (x y : ℝ) : biscale x y 0 = 0 := fold_zero _

@[simp] lemma biscale_packet (x y : ℝ) (w : Wave) :
    w.packet.biscale x y = (w.biscale x y).packet := fold_packet _ _

@[simp] lemma biscale_add (x y : ℝ) (p t : Packet) :
    (p+t).biscale x y = p.biscale x y + t.biscale x y :=
  fold_add _ _ _


variable (p : Packet) (x y : ℝ)

lemma biscale_eq (G : QGroup) :
    p.biscale x y = (p.rt (Z.tau (x-y) : Z G)).scale (Real.exp y) := by
  induction p <;> simp [Wave.biscale_eq _ _ _ G, *]


@[simp] lemma q_biscale : (p.biscale x y).q = Real.exp ((x+y)/2) • p.q := by
  induction p <;> simp [*, smul_add]

@[simp] lemma b_biscale : (p.biscale x y).b = Real.exp ((x+y)/2) * p.b := by
  induction p <;> simp [*, mul_add]

@[simp] lemma δ_biscale : (p.biscale x y).δ = Real.exp ((x+y)/2) * p.δ := by
  induction p <;> simp [*, mul_add]

@[simp] lemma mass_biscale : (p.biscale x y).mass = Real.exp y * p.mass := by
  induction p <;> simp [*, mul_add]

@[simp] lemma comass_biscale : (p.biscale x y).comass = Real.exp x * p.comass := by
  induction p <;> simp [*, mul_add]

lemma profile_biscale (G : QGroup) :
    (p.biscale x y).profile G = ((p.profile G).rt (Z.tau (x-y))).scale (Real.exp y) := by
  rw [p.biscale_eq x y G, profile_scale, profile_rt]

lemma star_biscale :
    star (p.biscale x y) = (star p).biscale y x := by
  induction p <;> simp [*, Wave.star_biscale]

lemma biscale_add_add (x' y' : ℝ) :
    p.biscale (x+x') (y+y') = (p.biscale x y).biscale x' y' := by
  induction p <;> simp [*, Wave.biscale_add_add]

@[simp] lemma biscale_zero_zero : p.biscale 0 0 = p := by induction p <;> simp [*]

lemma biscale_self : p.biscale x x = p.scale (Real.exp x) := by
  induction p <;> simp [*, Wave.biscale_self]

@[simp] lemma scale_one : p.scale 1 = p := by induction p <;> simp [*]

lemma biscale_zero_right (G : QGroup) :
    p.biscale x 0 = p.rt (Z.tau x : Z G) := by
  rw [p.biscale_eq x 0 G, Real.exp_zero, scale_one, sub_zero]

end Packet
end OAI.NumberTheory.BSD.RADCOM.C09
