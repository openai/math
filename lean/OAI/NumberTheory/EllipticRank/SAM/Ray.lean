module
public import OAI.NumberTheory.EllipticRank.SAM.Ink

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}
abbrev Page (I : NSA.Obj.{0}) := I ⟶ᵢ fixed ℝ
abbrev Meter (I : NSA.Obj.{0}) := Page I ⟶ᵢ fixed ℕ
/-- Read the first arm on input pages, second arm on output/control pages. -/
abbrev Ray (I : NSA.Obj.{0}) := Meter I ×ᵢ Meter I

variable {I D A : NSA.Obj.{0}} {X Z : C.Obj}
variable {c : Clock G} {P p B : ℝˢ} {h : G.R}

@[trop_unfold, internal] def unit (c : Clock G) : ℝˢ := (c.M : ℝˢ)⁻¹
open scoped Clock

@[internal] def fits (P : ℝˢ) (x : Page I) : Prop := ★(∀ i, |x i| ≤ P)

theorem fits_iff {x : Page I} : fits P x ↔ ∀ i, |x i| ≤ P := by standardize; rfl

/-- Natural readings interpreted in units of 1/M. Pose gives magnitude
bound B and momentum error bound B/M after interpretation. -/
structure Pose (c : Clock G) (P B : ℝˢ) (w : Ray I) : Prop where
  left {x} : fits P x → (ifst w x : ℝˢ) ≤ B * c.M
  right {x} : fits P x → (isnd w x : ℝˢ) ≤ B * c.M
  law {x y z} : fits P x → fits P y → fits P z →
    (∀ i, |x i - (z i + y i)| ≤ unit c) →
    |(ifst w x : ℝˢ) - (isnd w z + (isnd w y : ℝˢ))| ≤ B

/-- Phase growth allowed. -/
structure Room (c : Clock G) (B : ℝˢ) : Prop where
  low : 1 ≤ B
  mod : B ≼ₐ[(c.S : ℝˢ)] 1

theorem Room.modG (g : Room c B) : G.Mod B := by rtrop only [g.mod]

theorem Room.cap (g : Room c B) {n : ℕˢ} (l : (n : ℝˢ) ≤ B * c.M) :
    n ≤ c.M^2 := by xrtrop +cash only [g.mod,l]

namespace Screen
variable (s : Screen A V)

@[internal]
def capRay (c : Clock G) (x : A ⟶ᵢ fixed ℕ) : A ⟶ᵢ fixed ℕ :=
  ★[m:=c.M](fun a => min (x a) (m^2))

def warm (c : Clock G) (x : A ⟶ᵢ fixed ℕ) :=
  s.ink (c.M^2) (capRay c x) (by standardize; exact fun _ => min_le_right ..)
    (unit c) (by xrtrop +cash)

def cold (c : Clock G) (x : A ⟶ᵢ fixed ℕ) :=
  s.ink (c.M^2) (capRay c x) (by standardize; exact fun _ => min_le_right ..)
    (-unit c) (by xrtrop +cash)

@[legal] theorem legal_warm : Legal (s.warm c) := by unfold warm; legal
@[legal] theorem legal_cold : Legal (s.cold c) := by unfold cold; legal

theorem axis_heat (c : Clock G) (x : A ⟶ᵢ fixed ℕ) : Axis (s.warm c x) (s.cold c x) :=
  (s.paint_ink ..).axis (s.paint_ink ..) (by simp)

variable {x : A ⟶ᵢ fixed ℕ}

private theorem cap_eq (g : Room c B) (bound : ∀ a, (x a : ℝˢ) ≤ B * c.M) (a) :
    capRay c x a = x a := by
  have l := g.cap (bound a)
  standardize with l; exact min_eq_left l

theorem warm_paint (g : Room c B) (bound : ∀ a, (x a : ℝˢ) ≤ B * c.M) :
    s.Paint (fun a => unit c * x a) (s.warm c x) :=
  (s.paint_ink ..).congr fun a => by rw [cap_eq g bound]

theorem cold_paint (g : Room c B) (bound : ∀ a, (x a : ℝˢ) ≤ B * c.M) :
    s.Paint (fun a => -unit c * x a) (s.cold c x) :=
  (s.paint_ink ..).congr fun a => by rw [cap_eq g bound]

theorem warm_box (g : Room c B) (bound : ∀ a, (x a : ℝˢ) ≤ B * c.M) :
    (s.warm c x).box B := by
  refine (s.warm_paint g bound).box (fun a => ?_) g.modG
  rw [abs_of_nonneg (by xrtrop +cash),unit, inv_mul_le_iff₀ (by rtrop), mul_comm]
  exact bound a

end Screen

namespace Rig
variable (r : Rig I D c X Z)

@[internal] def read (w : Ray I) := icomp (ifst w) r.x

def warm (w : Ray I) : X.Flag := r.sx.warm c (r.read w)
def cold (w : Ray I) : X.Flag := r.sx.cold c (r.read w)
/-- Return, with flags painted from positive- and negative-sign readings
(capped, immaterial under Room, Pose and Laser bounds). -/
def spin (w : Ray I) := ringBack (r.warm w) (r.cold w)
def fee (w : Ray I) := width (r.warm w) (r.cold w)
def work (w : Ray I) := energy (r.warm w) (r.cold w)

@[legal] theorem legal_warm : Legal r.warm := by unfold warm; legal
@[legal] theorem legal_cold : Legal r.cold := by unfold cold; legal
@[legal] theorem legal_spin : Legal r.spin := by unfold spin; legal
@[legal] theorem legal_fee : Legal r.fee := by unfold fee; legal
@[legal] theorem legal_work : Legal r.work := by unfold work; legal

theorem axis (w) : Axis (r.warm w) (r.cold w) := r.sx.axis_heat ..

theorem spin_tr (w F) : (r.spin w F).tr = F.tr := (r.axis _).tr _

theorem fee_nonneg (w F) : 0 ≤ r.fee w F := (r.axis _).width_nonneg _

@[simp] theorem read_eq (w a) : r.read w a = ifst w (r.x a) := icomp_apply ..

variable {r}

namespace Laser
variable (L : r.Laser P p h)

include L in
theorem page (a) : fits P (r.x a) := fits_iff.mpr (L.bound_x a)

variable {w : Ray I}
include L

theorem safe (pose : Pose c P B w) (a) : (r.read w a : ℝˢ) ≤ B * c.M := by
  rw [read_eq]; exact pose.left (L.page a)

theorem warm (room : Room c B) (pose : Pose c P B w) :
    r.sx.Paint (fun a => unit c * r.read w a) (r.warm w) :=
  r.sx.warm_paint room (L.safe pose)

theorem cold (room : Room c B) (pose : Pose c P B w) :
    r.sx.Paint (fun a => -unit c * r.read w a) (r.cold w) :=
  r.sx.cold_paint room (L.safe pose)

theorem warm_norm (room : Room c B) (pose : Pose c P B w) :
    (r.warm w).norm ^ 2 ≤ G.res B ^ 2 * G.res P :=
  (norm_box (r.sx.warm_box room (L.safe pose)) room.modG).trans
    (mul_le_mul_of_nonneg_left L.dim_x (sq_nonneg _))

end Laser
end Rig
end OAI.NumberTheory.EllipticRank.SAM
