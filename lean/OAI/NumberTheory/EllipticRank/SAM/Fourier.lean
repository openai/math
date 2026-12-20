module
public import OAI.NumberTheory.EllipticRank.SAM.Tone
public import OAI.NumberTheory.RankCircuits.HX.DimPi
public import OAI.NumberTheory.EllipticRank.HX.Peel

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

variable {c : Clock G} {X Z : C.Obj}
open Hom

namespace Beat
variable (u : Beat c X)

/-- Time into frequency. -/
def pulse (t : c.Time) : X ⟶ₕ Stage X c.N :=
  Hom.pi fun z => u.w (zval z * zval t)

@[legal] theorem legal_pulse : Legal u.pulse := by unfold pulse; legal

theorem read_pulse (z t : c.Time) :
    (Hom.eval _ z).comp (u.pulse t) = u.w (zval z * zval t) :=
  eval_comp_pi ..

def fourier := Hom.copi u.pulse

theorem fourier_single (t : c.Time) :
    u.fourier.comp (Hom.single _ t) = u.pulse t :=
  copi_comp_single ..

def pick (t : c.Time) : Stage X c.N ⟶ₕ X :=
  Hom.copi fun z => u.w (-(zval z * zval t))

@[legal] theorem legal_pick : Legal u.pick := by unfold pick; legal

theorem pick_pulse (t v : c.Time) :
    (u.pick t).comp (u.pulse v) =
    ∑ₕ z : c.Time, u.w (zval z * (zval v - zval t)) := by
  unfold pick pulse
  rw [copi_comp_pi]
  apply Hom.sum_congr; intro z
  rw [←u.add]; congr 1
  standardize; ring

theorem pick_pulse_ker (t : c.Time) :
    ((u.pick t).comp (u.pulse t)).ker = ⊥ := by
  have e : (u.pick t).comp (u.pulse t) = ∑ₕ _ : c.Time, Hom.id X := by
    rw [pick_pulse]
    apply Hom.sum_congr; intro z
    rw [show zval z * (zval t-zval t) = (0:ℤˢ) by standardize; ring, u.zero]
  rw [e]
  have : G.Small (HFin (2^(c.L*c.g^3))) := c.small_Time
  have k : (∑ₕ _ : c.Time, Hom.id X).ker = (Hom.id X).ker :=
    copies_two_ker u.two_ker (Hom.id X) (c.L*c.g^3)
  rw [k]; ext; simp

theorem pick_pulse_other {t v : c.Time} (h : t ≠ v) :
    (u.pick t).comp (u.pulse v) = 0 := by
  rw [pick_pulse]
  apply u.orthogonal <;> standardize with h <;> omega

theorem fourier_ker : u.fourier.ker = ⊥ := by
  have diag (t : c.Time) : ((u.pick t).comp (u.pulse t)).rank = X.dim := by
    simpa [rank,u.pick_pulse_ker] using ((u.pick t).comp (u.pulse t)).dim_ker_add_range
  have pulse (t : c.Time) : (u.pulse t).range ≤ u.fourier.range := by
    rw [← fourier_single,range,image_comp]
    exact Hom.image_mono _ le_top
  have e := Sub.triangular_rank (fun _ : c.Time => 0) u.fourier.range u.pulse u.pick
    pulse (fun _ _ h _ => pick_pulse_other u h)

  simp only [diag] at e
  have m : (Stage X c.N).dim ≤ u.fourier.range.dim :=
    (Obj.dim_pi _).le.trans e
  rw [← Sub.dim_eq_zero]
  linarith only [u.fourier.dim_ker_add_range,m,u.fourier.ker.dim_nonneg]

end Beat

namespace Clock
variable (c : Clock G)
open scoped Clock

/-- Number of inputs in a short convolution. -/
def T : ℕˢ := c.N - c.M^2

@[scoped trop_trigger hnatCast]
theorem T_trigger : (c.T : ℝˢ) = c.N - (c.M:ℝˢ)^2 := by
  have le : c.M^2 ≤ c.N := by xrtrop +cash
  unfold T
  generalize c.N = n, c.M = m at *
  standardize with le
  rw [Nat.cast_sub le,Nat.cast_pow]

instance : G.Small (HFin c.T) := Scale.small_hFin (by rtrop)

abbrev Lane := HFin c.T

/-- Encode a time. -/
@[internal]
def fin (n t : ℕˢ) (h : 0 < n) : HFin n :=
  ★((⟨t%n, Nat.mod_lt _ h⟩ : Fin n))

def encode (t : ℕˢ) : c.Time :=
  fin c.N t (by xrtrop +cash)

@[legal] theorem legal_encode : Legal c.encode := by unfold encode; legal

theorem val_encode {t} (h : t < c.N) : hval (c.encode t) = t := by
  unfold encode
  standardize with h
  exact Nat.mod_eq_of_lt h

theorem lane_bound (t : c.Lane) {m} (h : m ≤ c.M^2) : hval t + m < c.N := by
  revert t; unfold Lane T; standardize with h
  intro t; omega

end Clock

namespace Convolution

variable {I : NSA.Obj.{0}} [G.Small I]
variable (c : Clock G) (d : I → ℕˢ) (f : I → (X ⟶ₕ Z))

def ray (t : c.Lane) : X ⟶ₕ Stage Z c.N :=
  ∑ₕ i, (Hom.single _ (c.encode (hval t + d i))).comp (f i)

/-- Time convolution, taps `f i` at delays `d i`. -/
def conv : Stage X c.T ⟶ₕ Stage Z c.N :=
  Hom.copi (ray c d f)

@[legal] theorem legal_ray : Legal (ray (X:=X) (Z:=Z) (I:=I) c) := by unfold ray; legal
@[legal] theorem legal_conv : Legal (conv (X:=X) (Z:=Z) (I:=I) c) := by unfold conv; legal

/-- Frequency response. -/
def tuned (v : Beat c Z) (d : I → ℕˢ) (f : I → (X ⟶ₕ Z)) (z : c.Time) : X ⟶ₕ Z :=
  ∑ₕ i, (v.w (zval z * d i)).comp (f i)

@[legal] theorem legal_tuned (v : Beat c Z) :
    Legal (tuned (X:=X) (I:=I) c v) := by unfold tuned; legal

structure Good (u : Beat c X) (v : Beat c Z) : Prop where
  bound (i) : d i ≤ c.M^2
  lock (i) : u.Locks v (f i)
  ld : Legal d
  lf : Legal f

namespace Good

variable {c d f} {u : Beat c X} {v : Beat c Z}
variable (h : Good c d f u v)
include h

theorem read_ray (z : c.Time) (t : c.Lane) :
    (Hom.eval _ z).comp (v.fourier.comp (ray c d f t)) =
    (tuned c v d f z).comp (u.w (zval z * zval t)) := by
  have ld := h.ld
  have := h.lf
  unfold ray tuned
  rw [comp_sum,comp_sum,sum_comp]
  apply Hom.sum_congr; intro i
  rw [← Hom.comp_assoc v.fourier, v.fourier_single, ← Hom.comp_assoc, v.read_pulse]
  have e (m : ℕˢ) (hm : m ≤ c.M^2) :
      zval z * zval (c.encode (hval t + m)) = zval z * m + zval z * zval t := by
    unfold zval; rw [c.val_encode (c.lane_bound t hm)]
    standardize; push_cast; ring
  rw [e _ (h.bound i), v.add, Hom.comp_assoc, Hom.comp_assoc, h.lock]

/-- Bound convolution rank from above using Fourier. Shifted application
later in Twist; unshifted with triangular bound in Lead. -/
theorem bound_dim (U : X.Sub) (hu : u.Stable U) :
    ((conv c d f).image (Sub.pi fun _ => U)).dim ≤
      Scale.sum fun z => ((tuned c v d f z).image U).dim := by
  have ld := h.ld
  have lf := h.lf
  have e := v.fourier.dim_inf_ker_add_image ((conv c d f).image (Sub.pi fun _ => U))
  rw [v.fourier_ker, inf_bot_eq, Sub.dim_bot, zero_add] at e
  rw [← e, ← Sub.dim_pi _]
  apply Sub.dim_mono
  rw [conv, image_copi_pi, Hom.image_le]
  refine Sub.join_le ?_
  intro t
  rw [← Hom.image_le, ← image_comp, Hom.image_le]
  refine Sub.le_iff.mpr fun x hx => ?_
  rw [Hom.mem_preimage, Sub.mem_pi]
  intro z
  rw [← Hom.eval_apply, ← Hom.comp_apply, h.read_ray, Hom.comp_apply]
  exact Hom.mem_image_of_mem _ (hu _ (Hom.mem_image_of_mem _ hx))

end Good
end Convolution
end OAI.NumberTheory.EllipticRank.SAM
