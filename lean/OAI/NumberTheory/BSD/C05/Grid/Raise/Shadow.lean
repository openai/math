module

public import OAI.NumberTheory.BSD.C05.Grid.Select.Diagrams
public import OAI.NumberTheory.BSD.C05.Frame.Shadow.Defs
public import OAI.NumberTheory.BSD.C05.Grid.Raise.Cohort
import OAI.NumberTheory.BSD.C05.Grid.Raise.DirectionCap
import OAI.NumberTheory.BSD.C05.Grid.Raise.Family
import OAI.NumberTheory.BSD.C04.Face.Basis
import Mathlib.Algebra.Order.Star.Real
import OAI.NumberTheory.BSD.C04.Herm.Basic

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C05.Shadow

open ShaFiniteness Stage Raise Paints Variation Filter Topology
open scoped Matrix

variable {ι : Type} {P : Paint} {C : Canvas P} {block : Bool → P.I} (s : Shadow C block ι)
  {M : MarkAlg} {A : Env} {b : Type} [Finite b] {Y : Pad b A.C}

@[expose] public section

variable [Finite ι]

/-- Numerical profile needed for realization of a shadow. -/
@[implicit_reducible] def profile (b : Type) [Finite b] :
    Profile (fun c => P.axis (block c)) b ι ι C.Lane s.k where
  Z := dpair (s.Z false) (s.Z true)
  lane i t f W := C.w i * f.cap (W + t.embed b (s.laneTag i))
  mass := s.mass
  call k c q w := C.call (s.lo k) (s.hi k) (P.probe (block c) q) (-w)

lemma pad_gram (i : C.Lane) (t : Tier) :
    ((s.profile b).Z.pad (t.left b ι ι)).gram (fun c => C.g i (block c)) =
      t.embed b (s.laneTag i) := by
  rw [DCols.pad_gram]
  unfold Tier.embed
  apply congrArg (DWidth.pad · (t.left b ι ι))
  funext c
  cases c <;> rfl

end

private def diagrams [Finite ι] (D : Realization M A Y (s.profile b)) :
    StageDiagrams M A Y s.stage where
  lane := D.lane
  step := D.step
  lane_reg := D.lane_reg
  step_reg := D.step_reg
  lane_vol := D.lane_vol
  compare t _ h := h.filtered_pi (D.filtered t)

/-- Unit tangent restricted to primary axes. -/
private def restrict (t : Tier) : (c : Bool) → (t.axes b ι ι c → ℝ) → (ι → ℝ)
  | false, x => x ∘ t.left b ι ι false
  | true, x => x ∘ t.left b ι ι true

variable [Fintype ι]

private lemma embed_quad (t : Tier) (g : Bool → Herm ι ℝ) (c x) :
    (t.embed b g c).quad x = (g c).quad (restrict t c x) := by
  rw [Tier.embed, DWidth.pad_apply, Brush.quad_pad]
  cases c <;> rfl

private lemma probe_mulVec (t : Tier) (c : Bool) [Fintype (t.axes b ι ι c)] (x) :
    ((s.profile b).Z.pad (t.left b ι ι) c) *ᵥ x = s.Z c *ᵥ restrict t c x := by
  let : (d : Bool) → Fintype (DPair ι ι d) :=
    dpair (inferInstanceAs (Fintype ι)) (inferInstanceAs (Fintype ι))
  rw [DCols.pad_mulVec]
  cases c <;> rfl

private lemma point_cap {κ : Bool → Type} [∀ c, Finite (κ c)] {f : DFace κ}
    (hf : f.Point) (W) : f.cap W = f.b := by
  rw [DFace.point_iff] at hf
  rw [DFace.cap, Face.cap_dim_zero (hf _), Face.cap_dim_zero (hf _)]; rfl

variable (D : Realization M A Y (s.profile b))
  (t : Tier) (f : {f : DFace (t.axes b ι ι) // f.Tiny}) (W : DWidth (t.axes b ι ι))

private def error : ℝ :=
  ∑ k : Fin s.k, |(((D.step k).tier t).cell f W).vol -
    s.mass k * f.val.cap (W + t.embed b (s.tag k))|

private lemma error_point (hf : f.val.Point) : error s D t f W = 0 := by
  apply Finset.sum_eq_zero
  intro k _
  rw [point_cap hf, D.step_point k t f hf W, mul_comm f.val.b]
  change |s.mass k * _ - _| = _
  rw [sub_self, abs_zero]

private lemma error_curve {c x} (hf : f.val.Direction c x) :
    error s D t f W = |f.val.b| * s.callErr c (restrict t c x) (-((W c).quad x)) := by
  let : (d : Bool) → Fintype (t.axes b ι ι d) := fun _ => Fintype.ofFinite _
  rw [callErr, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [D.step_curve _ _ _ hf, probe_mulVec, hf.cap, Pi.add_apply, Herm.quad_add, embed_quad,
    mul_left_comm (s.mass _), ← mul_sub, abs_mul, sub_neg_eq_add,
    add_comm ((W c).quad x)]
  rfl

end OAI.NumberTheory.BSD.C05.Shadow

namespace OAI.NumberTheory.BSD.C05
open Paints Variation Raise Filter Topology Shadow

variable {ι : Type} [Fintype ι] {P : ℕ → Paint} {C : ∀ n, Canvas (P n)}
  {block : ∀ n, Bool → (P n).I} {s : ∀ n, Shadow (C n) (block n) ι}
  {M : MarkAlg} {A : Env} {b : Type} [Finite b] {Y : Pad b A.C}

public theorem ShadowLaw.hasDiagrams {β K} (h : ShadowLaw s β K)
    (hD : ∀ n, Nonempty (Realization M A Y ((s n).profile b))) :
    HasDiagrams M A Y β K ι := by
  let D n := (hD n).some
  refine ⟨_, h.shift, fun n => diagrams (s n) (D n), fun t f W => ?_⟩
  change Tendsto (fun n => error (s n) (D n) t f W) ..
  rcases DFace.tiny_iff.mp f.2 with hf | hf
  · exact tendsto_const_nhds.congr fun n => (error_point _ _ _ _ _ hf).symm
  · obtain ⟨c, x, hx⟩ := hf.exists_direction
    simp only [fun n => error_curve (s n) (D n) t f W hx]
    convert (h.tendsto_callErr c (restrict t c x) _).const_mul |f.val.b| using 1
    rw [mul_zero]

end OAI.NumberTheory.BSD.C05
