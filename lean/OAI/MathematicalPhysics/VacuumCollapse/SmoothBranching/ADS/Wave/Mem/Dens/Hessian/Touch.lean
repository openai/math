module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens.BV
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens.Hessian.Stock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.HartTrapForce
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow

/-!
# Pair estimates

Reflecting proof (ADS hcell). We estimate interaction kernels and log-width
derivatives at one angle. The two principal states interact with substantial
width mismatch and both have good fixed-order bounds. At broad receiver
we replace narrow state by a point. At narrow receiver the centered force has
two powers of width ratio. We use these estimates for the probe detuning
and the ruling Hessian.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens.Hessian

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped ZoomCalc.KGrow

section
open ZoomCalc Ultra Hart Reel Pack Finset
open scoped ComplexConjugate

set_option genSizeOf false
set_option genInjectivity false

variable [Request] [Design] [Block]
 {i : Species} {a b : Node}

theorem depth_pos (i : Species) : 0 < depth i := by
  unfold depth; split
  · exact slip_pos
  · positivity

theorem depth_save (i : Species) : slip ≲ₖ depth i := by
  unfold depth; split <;> kgrow [slip_tiny]

variable [Selection] {p : Reel}

namespace Stock

variable (h : Stock p)
include h

theorem mass_main (s) : mass p (.main s) - 1 ≲ₖ mu :=
  Selection.plain.frac_main h.z_small s

theorem mass_outer (o) : mass p (.outer o) ≐ₖ mu :=
  Selection.plain.frac_outer h.z_small o

theorem mass_b : mass p .broad ≐ₖ 1 := by
  change mass p (.main true) ≐ₖ 1
  kgrow [h.mass_main true, mu_tiny]

theorem mass_n : mass p .narrow ≐ₖ 1 := by
  change mass p (.main false) ≐ₖ 1
  kgrow [h.mass_main false, mu_tiny]

theorem mass_small (I : i ∈ active false) : mass p i ≲ₖ 1 := by
  rcases active_cases I with rfl|rfl|⟨_, o, rfl⟩
  · exact h.mass_n.1
  · exact h.mass_b.1
  · kgrow [h.mass_outer o, mu_tiny]

variable [Limit] [Hart.Theory] [Loom] [Stages]

theorem wb : width p .broad ≐ₖ 1 := by
  change (p.pair 0).screen ≐ₖ 1
  kgrow [h.sound0.unit rfl, tol_tiny]

theorem rb : width p .narrow / width p .broad ≐ₖ slip :=
  h.sound0.ratio rfl

theorem thin_n : width p .narrow ≤ width p .broad := by
  kgrow [h.rb, h.w_pos .broad, slip_tiny]

theorem narrow : width p .narrow ≐ₖ slip := by
  kgrow [h.rb, h.wb]

theorem wm (s) : width p (.main s) ≐ₖ[mist] 1 :=
  h.sound0.width_main s _

theorem wo (o) : width p (.outer o) ≐ₖ halo :=
  h.sound0.width_outer_abs o 0 rfl

theorem sat : width p .sat ≺ₖ slip := by
  have z : width p .sat ≺ₖ[haze] 1 := h.sound0.width_sat rfl 0
  kgrow [z, slip_mist, mist_le_haze]

end Stock

/-- Scalar growth of pair energy due to widths. -/
def bulk (p : Reel) (a b : Node) := K.log (max (width p a.i) (width p b.i))

theorem bulk_rev : bulk p a b = bulk p b a := by unfold bulk; rw [max_comm]

def Q (a b : Node) (u z : Orbital) := (Point.rotB (θ a b) z u).re

omit [Selection] in
theorem qTest_eq (t u z) : qTest t u z = Point.rotB t z u := rfl

abbrev V : Orbital := Point.ground

variable [Limit] [Hart.Theory]

def proj (p : Reel) (a : Node) (z : Orbital) := (kip2 z (state p a)).re

def red (p : Reel) (d) (a b : Node) (z) :=
  D p d a b z - (if d = [] then bulk p a b * proj p a z else 0)

/-- Dominant term of reduced interaction by replacing narrower state
with a point source. -/
def widePoint (p : Reel) (d : List TrapD) (a b : Node) z :=
  if d = [] then Q a b (state p a) z
  else if d = [.s] then proj p a z else 0

/-- Scalar acting on a narrow receiver. -/
def tollPoint (p : Reel) (d : List TrapD) (a b : Node) : KC :=
  if d = [] then Point.rotB (θ a b) (state p b) (state p b)
  else if d = [.t] then 1 else 0

def narrowPoint (p : Reel) d (a b : Node) z :=
  (tollPoint p d a b * kip2 z (state p a)).re

def debit (p : Reel) d a b z :=
  qError d (width p a.i) (width p b.i) (θ a b)
    (state p b) (state p b) (state p a) z

def centered (p : Reel) d a b :=
  qCenterβ d (width p a.i) (width p b.i) (θ a b)
    (state p b) (state p b) (state p a)

variable {d : List TrapD} {z : Orbital}

theorem red_tangent (l : kip2 (state p a) z = 0) :
    red p d a b z = D p d a b z := by
  simp [red, proj, ortho l]

variable [Loom] [Stages] [GenericTheory]

namespace Stock
open scoped KArith

variable (h : Stock p)
include h

theorem proj_self : proj p a (state p a) = 1 := by simp [proj, h.unit]

theorem twin (a) : QTwin (state p a) (state p a) := by
  have k : Centered a.i (state p a) := h.ok.centered _ (present_false _) _
  have e y : state p a (-y) = a.i.parity • state p a y := by
    rw [←(k y).2, ← (k (arr2 (y 0) (-y 1))).1]
    congr 1
    funext j
    fin_cases j <;> rfl
  exact ⟨_, parity_sq _, e, e⟩

theorem wide_eq (le : width p b.i ≤ width p a.i) :
    red p d a b z - widePoint p d a b z = (debit p d a b z).re := by
  simp only [red, D, T, bulk, max_eq_left le, proj, widePoint, Q,
    debit, qError, qTest_eq, h.unit, one_mul]
  split_ifs <;> simp
  karith

theorem narrow_eq (le : width p a.i ≤ width p b.i) :
    red p d a b z - narrowPoint p d a b z =
      (kip2 z (centered p d a b)).re := by
  simp only [red, D, T, bulk, max_eq_right le, proj, narrowPoint, tollPoint,
    centered, qCenterβ, kip2_sub_right, kip2_smul_right, qAt, qTest_eq, h.unit]
  split_ifs <;> simp
  karith

variable [SobTheory]

theorem sobs (a k) : sob k (state p a) ≲ₖ 1 :=
  (schwartzCap_iff_sob.mp (h.state_tame _)).2 k

theorem kn (a) : knorm2 (state p a) ≲ₖ 1 := by rw [← sob_zero (h.soft a)]; exact h.sobs ..

end Stock
end

section
open ZoomCalc Ultra Hart Reel Pack

variable [Request] [Design] [Block]
 {a b : Node} {d : List TrapD} {u z : Orbital}

theorem cs [IntegrationTheory] [KIPTheory] (l : SoftZ u) (k : SoftZ z) :
    (kip2 u z).abs ≤ knorm2 u*knorm2 z :=
  KIPTheory.kip2_abs_le l.integrableZ k.integrableZ

theorem cs_bound [IntegrationTheory] [KIPTheory] (l : SoftZ u) (k : SoftZ z) :
    (kip2 u z).abs ≲ₖ knorm2 u*knorm2 z := by kgrow [cs l k, KC.abs_nonneg (kip2 u z)]

theorem small_re (u : KC) : u.re ≲ₖ u.abs := by kgrow [KC.abs_re_le_abs u]

variable [ForceTheory]

theorem Q_bound (l : SoftZ u) (k : SoftZ z) :
    Q a b u z ≲ₖ sob 2 u * knorm2 z := by
  rw [Q, ← qTest_eq]
  exact (small_re _).trans (abs_qTest l k _)

variable [SobTheory] [Selection] [Limit] [Hart.Theory] [Loom] [Stages] [GenericTheory]
  {p : Reel}

namespace Stock

variable (h : Stock p)
include h

theorem wide_bound (le : width p b.i ≤ width p a.i)
    (nd : .angle ∉ d) (k : SoftZ z) :
    red p d a b z - widePoint p d a b z
      ≲ₖ K.sqrt (width p b.i / width p a.i) * knorm2 z := by
  rw [h.wide_eq le, debit]
  refine ((small_re _).trans (abs_qError_smooth (h.soft _) (h.soft _) (h.soft _)
    k (h.wn _) (h.wn _) nd 1 1 (by decide) _)).trans ?_
  kgrow [qFee_sqrt (width p b.i / width p a.i), h.w_pos a.i, h.w_pos b.i,
    h.sobs b (1+2*d.length), h.sobs a 2]

theorem dip_bound (le : width p b.i ≤ width p a.i)
    (nd : .angle ∉ d) (k : SoftZ z) :
    red p d a b z - widePoint p d a b z
      ≲ₖ qDipFee (width p b.i / width p a.i) * qSize (θ a b) z := by
  rw [h.wide_eq le, debit]
  refine ((small_re _).trans (abs_qError_twin (h.soft _) (h.soft _) (h.soft _)
    k (h.wn _) (h.wn _) (h.twin _) nd 2 2 (by decide) _)).trans ?_
  kgrow [h.sobs b (2+2*d.length), h.sobs a 2]

theorem toll_bound (d a b) : (tollPoint p d a b).abs ≲ₖ 1 := by
  rw [tollPoint]
  split_ifs
  · rw [← qTest_eq]
    kgrow [abs_qTest (h.soft b) (h.soft b) (θ a b), h.sobs b 2, h.kn b]
  · rw [KC.abs_one]
  · rw [KC.abs_zero]
    exact .zero

variable [IntegrationTheory] [KIPTheory]

theorem wide_small (d a b) (k : SoftZ z) :
    widePoint p d a b z ≲ₖ knorm2 z := by
  rw [widePoint]
  split_ifs
  · kgrow [Q_bound (a := a) (b := b) (h.soft a) k, h.sobs a 2]
  · rw [proj]
    exact (small_re _).trans ((cs_bound k (h.soft a)).trans (by kgrow [h.kn a]))
  · exact .zero

theorem narrow_small (d a b) (k : SoftZ z) :
    narrowPoint p d a b z ≲ₖ knorm2 z := by
  rw [narrowPoint]
  refine (small_re _).trans ?_
  rw [KC.abs_mul]
  kgrow [cs_bound k (h.soft a), h.kn a, h.toll_bound d a b]

variable [QuadTheory]

omit [ForceTheory] [SobTheory] [IntegrationTheory] [KIPTheory] in
theorem centered_soft : SoftZ (centered p d a b) :=
  (soft_logTrapβ (h.soft _) (h.soft _) (h.soft _) (h.wn _) (h.wn _) _ _).sub
    ((h.soft a).const_smul (_:KC))

theorem narrow_bound (le : width p a.i ≤ width p b.i)
    (nd : .angle ∉ d) (k : SoftZ z) :
    red p d a b z - narrowPoint p d a b z
      ≲ₖ (width p a.i / width p b.i)^2 * knorm2 z := by
  rw [h.narrow_eq le]
  refine ((small_re _).trans (cs_bound k h.centered_soft)).trans ?_
  rw [← sob_zero h.centered_soft, centered]
  have z : |width p a.i/width p b.i| ≤ 1 := by
    rw [abs_of_pos (div_pos (h.w_pos _) (h.w_pos _)), div_le_one (h.w_pos _)]
    exact le
  kgrow [sob_qCenterβ (h.soft b) (h.soft b) (h.soft a) (h.wn _) (h.wn _) (h.twin b)
      z nd (θ a b) 0, h.sobs b (max 0 4 + 2*d.length), h.sobs a (0+2)]

theorem red_bound (a b) (nd : .angle ∉ d) (k : SoftZ z) :
    red p d a b z ≲ₖ knorm2 z := by
  rcases le_total (width p a.i) (width p b.i) with s | s
  · kgrow [h.narrow_bound (a := a) (b := b) s nd k, h.narrow_small d a b k, s, h.w_pos a.i]
  · kgrow [h.wide_bound (a := a) (b := b) s nd k, h.wide_small d a b k, s, h.w_pos b.i]

theorem state_red_bound (a b) (nd : .angle ∉ d) :
    red p d a b (state p a) ≲ₖ 1 :=
  (h.red_bound a b nd (h.soft _)).trans (h.kn _)

theorem d_bound (b) (nd : .angle ∉ d) (k : SoftZ z) (l : kip2 (state p a) z = 0) :
    D p d a b z ≲ₖ knorm2 z := by rw [← red_tangent l]; exact h.red_bound a b nd k

theorem d_gain (b) (nd : .angle ∉ d) (k : SoftZ z) (l : kip2 (state p a) z = 0) :
    D p d a b z ≲ₖ (width p a.i / width p b.i)^2 * knorm2 z := by
  rcases le_total (width p a.i) (width p b.i) with s | s
  · simpa [narrowPoint, ortho l, red_tangent l] using h.narrow_bound (a := a) (b := b) s nd k
  · kgrow [h.d_bound b nd k l, s, h.w_pos b.i]

theorem d_narrow (a0 : a.i = .narrow) (e : a.sees b)
    (nd : .angle ∉ d) (k : SoftZ z) (l : kip2 (state p a) z = 0) :
    D p d a b z ≲ₖ slip^2 * knorm2 z := by
  refine (h.d_gain b nd k l).trans ?_
  rw [a0]
  have nn : b.i ≠ .narrow := fun t => e.ne (by rw [t, a0])
  rcases active_cases e.ok with n|b|⟨_, o, y⟩
  · contradiction
  · rw [b]; kgrow [h.rb]
  · rw [y]; kgrow [h.wo o, h.narrow, halo_mist]

theorem d_depth (e : a.sees b)
    (nd : .angle ∉ d) (k : SoftZ z) (l : kip2 (state p a) z = 0) :
    D p d a b z ≲ₖ depth a.i * knorm2 z := by
  unfold depth; split
  next n => kgrow [h.d_narrow n e nd k l, slip_tiny]
  next => rw [one_mul]; exact h.d_bound b nd k l

end Stock

end

/-! ## Main pair -/

section
open ZoomCalc Ultra Hart Reel Pack

variable [Request] [Design] [Block]

abbrev br (φ) := Node.mk .broad φ
abbrev nr (φ) := Node.mk .narrow φ

variable [Selection] [Limit] [Hart.Theory] [Loom] [Stages] [GenericTheory]
  [SobTheory] [ForceTheory] {p : Reel} {d : List TrapD} {z : Orbital}

namespace Stock

variable (h : Stock p)
include h

theorem wide_bn (φ ψ) (nd : .angle ∉ d) (k : SoftZ z) :
    red p d (br φ) (nr ψ) z -
      widePoint p d (br φ) (nr ψ) z
        ≲ₖ slipRoot * knorm2 z := by
  refine (h.wide_bound h.thin_n nd k).trans ?_
  change K.sqrt (width p .narrow / width p .broad)*_ ≲ₖ _
  kgrow [h.rb, slipRoot_tiny, slipRoot_pow]

theorem wide_L (φ ψ) (nd : .angle ∉ d) :
    red p d (br φ) (nr ψ) (state p (br φ)) -
      widePoint p d (br φ) (nr ψ) (state p (br φ))
        ≲ₖ slipRoot :=
  (h.wide_bn φ ψ nd (h.soft _)).trans (by kgrow [h.kn (br φ)])

theorem ls_bn (φ ψ) : L p [.s] (br φ) (nr ψ)-1 ≲ₖ slipRoot := by
  simpa [red, L, widePoint, h.proj_self] using h.wide_L φ ψ (d := [.s]) (by simp)

theorem lss_bn (φ ψ) : L p [.s, .s] (br φ) (nr ψ) ≲ₖ slipRoot := by
  simpa [red, L, widePoint] using h.wide_L φ ψ (d := [.s, .s]) (by simp)

theorem ds_bn {φ} (ψ) (k : SoftZ z) (l : kip2 (state p (br φ)) z = 0) :
    D p [.s] (br φ) (nr ψ) z ≲ₖ slipRoot * knorm2 z := by
  simpa [red, widePoint, proj, ortho l] using h.wide_bn φ ψ (d := [.s]) (by simp) k

variable [Point.Spectral]

omit [GenericTheory] [ForceTheory] [Point.Spectral] in
theorem fuzz (φ j) :
    sob j (state p (br φ) - V) ≲ₖ slipRoot := by
  simp only [state, h.state_flat]
  exact (schwartzCap_iff_sob.mp h.uniform.choose_spec.broad).2 j

theorem Q_change (φ ψ) (k : SoftZ z) :
    Q (br φ) (nr ψ) (state p (br φ)) z - Q (br φ) (nr ψ) V z ≲ₖ slipRoot * knorm2 z := by
  have e x y : Q (br φ) (nr ψ) x z - Q (br φ) (nr ψ) y z = Q (br φ) (nr ψ) (x-y) z := by
    simp only [Q, ← qTest_eq, ← qTestLinear_apply, map_sub, LinearMap.sub_apply, KC.sub_re]
  rw [e]
  exact (Q_bound ((h.soft _).sub Point.Spectral.soft) k).trans (by kgrow [h.fuzz φ 2])

theorem red_bn (φ ψ) (k : SoftZ z) :
    red p [] (br φ) (nr ψ) z - Q (br φ) (nr ψ) V z ≲ₖ slipRoot * knorm2 z := by
  have m := h.wide_bn φ ψ (d := []) (by simp) k
  simp only [widePoint, ite_true] at m
  simpa only [sub_add_sub_cancel] using m.add (h.Q_change φ ψ k)

theorem d_bn {φ} (ψ) (k : SoftZ z) (l : kip2 (state p (br φ)) z = 0) :
    D p [] (br φ) (nr ψ) z - Q (br φ) (nr ψ) V z ≲ₖ slipRoot * knorm2 z :=
  red_tangent l ▸ h.red_bn φ ψ k

theorem L_bn (φ ψ) :
    red p [] (br φ) (nr ψ) (state p (br φ)) - Q (br φ) (nr ψ) V V ≲ₖ slipRoot := by
  have k := (h.soft (br φ)).sub Point.Spectral.soft
  rw [← sub_add_sub_cancel _ (Q (br φ) (nr ψ) V (state p (br φ))) _]
  refine ((h.red_bn φ ψ (h.soft _)).trans (by kgrow [h.kn (br φ)])).add ?_
  have e x y : Q (br φ) (nr ψ) V x - Q (br φ) (nr ψ) V y = Q (br φ) (nr ψ) V (x-y) := by
    simp only [Q, ← qTest_eq, ← qTestLinear_apply, map_sub, KC.sub_re]
  rw [e]
  refine (Q_bound Point.Spectral.soft k).trans ?_
  rw [← sob_zero k]
  kgrow [h.fuzz φ 0, (schwartzCap_iff_sob.mp Point.Spectral.tame).2 2]

end Stock

end

/-! ## Averaging and extracting the dominant pair -/

open ZoomCalc Ultra Hart Reel Pack Finset

variable [Request] [Design] [Block]

/-- Heat-weighted average. -/
def warm (f : K → K) := ∫ᶻ t, heat t * f t ∂circleZ

theorem warm_add (f g : K → K) :
    warm (fun t => f t + g t) = warm f+warm g := by
  simp [warm, mul_add, integralZ_add]

theorem warm_sub (f g : K → K) :
    warm (fun t => f t - g t) = warm f-warm g := by
  simp [warm, mul_sub, integralZ_sub]

theorem warm_mul (c) (f : K → K) :
    warm (fun t => c * f t) = c * warm f := by
  rw [warm, warm, ← integralZ_const_mul]
  exact integralZ_congr fun _ _ => mul_left_comm ..

variable [GenericTheory] [IntegrationTheory]

theorem span_toll {b : Budget} {f : K → K} (l : Lifts f) :
    Toll b (span f) f := by
  have c : span (fun x => |f x|) = span f := by simp [span]
  have t := Dens.cs l.abs (.const 1)
  rw [span_const, c, abs_one, mul_one] at t
  exact ⟨l, KBound.of_abs_le (by rw [abs_of_nonneg (span_nonneg _)]; simpa using t)⟩

theorem avg_span {b : Budget} [Wispy b] {f g : K → K} {c}
    (l : Lifts f) (m : Lifts g)
    (k : ∀ t, f t ≲ₖ[b] c*g t) :
    integralZ circleZ f ≲ₖ[b] c*span g :=
  (((span_toll m).scale c).cover l k).avg

theorem warm_span {b : Budget} [Wispy b] {f g : K → K} {c}
    (l : Lifts f) (m : Lifts g)
    (k : ∀ t, f t ≲ₖ[b] c*g t) :
    warm f ≲ₖ[b] c*span g :=
  avg_span (heat_lifts.mul l) m (fun t => by kgrow [heat_small t, k t])

theorem warm_bound {b : Budget} [Wispy b] {f : K → K} {c} (l : Lifts f)
    (k : ∀ t, f t ≲ₖ[b] c) :
    warm f ≲ₖ[b] c :=
  (Toll.ofVal (heat_lifts.mul l) (fun t => by kgrow [heat_small t, k t])).avg

theorem span_four {f : K → K} (l : Lifts f) :
    span f^4 ≤ ∫ᶻ t, f t ^4 ∂circleZ := by
  rw [show 4 = 2*2 by decide, pow_mul, span_sq l]
  simp only [pow_mul]
  simpa [circleZ_const] using integralZ_mul_sq_le (((l.pow 2).restrict circleZ.set).integrableZ)
    ((LiftsOn.const (1:K)).integrableZ)

theorem warm_joint {f : K → K → K} (l : Lifts (Function.uncurry f)) :
    Lifts (fun x => warm (f x)) :=
  LiftsOn.integralZ_finite ((LiftsOn.id.snd.post heat_lifts).mul (l.restrict _))

def pass (F : Node → Node → K) (i j) φ t :=
  F ⟨i, φ⟩ ⟨j, φ-t⟩

def orbit (F : Node → Node → K) i j φ :=
  warm (pass F i j φ)

def trip (F : Node → Node → K) i j :=
  integralZ circleZ (orbit F i j)

variable [Selection] {p : Reel} {i j : Species}
  {F : Node → Node → K}

omit [GenericTheory] [IntegrationTheory] in
theorem toss_trip :
    toss p F = ∑ i ∈ active false, ∑ j ∈ acrossFrom i,
      mass p i * (mass p j * trip F i j) := by
  simp only [toss, rink, pull, integralZ_sum, integralZ_const_mul, mul_sum]
  rfl

/-- Extracting a dominant ordered pair. `target` is what remains
at a single longitude after averaging the interaction angle
of this pair. -/
structure Strike (p : Reel) (S : Species → K → K) (B : K)
    (F : Node → Node → K) (target : K → K) : Prop where
  rotor : Rotor F
  size {i : Species} : i ∈ active false → K.sqrt (mass p i) * span (S i) ≲ₖ B
  lifts {i : Species} : i ∈ active false → Lifts (S i)
  coarse {a b} : Link a b → F a b ≲ₖ S a.i a.φ
  fine (φ ψ) : F (nr φ) (br ψ) ≲ₖ slipRoot * S .narrow φ
  ready : Lifts target
  strike (φ) : orbit F .broad .narrow φ - target φ ≲ₖ slipRoot * S .broad φ

omit [GenericTheory] [IntegrationTheory] [Selection] in
theorem Rotor.joint_pass (r : Rotor F) (a : i ∈ active false) (b : j ∈ active false) :
    Lifts (Function.uncurry (pass F i j)) :=
  (LiftsOn.id.fst.pair (LiftsOn.id.fst.sub LiftsOn.id.snd)).post (r.lifts a b)

omit [GenericTheory] [IntegrationTheory] [Selection] in
theorem Rotor.pass_lifts (r : Rotor F) (a : i ∈ active false) (b : j ∈ active false) (φ) :
    Lifts (pass F i j φ) :=
  ((LiftsOn.const φ).pair .id).post (r.joint_pass a b)

omit [Selection] in
theorem Rotor.orbit_lifts (r : Rotor F) (a : i ∈ active false) (b : j ∈ active false) :
    Lifts (orbit F i j) :=
  warm_joint (r.joint_pass a b)

omit [Request] [Design] [Block] [GenericTheory] [IntegrationTheory] [Selection] in
theorem bn : Species.narrow ∈ acrossFrom Species.broad :=
  mem_filter.mpr ⟨narrow_active _, by decide⟩

namespace Strike

variable {S : Species → K → K} {B : K} {A : K → K}
  (s : Strike p S B F A)
include s

theorem crude (ai : i ∈ active false) (aj : j ∈ acrossFrom i) :
    K.sqrt (mass p i) * trip F i j ≲ₖ B := by
  refine (KBound.mul KBound.rfl ?_).trans (s.size ai)
  have aj' := (mem_filter.mp aj).1
  simpa [trip] using avg_span (c := 1) (b := Budget.base)
    (s.rotor.orbit_lifts ai aj') (s.lifts ai) (fun φ => by
      rw [one_mul]
      exact warm_bound (s.rotor.pass_lifts ai aj' φ) (fun _ => s.coarse ⟨ai, aj⟩))

variable (h : Stock p)
include h

theorem narrow_trip :
    trip F .narrow .broad ≲ₖ slipRoot * B := by
  have ai := narrow_active false
  have aj := broad_active false
  refine (avg_span (s.rotor.orbit_lifts ai aj) (s.lifts ai) (fun φ =>
    warm_bound (s.rotor.pass_lifts ai aj φ) (fun t => s.fine φ (φ-t)))).trans ?_
  kgrow [s.size ai, h.mass_n, h.mass_pos ai]

theorem broad_trip :
    mass p .broad * (mass p .narrow * trip F .broad .narrow) -
      integralZ circleZ A ≲ₖ slipRoot * B := by
  have ai := broad_active false
  have aj := narrow_active false
  let x := trip F .broad .narrow
  have u : mass p .broad * mass p .narrow - 1 ≲ₖ mu := by
    have hb : mass p .broad - 1 ≲ₖ mu := h.mass_main true
    have hn : mass p .narrow - 1 ≲ₖ mu := h.mass_main false
    rw [← sub_add_sub_cancel _ (mass p .broad), ← mul_sub_one]
    kgrow [hb, hn, h.mass_b]
  rw [← sub_add_sub_cancel _ x]
  refine KBound.add ?_ ?_
  · unfold x
    rw [← mul_assoc, ← sub_one_mul]
    kgrow [u, rates, s.crude ai bn, h.mass_b, h.mass_pos ai]
  · unfold x
    rw [trip, ← integralZ_sub]
    refine (avg_span ((s.rotor.orbit_lifts ai aj).sub s.ready) (s.lifts ai) s.strike).trans ?_
    kgrow [s.size ai, h.mass_b, h.mass_pos ai]

theorem off (ai : i ∈ active false) (aj : j ∈ acrossFrom i)
    (no : ¬ (i = .broad ∧ j = .narrow)) :
    mass p i * (mass p j * trip F i j) ≲ₖ slipRoot * B := by
  obtain ⟨aj', ne⟩ := mem_filter.mp aj
  by_cases e : i = .narrow ∧ j = .broad
  · rcases e with ⟨rfl, rfl⟩
    kgrow [s.narrow_trip h, h.mass_b, h.mass_n]
  have t : (∃ o, i = .outer o) ∨ ∃ o, j = .outer o := by
    rcases active_cases ai with rfl|rfl|⟨_, o, rfl⟩
    · rcases active_cases aj' with rfl|rfl|⟨_, o, rfl⟩
      · contradiction
      · exact (e ⟨rfl, rfl⟩).elim
      · exact .inr ⟨_, rfl⟩
    · rcases active_cases aj' with rfl|rfl|⟨_, o, rfl⟩
      · exact (no ⟨rfl, rfl⟩).elim
      · contradiction
      · exact .inr ⟨_, rfl⟩
    · exact .inl ⟨_, rfl⟩
  rcases t with ⟨o, rfl⟩|⟨o, rfl⟩ <;>
    kgrow [s.crude ai aj, h.mass_outer o, h.mass_small ai, h.mass_small aj', h.mass_pos ai, rates]

theorem extract :
    toss p F - integralZ circleZ A ≲ₖ slipRoot * B := by
  have e : (∑ i ∈ active false, ∑ j ∈ acrossFrom i,
      if i = .broad ∧ j = .narrow then integralZ circleZ A else 0)
       = integralZ circleZ A := by
    rw [sum_eq_single_of_mem _ (broad_active false)]
    · simp [bn]
    · intro i _ ni; simp [ni]
  rw [toss_trip, ← e, ← sum_sub_distrib]
  refine KBound.sum (fun i ai => ?_)
  rw [← sum_sub_distrib]
  refine KBound.sum (fun j aj => ?_)
  split
  next e => rcases e with ⟨rfl, rfl⟩; exact s.broad_trip h
  next n => rw [sub_zero]; exact s.off h ai aj n

end Strike

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens.Hessian
