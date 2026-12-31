module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Vacuum
public import Mathlib.Algebra.BigOperators.Fin
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Diff.GeoTensorDiffIdentities

/-!
# Phase equation and dark field in differential rings

Massless shell geometry over the same kinds of rings as `Vacuum`. Work with a physical metric and the `Shell` of null
momenta parametrized by space momentum. Only the **primal** Hamiltonian
is needed: the dark field solves a transport equation (`Scan`) with a
source linear in the dark metric variation. The equation is invariant
under spacetime gauge. A phase-linear dark field forces the metric variation
to be a pure gauge plus conformal (`Scan.conformal`); crucially the argument
works in these rings too.

No need for causality or signature assumptions here: our shell is an
algebraic version of some germs along the cone; enough to know we have a
choice of root with good nondegeneracies (`Shell.Laws`).
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat

set_option autoImplicit false

open scoped TensRing

open Diff
open scoped DualNumber Quick

variable {ι R S : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]

/-! ## Phase differential structure -/

variable (Dz : Diff iZ R)

def restrictDiff {κ : Type} (D : Diff ι R) (f : κ → ι) : Diff κ R where
  D i := D (f i)
  add _ := D.add _
  mul _ := D.mul _
  swap _ _ := D.swap _ _

def dx : Diff i4 R := restrictDiff Dz Sum.inl
def dp : Diff i3 R := restrictDiff Dz Sum.inr

omit [Algebra ℚ R] in
theorem dp_dx (a i f) : dp Dz a (dx Dz i f) = dx Dz i (dp Dz a f) := Dz.swap ..

/-- Spatial Poisson bracket. -/
def bracket (h y : R) : R :=
  ∑ a : i3, (dp Dz a h * dx Dz a.succ y - dx Dz a.succ h * dp Dz a y)

/-- Ray derivative for Hamiltonian h (coordinate time parametrization). -/
def rayD (h y : R) : R := dx Dz 0 y + bracket Dz h y

/-- Vertical Laplacian. -/
def lap (h : R) : R := ∑ a, dp Dz a (dp Dz a h)

/-- Vertically constant. -/
abbrev Ground (f : R) : Prop := ∀ a, dp Dz a f = 0

section
variable {Dz} {x y : R}
omit [Algebra ℚ R]

theorem Ground.dx (h : Ground Dz x) (i) : Ground Dz (dx Dz i x) :=
  fun a => by rw [dp_dx, h, Diff.zero]

theorem Ground.add (h : Ground Dz x) (h' : Ground Dz y) : Ground Dz (x+y) :=
  fun _ => by rw [Diff.add, h, h', add_zero]

theorem Ground.sub (h : Ground Dz x) (h' : Ground Dz y) : Ground Dz (x-y) :=
  fun _ => by rw [Diff.sub, h, h', sub_self]

theorem Ground.mul (h : Ground Dz x) (h' : Ground Dz y) : Ground Dz (x*y) :=
  fun _ => by rw [Diff.mul, h, h', zero_mul, mul_zero, add_zero]

theorem Ground.sum [Fintype ι] {x : ι → R} (h : ∀ i, Ground Dz (x i)) :
    Ground Dz (∑ i, x i) :=
  fun _ => by simp only [Diff.sum, h, Finset.sum_const_zero]

end

section
variable (h x y : R)

@[simp] theorem bracket_self : bracket Dz x x = 0 := by unfold bracket; tens_ring

theorem rayD_add : rayD Dz h (x+y) = rayD Dz h x + rayD Dz h y := by
  simp only [rayD, bracket, Diff.add]
  tens_ring

theorem rayD_mul : rayD Dz h (x*y) = rayD Dz h x * y + x * rayD Dz h y := by
  simp only [rayD, bracket, Diff.mul]
  tens_ring

theorem rayD_sum [Fintype ι] (x : ι → R) :
    rayD Dz h (∑ i, x i) = ∑ i, rayD Dz h (x i) := by
  simp only [rayD, bracket, Diff.sum]
  tens_ring

end

theorem rayD_bracket (h x y : R) :
    rayD Dz h (bracket Dz x y) =
      bracket Dz (rayD Dz h x) y + bracket Dz x (rayD Dz h y) := by
  simp only [rayD, bracket, Diff.sum, Diff.sub, Diff.mul, Diff.add, dp_dx]
  tens_ring [(dx Dz).swap, (dp Dz).swap]

section
variable {Dz} {P : Diff iZ S} {f : R →+* S}

theorem RLink.bracket (p : RLink Dz P) {x x' y y'} (hx : p.rel x x') (hy : p.rel y y') :
    p.rel (bracket Dz x y) (bracket P x' y') :=
  p.sum fun _ => p.sub (p.mul (p.deriv _ hx) (p.deriv _ hy)) (p.mul (p.deriv _ hx) (p.deriv _ hy))

theorem RLink.rayD (p : RLink Dz P) {x x' y y'} (hx : p.rel x x') (hy : p.rel y y') :
    p.rel (rayD Dz x y) (rayD P x' y') :=
  p.add (p.deriv _ hy) (p.bracket hx hy)

theorem RPass.ground (p : RPass Dz P) {x x'} (r : p.rel x x') (h : Ground Dz x) : Ground P x' :=
  fun a => p.eq (h a) (p.deriv _ r) p.zero

def RPass.horizontal (p : RPass Dz P) : RPass (dx Dz) (dx P) :=
  { p with deriv := fun i => p.deriv (.inl i) }

theorem Hom.bracket (hf : Hom Dz P f) (x y) :
    f (bracket Dz x y) = bracket P (f x) (f y) :=
  hf.pass.bracket rfl rfl

theorem Hom.rayD (hf : Hom Dz P f) (x y) :
    f (rayD Dz x y) = rayD P (f x) (f y) :=
  hf.pass.rayD rfl rfl

theorem Ground.map {x} (h : Ground Dz x) (hf : Hom Dz P f) : Ground P (f x) :=
  hf.pass.ground rfl h

end

/-! ## The massless shell -/

/-- Metric, space momentum, Hamiltonian. -/
structure Shell (R : Type) [CommRing R] extends GPair R where
  p : V3 R
  H : R

namespace Shell

variable (s : Shell R)

def q : V4 R := Fin.cons (-s.H) s.p

omit [Algebra ℚ R] in
@[simp] theorem q_zero : s.q 0 = -s.H := rfl
omit [Algebra ℚ R] in
@[simp] theorem q_succ (a : i3) : s.q a.succ = s.p a := rfl

def ell : V4 R := s.sharp s.q

theorem lower : s.flat s.ell = s.q := s.flat_sharp _

/-- The laws include the shell constraints, derivative rules for the
coordinates, and nondegeneracy (`up`: simple root; `bend`: nonvanishing
vertical Laplacian, useful in detecting linear phases). -/
structure Laws : Prop where
  base : ∀ i j, Ground Dz (s.g i j)
  dx_p : ∀ i a, dx Dz i (s.p a) = 0
  dp_p : ∀ a b, dp Dz a (s.p b) = if a = b then 1 else 0
  null : bil s.u s.q s.q = 0
  up : IsUnit (s.ell 0)
  bend : IsUnit (lap Dz s.H)

/-- Phase transport with dark metric source. -/
def Scan (w : M4 R) (y : R) : Prop :=
  2 * s.ell 0 * rayD Dz s.H y = bil w s.ell s.ell

/-- Phase y is linear in vertical variables, specified by v. -/
def Linear (v : V4 R) (y : R) : Prop :=
  (∀ i, Ground Dz (v i)) ∧ s.q ⬝ᵥ v = y

def map (f : R →+* S) : Shell S where
  toGPair := s.toGPair.map f
  p := vmap f s.p
  H := f s.H

end Shell

/-! ### Naturality -/

section
variable {D : Diff ι R} {P : Diff ι S}

namespace RLink

structure shell (p : RLink D P) (r : Shell R) (r' : Shell S) : Prop where
  metric : p.metric r.toGPair r'.toGPair
  coord : p.vec r.p r'.p
  H : p.rel r.H r'.H

variable {p : RLink D P} {r : Shell R} {r' : Shell S}

theorem shell.q (h : p.shell r r') : p.vec r.q r'.q := by
  intro i
  induction i using Fin.cases with
  | zero => exact p.neg h.H
  | succ a => exact h.coord a

theorem shell.ell (h : p.shell r r') : p.vec r.ell r'.ell := p.mv h.metric.2 h.q

end RLink

theorem RPass.null (p : RPass D P) {r r'} (h : p.shell r r')
    (n : bil r.u r.q r.q = 0) : bil r'.u r'.q r'.q = 0 :=
  p.eq n (p.bil h.metric.2 h.q h.q) p.zero

theorem Hom.shell {f} (hf : Hom D P f) (s : Shell R) : hf.pass.shell s (s.map f) where
  metric := hf.metric _
  coord _ := rfl
  H := rfl

end

variable {Dz} in
theorem RPass.dp_p {P : Diff iZ S} (p : RPass Dz P) {r : Shell R} {r' : Shell S}
    (h : p.shell r r') (a c)
    (z : dp Dz a (r.p c) = if a = c then 1 else 0) :
    dp P a (r'.p c) = if a = c then 1 else 0 :=
  p.eq z (p.deriv _ (h.coord c)) (p.delta _ _)

namespace Shell

section
variable (s : Shell R) (f : R →+* S)

section
omit [Algebra ℚ R] [Algebra ℚ S]
@[simp] theorem map_metric : (s.map f).toGPair = s.toGPair.map f := rfl
@[simp] theorem map_p : (s.map f).p = vmap f s.p := rfl
@[simp] theorem map_H : (s.map f).H = f s.H := rfl
end

@[simp] theorem map_q : (s.map f).q = vmap f s.q :=
  (funext ((hom_still f).shell s).q).symm

@[simp] theorem map_ell : (s.map f).ell = vmap f s.ell :=
  (funext ((hom_still f).shell s).ell).symm

end

variable {Dz} {s : Shell R} {P : Diff iZ S} {f : R →+* S}

theorem null_map (n : bil s.u s.q s.q = 0) (f : R →+* S) :
    bil (s.map f).u (s.map f).q (s.map f).q = 0 :=
  let h := hom_still f
  h.pass.null (h.shell s) n

theorem Laws.map (h : s.Laws Dz) (hf : Hom Dz P f) : (s.map f).Laws P where
  base i j := (h.base i j).map hf
  dx_p i a := hf.pass.eq (h.dx_p i a) (hf.pass.deriv _ ((hf.shell s).coord a)) hf.pass.zero
  dp_p a b := hf.pass.dp_p (hf.shell s) a b (h.dp_p a b)
  null := null_map h.null f
  up := by rw [map_ell]; exact h.up.map f
  bend := by
    have hh : f (lap Dz s.H) = lap P (s.map f).H :=
      hf.pass.sum fun _ => hf.pass.deriv _ (hf.pass.deriv _ (hf.shell s).H)
    exact hh ▸ h.bend.map f

variable {w : M4 R} {y : R}

theorem Scan.map (h : s.Scan Dz w y) (hf : Hom Dz P f) :
    (s.map f).Scan P (mmap f w) (f y) := by
  have l := (hf.shell s).ell
  exact hf.pass.eq h
    (hf.pass.mul (hf.pass.mul hf.pass.two (l 0)) (hf.pass.rayD (hf.shell s).H rfl))
    (hf.pass.bil (fun _ _ => rfl) l l)

theorem Linear.map {v} (h : s.Linear Dz v y) (hf : Hom Dz P f) :
    (s.map f).Linear P (vmap f v) (f y) := by
  obtain ⟨hv, rfl⟩ := h
  refine ⟨fun i => (hv i).map hf, Eq.symm ?_⟩
  exact hf.pass.dot (hf.shell s).q (fun _ => rfl)

/-! ### Root variation. -/

section
open TrivSqZeroExt

theorem dual_H {s : Shell R[ε]} (n : bil s.u s.q s.q = 0)
    (p : ∀ a, (s.p a).snd = 0) :
    let l := (s.map db).ell
    2 * (l 0 * s.H.snd) = -bil s.toGPair.snd l l := by
  have i : (s.map db).ell ⬝ᵥ vmap snd s.q = - ((s.map db).ell 0 * s.H.snd) := by
    rw [dotProduct, Fin.sum_univ_succ]
    simp [p]
  intro l
  have eq := norm_snd s.toGPair s.q
  have t : (s.toGPair.map db).sharp (vmap db s.q) = l := by
    rw [← s.map_q]; rfl
  rw [n, snd_zero, t] at eq
  dsimp only at eq
  change l ⬝ᵥ vmap snd s.q = _ at i
  tens_ring [eq, i]

end

/-- Momentum coordinates do not vary in jets. -/
abbrev Pinned (s : Shell (Jet R)) := ∀ a, s.p a = jin (jb (s.p a))

/-- Quiet metric implies quiet Hamiltonian. -/
theorem js_zero {s : Shell (Jet R)} (n : bil s.u s.q s.q = 0)
    (p : s.Pinned)
    (up : IsUnit ((s.map jb).ell 0)) (c)
    (z : ∀ i j, js c (s.g i j) = 0) :
    js c s.H = 0 := by
  have d := dual_H (null_map n (jslice c)) (by
    intro a
    rw [Shell.map_p, vmap, jslice_snd, p a, js_jin])
  simp only [Shell.map_H, Shell.map_ell, Shell.map_metric, GPair.snd, GPair.map_g, bil, mmap, vmap,
    jslice_snd, z, zero_mul, Finset.sum_const_zero, neg_zero,
    show ⇑(db (R := R)) = TrivSqZeroExt.fst from rfl, jslice_fst] at d
  rw [Shell.map_ell, vmap] at up
  apply up.mul_left_cancel
  tens_ring [d]

/-! ### Differentiating. Gauge invariance. -/

namespace Laws

variable (h : s.Laws Dz)
include h

theorem u_base (i j) : Ground Dz (s.u i j) := by
  intro a
  have := deriv_metric_inv ((dp Dz).derivation a) s.pair i j
  simpa [Diff.derivation_apply, h.base, dInv] using this

theorem null_diff (D : Diff ι R) (a) :
    2 * (s.ell ⬝ᵥ vmap (D a) s.q) = bil (mmap (D a) s.g) s.ell s.ell := by
  have hu (i j) := deriv_metric_inv (D.derivation a) s.pair i j
  simp only [Diff.derivation_apply, dInv] at hu
  have hab := congrArg (D a) h.null
  simp only [bil, D.sum, D.mul, D.zero, hu] at hab
  unfold ell GPair.sharp mv vmap bil mmap dotProduct
  tens_ring [hab, s.pair.symm_inv]

theorem p_null (a) : (s.ell ⬝ᵥ vmap (dp Dz a) s.q) = 0 := by
  have := h.null_diff (dp Dz) a
  simp only [bil, mmap, h.base, zero_mul, Finset.sum_const_zero] at this
  tens_ring [this]

theorem dot_vertical (v : V4 R) (a) :
    v ⬝ᵥ vmap (dp Dz a) s.q = v a.succ - v 0 * dp Dz a s.H := by
  rw [dotProduct, Fin.sum_univ_succ]
  simp only [vmap, q_zero, q_succ, Diff.neg, h.dp_p]
  tens_ring

theorem velocity (a : i3) : s.ell 0 * dp Dz a s.H = s.ell a.succ :=
  (sub_eq_zero.mp ((h.dot_vertical _ _).symm.trans (h.p_null a))).symm

theorem x_H (i) :
    -(2 * s.ell 0 * dx Dz i s.H) = bil (mmap (dx Dz i) s.g) s.ell s.ell := by
  rw [← h.null_diff, dotProduct, Fin.sum_univ_succ]
  simp only [vmap, q_zero, q_succ, Diff.neg, h.dx_p]
  tens_ring

theorem ray_ground {x} (hx : Ground Dz x) :
    s.ell 0 * rayD Dz s.H x = ∑ i, s.ell i * dx Dz i x := by
  rw [Fin.sum_univ_succ]
  simp only [rayD, bracket, hx]
  tens_ring [h.velocity]

theorem ray_q_sp (a) : rayD Dz s.H (s.p a) = - dx Dz a.succ s.H := by
  simp only [rayD, bracket, h.dp_p, h.dx_p]
  tens_ring

theorem ray_q (i) : rayD Dz s.H (s.q i) = - dx Dz i s.H := by
  induction i using Fin.cases with
  | zero =>
    simp only [q_zero, rayD, bracket, Diff.neg]
    tens_ring
  | succ a => exact h.ray_q_sp a

/-- Gauge solves phase transport. -/
theorem ray_linear {v : V4 R} (hv : ∀ i, Ground Dz (v i)) :
    s.Scan Dz ((dx Dz).lie v s.g) (s.q ⬝ᵥ v) := by
  have lower (i) := congrFun s.lower i
  unfold GPair.flat mv at lower
  have step (i) := h.x_H i
  unfold bil mmap at step
  unfold Scan bil Diff.lie dotProduct
  simp only [rayD_sum, rayD_mul, h.ray_q]
  tens_ring [fun i => h.ray_ground (hv i), lower, step, s.pair.symm]

end Laws

theorem Scan.add {w' : M4 R} {y' : R} (h : s.Scan Dz w y) (h' : s.Scan Dz w' y') :
    s.Scan Dz (w+w') (y+y') := by
  unfold Scan
  rw [rayD_add, mul_add, h, h']
  simp [bil, add_mul, Finset.sum_add_distrib]

theorem Scan.gauge (r : s.Scan Dz w y) (h : s.Laws Dz) {v : V4 R}
    (hv : ∀ i, Ground Dz (v i)) :
    s.Scan Dz (w + (dx Dz).lie v s.g) (y + s.q ⬝ᵥ v) :=
  r.add (h.ray_linear hv)

omit [Algebra ℚ R] in
theorem Linear.gauge {w} (r : s.Linear Dz w y) {v : V4 R} (hv : ∀ i, Ground Dz (v i)) :
    s.Linear Dz (w + v) (y + s.q ⬝ᵥ v) := by
  obtain ⟨hw, rfl⟩ := r
  exact ⟨fun i => (hw i).add (hv i), dotProduct_add _ _ _⟩

/-! ### Tensors vanishing on the null cone -/

namespace Laws

variable (h : s.Laws Dz)
include h

/-- No nonzero spacetime linear form vanishes on the null cone, in our
ring-theoretic sense. Differentiate twice and exploit bending. -/
theorem dot_zero {v : V4 R} (hv : ∀ i, Ground Dz (v i))
    (e : s.q ⬝ᵥ v = 0) : v = 0 := by
  have first (a) : dp Dz a (s.q ⬝ᵥ v) = v a.succ - v 0 * dp Dz a s.H := by
    rw [← h.dot_vertical]
    simp [dotProduct, Diff.sum, Diff.mul, hv, mul_comm]
  have second : lap Dz (s.q ⬝ᵥ v) = -v 0 * lap Dz s.H := by
    unfold lap
    simp only [first, Diff.sub, Diff.mul, hv]
    tens_ring
  rw [e] at second
  have z : v 0 = 0 := by
    apply h.bend.mul_right_cancel
    simpa only [zero_mul, neg_mul, lap, Diff.zero, Finset.sum_const_zero,
      neg_eq_zero] using second.symm
  funext i
  induction i using Fin.cases with
  | zero => exact z
  | succ a => simpa [e, z] using (first a).symm

/-- When `A(q,q)` vanishes, a vertical derivative shows that `A q` is
normal to the cone. -/
private theorem proportional {A : M4 R} (sym : Symm A)
    (base : ∀ i j, Ground Dz (A i j)) (n : bil A s.q s.q = 0) :
    ∃ f, ∀ i, mv A s.q i = f * s.ell i := by
  have ver (a) : mv A s.q ⬝ᵥ vmap (dp Dz a) s.q = 0 := by
    have d := congrArg (dp Dz a) n
    simp only [bil, Diff.sum, Diff.mul, base, Diff.zero] at d
    unfold mv dotProduct vmap
    tens_ring [sym, d]
  obtain ⟨b, hb⟩ := h.up.exists_left_inv
  refine ⟨b * mv A s.q 0, ?_⟩
  intro i
  induction i using Fin.cases with
  | zero => tens_ring [hb]
  | succ a =>
    rw [← h.velocity]
    specialize ver a
    rw [h.dot_vertical] at ver
    tens_ring [hb, ver]

/-- Tangent trace observation: a symmetric form that kills `q`
and sends vertical tangents of `q` into the ray line has zero trace. -/
private theorem tangent_trace {A : M4 R} (sym : Symm A) (z : ∀ i, mv A s.q i = 0)
    {v : V3 R} (tan : ∀ a i, mv A (vmap (dp Dz a) s.q) i = v a * s.ell i) :
    trace s.g A = 0 := by
  have outer (i j) :
      s.ell 0 ^ 2 * A i j = s.ell 0 * (A i 0 * s.ell j + A 0 j * s.ell i)
        - A 0 0 * s.ell i * s.ell j := by
    induction j using Fin.cases with
    | zero => tens_ring
    | succ a =>
      have t (k) := (h.dot_vertical (A k) a).symm.trans (tan a k)
      rw [← h.velocity]
      tens_ring [t i, t 0]
  apply (h.up.pow 2).mul_left_cancel
  have lower (i) := congrFun s.lower i
  unfold GPair.flat mv at lower
  have n : s.q ⬝ᵥ s.ell = 0 := by
    rw [← h.null]
    unfold ell GPair.sharp mv dotProduct bil
    tens_ring
  unfold dotProduct at n
  unfold mv at z
  unfold trace
  tens_ring [outer, sym, lower, n, z, s.pair.symm]

-- Work contravariantly. Subtract the metric multiple `f` given
-- by proportionality; now, differentiating once more, we find the
-- remainder `B` has to satisfy the hypotheses of `tangent_trace`.
-- Consequently `f` is the normalized trace of the original form.
-- In particular `B` is also vertically constant, and we finish with
-- the linear version of the argument (`dot_zero`).

private theorem pure {A : M4 R} (sym : Symm A) (base : ∀ i j, Ground Dz (A i j))
    (n : bil A s.q s.q = 0) : ∃ f, ∀ i j, A i j = f * s.u i j := by
  obtain ⟨f, ef⟩ := h.proportional sym base n
  let B := fun i j => A i j - f * s.u i j
  have bs : Symm B := by
    intro i j; unfold B; rw [sym i j, s.pair.symm_inv i j]
  have z (i) : mv B s.q i = 0 := by
    specialize ef i; unfold ell GPair.sharp mv at ef
    unfold mv B
    tens_ring [ef]
  have tan (a i) : mv B (vmap (dp Dz a) s.q) i = dp Dz a f * s.ell i := by
    have d := congrArg (dp Dz a) (z i)
    simp only [mv, B, Diff.sum, Diff.mul, Diff.sub, base, h.u_base, Diff.zero] at d
    unfold B vmap ell GPair.sharp mv
    tens_ring [d]
  have t := h.tangent_trace bs z tan
  have fe : f = algebraMap ℚ R (1/4) * trace s.g A := by
    unfold trace B at t
    unfold trace
    tens_ring [t, s.pair.symm_inv, s.pair.mul]
  have fb : Ground Dz f := by
    rw [fe]
    intro a
    simp [trace, Diff.sum, Diff.mul, h.base, base]
  have vb (i j) : Ground Dz (B i j) := (base i j).sub (fb.mul (h.u_base i j))
  refine ⟨f, fun i j => sub_eq_zero.mp ?_⟩
  exact congrFun (h.dot_zero (vb i) (by rw [dotProduct_comm]; exact z i)) j

/-- A symmetric form vanishing on null vectors (here in an algebra
of vertical germs) is pure trace. -/
theorem pure_trace {w : M4 R} (sym : Symm w) (base : ∀ i j, Ground Dz (w i j))
    (n : bil w s.ell s.ell = 0) : ∃ f : R, w = f • s.g := by
  let A := fun i j => ∑ a, ∑ b, s.u i a * s.u j b * w a b
  have sy : Symm A := by intro i j; unfold A; tens_ring [sym]
  have ab (i j) : Ground Dz (A i j) := by
    intro a
    simp [A, Diff.sum, Diff.mul, base, h.u_base]
  have an : bil A s.q s.q = 0 := by
    unfold ell GPair.sharp mv bil at n
    unfold bil A
    tens_ring [n, s.pair.symm_inv]
  obtain ⟨f, hf⟩ := h.pure sy ab an
  refine ⟨f, ?_⟩
  funext i j
  change w i j = f * s.g i j
  calc
    _ = ∑ a, ∑ b, s.g i a * s.g j b * A a b := by unfold A; tens_ring [s.pair.mul]
    _ = _ := by tens_ring [hf, s.pair.mul, s.pair.symm]

end Laws

/-- Dark metric decomposition when the phase is linear. -/
theorem Scan.conformal (r : s.Scan Dz w y) (h : s.Laws Dz) (sym : Symm w)
    (hw : ∀ i j, Ground Dz (w i j)) {v} (lin : s.Linear Dz v y) :
    ∃ f : R, w - (dx Dz).lie v s.g = f • s.g := by
  obtain ⟨hv, hy⟩ := lin
  apply h.pure_trace
  · exact fun i j => congrArg₂ (· - ·) (sym i j) ((dx Dz).lie_symm _ s.pair.symm i j)
  · intro i j
    apply (hw i j).sub
    apply Ground.sum
    intro k
    exact (((hv k).mul ((h.base i j).dx k)).add (((hv k).dx i).mul
      (h.base k j))).add (((hv k).dx j).mul (h.base i k))
  · have t := h.ray_linear hv
    rw [hy] at t
    simp only [bil, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (r.symm.trans t)

end Shell

/-! ## At a linear endpoint -/

open TrivSqZeroExt

/-- Linear phase in the dual ring; zero phase in the base ring.
Then the dark metric is conformal plus a *purely infinitesimal* Lie
derivative. Here is the resulting slot decomposition. -/
theorem Shell.Scan.endpoint {P : Diff iZ R} {s : Shell R[ε]} {w : M4 R[ε]} {y : R[ε]}
    (r : s.Scan P.onDual w y) (law : s.Laws P.onDual)
    (sy : Symm w) (base : ∀ i j, Ground P.onDual (w i j))
    {v} (lin : s.Linear P.onDual v y) (yz : y.fst = 0) :
    let m := s.toGPair.map db
    ∃ a c : R,
      mmap fst w = a • m.g ∧
      mmap snd w = a • s.toGPair.snd + c • m.g + (dx P).lie (vmap snd v) m.g := by
  intro m
  obtain ⟨hv, rfl⟩ := lin
  have hl : Hom P.onDual P db := hom_db P
  have z : vmap db v = 0 := by
    apply (law.map hl).dot_zero (fun i => (hv i).map hl)
    simpa [dotProduct] using (show db (s.q ⬝ᵥ v) = 0 from yz)
  obtain ⟨a, e⟩ := r.conformal law sy base ⟨hv, rfl⟩
  have ew : w = a • s.g + (dx P).onDual.lie v s.g := sub_eq_iff_eq_add.mp e
  refine ⟨a.fst, a.snd, ?_, ?_⟩
  · have u := (hom_db (dx P)).lie v s.g
    rw [z, lie_zero] at u
    funext i j
    rw [ew]
    simp only [mmap, Pi.smul_apply, smul_eq_mul, Pi.add_apply, fst_add, fst_mul]
    exact add_eq_left.mpr (congrFun (congrFun u i) j)
  · have u : mmap snd ((dx P).onDual.lie v s.g) = (dx P).lie (vmap snd v) m.g :=
      lie_snd _ (fun i => congrFun z i) _
    rw [ew, ← u]
    funext i j
    simp only [mmap, Pi.smul_apply, smul_eq_mul, Pi.add_apply, snd_add, DualNumber.snd_mul]
    rfl

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat
