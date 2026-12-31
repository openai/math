module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Rad.RadQ
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Strip.RadBand
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.RadGal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.RadGal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.OnModes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierTest
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierHaar
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcNorm2
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

/-!
# Galerkin solvability and the longitudinal inverse

General Galerkin principle (`Galerkin.solve`):

* We have a linear equation `f = T f + g` for arrays of fields; T takes values
  in a finite Fourier box with power-bounded frequencies. On that box,
  moderate L² norm implies regularity.
* Suppose T passes to the quotient algebra, where `1 - T` has
  no kernel. Then the `loop` solution is indeed regular for regular g
  and solves the equation. This is just finite rank and an a priori
  estimate by contradiction: normalize a bad solution by the L² size of
  `T f` to get a nonzero kernel vector in the quotient.
* Used here for the longitudinal inverse and later for radiative evolution.

The longitudinal inverse (`Gal.sol`) on a frequency strip with central
longitudinal frequency τ:

* Supports linear systems whose principal part is generator transport
  with an admissible transverse drift, plus lower order admissible
  coefficients.
* After normalization by iτ and projection to an enclosing Fourier box,
  iterating for the solution is contracting with power gain. Thus the
  Galerkin principle applies, with a good power bound for the solution.
* For input on the strip, we may approximate the output to any power by
  ordinary (unprojected) iteration. Thus in particular it too is on the
  strip. We obtain both inverse identities there.

Internal to E-Thick / E-Born radiative solver.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Rad

set_option autoImplicit false

open scoped Price

open Scale Torus Q

namespace Galerkin

/-! ## General principle -/

abbrev Arr (n : ℕ) := Fin n → X 4 → ℂ

variable {n : ℕ}

section

variable (p : Set (Z 4))

/-- Arrays in the range of a Fourier projection. -/
def ran : Submodule ℂ (Arr n) :=
  Submodule.pi Set.univ (fun _ => LinearMap.range (project p))

variable {p}

private lemma modes (hp : p.Finite) {f : Arr n} (hf : f ∈ ran p) (i : Fin n) :
    OnModes p (f i) := by
  obtain ⟨g, hg⟩ := hf i (Set.mem_univ _)
  rw [← hg]
  exact OnModes.proj hp _

private lemma finite (n : ℕ) (hp : p.Finite) :
    FiniteDimensional ℂ (ran (n := n) p) := by
  let := hp.fintype
  let v : ran (n := n) p →ₗ[ℂ] Fin n → p → ℂ :=
    LinearMap.pi fun i => LinearMap.pi fun k =>
      LinearMap.proj k.val ∘ₗ linearFc 4 ∘ₗ LinearMap.proj i ∘ₗ (ran p).subtype
  apply FiniteDimensional.of_injective v
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  refine Subtype.ext (funext fun i => ?_)
  have hm := modes hp f.property i
  refine hm.ext_zero fun k hk => ?_
  rw [← linearFc_apply hm.smooth.continuous]
  exact congrFun (congrFun hf i) ⟨k, hk⟩

end

section

variable {V : Type} [AddCommGroup V] [Module ℂ V] (T : Module.End ℂ V)

private def Good : Prop := Function.Bijective (LinearMap.id - T : Module.End ℂ V)

private lemma loop_eq (h : Good T) (g : V) :
    loop T g = T (loop T g) + g := by
  have he : loop T g - T (loop T g) = g := by
    unfold Good at h
    simp only [loop, dite_eq_left h]
    exact (LinearEquiv.ofBijective _ h).apply_symm_apply _
  exact (sub_eq_iff_eq_add'.mp he)

lemma loop_mem {W : Submodule ℂ V} (hT : ∀ f, T f ∈ W)
    {g : V} (hg : g ∈ W) : loop T g ∈ W := by
  by_cases h : Good T
  · rw [loop_eq T h]; exact W.add_mem (hT _) hg
  · unfold Good at h
    simp only [loop, dite_eq_right h, LinearMap.zero_apply]
    exact W.zero_mem

private lemma good_of (W : Submodule ℂ V) [FiniteDimensional ℂ W]
    (hT : ∀ f, T f ∈ W) (h : ∀ f, f = T f → f = 0) : Good T := by
  let L : Module.End ℂ V := LinearMap.id - T
  have hi : Function.Injective L :=
    (injective_iff_map_eq_zero L).mpr fun _ hf => h _ (sub_eq_zero.mp hf)
  let M : W →ₗ[ℂ] W := L.restrict fun _ hf => W.sub_mem hf (hT _)
  have hs : Function.Surjective M :=
    LinearMap.surjective_of_injective fun _ _ he => Subtype.ext (hi (congrArg Subtype.val he))
  refine ⟨hi, fun g => ?_⟩
  obtain ⟨f, hf⟩ := hs ⟨T g, hT g⟩
  have he : L f.val = T g := congrArg Subtype.val hf
  refine ⟨g+f.val, ?_⟩
  change L _ = _
  rw [map_add, he]
  exact sub_add_cancel _ _

end

private def size (f : Arr n) := ∑ i, n2t (f i)

private lemma size_smul (c : ℂ) (f : Arr n) : size (c • f) = ‖c‖ * size f := by
  simp only [size, Pi.smul_apply, n2t, norm2_smul, Finset.mul_sum]

private lemma coeff_bound {f : Arr n} {i : Fin n} (hf : Test (f i)) (k : Z 4) :
    ‖fc (f i) k‖ ≤ size f :=
  (norm_fc_le_n2t (memLp_μ hf.continuous _) k).trans <|
    Finset.single_le_sum (f := fun j => n2t (f j)) (fun _ _ => norm2_nonneg ..) (Finset.mem_univ i)

private lemma eq_zero {p : Set (Z 4)} (hp : p.Finite) {f : Arr n}
    (hf : f ∈ ran p) (h : size f = 0) : f = 0 := by
  funext i
  have hm := modes hp hf i
  exact hm.ext_zero fun k _ => norm_le_zero_iff.mp ((coeff_bound hm.smooth k).trans h.le)

/-- Admissibility of the finite Galerkin frequencies. -/
structure Box (K : Scale) (p : ℋ (Set (Z 4))) : Prop where
  finite : Ev p.Finite
  cap : ∃ a, 0 ≤ a ∧ ∀ k : ℋ (Z 4), Ev (k ∈ p) → K.Bd a (lat k)

variable {K : Scale} {p : ℋ (Set (Z 4))}

private lemma reg (hp : Box K p) {f : ℋ (Arr n)}
    (hf : Ev (f ∈ ran p)) (h : K.Modt (size f)) (i : Fin n) :
    K.RegT (f i) := by
  have hm : Ev (OnModes p (f i)) := by
    evt [hp.finite, hf] with hp hf; exact modes hp hf _
  obtain ⟨_, _, hcap⟩ := hp.cap
  refine OnModes.reg hm (fun k => ?_) (fun k hk => (hcap k hk).modt)
  obtain ⟨a, ha⟩ := h
  refine ⟨a, ha.mono_left ?_⟩
  evt [hm]
  exact (coeff_bound hm.smooth k).trans (le_abs_self _)

/-- Frequency support in the Galerkin box. -/
abbrev Boxed (p : ℋ (Set (Z 4))) : Q K → Prop :=
  Fq (fun k => Ev (k ∈ p))

abbrev Vec (K : Scale) (n : ℕ) := Fin n → Q K

@[expose] def Reps (f : ℋ (Arr n)) (y : Vec K n) : Prop :=
  ∀ i : Fin n, Rep (f i) (y i)

section
open scoped Dominance

variable {T : ℋ (Module.End ℂ (Arr n))} {g : ℋ (Arr n)}
  (F : Vec K n → Vec K n) {x : Vec K n}
  (hp : Box K p) (hT : Ev (∀ f, T f ∈ ran p))
  (hF : ∀ f : ℋ (Arr n), ∀ y, Reps f y → Reps (T f) (F y))
  (hker : ∀ y, y = F y → y = 0)

include hp hT hF

-- Moderate solutions pass to Q.

private lemma lift_eq {f : ℋ (Arr n)} (hx : Reps g x)
    (he : Ev (f = T f + g)) (hm : K.Modt (size (T f))) :
    ∃ y, Reps f y ∧ y = F y + x := by
  have h : Ev (T f ∈ ran p) := by evt [hT]; exact hT _
  let z (i) := Q.mk K (T f i)
  have hz : Reps (T f) z := fun i => rep_mk (reg hp h hm i)
  have hy : Reps f (z+x) := fun i =>
    ((hz i).add (hx i)).congr (by evt [he]; exact congrFun he.symm i)
  have hFy : z = F (z+x) := funext fun i => (hz i).eq (hF _ _ hy i)
  exact ⟨_, hy, by rw [← hFy]⟩

include hker

-- Normalize a would-be bad solution. For f = Tf + cg, the size of Tf
-- cannot exceed c (in norm) by a super-polynomial factor.

private lemma estimate (hx : Reps g x) {f : ℋ (Arr n)} (c : ℋ ℂ)
    (he : Ev (f = T f + c • g))
    (hc : K.Negl ((Complex.ofReal (size (T f)))⁻¹ * c)) :
    Ev (size (T f) = 0) := by
  by_contra hn
  let s : ℋ ℂ := (Complex.ofReal (size (T f)))⁻¹
  let v : ℋ (Arr n) := s • f
  have one : K.Mag 0 (size (T v)) := by
    simp only [v, map_smul, size_smul, s]
    dominance only [hn]
  have he' : Ev (v = T v + (s*c) • g) := by
    evt [he]; change s • f = T (s • f) + _
    rw [map_smul, mul_smul, ← smul_add, ← he]
  have hx' : Reps ((s*c) • g) (0 : Vec K n) := by
    change K.Negl (s*c) at hc
    intro i
    change Rep ((s*c) • g i) (0 : Q K)
    simpa only [(asc_eq_zero hc.modt).mpr hc, zero_smul] using (hx i).smul hc.modt
  obtain ⟨y, hy, h⟩ := lift_eq F hp hT hF hx' he' one.bd.modt
  rw [add_zero] at h
  have hv := hF _ _ hy
  rw [← h, hker y h] at hv
  apply one.lo.not_negl
  intro a
  apply Bd.sum
  exact fun i _ => ((hv i).l.mp L.zero).bd

/-- Galerkin principle. Hypotheses: `T` has range in a Fourier box
(`hp`, `hT`); lifts to an operator `F` on vectors over Q (`hF`); and
`1 - F` has trivial kernel (`hker`). Then the ordinary solver
`loop T` really solves the equation for regular forcing (see `he`
below), and lifts in turn. -/
theorem solve (hx : Reps g x) :
    ∃ y, Reps (loop T g) y ∧ y = F y + x := by
  -- First exclude a kernel even for the exact internal equation.
  have hfix : Ev (∀ f, f = T f → f = 0) := by
    apply Ev.forall_iff.mpr; intro f
    apply Ev.imp_iff.mpr; intro he
    have hz := estimate F hp hT hF hker hx (f := f) 0
      (by simpa only [zero_smul, add_zero]) (by simp only [mul_zero]; exact Negl.zero)
    evt [hp.finite, hT, he, hz] with hp hT he hz
    exact he.trans (eq_zero hp (hT f) hz)
  let f : ℋ (Arr n) := loop T g
  have he : Ev (f = T f + g) := by
    evt [hp.finite, hfix, hT] with hp hfix hT
    have := finite n hp
    exact loop_eq _ (good_of _ _ hT hfix) g
  have hm : K.Modt (size (T f)) := by
    by_contra h
    have hz := estimate F hp hT hF hker hx (f := f) 1
      (by simpa only [one_smul]) (by dominance only [h])
    dominance only [h, hz]
  exact lift_eq F hp hT hF hx he hm

end

/-! Scalar version. -/

abbrev FieldFn := X 4 → ℂ

private def singletonOp (T : Module.End ℂ FieldFn) : Module.End ℂ (Arr 1) :=
  LinearMap.pi fun i => T ∘ₗ LinearMap.proj i

/-- Scalar solver; use one-component arrays. -/
def scalar (T : Module.End ℂ FieldFn) : Module.End ℂ FieldFn :=
  LinearMap.proj 0 ∘ₗ loop (singletonOp T) ∘ₗ LinearMap.pi (fun _ => LinearMap.id)

theorem solve_scalar {T : ℋ (Module.End ℂ FieldFn)} {g : ℋ FieldFn} {x : Q K}
    (F : Q K → Q K) (hp : Box K p)
    (hT : Ev (∀ f, T f ∈ LinearMap.range (project p)))
    (hF : ∀ f : ℋ FieldFn, ∀ y, Rep f y → Rep (T f) (F y))
    (hker : ∀ y, y = F y → y = 0)
    (hx : Rep g x) :
    ∃ y, Rep (scalar T g) y ∧ y = F y + x := by
  obtain ⟨y, hy, he⟩ := solve (T := singletonOp T) (g := fun _ => g)
    (fun y i => F (y i)) (x := fun _ => x) hp
    (by evt [hT]; exact fun f i _ => hT (f i))
    (fun _ _ hr i => hF _ _ (hr i))
    (fun _ he => funext fun i => hker _ (congrFun he i))
    (fun _ => hx)
  exact ⟨y 0, hy 0, congrFun he 0⟩

end Galerkin

/-- Iterating a power improvement. -/
lemma iterate_improvement {δ : ℝ} (hδ : 0 < δ) (P : ℝ → Prop)
    (start : ∃ t, P t) (step : ∀ t, P t → P (t-δ)) (a : ℝ) :
    ∃ t ≤ a, P t := by
  obtain ⟨t, h⟩ := start
  have go (n : ℕ) : P (t - n*δ) := by
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← sub_sub]
      exact step _ ih
  obtain ⟨n, hn⟩ := exists_nat_gt ((t-a)/δ)
  exact ⟨_, sub_le_comm.mp ((div_lt_iff₀ hδ).mp hn).le, go n⟩

/-! ## Generator transport in Q -/

open Galerkin

namespace Q

variable {K : Scale}

/-- Generator derivative with drift. -/
@[expose] def dr (b : Fin 2 → Q K) : Op K :=
  dv 1 + ∑ i, mx (b i) * dv i.succ.succ

lemma dr_apply (b : Fin 2 → Q K) (z : Q K) :
    dr b z = dv 1 z + ∑ i, b i * dv i.succ.succ z := by
  simp only [dr, LinearMap.add_apply, LinearMap.sum_apply, Module.End.mul_apply, mx_apply]

lemma Rep.dr {β : ℋ (Fin 2 → X 4 → ℝ)} {b : Fin 2 → Q K}
    {f : ℋ FieldFn} {z : Q K} (hz : Rep f z) (hb : ∀ i, Rep (cx (β i)) (b i)) :
    Rep (transport β f) (dr b z) := by
  rw [dr_apply]
  exact (hz.dv 1).add (total (fun i => (hb i).mul (hz.dv _)))

/-- Spectrum in a rectangle. -/
abbrev Rectangle (S : Strip) (t : ℋ ℝ) : Q S.K → Prop :=
  Fq (fun k => S.Rect t (lat k))

abbrev Band (S : Strip) := Rectangle S S.τ

variable {S : Strip} {t : ℋ ℝ} {z w : Q S.K}

lemma Rep.rect {f : ℋ FieldFn} (hz : Rep f z) :
    Rectangle S t z ↔ S.In t f :=
  ⟨fun h => ⟨hz.reg, fun k hk => h k (hz.sp.mpr hk)⟩,
   fun h k hk => h.rect k (hz.sp.mp hk)⟩

lemma Rectangle.mul (hz : Rectangle S 0 z) (hw : Rectangle S t w) :
    Rectangle S t (z*w) :=
  (z.r.mul w.r).rect.mpr ((z.r.rect.mp hz).mul (w.r.rect.mp hw))

lemma Rectangle.dr (hz : Rectangle S t z) {b : Fin 2 → Q S.K}
    (hb : ∀ i, Rectangle S 0 (b i)) : Rectangle S t (dr b z) := by
  rw [dr_apply]
  exact (hz.dv 1).add (Fq.total fun i => (hb i).mul (hz.dv _))

end Q

/-! ## Lattice boxes -/

private def radius (g : Gal) : ℝ := ‖g.u‖ + ‖g.t‖ + ‖g.τ‖ + ‖g.y‖

private lemma extent (g : Gal) {k : Z 4} (hk : k ∈ g.lattice) :
    ‖lat k‖ ≤ radius g := by
  unfold radius
  simp only [Real.norm_eq_abs]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs]
  cases i using Fin.cases with
  | zero => price! only [hk.1]
  | succ i =>
    cases i using Fin.cases with
    | zero =>
      change |lat k 1| ≤ _
      price! only [hk.2.1]
    | succ i => price! only [hk.2.2 i]

lemma lattice_finite (g : Gal) : g.lattice.Finite :=
  (finite_lat (radius g) 0).subset fun k hk => by simpa using extent g hk

lemma lattice_box {K : Scale} {g : ℋ Gal}
    (hu : K.Modt g.u) (ht : K.Modt g.t) (hτ : K.Modt g.τ) (hy : K.Modt g.y) :
    Box K g.lattice := by
  refine ⟨by evt []; exact lattice_finite _, ?_⟩
  have hr : K.Modt (radius g) := ((hu.norm.add ht.norm).add hτ.norm).add hy.norm
  obtain ⟨r, hr⟩ := hr
  refine ⟨max 0 r, le_max_left .., fun k hk => (hr.mono (le_max_right ..)).mono_left ?_⟩
  evt [hk]; exact (extent _ hk).trans (le_abs_self _)

namespace Long

/-! ## The longitudinal Galerkin solve -/

section

variable {S : Strip} {g : ℋ Gal} {b : ℝ}

lemma box (hg : Gal.Fits S g b) : Box S.K g.lattice := by
  obtain ⟨_, _, hu⟩ := hg.u
  obtain ⟨_, _, _, ht⟩ := hg.t
  obtain ⟨_, _, _, hy⟩ := hg.y
  exact lattice_box hu.bd.modt ht.bd.modt
    (S.hτ.bd.modt.congr (by evt [hg.center] with h; exact h.symm)) hy.bd.modt

lemma boxed (hg : Gal.Fits S g b) {z : Q S.K}
    (hz : Q.Band S z) : Boxed g.lattice z := by
  intro k hk
  obtain ⟨_, wu, hu⟩ := hg.u
  obtain ⟨_, wt, _, ht⟩ := hg.t
  obtain ⟨_, wy, _, hy⟩ := hg.y
  have r := hz k hk
  have hall : Ev (∀ i : Fin 2, ‖lat k i.succ.succ‖ < ‖g.y‖) :=
    Filter.eventually_all.mpr (fun i => (r.y i).ev_lt hy.lo wy)
  evt [hg.pos, hg.center, r.u.ev_lt hu.lo wu, r.t.ev_lt ht.lo wt, hall] with pos he hu ht hy
  rw [Real.norm_of_nonneg pos.1.le] at hu
  rw [Real.norm_of_nonneg pos.2.1.le] at ht
  refine ⟨hu.le, by rw [he]; exact ht.le, fun i => ?_⟩
  have h := hy i
  rw [Real.norm_of_nonneg pos.2.2.le] at h
  exact h.le

def omega (S : Strip) : S.K.A ℂ :=
  ii S.K * ar S.K S.τ

private lemma omega_mag (S : Strip) : A.Mag S.m (omega S) := by
  simpa only [zero_add, omega] using (ii_mag _).mul (ar_mag S.hτ)

private lemma inv_omega_rep (S : Strip) :
    S.K.Modt ((Complex.I * S.τ)⁻¹) ∧
    S.K.asc ((Complex.I * S.τ)⁻¹) = (omega S)⁻¹ := by
  have hm := (S.K.const_bd Complex.I).modt.mul (modt_real S.hτ.bd.modt)
  have he : S.K.asc (Complex.I * S.τ) = omega S := (ii_ar S.hτ.bd.modt).symm
  have h := (asc_mag (a := S.m) hm).mp (by rw [he]; exact omega_mag S)
  exact ⟨h.inv.bd.modt, by rw [asc_inv hm h.lo.not_negl, he]⟩

end

abbrev Drift := Fin 2 → X 4 → ℝ
abbrev Potential (n : ℕ) := Fin n → Fin n → X 4 → ℝ

variable {n : ℕ}

private lemma proj_mem (g : Gal) (f : Arr n) :
    Gal.proj g f ∈ ran g.lattice :=
  fun i _ => ⟨f i, rfl⟩

private lemma feedback_mem (g : Gal) (β : Drift) (B : Potential n) (f : Arr n) :
    g.feedback β B f ∈ ran g.lattice :=
  proj_mem g _

private lemma seed_mem (g : Gal) (f : Arr n) : g.seed f ∈ ran g.lattice :=
  (ran g.lattice).smul_mem _ (proj_mem g f)

lemma test_sol (g : Gal) (β : Drift) (B : Potential n) (f : Arr n) (i : Fin n) :
    Test (g.sol β B f i) :=
  (modes (lattice_finite g)
    (loop_mem _ (feedback_mem g β B) (seed_mem g f)) i).smooth

/-- Admissibility context; also indexes the quotient operators below. -/
structure Ctx (S : Strip) (g : ℋ Gal) (b : ℝ) (β : ℋ Drift)
    (B : ℋ (Potential n)) : Prop where
  fits : Gal.Fits S g b
  drift : Gal.Drift S b β
  pot : Gal.Potential S B

variable {S : Strip} {g : ℋ Gal} {b : ℝ} {β : ℋ Drift} {B : ℋ (Potential n)}

namespace Ctx

variable (C : Ctx S g b β B)

@[expose] def vel (_C : Ctx S g b β B) (i : Fin 2) : Q S.K :=
  Q.mk S.K (cx (β i))

private def mat (_C : Ctx S g b β B) (i j : Fin n) : Q S.K :=
  Q.mk S.K (cx (B i j))

/-- The longitudinal system operator on the quotient. -/
def D : Module.End (S.K.A ℂ) (Vec S.K n) :=
  LinearMap.pi fun i =>
    (dr C.vel ∘ₗ LinearMap.proj i) - ∑ j, mx (C.mat i j) ∘ₗ LinearMap.proj j

private lemma D_apply (y : Vec S.K n) (i : Fin n) :
    C.D y i = dr C.vel (y i) - ∑ j, C.mat i j * y j := by
  simp only [D, LinearMap.pi_apply, LinearMap.sub_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, mx_apply]

private lemma rv (i) : Rep (cx (β i)) (C.vel i) :=
  rep_mk (C.drift.mult i).reg

private lemma rm (i j) : Rep (cx (B i j)) (C.mat i j) :=
  rep_mk (C.pot.mult i j).reg

private lemma vel_rect (i) : Rectangle S 0 (C.vel i) :=
  (C.rv i).rect.mpr (C.drift.mult i)

private lemma mat_rect (i j) : Rectangle S 0 (C.mat i j) :=
  (C.rm i j).rect.mpr (C.pot.mult i j)

private lemma vel_cost (i) : U (-b) (C.vel i) :=
  (C.rv i).u.mpr (C.drift.sup i)

private lemma mat_cost (i j) : U 0 (C.mat i j) :=
  (C.rm i j).u.mpr (C.pot.sup i j)

variable {y z : Vec S.K n} {f : ℋ (Arr n)}

lemma rep_D (h : Reps f y) : Reps (Gal.op β B f) (C.D y) := by
  intro i
  rw [D_apply]
  exact ((h i).dr C.rv).sub (.total fun j => (C.rm i j).mul (h j))

private lemma rep_lin (h : Reps f y) : Reps (Gal.linOp β B f) (C.D y) := by
  intro i
  apply (C.rep_D h i).congr
  have he : Ev (∀ j : Fin 4, pdOp j (f i) = pd j (f i)) :=
    Filter.eventually_all.mpr (h i).reg.pdOp_eq
  evt [he]
  simp only [Gal.linOp, Gal.op, transport, LinearMap.pi_apply, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, LinearMap.mulLeft_apply, he]

lemma band_D (h : ∀ i, Q.Band S (y i)) (i) : Q.Band S (C.D y i) := by
  rw [D_apply]
  exact ((h i).dr C.vel_rect).sub (Fq.total fun j => (C.mat_rect i j).mul (h j))

-- Homogeneous iteration and seed across the Galerkin cutoff.

private def cut (_C : Ctx S g b β B) : Module.End (S.K.A ℂ) (Vec S.K n) :=
  LinearMap.pi fun i => proj g.lattice ∘ₗ LinearMap.proj i

def feedback : Module.End (S.K.A ℂ) (Vec S.K n) :=
  C.cut ∘ₗ (LinearMap.id - (omega S)⁻¹ • C.D) ∘ₗ C.cut

private lemma feedback_apply (y : Vec S.K n) (i) :
    C.feedback y i = proj g.lattice (C.cut y i - (omega S)⁻¹ • C.D (C.cut y) i) :=
  rfl

def input : Module.End (S.K.A ℂ) (Vec S.K n) := (omega S)⁻¹ • C.cut

private lemma input_apply (y : Vec S.K n) (i) :
    C.input y i = (omega S)⁻¹ • proj g.lattice (y i) :=
  rfl

lemma rep_omega {f : ℋ FieldFn} {v : Q S.K} (h : Rep f v) :
    Rep ((Complex.I * S.τ)⁻¹ • f) ((omega S)⁻¹ • v) := by
  obtain ⟨hm, he⟩ := inv_omega_rep S
  rw [← he]
  exact h.smul hm

include C in
private lemma rep_center {f : ℋ FieldFn} {v : Q S.K} (h : Rep f v) :
    Rep ((Complex.I * g.τ)⁻¹ • f) ((omega S)⁻¹ • v) :=
  (rep_omega h).congr (by evt [C.fits.center] with he; rw [he])

private lemma rep_feedback (h : Reps f y) :
    Reps (g.feedback β B f) (C.feedback y) := by
  intro i
  rw [feedback_apply]
  have hp : Reps (g.proj f) (C.cut y) := fun i => (h i).proj _
  exact ((hp i).sub (C.rep_center (C.rep_lin hp i))).proj _

private lemma rep_input (h : Reps f y) : Reps (g.seed f) (C.input y) := by
  intro i
  rw [input_apply]
  exact C.rep_center ((h i).proj _)

/-! ### Contraction and solution -/

private lemma input_cost {a : ℝ} (h : ∀ i, L a (y i)) (i) :
    L (a - S.m) (C.input y i) := by
  rw [input_apply]
  exact (((h i).proj _).smul (omega_mag S).lo.inv).mono (by price)

-- In the cutoff box, the centered longitudinal derivative gains
-- compared to m, and so does the drift term by the small size
-- of its coefficient. The potential only costs zero.

private lemma contraction :
    ∃ δ > (0 : ℝ), ∀ y : Vec S.K n,
      ∀ a, (∀ i, L a (y i)) → ∀ i, L (a-δ) (C.feedback y i) := by
  obtain ⟨t, _, ht, wt⟩ := C.fits.t
  obtain ⟨v, _, hv, wv⟩ := C.fits.y
  let d := max (max t (v-b)) 0
  have hd : d < S.m := max_lt (max_lt ht hv) S.m_pos
  refine ⟨S.m-d, sub_pos.mpr hd, fun x a hx i => ?_⟩
  let y := C.cut x
  have hy (i) : Boxed g.lattice (y i) := fq_proj _ _
  have ha (i) : L a (y i) := (hx i).proj _
  have along : L (a+d) (dv 1 (y i) - omega S • y i) := by
    have : L (a+t) (dv 1 (y i) - omega S • y i) := by
      apply (ha i).dv_shift 1 S.hτ.bd.modt
      intro k hk
      apply wt.bd.mono_left
      evt [hy i k hk, C.fits.center] with h he
      rw [← he]
      exact h.2.1.trans (le_abs_self _)
    exact this.mono (by unfold d; price)
  have drift (j : Fin 2) : L (a+d) (C.vel j * dv j.succ.succ (y i)) := by
    have h : L (a+v) (dv j.succ.succ (y i)) := by
      apply (ha i).dv
      intro k hk
      apply wv.bd.mono_left
      evt [hy i k hk] with h; exact (h.2.2 j).trans (le_abs_self _)
    exact ((C.vel_cost j).mulL h).mono (by unfold d; price)
  have centered : L (a+d) (C.D y i - omega S • y i) := by
    rw [D_apply, dr_apply, sub_right_comm, add_sub_right_comm]
    exact (along.add (.total drift)).sub (.total fun j =>
      ((C.mat_cost i j).mulL (ha j)).mono (by unfold d; price))
  have gained := (centered.smul (omega_mag S).lo.inv).neg
  rw [smul_sub, inv_smul_smul₀ (omega_mag S).lo.ne_zero, neg_sub] at gained
  rw [feedback_apply]
  exact (gained.proj _).mono (by price)

private lemma exists_array_l (y : Vec S.K n) : ∃ a, ∀ i, L a (y i) := by
  choose b hb using fun i => exists_l (y i)
  obtain ⟨a, ha⟩ := (Set.finite_range b).bddAbove
  exact ⟨a, fun i => (hb i).mono (ha ⟨_, rfl⟩)⟩

/-- A fixed point y lies in the closure of any class preserved by
iteration and containing zero. -/
lemma approx (hy : y = C.feedback y + z) (P : Vec S.K n → Prop) (zero : P 0)
    (step : ∀ w, P w → P (C.feedback w + z)) (a : ℝ) :
    ∃ w, P w ∧ ∀ i, L a (y i - w i) := by
  obtain ⟨δ, hδ, gain⟩ := C.contraction
  obtain ⟨t, ht, w, hw, err⟩ := iterate_improvement hδ
    (fun t => ∃ w, P w ∧ ∀ i, L t ((y-w) i))
    (by
      obtain ⟨t, ht⟩ := exists_array_l y
      exact ⟨t, 0, zero, by rwa [sub_zero]⟩)
    (by
      rintro t ⟨w, hw, err⟩
      refine ⟨_, step w hw, ?_⟩
      rw [hy, add_sub_add_right_eq_sub, ← map_sub]
      exact gain _ _ err)
    a
  exact ⟨w, hw, fun i => (err i).mono ht⟩

private lemma bound {a : ℝ} (hz : ∀ i, L a (z i)) (hy : y = C.feedback y + z) (i) :
    L a (y i) := by
  obtain ⟨δ, hδ, gain⟩ := C.contraction
  obtain ⟨w, hw, err⟩ := C.approx hy (fun w => ∀ i, L a (w i)) (fun _ => L.zero)
    (fun w hw i => ((gain w a hw i).mono (by price)).add (hz i)) a
  rw [← sub_add_cancel (y i) (w i)]
  exact (err i).add (hw i)

private lemma kernel (y) (h : y = C.feedback y) : y = 0 := by
  funext i
  exact L.eq_zero (fun _ => C.bound (z := 0) (fun _ => L.zero) (by rwa [add_zero]) i)

private lemma solve (hz : Reps f z) :
    ∃ y, Reps (loop (g.feedback β B) f) y ∧ y = C.feedback y + z :=
  Galerkin.solve C.feedback (box C.fits)
    (by evt []; exact feedback_mem _ _ _) (fun _ _ => C.rep_feedback) C.kernel hz

private def equiv : Vec S.K n ≃ₗ[S.K.A ℂ] Vec S.K n :=
  LinearEquiv.ofBijective (LinearMap.id - C.feedback) (by
    constructor
    · exact (injective_iff_map_eq_zero _).mpr (fun _ hy => C.kernel _ (sub_eq_zero.mp hy))
    · intro z
      obtain ⟨y, -, he⟩ := C.solve (f := fun i => (z i).rep) (fun i => (z i).r)
      exact ⟨y, sub_eq_iff_eq_add'.mpr he⟩)

/-- Solution operator on Q. -/
def solution : Module.End (S.K.A ℂ) (Vec S.K n) :=
  C.equiv.symm.toLinearMap ∘ₗ C.input

private lemma eq_solution :
    y = C.solution z ↔ y = C.feedback y + C.input z :=
  C.equiv.eq_symm_apply.trans sub_eq_iff_eq_add'

lemma fixed (z) : C.solution z = C.feedback (C.solution z) + C.input z :=
  C.eq_solution.mp rfl

lemma rep_solution (hz : Reps f z) : Reps (g.sol β B f) (C.solution z) := by
  obtain ⟨y, hy, he⟩ := C.solve (C.rep_input hz)
  rwa [← C.eq_solution.mpr he]

lemma cost {a : ℝ} (hz : ∀ i, L a (z i)) (i) :
    L (a-S.m) (C.solution z i) :=
  C.bound (C.input_cost hz) (C.fixed z) i

/-! ### Closure, inverse identities -/

-- Spectral constraints preserved by D are preserved under solution.

lemma spec {P : (ℋ (Z 4)) → Prop}
    (step : ∀ y, (∀ i, Fq P (y i)) → ∀ i, Fq P (C.D y i))
    (hz : ∀ i, Fq P (z i)) (i) : Fq P (C.solution z i) := by
  apply Fq.close
  intro a
  obtain ⟨w, hw, err⟩ := C.approx (C.fixed z) (fun w => ∀ i, Fq P (w i)) (fun _ => Fq.zero)
    (by
      intro w hw j
      rw [Pi.add_apply, feedback_apply, input_apply]
      have hp (j) : Fq P (C.cut w j) := (hw j).proj _
      exact (((hp j).sub ((step _ hp j).smul _)).proj _).add (((hz j).proj _).smul _))
    a
  exact ⟨w i, hw i, err i⟩

lemma band (hz : ∀ i, Q.Band S (z i)) : ∀ i, Q.Band S (C.solution z i) :=
  C.spec (fun _ => C.band_D) hz

-- For fields in the band the projections are redundant.

private lemma cut_eq (hy : ∀ i, Q.Band S (y i)) : C.cut y = y :=
  funext fun i => proj_eq_iff.mpr (boxed C.fits (hy i))

lemma unproject (hy : ∀ i, Q.Band S (y i)) (hz : ∀ i, Q.Band S (z i)) :
    C.feedback y + C.input z = y + (omega S)⁻¹ • (z - C.D y) := by
  change C.cut (C.cut y - (omega S)⁻¹ • C.D (C.cut y)) + (omega S)⁻¹ • C.cut z = _
  rw [C.cut_eq hy, C.cut_eq hz, C.cut_eq, smul_sub, sub_add_eq_add_sub, add_sub_assoc]
  exact fun i => (hy i).sub ((C.band_D hy i).smul _)

private lemma inverse (hy : ∀ i, Q.Band S (y i)) (hz : ∀ i, Q.Band S (z i)) :
    y = C.solution z ↔ z = C.D y := by
  rw [eq_solution, C.unproject hy hz, left_eq_add, smul_eq_zero,
    or_iff_right (inv_ne_zero (omega_mag S).lo.ne_zero), sub_eq_zero]

lemma right_inv (hz : ∀ i, Q.Band S (z i)) : C.D (C.solution z) = z :=
  ((C.inverse (C.band hz) hz).mp rfl).symm

lemma left_inv (hy : ∀ i, Q.Band S (y i)) : C.solution (C.D y) = y :=
  ((C.inverse hy (C.band_D hy)).mpr rfl).symm

end Ctx

/-! Scalar special case (zero potential). -/

private lemma cx_zero : cx (0 : X 4 → ℝ) = 0 :=
  funext fun _ => Complex.ofReal_zero

lemma potential_zero (S : Strip) : Gal.Potential (n := 1) S 0 where
  mult i j := by
    apply (Strip.In.zero (S := S) (t := 0)).congr
    evt []; exact cx_zero.symm
  sup i j x := by
    simpa [cx] using S.K.const_bd (0 : ℂ)

lemma op_zero (β : Drift) (f : Arr 1) : Gal.op β 0 f = fun i => transport β (f i) := by
  funext i
  simp [Gal.op, cx_zero]

lemma Ctx.D_scalar (C : Ctx (n := 1) S g b β 0) (y) (i) :
    C.D y i = dr C.vel (y i) :=
  (C.rep_D (f := fun i => (y i).rep) (fun i => (y i).r) i).eq
    (((y i).r.dr C.rv).congr (by evt []; rw [op_zero]))

end Long

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Rad
