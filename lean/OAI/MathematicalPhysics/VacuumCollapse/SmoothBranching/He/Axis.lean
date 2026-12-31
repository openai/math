module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Scale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.CoreWave
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He.Damp.DampDesign
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Evolution.ManODEEvolution
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Escape functions for timelike concentrations

Also, convergence of bicharacteristics through such concentrations:
see the last part of the file (`lite`).

A real-variable lemma for the laser wave estimates (He). Work in phase
spacetime (t, x, ξ) with a transport field X=(1, v, F). Near possible
concentration on the axis x=z(t), require that rays cross it transversely:

  ξ · (v−z') < 0  (appreciably),
  r |F| = o(1)     for r=|x−z|+1/K.

F may itself be unbounded. For errors e with `r e` power-small, we find a
local minorant: `Xw ≤ −e`, with w very small. In detail, for

  u = (ξ / |ξ|) · (x−z),
  w = arsinh(K u) / L,

one has Xu strictly negative, hence Xw ≤ −c/(L r). L beats log(K)
but is sub-power, just as needed. This choice avoids angular partitions.
Also glue local minorants on a torus. All homogeneous of degree 0; test
the flux inequality on a fixed frequency compactum away from zero.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He.Axis

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open SmoothBranching.Extensions Ultra.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith Ultra.Grow

section

open _root_.Set _root_.Filter Ultra PDE Stab.Laser
open scoped Topology _root_.ContDiff
open scoped FastInstances FastInstances.Normed

@[expose] public section

abbrev Q := ℝ × V 3 × V 3

def base (q : Q) : V 4 := tx q.1 q.2.1

def dil (l : ℝ) (q : Q) : Q := (q.1, q.2.1, l • q.2.2)

def transQ (n : Freq) (q : Q) : Q := (q.1, q.2.1 + latt n, q.2.2)

abbrev Field := Q → V 3 × V 3

/-- Derivative along (1, v, F). -/
def flux (X : Field) (w : Q → ℝ) (q : Q) : ℝ :=
  fderiv ℝ w q (1, X q)

structure Global (k : ℕ) (w : Q → ℝ) : Prop where
  cd {q : Q} : q.2.2 ≠ 0 → ContDiffAt ℝ k w q
  hom (q : Q) {l} : 0 < l → w (dil l q) = w q
  per (n q) : w (transQ n q) = w q

/-- The symbol has infinitesimal values around any finite nonzero frequency,
with k derivatives polynomially bounded. No symbol class is needed here. -/
structure Tiny (s : Scale) (k : ℕ) (w : Hy (Q → ℝ)) : Prop where
  glob : Ev (Global k w)
  near : ∀ {q : Hy Q} {q₀ : Q}, q₀.2.2 ≠ 0 → Near (𝓝 q₀) q →
    JetAt s.poly k 1 w q ∧ w q ≺ 1

def r (K : ℝ) (z : ℝ → V 3) (q : Q) : ℝ :=
  K⁻¹ + ‖q.2.1 - z q.1‖

variable (s : Scale) (X : Hy Field) (e : Hy (Q → ℝ)) (D : Hy (Set Q))

structure AxisTest (z : ℝ → V 3) (q : Hy Q) : Prop where
  cross : ∃ c : ℝ, c < 0 ∧ Ev (dir q.2.2 ⬝ᵥ ((X q).1 - deriv z q.1) ≤ c)
  force : r s.K z q * ‖(X q).2‖ ≺ 1
  pay : r s.K z q * e q ≺[s.sub] 1

/-- Sufficient conditions at p for a local flux minorant. Regular:
cost already infinitesimal on an ordinary neighborhood; or Axis:
transversality and power gain on the halo. -/
def LocalTest (p : V 4) : Prop :=
  (∃ U ∈ 𝓝 p, ∀ q : Hy Q, Ev (base q ∈ U) → Ev (q ∈ D) → e q ≺ 1) ∨
  ∃ z : ℝ → V 3, ContDiffAt ℝ ∞ z (p 0) ∧
    ∀ q : Hy Q, Near (𝓝 p) (base q) → Ev (q ∈ D) →
      AxisTest s X e z q

/-- The frequencies in D stay near standard, nonzero frequencies. -/
def Freqs : Prop :=
  ∀ q : Hy Q, Ev (q ∈ D) → ∃ ξ : V 3, ξ ≠ 0 ∧ Near (𝓝 ξ) q.2.2

end

variable {s : Scale} {X : Hy Field} {e : Hy (Q → ℝ)} {D : Hy (Set Q)}
variable {k : ℕ} {p : V 4}

/-! ### Applying arsinh at polynomial arguments -/

private lemma log_tiny {u : Hy ℝ} (hu : u ≐[s.poly] 1) (hp : Ev (0 < u)) :
    Real.log u ≺ s.L := by
  obtain ⟨a, ha⟩ := s.poly_iff.mp hu.1
  obtain ⟨b, hb⟩ := s.poly_iff.mp hu.2
  have e : Ev (- (b * Real.log s.K) ≤ Real.log u ∧ Real.log u ≤ a * Real.log s.K) := by
    filter_upwards [hp, ha, hb, s.K_pos] with i p h g k
    rw [abs_of_pos p, abs_one, mul_one] at h
    rw [abs_of_pos p, abs_one] at g
    rw [← Real.log_pow, ← Real.log_pow]
    constructor
    · rw [neg_le_iff_add_nonneg', ← Real.log_mul (by positivity) p.ne']
      exact Real.log_nonneg g
    · exact Real.log_le_log p h
  have l : Real.log s.K ≺ s.L := by ugrow [s.log_slim, s.L_slim]
  ugrow [e, l]

private lemma same_radical {u : Hy ℝ} (hu : u ≲[s.poly] 1) :
    u + √(1 + u^2) ≐[s.poly] 1 := by
  have e : Ev ((√(1+u^2)-u)*(u+√(1+u^2)) = 1) := Ev.of_forall (by
    intro
    rarith [Real.sq_sqrt (show (0 : ℝ) ≤ 1 + u^2 by positivity)])
  ugrow [hu, e]

private lemma rad_pos' (x : ℝ) : 0 < x + √(1+x^2) :=
  (Real.exp_arsinh x) ▸ Real.exp_pos _

section

variable {q : Hy Q} {f : Hy (Q → ℝ)}

private abbrev J (s : Scale) (k : ℕ) (q : Hy Q) (f : Hy (Q → ℝ)) :=
  JetAt s.poly k 1 f q

private lemma jscalar (hf : J s k q f) {t : Hy ℝ} (ht : t ≲[s.poly] 1) :
    J s k q (fun x => t * f x) := by
  simpa only [smul_eq_mul, one_mul] using JetAt.const_smul hf ht

private lemma jnormed (hf : J s k q f) (hv : f q ≐[s.poly] 1)
    {g : ℝ → ℝ} (hg : ContDiffAt ℝ k g 1) :
    J s k q (fun x => g ((f q)⁻¹ * f x)) := by
  refine JetAt.comp_left (jscalar hf (by ugrow [hv])) (.of_near hg ?_) (.const _)
  exact (Near.const 1).congr (by
    have hn : Ev (f q ≠ 0) := by ugrow [hv]
    exact hn.mono fun h => (inv_mul_cancel₀ h).symm)

private lemma jsqrt (hf : J s k q f) (hv : f q ≐[s.poly] 1) (hp : Ev (0 < f q)) :
    J s k q (fun x => √(f x)) := by
  have hr : √(f q) ≲[s.poly] 1 := by ugrow [hv]
  refine JetAt.congr (jscalar (jnormed hf hv (Real.contDiffAt_sqrt one_ne_zero)) hr) ?_
  refine hp.mono fun h => .of_forall fun _ => ?_
  dsimp only
  rw [← Real.sqrt_mul h.le, mul_inv_cancel_left₀ h.ne']

private lemma jlog (hf : J s k q f) (hv : f q ≐[s.poly] 1) (hp : Ev (0 < f q)) :
    J s k q (fun x => Real.log (f x)) := by
  have hr : ‖Real.log (f q)‖ ≲[s.poly] 1 := by ugrow [log_tiny hv hp, s.L_poly]
  refine JetAt.congr ((JetAt.const hr).add (jnormed hf hv
    (Real.contDiffAt_log.mpr one_ne_zero))) ?_
  filter_upwards [hp, JetAt.cd hf] with i h hi
  filter_upwards [hi.continuousAt.eventually (lt_mem_nhds h)] with x (hx : 0 < f x)
  rw [← Real.log_mul h.ne' (mul_ne_zero (inv_ne_zero h.ne') hx.ne'),
    mul_inv_cancel_left₀ h.ne']

private lemma jarsinh (hf : J s k q f) :
    J s k q (fun x => Real.arsinh (f x)) ∧ Real.arsinh (f q) ≺ s.L := by
  have hu : f q ≲[s.poly] 1 := by ugrow [JetAt.val hf]
  have hr := same_radical hu
  have hp : Ev (0 < f q + √(1 + f q ^ 2)) := Ev.of_forall (rad_pos' _)
  have hg : J s k q (fun x => 1 + f x ^ 2) := by
    refine (JetAt.const (by ugrow [])).add ?_
    simpa only [sq, one_mul] using JetAt.mul hf hf (.const _)
  have hv : 1 + f q ^ 2 ≐[s.poly] 1 := by ugrow [hu]
  exact ⟨jlog (JetAt.add hf (jsqrt hg hv (by ugrow []))) hr hp, log_tiny hr hp⟩

end

/-! ### A periodic escape for one axis -/

public lemma cd_base {n : ℕ∞ω} : ContDiff ℝ n base :=
  (txCLE 3).contDiff.comp (contDiff_fst.prodMk contDiff_snd.fst)

public lemma base_trans (q : Q) (j : Freq) :
    base (transQ j q) = base q + latt4 j := tx_add_latt ..

private lemma displacement {z : ℝ → V 3} (h : ContDiffAt ℝ k z (p 0)) :
    ∃ ρ : V 4 → V 3, ContDiff ℝ k ρ ∧ PerOn univ ρ ∧
      ρ =ᶠ[𝓝 p] (fun y => sp y - z (y 0)) := by
  let f (y : V 4) := sp y - z (y 0)
  have b := (txCLE 3).symm.contDiff (n := k)
  have a : ContDiffAt ℝ k f p := b.snd.contDiffAt.sub (h.comp p b.fst.contDiffAt)
  obtain ⟨g, gp, gc, ga, ge⟩ := exists_contDiff_periodic_local_id4 (a.eventually (by simp))
  refine ⟨f ∘ g, ?_, gp.comp f, ge.mono fun _ e => congrArg f e⟩
  exact contDiff_iff_contDiffAt.mpr fun y =>
    (show ContDiffAt ℝ k f (g y) from ga y).comp y
      (gc.of_le (by exact_mod_cast le_top (a := (k : ℕ∞)))).contDiffAt

private abbrev dot : V 3 →L[ℝ] V 3 →L[ℝ] ℝ := dotProductB

private def u (ρ : V 4 → V 3) (q : Q) :=
  dot (dir q.2.2) (ρ (base q))

section

variable {ρ : V 4 → V 3}

private lemma cd_u (h : ContDiff ℝ k ρ) {q : Q} (hξ : q.2.2 ≠ 0) :
    ContDiffAt ℝ k (u ρ) q :=
  (dot.contDiff.contDiffAt.comp q
    ((contDiffAt_dir hξ).comp q (g := dir) contDiffAt_snd.snd)).clm_apply
      (h.comp cd_base).contDiffAt

private def escape (s : Scale) (ρ : V 4 → V 3) : Hy (Q → ℝ) :=
  fun q => s.L⁻¹ * Real.arsinh (s.K * u ρ q)

private lemma tiny_escape (h : ContDiff ℝ k ρ) (hp : PerOn univ ρ) :
    Tiny s k (escape s ρ) where
  glob := by
    refine Ev.of_forall ?_
    intro
    constructor
    · exact fun hξ => contDiffAt_const.mul (contDiffAt_const.mul (cd_u h hξ)).arsinh
    · intro q l hl
      simp only [escape, u, dil, dir_smul hl]
      rfl
    · intro n q
      simp only [escape, u, base_trans, hp.add_latt4 (by trivial)]
      rfl
  near hξ hq := by
    obtain ⟨j, l⟩ := jarsinh <| jscalar (JetAt.of_near (cd_u h hξ) hq) s.K_poly.1
    exact ⟨jscalar j (by ugrow [s.L_poly]), by unfold escape; ugrow [l]⟩

private lemma flux_u {q : Q} {z : ℝ → V 3} (X : Field)
    (hξ : q.2.2 ≠ 0) (hz : DifferentiableAt ℝ z q.1)
    (h : ρ =ᶠ[𝓝 (base q)] fun y => sp y - z (y 0)) :
    flux X (u ρ) q =
      dir q.2.2 ⬝ᵥ ((X q).1 - deriv z q.1) +
      dot (fderiv ℝ dir q.2.2 (X q).2) (q.2.1 - z q.1) := by
  have hg : u ρ =ᶠ[𝓝 q] fun x => dot (dir x.2.2) (x.2.1 - z x.1) := by
    filter_upwards [cd_base.continuous (n := 1) |>.continuousAt |>.eventually h] with x e
    rw [u, e, base, sp_tx, tx_zero]
  have hf := (dot.hasFDerivAt.comp q
    ((differentiableAt_dir hξ).hasFDerivAt.comp q (g := dir) hasFDerivAt_snd.snd)).clm_apply
      (hasFDerivAt_snd.fst.sub (hz.hasFDerivAt.comp q (g := z) hasFDerivAt_fst))
  unfold flux
  exact congrArg (fun L : Q →L[ℝ] ℝ => L (1, X q)) (hg.fderiv_eq.trans hf.fderiv)

private lemma flux_chain {q : Q} {f : Q → ℝ} (hf : DifferentiableAt ℝ f q)
    (X : Field) (L K : ℝ) :
    flux X (fun x => L⁻¹ * Real.arsinh (K * f x)) q =
      L⁻¹ * ((√(1 + (K * f q)^2))⁻¹ * (K * flux X f q)) :=
  congrArg (fun A : Q →L[ℝ] ℝ => A (1, X q))
    (((hf.hasFDerivAt.const_mul K).arsinh.const_mul L⁻¹).fderiv)

public lemma norm_bdd {F : Type*} [SeminormedAddCommGroup F]
    {x : Hy F} {x₀ : F} (h : Near (𝓝 x₀) x) : ‖x‖ ≲ 1 := by
  obtain ⟨_, _, hx⟩ := h.bounded
  ugrow [hx]

public lemma eval_bdd {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F]
    {L : Hy (E →L[ℝ] F)} (h : ‖L‖ ≲ 1) (x : Hy E) :
    ‖L x‖ ≲ ‖x‖ := by
  have e : Ev (‖L x‖ ≤ ‖L‖ * ‖x‖) := .of_forall (L.le_opNorm x)
  ugrow [e, h]

private lemma dot_bdd (x y : Hy (V 3)) :
    dot x y ≲ ‖x‖ * ‖y‖ := by
  have e : Ev (‖dot x y‖ ≤ ‖dot‖ * ‖x‖ * ‖y‖) := .of_forall (dot.le_opNorm₂ x y)
  ugrow [e]

variable {q : Hy Q} {z : ℝ → V 3}

private lemma u_bounds (test : AxisTest s X e z q)
    (fq : ∃ ξ, ξ ≠ 0 ∧ Near (𝓝 ξ) q.2.2)
    (hz : Ev (DifferentiableAt ℝ z q.1))
    (h : Ev (ρ =ᶠ[𝓝 (base q)] fun y => sp y - z (y 0))) :
    u ρ q ≲ r s.K z q ∧
    ∃ c : ℝ, c < 0 ∧ Ev (flux X (u ρ) q ≤ c) := by
  obtain ⟨ξ, hξ, hq⟩ := fq
  have d := contDiffAt_dir (k := 1) hξ
  have a := norm_bdd (hq.map_nhds d.continuousAt)
  have b := norm_bdd (hq.map_nhds (d.continuousAt_fderiv one_ne_zero))
  have c : ‖q.2.1 - z q.1‖ ≲ r s.K z q := by
    unfold r; ugrow [s.K_pos]
  constructor
  · have v : Ev (u ρ q = dot (dir q.2.2) (q.2.1 - z q.1)) := by
      filter_upwards [h] with i h
      rw [u, h.eq_of_nhds, base, sp_tx, tx_zero]
    ugrow [v, a, c, dot_bdd (dir q.2.2) (q.2.1 - z q.1)]
  · obtain ⟨l, hl, hl'⟩ := test.cross
    refine ⟨l/2, by rarith [hl], ?_⟩
    have t : dot (fderiv ℝ dir q.2.2 (X q).2) (q.2.1 - z q.1) ≺ 1 := by
      ugrow [dot_bdd (fderiv ℝ dir q.2.2 (X q).2) (q.2.1-z q.1),
        eval_bdd b (X q).2, c, test.force]
    have t' : Ev (dot (fderiv ℝ dir q.2.2 (X q).2) (q.2.1 - z q.1) ≤ -l/2) := by
      ugrow [t, hl]
    filter_upwards [hq.ev_ne (.const 0) hξ, hz, h, t', hl'] with i n d h t' hl'
    rw [flux_u X n d h]
    rarith [t', hl']

private lemma payment (s : Scale) (r x v e : Hy ℝ)
    (hr : 1 ≲ s.K * r) (hx : x ≲ r)
    {c : ℝ} (hc : c < 0) (hv : Ev (v ≤ c))
    (he : r * e ≺[s.sub] 1) :
    Ev (s.L⁻¹ * ((√(1 + (s.K * x)^2))⁻¹ * (s.K * v)) ≤ -e) := by
  have d : √(1 + (s.K * x)^2) ≲ s.K * r := by ugrow [hr, hx]
  ugrow [hc, hv, d, s.K_pos, s.L_pos, s.L_sub, he]

end

public lemma uniform_tiny {E : Type*} [Nonempty E] (D : Hy (Set E))
    (f : Hy (E → ℝ)) (h : ∀ x : Hy E, Ev (x ∈ D) → f x ≺ 1) :
    ∃ δ : Hy ℝ, δ ≺ 1 ∧ Ev (∀ x ∈ D, f x ≤ δ) := by
  obtain ⟨δ, hd, -, ht⟩ := Budget.base.uniform_little (fun x => x ∈ D) f (fun _ => 1)
    (fun x hx => by ugrow [h x hx])
  refine ⟨δ, by ugrow [hd], ht.mono fun a x hx => (le_abs_self _).trans ?_⟩
  simpa only [abs_one, mul_one] using a x hx

private def slope (m : ℝ) (q : Q) := -m * q.1

private lemma slope_tiny {m : Hy ℝ} (h : m ≺ 1) : Tiny s k (slope m) where
  glob := .of_forall ⟨fun _ => contDiffAt_const.mul contDiffAt_fst,
    fun _ _ _ => rfl, fun _ _ => rfl⟩
  near _ hn := by
    unfold slope
    exact ⟨jscalar (JetAt.of_near contDiffAt_fst hn) (by ugrow [h]),
      by ugrow [h, norm_bdd hn.fst]⟩

private lemma slope_flux (X : Field) (m : ℝ) (q : Q) : flux X (slope m) q = -m := by
  unfold flux slope
  rw [(hasFDerivAt_fst.const_mul (-m)).fderiv]
  exact mul_one _

/-- Local minorant. The conclusion holds even on a standard neighborhood. -/
public theorem LocalTest.escape (h : LocalTest s X e D p) (hk : k ≠ 0)
    (hf : Freqs D) :
    ∃ w : Hy (Q → ℝ), Tiny s k w ∧ ∃ U ∈ 𝓝 p,
      Ev (∀ q ∈ D, base q ∈ U → flux X w q ≤ -e q) := by
  rcases h with ⟨U, hU, he⟩ | ⟨z, hz, test⟩
  · obtain ⟨m, hm, h⟩ := uniform_tiny {q | base q ∈ U ∧ q ∈ D} e
      (fun q hq => he q (hq.mono fun h => h.1) (hq.mono fun h => h.2))
    refine ⟨slope m, slope_tiny hm, U, hU, h.mono fun a q hq d => ?_⟩
    rw [slope_flux]
    exact neg_le_neg (a q ⟨d, hq⟩)
  · have hk' : (k : ℕ∞ω) ≠ 0 := by exact_mod_cast hk
    have zc := hz.of_le (m := k) (by exact_mod_cast le_top (a := (k : ℕ∞)))
    obtain ⟨ρ, hc, hp, hr⟩ := displacement zc
    refine ⟨Axis.escape s ρ, tiny_escape hc hp, ?_⟩
    have halo (q : Hy Q) (hq : Near (𝓝 p) (base q)) (d : Ev (q ∈ D)) :
        Ev (flux X (Axis.escape s ρ) q ≤ -e q) := by
      have ht : Near (𝓝 (p 0)) q.1 := hq.map_nhds (continuous_apply 0).continuousAt
      have hd : Ev (ContDiffAt ℝ k z q.1) := ht.mem (zc.eventually (by simp))
      have test' := test q hq d
      obtain ⟨hx, c, hc', hv⟩ := u_bounds test' (hf q d)
        (hd.mono fun h => h.differentiableAt hk') (hq.mem hr.eventuallyEq_nhds)
      have hr' : 1 ≲ s.K * r s.K z q := by unfold r; ugrow [s.K_pos]
      obtain ⟨ξ, hn, hv'⟩ := hf q d
      filter_upwards [payment _ _ _ _ _ hr' hx hc' hv test'.pay,
        hv'.ev_ne (.const 0) hn] with i a b
      unfold Axis.escape
      rw [flux_chain ((cd_u hc b).differentiableAt hk')]
      exact a
    obtain ⟨U, hU, ht⟩ := exists_set_of_near (l := 𝓝 p) (fun x =>
        ∀ q ∈ D, x = base q → flux X (Axis.escape s ρ) q ≤ -e q)
      (fun x hx => ev_forall.mpr fun q => ev_imp.mpr fun d =>
        ev_imp.mpr fun g => halo q (hx.congr g) d)
    exact ⟨U, hU, ht.mono fun a q d hq => a _ hq q d rfl⟩

/-! ### Gluing on a torus -/

private lemma transQ_eq (n : Freq) (q : Q) :
    transQ n q = (0, latt n, 0) + q := by
  exact Prod.ext (zero_add _).symm (Prod.ext (add_comm ..) (zero_add _).symm)

public lemma near_q {q : Hy Q} {p : V 4} {ξ : V 3}
    (hp : Near (𝓝 p) (base q)) (hξ : Near (𝓝 ξ) q.2.2) :
    Near (𝓝 (p 0, sp p, ξ)) q := by
  have h := hp.map_nhds (txCLE 3).symm.continuous.continuousAt
  have h' : Near (𝓝 (p 0, sp p)) (q.1, q.2.1) := h.congr
    (.of_forall ((txCLE 3).symm_apply_apply (q.1, q.2.1)))
  exact h'.fst.prodMk (h'.snd.prodMk hξ)

variable {I : Set ℝ} {w : Hy (Q → ℝ)}

private lemma into_reps {q : Q} (h : q.1 ∈ I) :
    ∃ n : Freq, base (transQ n q) ∈ slabReps I := by
  obtain ⟨n, hn⟩ := exists_reduce4 (base q)
  refine ⟨n, ?_⟩
  rw [base_trans, ← hn]
  exact reduce4_mem_slabReps h

public lemma Tiny.at_any (h : Tiny s k w) {q : Hy Q} (hi : IsCompact I)
    (hq : Ev (q.1 ∈ I)) (hf : ∃ ξ, ξ ≠ 0 ∧ Near (𝓝 ξ) q.2.2) :
    JetAt s.poly k 1 w q ∧ w q ≺ 1 := by
  obtain ⟨n, hn⟩ := ev_exists.mp (hq.mono into_reps)
  obtain ⟨p, -, hp⟩ := (isCompact_slabReps hi).exists_near hn
  obtain ⟨ξ, hξ, hqξ⟩ := hf
  obtain ⟨j, l⟩ := h.near (q := transQ n q) hξ (near_q hp hqξ)
  have per : Ev (∀ y, w (transQ n y) = w y) := h.glob.mono fun a => a.per n
  have eq : Ev (w (transQ n q) = w q) := per.mono fun a => a q
  refine ⟨?_, by ugrow [l, eq]⟩
  have j' := j.congr_point (.of_forall (transQ_eq ..))
  refine (JetAt.comp_add_left _ j').congr (per.mono fun a => .of_forall fun y => ?_)
  simpa only [transQ_eq] using (a y).symm

private lemma Tiny.add {v : Hy (Q → ℝ)} (h : Tiny s k w) (g : Tiny s k v) :
    Tiny s k (w + v) where
  glob := by
    filter_upwards [h.glob, g.glob] with i a b
    exact ⟨fun n => (a.cd n).add (b.cd n),
      fun q _ hl => congrArg₂ (· + ·) (a.hom q hl) (b.hom q hl),
      fun n q => congrArg₂ (· + ·) (a.per n q) (b.per n q)⟩
  near hn hq := by
    obtain ⟨a, b⟩ := h.near hn hq
    obtain ⟨c, d⟩ := g.near hn hq
    simp only [Pi.add_apply]
    exact ⟨a.add c, by ugrow [b, d]⟩

private lemma Tiny.cut {g : V 4 → ℝ} (gc : ContDiff ℝ k g) (gp : PerOn univ g)
    (h : Tiny s k w) :
    Tiny s k ((g ∘ base) * w) where
  glob := by
    filter_upwards [h.glob] with i a
    have cg := gc.comp cd_base
    refine ⟨fun n => cg.contDiffAt.mul (a.cd n), ?_, ?_⟩
    · intro q l hl
      rw [Pi.mul_apply, Pi.mul_apply, a.hom q hl]
      rfl
    · intro n q
      simp only [Pi.mul_apply, a.per, Function.comp_apply, base_trans, gp.add_latt4 (by trivial)]
  near {q} _ hn hq := by
    obtain ⟨a, b⟩ := h.near hn hq
    have cg := gc.comp cd_base
    have c := JetAt.of_near (b := s.poly) cg.contDiffAt hq
    have d : ‖(g ∘ base) q‖ ≲ 1 := norm_bdd (hq.map_nhds cg.continuous.continuousAt)
    simp only [Pi.mul_apply]
    have e := c.mul a (.const _)
    simp only [one_mul] at e
    exact ⟨e, by ugrow [b, d]⟩

private lemma flux_add (X : Field) {w v : Q → ℝ} {q : Q}
    (a : DifferentiableAt ℝ w q) (b : DifferentiableAt ℝ v q) :
    flux X (w+v) q = flux X w q + flux X v q := by
  unfold flux
  rw [fderiv_add a b]
  rfl

private lemma flux_mul (X : Field) {w v : Q → ℝ} {q : Q}
    (a : DifferentiableAt ℝ w q) (b : DifferentiableAt ℝ v q) :
    flux X (w*v) q = w q * flux X v q + v q * flux X w q := by
  unfold flux
  rw [fderiv_mul a b]
  rfl

private lemma flux_trans {X : Field} {w : Q → ℝ} {n : Freq} {q : Q}
    (hw : ∀ y, w (transQ n y) = w y) (hx : X (transQ n q) = X q) :
    flux X w (transQ n q) = flux X w q := by
  unfold flux
  simp only [transQ_eq] at hw
  rw [hx, transQ_eq, ← fderiv_comp_add_left,
    show (fun y => w ((0, latt n, 0) + y)) = w from funext hw]

@[expose] public section

structure PeriodicData (X : Field) (e : Q → ℝ) (D : Set Q) : Prop where
  dom {q} : q ∈ D → ∀ n, transQ n q ∈ D
  field {q} : q ∈ D → ∀ n, X (transQ n q) = X q
  cost {q} : q ∈ D → ∀ n, e (transQ n q) = e q
  nn {q} : q ∈ D → 0 ≤ e q

structure Test (s : Scale) (I : Set ℝ) (X : Hy Field) (e : Hy (Q → ℝ))
    (D : Hy (Set Q)) : Prop where
  compact : IsCompact I
  periodic : Ev (PeriodicData X e D)
  time : Ev (∀ q ∈ D, q.1 ∈ I)
  freq : Freqs D
  vel : ∀ {q : Hy Q}, Ev (q ∈ D) → Ev (base q ∈ slabReps I) → ‖(X q).1‖ ≲ 1
  test {p : V 4} : p ∈ slabReps I → LocalTest s X e D p

end

private lemma Freqs.nz (h : Freqs D) : Ev (∀ q ∈ D, q.2.2 ≠ 0) := by
  refine ev_forall.mpr fun q => ev_imp.mpr fun d => ?_
  obtain ⟨ξ, hξ, hn⟩ := h q d
  exact hn.ev_ne (.const _) hξ

/-- w pays on S and is monotone elsewhere (among representatives). -/
private def Works (I : Set ℝ) (S : Set (V 4)) (X : Field) (e : Q → ℝ)
    (D : Set Q) (w : Q → ℝ) : Prop :=
  ∀ q ∈ D, base q ∈ slabReps I →
    flux X w q ≤ 0 ∧ (base q ∈ S → flux X w q ≤ -e q)

private def Solved (s : Scale) (k : ℕ) (I : Set ℝ)
    (X : Hy Field) (e : Hy (Q → ℝ)) (D : Hy (Set Q)) (S : Set (V 4)) : Prop :=
  ∃ w : Hy (Q → ℝ), Tiny s k w ∧ Ev (Works I S X e D w)

private lemma Global.diff {w : Q → ℝ} (h : Global k w) (hk : k ≠ 0) {q : Q}
    (hn : q.2.2 ≠ 0) : DifferentiableAt ℝ w q :=
  (h.cd hn).differentiableAt (by exact_mod_cast hk)

private lemma Solved.empty : Solved s k I X e D ∅ := by
  refine ⟨slope 0, slope_tiny (by ugrow []), Ev.of_forall ?_⟩
  intro i q d r
  rw [slope_flux, neg_zero]
  exact ⟨le_rfl, fun h => False.elim h⟩

private lemma Solved.mono {S T} (h : Solved s k I X e D T) (st : S ⊆ T) :
    Solved s k I X e D S :=
  h.imp fun _ hw => ⟨hw.1, hw.2.mono fun h q d r =>
    ⟨(h q d r).1, fun s => (h q d r).2 (st s)⟩⟩

private lemma Solved.union {S T} (hk : k ≠ 0) (hf : Freqs D)
    (h : Solved s k I X e D S) (g : Solved s k I X e D T) :
    Solved s k I X e D (S ∪ T) := by
  obtain ⟨w, hw, h⟩ := h
  obtain ⟨v, hv, g⟩ := g
  refine ⟨w + v, hw.add hv, ?_⟩
  filter_upwards [hw.glob, hv.glob, h, g, hf.nz] with i a b f g n q d r
  rw [flux_add _ (a.diff hk (n q d)) (b.diff hk (n q d))]
  obtain ⟨f, f'⟩ := f q d r
  obtain ⟨g, g'⟩ := g q d r
  refine ⟨add_nonpos f g, ?_⟩
  rintro (s|t)
  · exact (add_le_of_nonpos_right g).trans (f' s)
  · exact (add_le_of_nonpos_left f).trans (g' t)

private lemma cutoff {U : Set (V 4)} (h : U ∈ 𝓝 p) (k : ℕ) :
    ∃ g : V 4 → ℝ, ContDiff ℝ k g ∧ PerOn univ g ∧ {x | g x = 1} ∈ 𝓝 p ∧
      (∀ x, 0 ≤ g x) ∧ ∀ x, g x ≠ 0 → x ∈ copies4 U := by
  obtain ⟨V, v, o, m⟩ := mem_nhds_iff.mp h
  have o' : IsOpen (copies4 V) := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro x ⟨n, hx⟩
    exact mem_of_superset
      ((continuousAt_id.add continuousAt_const) (o.mem_nhds hx)) (fun _ hy => ⟨n, hy⟩)
  have f : IsPeriodicSet4 (copies4 V)ᶜ := fun x n => (isPeriodicSet4_copies4 V x n).not
  obtain ⟨g, gp, gc, gb, g1, g0⟩ :=
    exists_contDiff_cutoff4_of_isCompact (s := {p}) isCompact_singleton f o'.isClosed_compl
      (disjoint_compl_right_iff_subset.mpr (singleton_subset_iff.mpr (subset_copies4 V m)))
  refine ⟨g, gc.of_le (by exact_mod_cast le_top (a := (k : ℕ∞))), gp,
    nhds_le_nhdsSet (mem_singleton p) g1, fun x => (gb x).1, fun x hx => ?_⟩
  have mx : x ∈ copies4 V := by
    by_contra hn
    exact hx ((g0.filter_mono (nhds_le_nhdsSet (show x ∈ (copies4 V)ᶜ from hn))).self_of_nhds)
  obtain ⟨n, hn⟩ := mx
  exact ⟨n, v hn⟩

private lemma base_flux (X : Field) {g : V 4 → ℝ} {q : Q} (h : DifferentiableAt ℝ g (base q)) :
    flux X (g ∘ base) q = fderiv ℝ g (base q) (txCLE 3 (1, (X q).1)) :=
  let d := (txCLE 3).hasFDerivAt.comp q (hasFDerivAt_fst.prodMk hasFDerivAt_snd.fst)
  congrArg (fun A : Q →L[ℝ] ℝ => A (1, X q)) (h.hasFDerivAt.comp q (f := base) d).fderiv

private lemma Test.cut_error (test : Test s I X e D) (hw : Tiny s k w)
    {g : V 4 → ℝ} (gc : ContDiff ℝ k g) (hk : (k : ℕ∞ω) ≠ 0) :
    ∃ δ : Hy ℝ, δ ≺ 1 ∧ Ev (∀ q, q ∈ D ∧ base q ∈ slabReps I →
      w q * flux X (g ∘ base) q ≤ δ) := by
  refine uniform_tiny {q | q ∈ D ∧ base q ∈ slabReps I}
    (fun q => w q * flux X (g ∘ base) q) ?_
  intro q hq
  have d : Ev (q ∈ D) := hq.mono fun h => h.1
  have r : Ev (base q ∈ slabReps I) := hq.mono fun h => h.2
  obtain ⟨p, -, hp⟩ := (isCompact_slabReps test.compact).exists_near r
  obtain ⟨ξ, hξ, hn⟩ := test.freq q d
  have a := hp.map_nhds (gc.contDiffAt.continuousAt_fderiv hk)
  have v : ∃ u, Near (𝓝 u) (X q).1 := by
    obtain ⟨C, -, hc⟩ := test.vel d r
    exact exists_near_of_norm_le (hc.mono fun h => by simpa using h)
  obtain ⟨u, hu⟩ := v
  have b := ((Near.const 1).prodMk hu).map_nhds (txCLE 3).continuous.continuousAt
  have n : Near (𝓝 (fderiv ℝ g p (txCLE 3 (1, u)))) (flux X (g ∘ base) q) :=
    (a.clm_apply b).congr (.of_forall (base_flux X (gc.contDiffAt.differentiableAt hk)).symm)
  ugrow [norm_bdd n, (hw.near hξ (near_q hp hn)).2]

private lemma Test.patch (test : Test s I X e D) (hk : k ≠ 0) (hp : p ∈ slabReps I) :
    ∃ S ∈ 𝓝 p, Solved s k I X e D S := by
  obtain ⟨w, hw, U, hU, hh⟩ := (test.test hp).escape hk test.freq
  obtain ⟨g, gc, gp, g1, nn, supp⟩ := cutoff hU k
  have hk' : (k : ℕ∞ω) ≠ 0 := by exact_mod_cast hk
  obtain ⟨δ, hδ, he⟩ := test.cut_error hw gc hk'
  have ct := hw.cut gc gp
  have sl := slope_tiny (s := s) (k := k) hδ
  refine ⟨_, g1, _, ct.add sl, ?_⟩
  filter_upwards [test.periodic, test.freq.nz, hw.glob, hh, sl.glob, he]
    with i hper hn hw hh sl he q d r
  have dw := hw.diff hk (hn q d)
  have dg := (gc.comp cd_base).differentiable hk' q
  rw [flux_add _ (dg.mul dw) (sl.diff hk (hn q d)), slope_flux, flux_mul _ dg dw,
    Function.comp_apply]
  have ls : g (base q) * flux X w q ≤ g (base q) * -e q := by
    by_cases h : g (base q) = 0
    · rw [h, zero_mul, zero_mul]
    obtain ⟨n, hn⟩ := supp _ h
    have t := hh (transQ n q) (hper.dom d n) (by rw [base_trans]; exact hn)
    rw [flux_trans (hw.per n) (hper.field d n), hper.cost d n] at t
    exact mul_le_mul_of_nonneg_left t (nn _)
  constructor
  · have a := mul_nonneg (nn (base q)) (hper.nn d)
    rarith [ls, a, he q ⟨d, r⟩]
  · intro (h : g (base q) = 1)
    rarith [ls, h * (e q), he q ⟨d, r⟩]

/-- Global minorant, by summing local ones. Periodicity transports the
local bound to the cutoff support. Differentiating cutoffs incurs
only infinitesimal errors, since cutoffs are independent of frequency
and spatial velocity is bounded. Absorb by tiny linear time functions. -/
public theorem Test.escape (test : Test s I X e D) (hk : k ≠ 0) :
    ∃ w : Hy (Q → ℝ), Tiny s k w ∧ Ev (∀ q ∈ D, flux X w q ≤ -e q) := by
  have sol : Solved s k I X e D (slabReps I) :=
    (isCompact_slabReps test.compact).induction_on Solved.empty
      (fun _ _ st h => h.mono st)
      (fun _ _ a => Solved.union hk test.freq a)
      (fun _ hp => (test.patch hk hp).imp fun _ h => ⟨nhdsWithin_le_nhds h.1, h.2⟩)
  obtain ⟨w, hw, h⟩ := sol
  refine ⟨w, hw, ?_⟩
  filter_upwards [test.periodic, test.time, hw.glob, h] with i hper ht hw h q d
  obtain ⟨n, hn⟩ := into_reps (ht q d)
  have a := (h (transQ n q) (hper.dom d n) hn).2 hn
  rwa [flux_trans (hw.per n) (hper.field d n), hper.cost d n] at a

/-! ## Preparing wave applications -/

open scoped _root_.Matrix Matrix.Norms.Elementwise FastInstances.Elementwise

sb_fix_matrix

open Damp

@[expose] public section

abbrev A := Mat 4 4

def Strict (a : A) : Prop := ∀ ξ : V 3, ξ ≠ 0 → 0 < disc a ξ

/-- Wave Hamiltonian as a function of dual metric and spatial covector. -/
def branch (y : A × V 3) : ℝ := -(shift y.1 ⬝ᵥ y.2) - √(disc y.1 y.2)

def velocity (y : A × V 3) : V 3 :=
  fun i => fderiv ℝ branch y (0, Pi.single i 1)

def force (y : A × V 3) (da : Fin 4 → A) : V 3 :=
  fun i => -fderiv ℝ branch y (da i.succ, 0)

def field (a : V 4 → A) : Field := fun q =>
  (velocity (a (base q), q.2.2), force (a (base q), q.2.2) (grad a (base q)))

end

variable {n : ℕ∞ω}

public lemma cd_shift : ContDiff ℝ n shift :=
  contDiff_pi.mpr fun i => contDiff_id.matrix_elem 0 i.succ

private lemma cd_linear : ContDiff ℝ n (fun y : A × V 3 => shift y.1 ⬝ᵥ y.2) :=
  isBoundedBilinearMap_dotProduct.contDiff_comp (cd_shift.comp contDiff_fst) contDiff_snd

public lemma cd_disc : ContDiff ℝ n (fun y : A × V 3 => disc y.1 y.2) := by
  have c : ContDiff ℝ n (fun y : A × V 3 => y.1.submatrix Fin.succ Fin.succ) :=
    contDiff_matrix.mpr fun i j => contDiff_fst.matrix_elem i.succ j.succ
  exact (cd_linear.pow 2).add (isBoundedBilinearMap_dotProduct.contDiff_comp contDiff_snd
    (isBoundedBilinearMap_matrix_mulVec.contDiff_comp c contDiff_snd))

public lemma cd_branch {a : A} {ξ : V 3} (h : Strict a) (hx : ξ ≠ 0) :
    ContDiffAt ℝ n branch (a, ξ) :=
  cd_linear.contDiffAt.neg.sub (cd_disc.contDiffAt.sqrt (h ξ hx).ne')

public lemma disc_smul (a : A) (ξ : V 3) (t : ℝ) :
    disc a (t • ξ) = t ^ 2 * disc a ξ := by
  simp only [disc, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rarith

public lemma branch_smul (a : A) (ξ : V 3) {t : ℝ} (ht : 0 ≤ t) :
    branch (a, t • ξ) = t * branch (a, ξ) := by
  simp only [branch, disc_smul, dotProduct_smul, smul_eq_mul,
    Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]
  rarith

public lemma velocity_dot (a : A) (ξ v : V 3) :
    v ⬝ᵥ velocity (a, ξ) = fderiv ℝ branch (a, ξ) (0, v) := by
  have e : (0, v) = ∑ i, v i • ((0, Pi.single i 1) : A × V 3) := by
    apply Prod.ext
    · simp [Prod.fst_sum]
    · funext i; simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  rw [e, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; rfl

public lemma velocity_euler {a : A} {ξ : V 3} (h : Strict a) (hx : ξ ≠ 0) :
    ξ ⬝ᵥ velocity (a, ξ) = branch (a, ξ) := by
  rw [velocity_dot]
  have v : HasDerivAt (fun t : ℝ => (a, t • ξ)) (0, ξ) 1 := by
    simpa using ((hasDerivAt_const (1:ℝ) a).prodMk ((hasDerivAt_id' (1:ℝ)).smul_const ξ))
  have d := ((cd_branch h (by simpa : (1:ℝ) • ξ ≠ 0)).differentiableAt one_ne_zero
    ).hasFDerivAt.comp_hasDerivAt (1:ℝ) v
  simp only [one_smul] at d
  have d' := (hasDerivAt_id' (1:ℝ)).mul_const (branch (a, ξ))
  rw [one_mul] at d'
  refine d.unique (d'.congr_of_eventuallyEq ?_)
  filter_upwards [eventually_gt_nhds zero_lt_one] with _ t
  exact branch_smul _ _ t.le

public lemma velocity_cross {a : A} {ξ : V 3} (h : Strict a) (hx : ξ ≠ 0) :
    dir ξ ⬝ᵥ (velocity (a, ξ) + shift a) < 0 := by
  rw [dir, smul_dotProduct, smul_eq_mul, dotProduct_add, velocity_euler h hx,
    dotProduct_comm, branch]
  apply mul_neg_of_pos_of_neg (inv_pos.mpr (rad_pos_iff.mpr hx))
  dsimp only
  rarith [Real.sqrt_pos.mpr (h ξ hx)]

public lemma cd_velocity {a : A} {ξ : V 3} (h : Strict a) (hx : ξ ≠ 0) :
    ContDiffAt ℝ n velocity (a, ξ) :=
  contDiffAt_pi.mpr fun _ =>
    ((cd_branch h hx).fderiv_right le_rfl).clm_apply contDiffAt_const

private lemma vnorm {x : Hy (V 3)} {r : Hy ℝ} (h : ∀ i, x i ≲ r) :
    ‖x‖ ≲ r := by
  have e : Ev (‖x‖ ≤ |x 0| + |x 1| + |x 2|) := by
    apply Ev.of_forall
    intro
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    rw [Real.norm_eq_abs]
    fin_cases i
    · exact (le_add_of_nonneg_right (abs_nonneg _)).trans (le_add_of_nonneg_right (abs_nonneg _))
    · exact (le_add_of_nonneg_left (abs_nonneg _)).trans (le_add_of_nonneg_right (abs_nonneg _))
    · exact le_add_of_nonneg_left (by positivity)
  ugrow [e, h 0, h 1, h 2]

public lemma force_norm {a : A} {ξ : V 3} (h : Strict a) (hx : ξ ≠ 0)
    {y : Hy (A × V 3)} (hy : Near (𝓝 (a, ξ)) y) (da : Hy (Fin 4 → A)) :
    ‖force y da‖ ≲ ‖da‖ := by
  have b := norm_bdd (hy.map_nhds ((cd_branch h hx).continuousAt_fderiv one_ne_zero))
  apply vnorm
  intro i
  have e : Ev (‖(da i.succ, (0 : V 3))‖ ≤ ‖da‖) := by
    apply Ev.of_forall
    intro
    rw [Prod.norm_def]
    dsimp only
    rw [norm_zero]
    exact max_le (norm_le_pi_norm da _) (norm_nonneg _)
  unfold force
  ugrow [e, eval_bdd b (da i.succ, 0)]

/-! ### Checking the axis test -/

open Stab.Laser.ShockData

variable {a₀ : V 4 → A} {a : Hy (V 4 → A)} {z : ℝ → V 3}
variable {E : Type*} [SeminormedAddCommGroup E]
variable {Ω : Hy (Set (V 4))} {err : Hy (V 4 → E)}

@[expose] public def error (a₀ a : V 4 → A) (err : V 4 → E) (q : Q) : ℝ :=
  ‖a (base q) - a₀ (base q)‖ + ‖grad a (base q) - grad a₀ (base q)‖ + ‖err (base q)‖

private lemma slope_center (n : Normal a₀ p z) :
    deriv z (p 0) = -shift (a₀ p) := by
  rw [n.slope.self_of_nhds.deriv, n.center, tx_sp]
  rfl

private lemma slope_cross {q : Hy Q} {ξ : V 3} (h : Strict (a₀ p))
    (hξ : ξ ≠ 0) (n : Normal a₀ p z)
    (hp : Near (𝓝 p) (base q)) (hx : Near (𝓝 ξ) q.2.2)
    (ha : Near (𝓝 (a₀ p)) (a (base q))) :
    ∃ c : ℝ, c < 0 ∧ Ev (dir q.2.2 ⬝ᵥ ((field a q).1 - deriv z q.1) ≤ c) := by
  have hv := (ha.prodMk hx).map_nhds (cd_velocity (n := 1) h hξ).continuousAt
  have hd := hx.map_nhds (f := dir) (differentiableAt_dir hξ).continuousAt
  have ht : Near (𝓝 (p 0)) q.1 := hp.map_nhds (continuous_apply 0).continuousAt
  have hz : Near (𝓝 (deriv z (p 0))) (deriv z q.1) :=
    (ht.map_nhds (n.smooth.continuousAt_fderiv (by simp))).clm_apply (.const 1)
  have hw := (hd.map_nhds dot.continuous.continuousAt).clm_apply (hv.sub hz)
  rw [slope_center n, sub_neg_eq_add] at hw
  obtain ⟨c, hc, hneg⟩ := exists_between (velocity_cross h hξ)
  exact ⟨c, hneg, (hw.ev_lt (.const c) hc).mono le_of_lt⟩

public lemma shock_close (shock : At s Ω a₀ a err p)
    {x : Hy (V 4)} (hp : Near (𝓝 p) x) (xm : Ev (x ∈ Ω)) :
    ‖a x - a₀ x‖ ≺ 1 := by
  rcases shock with ⟨U, hu, reg⟩|⟨z, -, e⟩
  · exact (reg x (hp.mem hu) xm).1
  · ugrow [(e x hp xm).1]

public lemma shock_value (shock : At s Ω a₀ a err p) (hc : ContinuousAt a₀ p)
    {x : Hy (V 4)} (hp : Near (𝓝 p) x) (xm : Ev (x ∈ Ω)) :
    Near (𝓝 (a₀ p)) (a x) := by
  refine (hp.map_nhds hc).trans_dist ?_
  simpa only [dist_eq_norm_sub', near_zero_iff] using shock_close shock hp xm

private lemma r_tiny (n : Normal a₀ p z) {q : Hy Q} (hp : Near (𝓝 p) (base q)) :
    r s.K z q ≺ 1 := by
  have ht : Near (𝓝 (p 0)) q.1 := hp.map_nhds (continuous_apply 0).continuousAt
  have hz := ht.map_nhds n.smooth.continuousAt
  rw [n.center] at hz
  have hx : Near (𝓝 (sp p)) q.2.1 :=
    (hp.map_nhds (txCLE 3).symm.continuous.continuousAt).snd.congr (.of_forall (sp_tx q.1 q.2.1))
  have hd := near_nhds_iff.mp (hx.sub hz)
  simp only [sub_self, dist_zero_right] at hd
  unfold Axis.r
  ugrow [hd, s.K_sub]

public theorem shock_local (h : Strict (a₀ p)) (hc : ContDiffAt ℝ 1 a₀ p)
    (shock : At s Ω a₀ a err p)
    (hd : Ev (∀ q ∈ D, base q ∈ Ω)) (hf : Freqs D) :
    LocalTest s (field a) (error a₀ a err) D p := by
  have h' := shock
  rcases h' with ⟨U, hu, reg⟩|⟨z, n, node⟩
  · left
    refine ⟨U, hu, fun q hq qm => ?_⟩
    unfold error
    ugrow [reg (base q) hq ((hd.and qm).mono fun t => t.1 _ t.2)]
  · right
    refine ⟨z, n.smooth, fun q hp qm => ?_⟩
    have dom := (hd.and qm).mono fun t => t.1 _ t.2
    have ha := shock_value shock hc.continuousAt hp dom
    obtain ⟨ξ, hξ, hx⟩ := hf q qm
    have r0 := r_tiny (s := s) n hp
    have re (q : Q) (K : ℝ) : ShockData.r K z (base q) = Axis.r K z q := by
      rw [ShockData.r, base, sp_tx, tx_zero]
      rfl
    have node' := node _ hp dom
    simp only [re] at node'
    refine ⟨slope_cross h hξ n hp hx ha, ?_, ?_⟩
    · have gc := norm_bdd (hp.map_nhds (hc.grad (k := 0) (by simp)).continuousAt)
      have tri : Ev (‖grad a (base q)‖ ≤
          ‖grad a (base q) - grad a₀ (base q)‖ + ‖grad a₀ (base q)‖) :=
        .of_forall (norm_le_norm_sub_add ..)
      simp only [field]
      ugrow [force_norm h hξ (ha.prodMk hx) (grad a (base q)), gc, tri, node'.2.1, r0]
    · unfold error
      ugrow [node', r0]

/-- Spatial periodicity data on the time slab. -/
public structure SlabData (I : Set ℝ) (a₀ a : V 4 → A) (err : V 4 → E) : Prop where
  per {x} (h : x ∈ slab I) (j) :
    a₀ (x + latt4 j) = a₀ x ∧ a (x + latt4 j) = a x ∧
    grad a₀ (x + latt4 j) = grad a₀ x ∧ grad a (x + latt4 j) = grad a x ∧
    err (x + latt4 j) = err x

private lemma SlabData.periodic {a : V 4 → A} {err : V 4 → E} {H : Set (V 3)}
    (h : SlabData I a₀ a err) :
    PeriodicData (field a) (error a₀ a err) {q | q.1 ∈ I ∧ q.2.2 ∈ H} where
  dom h _ := h
  field {q} d j := by
    obtain ⟨-, b, -, c, -⟩ := h.per (x := base q) d.1 j
    rw [field, base_trans, b, c]; rfl
  cost {q} d j := by
    obtain ⟨a, b, c, d, e⟩ := h.per (x := base q) d.1 j
    rw [error, base_trans, a, b, c, d, e]; rfl
  nn _ := by unfold error; positivity

/-- Wave version on a torus. -/
public theorem torus (hk : k ≠ 0) (hi : IsCompact I) {H : Set (V 3)}
    (hc : IsCompact H) (hn : 0 ∉ H)
    (good : ∀ p ∈ slab I, Strict (a₀ p) ∧ ContDiffAt ℝ 1 a₀ p)
    (per : Ev (SlabData I a₀ a err))
    (shock : Shock s (slab I) a₀ a err) :
    (∀ x : Hy (V 4), Ev (x ∈ slab I) → ‖a x - a₀ x‖ ≺ 1) ∧
    ∃ w : Hy (Q → ℝ), Tiny s k w ∧ Ev (∀ q ∈ {q | q.1 ∈ I ∧ q.2.2 ∈ H},
      flux (field a) w q ≤ -error a₀ a err q) := by
  constructor
  · intro x hx
    have hr := hx.mono reduce4_mem_slabReps
    obtain ⟨p, -, hp⟩ := (isCompact_slabReps hi).exists_near hr
    have ht := shock_close (shock p) hp (hr.mono fun h => h.1)
    have he : Ev (‖a (reduce4 x) - a₀ (reduce4 x)‖ = ‖a x - a₀ x‖) := by
      filter_upwards [per, hx] with i g h
      obtain ⟨j, hj⟩ := exists_reduce4 x
      rw [hj, (g.per h j).1, (g.per h j).2.1]
    ugrow [ht, he]
  · have f : Freqs {q | q.1 ∈ I ∧ q.2.2 ∈ H} := by
      intro q d
      obtain ⟨ξ, hξ, hx⟩ := hc.exists_near (d.mono fun h => h.2)
      exact ⟨ξ, fun h => hn (h ▸ hξ), hx⟩
    refine Test.escape (I := I) ⟨hi, per.mono SlabData.periodic,
      .of_forall (fun _ h => h.1), f, ?_, ?_⟩ hk
    · intro q d r
      obtain ⟨p, g, hp⟩ := (isCompact_slabReps hi).exists_near r
      obtain ⟨ξ, hξ, hx⟩ := f q d
      obtain ⟨hs, hc⟩ := good p g.1
      have ha := shock_value (shock p) hc.continuousAt hp (r.mono fun h => h.1)
      exact norm_bdd ((ha.prodMk hx).map_nhds (cd_velocity (n := 1) hs hξ).continuousAt)
    · intro p hp
      exact shock_local (good p hp.1).1 (good p hp.1).2 (shock p)
        (.of_forall (fun _ h => h.1)) f

end

/-!
# Convergence of rays through timelike shocks

`He.Axis.lite`: C⁰ convergence of metrics plus `ShockData.At`
for normalized duals suffices for C⁰ convergence of full bicharacteristics,
despite possible gradient concentrations.

Work in short time boxes near a limiting phase point. The limiting vector
field is Lipschitz; the field error satisfies `‖X−X₀‖ ≤ −Xw` there by
the local escape function (w uniformly tiny). Compare any segment of an
actual ray against a smooth limiting ray y. Bootstrap distance ≤ ε.
Fencing with w gives strict improvement. Thus solutions remain trapped, prolong
and converge throughout the short interval. Iterate over limiting rays.
-/

open _root_.Set _root_.Filter Metric Ultra Bichar Stab.Laser
open scoped Topology _root_.ContDiff NNReal _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

/-! ## Identifying fields -/

@[expose] public def normDual (g : Mat 4 4) := (-g⁻¹ 0 0)⁻¹ • g⁻¹

variable {G : A} {p : V 3}

private lemma root {a : A} (h : a.IsSymm) (h0 : a 0 0 = -1) {b : ℝ}
    (null : bil a (tx (-b) p) (tx (-b) p) = 0)
    (neg : (a *ᵥ tx (-b) p) 0 < 0) :
    0 < Damp.disc a p ∧ branch (a, p) = b := by
  have t : (a *ᵥ tx (-b) p) 0 = b + Damp.shift a ⬝ᵥ p := by
    change a 0 ⬝ᵥ _ = _
    rw [dot_tx, h0, neg_mul_neg, one_mul]
    rfl
  have s : sp (a *ᵥ tx (-b) p) =
      (-b) • Damp.shift a + a.submatrix Fin.succ Fin.succ *ᵥ p := by
    funext i
    change a i.succ ⬝ᵥ _ = _
    rw [dot_tx, h.apply 0 i.succ, mul_comm (a 0 i.succ)]
    rfl
  rw [t] at neg
  rw [bil, dotProduct_comm, dot_tx, t, s, dotProduct_comm (_ + _), dotProduct_add,
    dotProduct_smul, smul_eq_mul, dotProduct_comm p (Damp.shift a)] at null
  have e : Damp.disc a p = (-(b + Damp.shift a ⬝ᵥ p)) ^ 2 := by
    unfold Damp.disc
    rarith [null]
  simp only [branch, e, Real.sqrt_sq (neg_nonneg.mpr neg.le)]
  exact ⟨sq_pos_of_pos (neg_pos.mpr neg), by rarith⟩

private lemma dual_root (h : Sliced G) (hp : p ≠ 0) :
    0 < Damp.disc (normDual G) p ∧ branch (normDual G, p) = ham G p := by
  have w := wav_spec h hp
  have r := neg_pos.mpr h.inv_neg
  refine root (h.isSymm.inv.smul _) ?_ ?_ ?_
  · change _ * G⁻¹ 0 0 = -1
    exact neg_eq_iff_eq_neg.mp (by rw [← mul_neg, inv_mul_cancel₀ r.ne'])
  · rw [bil, Matrix.smul_mulVec, dotProduct_smul]
    exact smul_eq_zero_of_right _ w.null
  · rw [Matrix.smul_mulVec]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr r) w.neg

public lemma dual_strict (h : Sliced G) : Strict (normDual G) :=
  fun _ hp => (dual_root h hp).1

public lemma branch_normDual (h : Sliced G) (hp : p ≠ 0) :
    branch (normDual G, p) = ham G p :=
  (dual_root h hp).2

public lemma cd_normDual {n : ℕ∞ω} (h : Sliced G) :
    ContDiffAt ℝ n normDual G :=
  let b := contDiffAt_id (n := n) |>.matrix_inv h.det_ne
  ((b.matrix_elem 0 0).neg.inv (neg_ne_zero.mpr h.inv_neg.ne)).smul b

public lemma velocity_normDual (h : Sliced G) (hp : p ≠ 0) :
    velocity (normDual G, p) = Bichar.vel G p := by
  have he : ham G =ᶠ[𝓝 p] branch ∘ (fun v => (normDual G, v)) :=
    (eventually_ne_nhds hp).mono fun _ hv => (branch_normDual h hv).symm
  have d := ((cd_branch (dual_strict h) hp).differentiableAt one_ne_zero).hasFDerivAt
  funext i
  have k := fderiv_ham h hp (Pi.single i 1)
  rw [single_dotProduct, one_mul, he.fderiv_eq] at k
  rw [← k, (d.comp p (f := fun v => (normDual G, v))
    ((hasFDerivAt_const ..).prodMk (hasFDerivAt_id p))).fderiv]
  rfl

variable {g : Met}

private lemma dual_cd {z} (h : Regular g z) : ContDiffAt ℝ 1 (normDual ∘ g) z :=
  (cd_normDual h.sliced).comp z (h.cd.of_le (by decide))

public lemma force_normDual {z} (h : Regular g z) (hp : p ≠ 0) :
    force (normDual (g z), p) (grad (normDual ∘ g) z) = Bichar.force g z p := by
  have he : (fun y => ham (g y) p) =ᶠ[𝓝 z] branch ∘ fun y => ((normDual ∘ g) y, p) :=
    h.sliced_near.mono fun _ hy => (branch_normDual hy hp).symm
  have d := ((cd_branch (dual_strict h.sliced) hp).differentiableAt one_ne_zero).hasFDerivAt
  funext i
  change _ = -fderiv ℝ (fun y => ham (g y) p) z (Pi.single i.succ 1)
  rw [he.fderiv_eq, (d.comp z (f := fun y => ((normDual ∘ g) y, p))
    (((dual_cd h).differentiableAt one_ne_zero).hasFDerivAt.prodMk
      (hasFDerivAt_const ..))).fderiv]
  rfl

public lemma field_normDual {q : Q} (h : q ∈ domain g) :
    field (normDual ∘ g) q = Bichar.field g q :=
  Prod.ext (velocity_normDual h.1.sliced h.2) (force_normDual h.1 h.2)

/-! ## Field error -/

private abbrev D := Fin 4 → A

private def mkField (z : (A × V 3) × D) : Phase :=
  (velocity z.1, force z.1 z.2)

private lemma mkField_cd {a : A} (ha : Strict a) (hp : p ≠ 0) (d : D) :
    ContDiffAt ℝ 1 mkField ((a, p), d) := by
  refine ((cd_velocity ha hp).comp (f := Prod.fst) ((a, p), d) contDiffAt_fst).prodMk (contDiffAt_pi.mpr fun i => ?_)
  exact ((((cd_branch ha hp).fderiv_right le_rfl).comp (f := Prod.fst) ((a, p), d) contDiffAt_fst).clm_apply
    ((contDiffAt_pi.mp contDiffAt_snd i.succ).prodMk contDiffAt_const)).neg

private lemma mkField_diff (y y₀ : A × V 3) (d d₀ : D) :
    ‖mkField (y, d) - mkField (y₀, d₀)‖ ≤
      ‖force y (d-d₀)‖ + ‖mkField (y, d₀) - mkField (y₀, d₀)‖ := by
  have e : mkField (y, d) - mkField (y, d₀) = (0, force y (d-d₀)) := by
    refine Prod.ext (sub_self _) ?_
    funext i
    change force y d i - force y d₀ i = force y _ i
    unfold force
    rw [← neg_sub', ← map_sub,
      show (d i.succ, (0 : V 3)) - (d₀ i.succ, 0) = ((d-d₀) i.succ, 0)
        from Prod.ext rfl (sub_self _)]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (mkField (y, d₀)) _).trans ?_
  rw [e]
  simp

private lemma field_err {a : A} (ha : Strict a) (hp : p ≠ 0)
    {a₁ a₀ : Hy A} {x : Hy (V 3)} {d₀ : Hy D} {d : D}
    (h₁ : Near (𝓝 a) a₁) (h₀ : Near (𝓝 a) a₀)
    (hx : Near (𝓝 p) x) (hd : Near (𝓝 d) d₀) (d₁ : Hy D) :
    ‖mkField ((a₁, x), d₁) - mkField ((a₀, x), d₀)‖ ≲ ‖a₁-a₀‖ + ‖d₁-d₀‖ := by
  obtain ⟨C, T, ht, lip⟩ := (mkField_cd ha hp d).exists_lipschitzOnWith
  have e : Ev (‖mkField ((a₁, x), d₁) - mkField ((a₀, x), d₀)‖ ≤
      ‖force (a₁, x) (d₁-d₀)‖ + C * ‖a₁-a₀‖) := by
    filter_upwards [((h₁.prodMk hx).prodMk hd).mem ht,
      ((h₀.prodMk hx).prodMk hd).mem ht] with i v w
    refine (mkField_diff ..).trans (add_le_add le_rfl ((lip.norm_sub_le v w).trans ?_))
    simp [Prod.norm_def]
  ugrow [e, force_norm ha hp (h₁.prodMk hx) (d₁-d₀)]

private def Paid (g g' : Met) (δ : ℝ) (S : Set Q) : Prop :=
  ∃ w : Q → ℝ, ∀ q ∈ S, q ∈ domain g' ∧
    DifferentiableAt ℝ w q ∧ |w q| ≤ δ ∧
    ‖Bichar.field g' q - Bichar.field g q‖ ≤ -flux (Bichar.field g') w q

private def CanPay (g : Met) (gi : Hy Met) (U : Set (V 4)) : Prop :=
  ∀ q ∈ domain g, base q ∈ U →
    ∃ S ∈ 𝓝 q, ∀ δ : ℝ, 0 < δ → Ev (Paid g gi δ S)

private abbrev dual (g : Met) := normDual ∘ g

variable {gi : Hy Met} {U : Set (V 4)}

section

variable {s : Scale} (h : BaseLimit uf @gi g U)
    {E : Type*} [SeminormedAddCommGroup E] {err : Hy (V 4 → E)}
    (shock : ∀ z ∈ U, ShockData.At s U (dual g) (dual gi) err z)

include h shock

private lemma canPay : CanPay g gi U := by
  intro q gq uq
  have b := (cd_base (n := 1)).continuous
  obtain ⟨K, hc, hq, hk⟩ := exists_compact_subset
    ((isOpen_domain g).inter (h.op.preimage b)) ⟨gq, uq⟩
  have dom : Ev (K ⊆ domain gi) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    obtain ⟨p, hp, hn⟩ := hc.exists_near hx
    exact ((hn.map_nhds b.continuousAt).index_pair.ev
      (h.eventually_regular _ (hk hp).2)).and (hx.mono fun y => (hk y).1.2)
  have f : Freqs K := by
    intro x hx
    obtain ⟨p, hp, hn⟩ := hc.exists_near hx
    exact ⟨_, (hk hp).1.2, hn.snd.snd⟩
  obtain ⟨w, tiny, V, hv, he⟩ := (shock_local (a₀ := dual g) (p := base q) (D := K)
    (dual_strict gq.1.sliced) (dual_cd gq.1) (shock _ uq)
    (.of_forall (fun _ a => (hk a).2)) f).escape one_ne_zero f
  obtain ⟨C, hc', pos, bd⟩ := Budget.base.uniform (fun x => x ∈ K)
    (fun x => ‖field (dual gi) x - field (dual g) x‖) (error (dual g) (dual gi) err) (by
      intro x hx
      obtain ⟨p, hp, hn⟩ := hc.exists_near hx
      obtain ⟨⟨hr, np⟩, up⟩ := hk hp
      have bp := hn.map_nhds b.continuousAt
      have cd := dual_cd hr
      have cost : ‖field (dual gi) x - field (dual g) x‖ ≲
          ‖dual gi (base x) - dual g (base x)‖ +
          ‖grad (dual gi) (base x) - grad (dual g) (base x)‖ :=
        field_err (a₁ := dual gi (base x)) (a₀ := dual g (base x))
          (d₀ := grad (dual g) (base x)) (x := x.2.2) (dual_strict hr.sliced) np
          (shock_value (shock _ up) cd.continuousAt bp (hx.mono fun y => (hk y).2))
          (bp.map_nhds cd.continuousAt) hn.snd.snd
          (bp.map_nhds (cd.grad (k := 0) (by simp)).continuousAt) (grad (dual gi) (base x))
      unfold error
      ugrow [cost])
  refine ⟨_, inter_mem (mem_interior_iff_mem_nhds.mp hq) (b.continuousAt hv), ?_⟩
  intro δ hδ
  have small : Ev (∀ x ∈ K, |C * w x| ≤ δ) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    obtain ⟨p, hp, hn⟩ := hc.exists_near hx
    ugrow [(tiny.near (hk hp).1.2 hn).2, hc', hδ]
  filter_upwards [dom, tiny.glob, he, pos, bd, small] with i dom glob he pos bd sm
  refine ⟨fun x => C * w x, ?_⟩
  rintro x ⟨hx, hv⟩
  have d := (glob.cd (hk hx).1.2).differentiableAt (by simp)
  refine ⟨dom hx, d.const_mul C, sm _ hx, ?_⟩
  rw [flux, ← field_normDual (hk hx).1, ← field_normDual (dom hx),
    (d.hasFDerivAt.const_mul C).fderiv]
  change _ ≤ -(C * flux (field (dual gi)) w x)
  have z := bd _ hx
  have nn : 0 ≤ error (dual g) (dual gi) err x := by unfold error; positivity
  rw [abs_norm, abs_of_nonneg nn] at z
  rw [← mul_neg]
  exact z.trans (mul_le_mul_of_nonneg_left (le_neg.mpr (he _ hx hv)) pos.le)

end

/-! ## Short trajectory comparison -/

/-- Derivative dominated by scalar derivative: estimate endpoint distance.
This formulation is insensitive to time orientation. -/
private lemma fence {a b : ℝ} (f : ℝ → Phase) (g : ℝ → ℝ)
    (h : ∀ u ∈ uIcc a b, ∃ v l, HasDerivAt f v u ∧ HasDerivAt g l u ∧ ‖v‖ ≤ l) :
    dist (f b) (f a) ≤ |g b - g a| := by
  wlog ab : a ≤ b generalizing a b
  · rw [dist_comm, abs_sub_comm]
    exact this (by rwa [uIcc_comm]) (le_of_not_ge ab)
  rw [uIcc_of_le ab] at h
  choose! v l dv dl e using h
  rw [dist_eq_norm]
  refine le_trans ?_ (le_abs_self _)
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (f := fun u => f u - f a) (B := fun u => g u - g a)
    (fun _ hu => ((dv _ hu).sub_const _).continuousAt.continuousWithinAt)
    (fun _ hu => ((dv _ (Ico_subset_Icc_self hu)).sub_const _).hasDerivWithinAt)
    (by simp)
    (fun _ hu => ((dl _ hu).sub_const _).continuousAt.continuousWithinAt)
    (fun _ hu => ((dl _ (Ico_subset_Icc_self hu)).sub_const _).hasDerivWithinAt)
    (fun _ hu => e _ (Ico_subset_Icc_self hu))
    (right_mem_Icc.mpr ab)

private structure Short (g : Met) (y : ℝ → Phase) (I : Set ℝ)
    (K : Set Phase) (L : ℝ≥0) (r : ℝ) : Prop where
  conn : IsPreconnected I
  compact : IsCompact K
  pos : 0 < r
  padding {t} : t ∈ I → closedBall (y t) r ⊆ K
  deriv {t} : t ∈ I → HasDerivAt y (Bichar.field g (t, y t)) t
  lip : LipschitzOnWith L (Bichar.field g) (I ×ˢ K)
  tiny {s t} : s ∈ I → t ∈ I → L * |t - s| ≤ (1/4 : ℝ)

variable {y : ℝ → Phase} {I : Set ℝ} {K : Set Phase} {L : ℝ≥0} {r : ℝ}

private lemma Short.compare (h : Short g y I K L r)
    {ε : ℝ} (hp : 0 < ε) (hr : ε ≤ r)
    {g' : Met} (paid : Paid g g' (ε/8) (I ×ˢ K))
    {s : ℝ} (hs : s ∈ I) {x : Phase} (hx : dist x (y s) ≤ ε/8) :
    ∀ t ∈ I, Lives g' s x t ∧ dist (ray g' s x t) (y t) ≤ ε := by
  obtain ⟨w, hw⟩ := paid
  have dom : I ×ˢ K ⊆ domain g' := fun q h => (hw q h).1
  have hx' : dist x (y s) ≤ ε := by rarith [hx, hp]
  have ds : (s, x) ∈ domain g' := dom ⟨hs, h.padding hs (hx'.trans hr)⟩
  let z := ray g' s x
  have zs : z s = x := Evolution.flow_self _ _ _
  have improve {t} (ht : t ∈ I) (live : Lives g' s x t)
      (close : ∀ u ∈ uIcc s t, dist (z u) (y u) ≤ ε) :
      dist (z t) (y t) < ε := by
    have sub := h.conn.ordConnected.uIcc_subset hs ht
    have zk {u} (hu : u ∈ uIcc s t) : (u, z u) ∈ I ×ˢ K :=
      ⟨sub hu, h.padding (sub hu) ((close u hu).trans hr)⟩
    let f (u : ℝ) := z u - y u
    let b (u : ℝ) := u * (L * ε) - w (u, z u)
    have estimate : dist (f t) (f s) ≤ |b t - b s| := by
      apply fence
      intro u hu
      obtain ⟨-, dw, -, cost⟩ := hw _ (zk hu)
      have dz : HasDerivAt z _ u := (live.sub hu).deriv
      refine ⟨_, L * ε - flux (Bichar.field g') w (u, z u),
        dz.sub (h.deriv (sub hu)), ?_, ?_⟩
      · have d := (hasDerivAt_id' u).mul_const (L * ε)
        rw [one_mul] at d
        exact d.sub (dw.hasFDerivAt.comp_hasDerivAt u ((hasDerivAt_id' u).prodMk dz))
      · rw [sub_eq_add_neg (L * ε), add_comm (L * ε)]
        refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add cost ?_)
        refine (h.lip.norm_sub_le (zk hu)
          ⟨sub hu, h.padding (sub hu) (mem_closedBall_self h.pos.le)⟩).trans ?_
        apply mul_le_mul_of_nonneg_left _ L.coe_nonneg
        simpa [Prod.norm_def, ← dist_eq_norm] using close u hu
    have linear : |(t - s) * (L * ε)| ≤ ε/4 := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg L.coe_nonneg hp.le)]
      rarith [mul_le_mul_of_nonneg_right (h.tiny hs ht) hp.le]
    have bs : |b t - b s| ≤ ε/2 := by
      obtain ⟨l, r⟩ := abs_le.mp linear
      obtain ⟨l₁, r₁⟩ := abs_le.mp (hw _ (zk left_mem_uIcc)).2.2.1
      obtain ⟨l₂, r₂⟩ := abs_le.mp (hw _ (zk right_mem_uIcc)).2.2.1
      unfold b
      exact abs_le.mpr ⟨by rarith [l, l₁, r₂], by rarith [r, r₁, l₂]⟩
    have sf : ‖f s‖ ≤ ε/8 := by unfold f; rwa [zs, ← dist_eq_norm]
    rw [dist_eq_norm] at estimate ⊢
    exact ((norm_le_norm_sub_add (f t) (f s)).trans
      (add_le_add (estimate.trans bs) sf)).trans_lt (by rarith [hp])
  have bound (t) (ht : t ∈ I) (live : Lives g' s x t) :
      dist (z t) (y t) ≤ ε := by
    have sub := h.conn.ordConnected.uIcc_subset hs ht
    have ct {u} (hu : u ∈ uIcc s t) :
        ContinuousWithinAt (fun v => dist (z v) (y v)) (uIcc s t) u :=
      ((live.sub hu).deriv.continuousAt.dist
        (h.deriv (sub hu)).continuousAt).mono_left nhdsWithin_le_nhds
    refine Evolution.bootstrap isPreconnected_uIcc left_mem_uIcc
      (fun v => dist (z v) (y v) ≤ ε) (zs.symm ▸ hx') ?_ ?_ t right_mem_uIcc
    · intro u hu cl
      exact ct hu (ge_mem_nhds (improve (sub hu) (live.sub hu) cl))
    · intro u hu fr
      exact le_of_tendsto_of_frequently (ct hu) (fr.mono fun v cl => cl v right_mem_uIcc)
  intro t ht
  have live := (good g').subset_life_of_isCompact h.conn hs ds h.compact dom
    (fun u hu live => h.padding hu ((bound u hu live).trans hr)) ht
  exact ⟨live, bound t ht live⟩

private def Step (gi : Hy Met) (y : ℝ → Phase) (u v : ℝ) : Prop :=
  ∀ ⦃s t : Hy ℝ⦄ ⦃x : Hy Phase⦄, Near (𝓝 u) s → Near (𝓝 v) t →
    Near (𝓝 (y u)) x →
    Ev (Lives gi s x t) ∧ Near (𝓝 (y v)) (ray gi s x t)

private lemma Short.step (h : Short g y I K L r)
    (pay : ∀ δ : ℝ, 0 < δ → Ev (Paid g gi δ (I ×ˢ K)))
    {u v} (hu : I ∈ 𝓝 u) (hv : I ∈ 𝓝 v) : Step gi y u v := by
  intro s t x hs ht hx
  have sy := hs.map_nhds (h.deriv (mem_of_mem_nhds hu)).continuousAt
  have ty := ht.map_nhds (h.deriv (mem_of_mem_nhds hv)).continuousAt
  have cmp (δ : ℝ) (hp : 0 < δ) : Ev (Lives gi s x t ∧ dist (ray gi s x t) (y t) < δ) := by
    obtain ⟨ε, ep, e⟩ := exists_between (lt_min hp h.pos)
    have small : Ev (dist x (y s) ≤ ε/8) :=
      (hx.dist sy).mem (ge_mem_nhds (by rw [dist_self]; positivity))
    filter_upwards [pay (ε/8) (by positivity), hs.mem hu, ht.mem hv, small] with i p a b c
    obtain ⟨lt, bd⟩ := h.compare ep (lt_min_iff.mp e).2.le p a c t b
    exact ⟨lt, bd.trans_lt (lt_min_iff.mp e).1⟩
  refine ⟨(cmp 1 one_pos).mono fun h => h.1, ty.trans_dist (Metric.tendsto_nhds.mpr fun δ hp => ?_)⟩
  filter_upwards [cmp δ hp] with i d
  simpa [dist_comm] using d.2

/-- Local convergence at a point of a limiting trajectory. -/
private lemma CanPay.steps (pay : CanPay g gi U)
    {t} (hd : (t, y t) ∈ domain g) (hu : base (t, y t) ∈ U)
    (dy : ∀ᶠ v in 𝓝 t, HasDerivAt y (Bichar.field g (v, y v)) v) :
    ∀ᶠ v in 𝓝 t, Step gi y t v ∧ Step gi y v t := by
  obtain ⟨S, hs, p⟩ := pay _ hd hu
  obtain ⟨L, T, ht, lip⟩ := (cd1_field hd).exists_lipschitzOnWith
  obtain ⟨V, hv, W, hw, sub⟩ := mem_prod_iff.mp (show S ∩ T ∈ 𝓝 t ×ˢ 𝓝 (y t) by
    rw [← nhds_prod_eq]; exact inter_mem hs ht)
  obtain ⟨R, hr, hk⟩ := nhds_basis_closedBall.mem_iff.mp hw
  have pad := dy.self_of_nhds.continuousAt (closedBall_mem_nhds _ (half_pos hr))
  have tiny : {v | L * dist v t ≤ (1/8 : ℝ)} ∈ 𝓝 t :=
    (continuous_const.mul (continuous_id'.dist continuous_const)).continuousAt
      (ge_mem_nhds (by simp))
  obtain ⟨ρ, hp, hi⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (inter_mem hv dy) (inter_mem pad tiny))
  let I := ball t ρ
  let K := closedBall (y t) R
  have hsub : I ×ˢ K ⊆ S ∩ T := fun _ a => sub ⟨(hi a.1).1.1, hk a.2⟩
  have short : Short g y I K L (R/2) := by
    refine ⟨(convex_ball ..).isPreconnected, isCompact_closedBall .., half_pos hr, ?_,
      fun a => (hi a).1.2, lip.mono (hsub.trans inter_subset_right), ?_⟩
    · intro u a x hx
      exact (dist_triangle x (y u) (y t)).trans
        ((add_le_add hx (hi a).2.1).trans_eq (add_halves _))
    · intro u v a b
      have d := mul_le_mul_of_nonneg_left (dist_triangle_right v u t) L.coe_nonneg
      rw [mul_add] at d
      exact d.trans ((add_le_add (hi b).2.2 (hi a).2.2).trans (by norm_num))
  have ok : ∀ δ : ℝ, 0 < δ → Ev (Paid g gi δ (I ×ˢ K)) :=
    fun δ hp => (p δ hp).mono fun h => h.imp fun _ hw x hx => hw x (hsub hx).1
  have tI : I ∈ 𝓝 t := ball_mem_nhds _ hp
  filter_upwards [eventually_eventually_nhds.mpr tI] with v hv
  exact ⟨short.step ok tI hv, short.step ok hv tI⟩

private lemma Step.trans {u v w} (f : Step gi y u v) (g : Step gi y v w) : Step gi y u w := by
  intro s t x hs ht hx
  obtain ⟨l, n⟩ := f hs (.const v) hx
  obtain ⟨l', n'⟩ := g (.const v) ht n
  have lt := (l.and l').mono fun h => h.1.trans h.2
  exact ⟨lt, n'.congr ((l.and lt).mono fun h => h.1.comp h.2)⟩

private lemma CanPay.chain (pay : CanPay g gi U)
    {u v e} (h : Through g U u e v) :
    Step gi (ray g u e) u v := by
  let y := ray g u e
  have localStep {t} (ht : t ∈ uIcc u v) : ∀ᶠ w in 𝓝 t, Step gi y t w ∧ Step gi y w t :=
    pay.steps (h.lives.sub ht).finish (h.mem t ht)
      (((good g).isOpen_life u e).eventually_mem (h.lives.sub ht) |>.mono
        fun _ l => Lives.deriv l)
  refine Evolution.induction_clopen isPreconnected_uIcc left_mem_uIcc
    (Step gi y u) ((localStep left_mem_uIcc).self_of_nhds.1) ?_ ?_ v right_mem_uIcc
  · intro t ht a
    exact nhdsWithin_le_nhds ((localStep ht).mono fun _ b => a.trans b.1)
  · intro t ht fr
    obtain ⟨w, hw, -, g⟩ := ((fr.filter_mono nhdsWithin_le_nhds).and_eventually
      (localStep ht)).exists
    exact hw.trans g

private lemma CanPay.limit (pay : CanPay g gi U) {a} (ha : a ∈ throughSet g U)
    {x : Hy (ℝ × Phase × ℝ)} (hx : Near (𝓝 a) x) :
    Ev (x ∈ (rays gi).flowSet) ∧
      Near (𝓝 ((rays g).flowMap a)) ((rays gi).flowMap x) :=
  pay.chain ha hx.fst hx.snd.snd (by rw [ray, Evolution.flow_self]; exact hx.snd.fst)

/-- C⁰ ray convergence under the local shock hypothesis on normalized
dual metrics. The auxiliary error in `ShockData.At` is unrestricted. -/
public theorem lite (s : Scale) (h : BaseLimit uf @gi g U)
    {E : Type*} [SeminormedAddCommGroup E] (err : Hy (V 4 → E))
    (shock : ∀ z ∈ U, ShockData.At s U
      (fun x => normDual (g x)) (fun x => normDual (gi x)) err z) :
    Lite uf @gi g U := by
  have pay := canPay h shock
  have lives (a) (ha : a ∈ throughSet g U) :=
    (eventually_prod_near (fun x => x ∈ (rays gi).flowSet)).mpr fun _ hx => (pay.limit ha hx).1
  refine ⟨h, lives, ?_⟩
  intro a ha
  refine TendsCAt.zero ?_ ?_ ?_
  · exact (tendsto_prod_near ((rays gi).flowMap) _).mpr fun _ hx => (pay.limit ha hx).2
  · exact (lives a ha).mono fun _ b => (good _).continuousAt_flowMap b
  · exact ha.lives.eventually.mono fun _ b => (good g).continuousAt_flowMap b

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He.Axis
