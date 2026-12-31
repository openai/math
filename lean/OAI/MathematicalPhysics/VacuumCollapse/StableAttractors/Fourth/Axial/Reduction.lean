module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial.Spec
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial.ProofAssembly -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinDiffAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.PullFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyRel.WaveEinsteinPolyTools -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Diff.GeoTensorDiffVariation -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial.Spec -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Diff.GeoTensorDiffIdentities -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Axial reduction theorem (EAxial, ELight)

See `Axial.Spec` for the conclusions.
`Proof.Assembly` reduces the problem to realizing regular-coordinate
circuits (a Kit), relating them to the frame operators (a Bridge),
including the classification of normalized auxiliary waves. These
three remaining steps are proved here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial

set_option autoImplicit false
open scoped Accelerate FastAdditive

noncomputable section

-- begin internal

/-!
# Circuits in regular coordinates

We build circuits for the regular-coordinate operators (metric and
auxiliary waves, Lie derivative, constraint, gauge correction). For
lower-order terms we take matrix coefficients (probe the first jet);
polynomial transfer serves both to identify the actual differential
operators in regular coordinates, and to read their formulas in
exact models of the circuit equations.
-/

section
namespace Regular
open scoped ER.PolyRel.Tactic Model.Tensor TensRing

section
open ER

abbrev Jet (ι R : Type) := Option I → ι → R
abbrev Action (ι κ R : Type) := Jet ι R → κ → R

variable {ι κ R S : Type}

def val (x : Jet ι R) := x none
def grad (x : Jet ι R) := fun a => x (some a)
def jet (x : ι → R) (dx : Four (ι → R)) : Jet ι R := fun d => d.elim x dx

variable [CommRing R] [CommRing S]

section
variable [DecidableEq ι]

def spike (d : Option I) (j : ι) : Jet ι R := Pi.single d (Pi.single j 1)
def probe (F : Action ι κ R) (d) (i) (j) := F (spike d j) i

end

lemma run_probe [Fintype ι] [DecidableEq ι] {F : Action ι κ R}
    (h : IsLinearMap R F) (x : Jet ι R) (i) :
    (∑ d, ∑ j, probe F d i j * x d j) = F x i := by
  have e : ∑ d, ∑ j, x d j • spike (R := R) d j = x := by
    funext d j
    simp only [Finset.sum_apply, Pi.smul_apply, spike, Pi.single_apply,
      ite_apply, Pi.zero_apply, smul_eq_mul]
    simp [-Fintype.sum_option]
  let L := h.mk' F
  change ∑ d, ∑ j, L (spike d j) i * x d j = L x i
  conv => rhs; rw [← e]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

variable [Algebra ℚ R] [Algebra ℚ S]

structure Carries (φ : R →ₐ[ℚ] S) (F : Action ι κ R) (G : Action ι κ S) : Prop where
  linear : IsLinearMap S G
  natural (x i) : φ (F x i) = G (fun d j => φ (x d j)) i

lemma Carries.probe_eq [DecidableEq ι] {φ : R →ₐ[ℚ] S} {F : Action ι κ R} {G}
    (h : Carries φ F G) (d i j) :
    φ (probe F d i j) = probe G d i j := by
  have e : (fun a k => φ (spike d j a k)) = spike d j := by
    funext a k
    simp only [spike, Pi.single_apply, ite_apply, Pi.zero_apply]
    split_ifs <;> simp
  rw [probe, probe, h.natural, e]

/-! ## Operators at a background jet -/

/-- Background jet (ER.Inp), inverse, and inverse time component.
These three suffice to build all our regular-coordinate operators
polynomially (including differentiation in our circuit language acting
on **input fields**, not on these coefficients). We accumulate the
transfer lemmas for them; the universal background will be mapped
to the sample at a point (real or complex), or via `base` to Ext. -/
@[ext] structure Bg (R : Type) where
  j : Inp R
  u : Ten R
  r : R

namespace Bg
variable (b : Bg R)

def map (φ : R →ₐ[ℚ] S) : Bg S := ⟨fun i => φ (b.j i), fun i => φ (b.u i), φ b.r⟩

def gauge : Action I IdS R :=
  fun x => Raw.J b.j.g b.j.p b.j.z (val x) (grad x)

def constraint : Action IdS I R :=
  fun x => b.j.linC b.u (Inp.mk (val x) (grad x) 0 0)

def correction : Action I IdS R :=
  fun x => (2 : R) • Raw.rev b.j.g b.u (Raw.B b.j.g b.u b.j.a (val x) (grad x))

/-- Lower terms of acceleration. -/
def low (k : Shape) : Action k.Idx k.Idx R :=
  match k with
  | .red => fun x =>
    (-b.r) • Raw.eFirst b.j.g b.u b.j.p b.j.a (grad x) -
      b.j.linF b.u b.r (Inp.mk (val x) 0 0 0)
  | .c => fun x => (-b.r) • b.j.cLow b.u (val x) (grad x)
  | .x => fun x => (-b.r) • b.j.xLow b.u (val x) (grad x)

variable (φ : R →ₐ[ℚ] S)

lemma gauge_map : Carries φ b.gauge (b.map φ).gauge where
  linear := by unfold gauge val grad; polylinear
  natural _ _ := by unfold gauge val grad; polygraph φ

lemma constraint_map : Carries φ b.constraint (b.map φ).constraint where
  linear := by unfold constraint val grad; polylinear
  natural _ _ := by unfold constraint val grad; polygraph φ

lemma correction_map : Carries φ b.correction (b.map φ).correction where
  linear := by unfold correction val grad; polylinear
  natural _ _ := by unfold correction val grad; polygraph φ

lemma low_map (k) : Carries φ (b.low k) ((b.map φ).low k) where
  linear := by
    cases k <;> simp only [low] <;> unfold val grad <;> polylinear
  natural _ _ := by
    cases k <;> simp only [low] <;> unfold val grad <;> polygraph φ

lemma C_map (i) : φ (b.j.C b.u i) = (b.map φ).j.C (b.map φ).u i := by polygraph φ

lemma F_map (i) : φ (b.j.F b.u b.r i) = (b.map φ).j.F (b.map φ).u (b.map φ).r i := by polygraph φ

end Bg

/-! ## The universal background; circuits -/

open Coef

def background : Bg Coef where
  j := Inp.mk covariant (d4 diff covariant) (dd4 diff covariant)
    (Data.mk aux (d4 diff aux) 0 0)
  u := pack contra
  r := invTime

lemma background_u : unpack background.u = contra :=
  unpack_pack_eq g_pair.symm_inv

open Circuit

def circJet : Jet ι (Circuit ι) :=
  jet var (fun a j => (ops ι).reg a (var j))

def act [DecidableEq ι] [Fintype ι] (F : Action ι κ Coef) (i) :=
  ∑ d, ∑ j, (ops ι).mul (probe F d i j) (circJet d j)

def principal (i : ι) :=
  let O := ops ι
  ∑ a, ∑ b, O.mul (invTime * contra a b) (O.reg a (O.reg b (var i)))

def kit : Model.Kit where
  operator k i := principal i - act (background.low k) i
  lie := act background.gauge
  constraint := act background.constraint
  correction := act background.correction

/-! ## Reading at a point

A basic calculus lemma: if a component in the optical chart agrees
with an underlying regular field, its regular derivative reads off
the underlying regular derivative.
-/

section

open Filter Topology

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {B : Box} {x : X 4} (hB : B.Valid) (hx : x ∈ B.dom)
variable [Fintype ι] {u : X 4 → ι → V} {i : ι} {f : X 4 → V}

include hB hx

lemma read_reg (hu : DifferentiableAt ℝ u (B.y x))
    (hf : f =ᶠ[𝓝 x] fun z => u (B.y z) i) (a) :
    DifferentiableAt ℝ f x ∧ B.reg a f x = pd a u (B.y x) i := by
  let L : (ι → V) →L[ℝ] V := .proj i
  have hv : DifferentiableAt ℝ (L ∘ u) (B.y x) :=
    L.differentiableAt.comp _ hu
  refine ⟨?_, ?_⟩
  · exact (hv.comp x (ChartCalc.diff hB hx)).congr_of_eventuallyEq hf
  · rw [ChartCalc.reg_congr _ _ hf]
    exact (ChartCalc.reg_pull hB hx a hv).trans (pd_clm a L hu)

end

section

open Filter Topology

variable {B : Box} {x : X 4} (hB : B.Valid) (hx : x ∈ B.dom)

/-- Differentiate agreement of coefficients everywhere on a box. -/
lemma diff_field [Fintype ι] {u : X 4 → ι → ℝ} {i : ι} {c : Coef}
    (hu : COn ⊤ u B.patch)
    (he : ∀ {x} (hx : x ∈ B.dom), eval hB hx c = u (B.y x) i) (a) :
    eval hB hx (diff a c) = pd a u (B.y x) i := by
  have hf : c.val B =ᶠ[𝓝 x] fun z => u (B.y z) i := by
    filter_upwards [hB.open_dom.mem_nhds hx] with z hz using he hz
  rw [eval_diff]
  exact (read_reg hB hx ((hu _ (ChartCalc.patch hx)).diff le_top) hf a).2

lemma eval_dg (a i) :
    eval hB hx (diff a (covariant i)) = pd a B.g (B.y x) i :=
  diff_field hB hx hB.smooth_g (fun hz => eval_covariant hB hz i) a

lemma eval_ddg (a b i) :
    eval hB hx (diff a (diff b (covariant i))) = pd a (pd b B.g) (B.y x) i :=
  diff_field hB hx (fun _ hz => (hB.smooth_g _ hz).pd _ le_top) (fun hz => eval_dg hB hz b i) a

lemma eval_da (a i) :
    eval hB hx (diff a (aux i)) = pd a B.a (B.y x) i :=
  diff_field hB hx hB.smooth_a (fun hz => eval_aux hB hz i) a

def sample (B : Box) (x : X 4) : Bg ℝ :=
  let j := B.frozen.input B.g (B.y x)
  ⟨j, j.u, j.r⟩

lemma eval_sample : background.map (eval hB hx) = sample B x := by
  apply Bg.ext
  · funext i
    cases i with
    | g _ => exact eval_covariant ..
    | p => exact eval_dg ..
    | q => exact eval_ddg ..
    | data d =>
        cases d with
        | a => exact eval_aux ..
        | da => exact eval_da ..
        | lam | f => exact map_zero _
  · apply ext_ten
    intro i j
    change eval hB hx (unpack background.u i j) = unpack (invTen (B.g (B.y x))) i j
    rw [background_u, eval_contra, invTen_unpack]; rfl
  · change eval hB hx invTime = normalizer (B.g (B.y x))
    rw [eval_invTime, normalizer, invTen_unpack]; rfl

end

lemma defect_C (i) : background.j.C background.u i ∈ defects := by
  refine ⟨.inl i, fun B hB x hx => ?_⟩
  have h := background.C_map (eval hB hx) i
  rw [eval_sample] at h
  exact h

lemma defect_F (i) : background.j.F background.u background.r i ∈ defects := by
  refine ⟨.inr i, fun B hB x hx => ?_⟩
  have h := background.F_map (eval hB hx) i
  rw [eval_sample] at h
  exact h

open Filter Topology
variable {B : Box} {U : Set (X 4)} {x : X 4}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

section
variable {O : Ops (X 4 → V)} (hO : O.On B U) (hx : x ∈ U)
variable [Fintype ι] {u : X 4 → ι → V} {h} (hu : Rel B x u h)
include hO hx

lemma reg_eq {f : X 4 → V} {i}
    (hf : f =ᶠ[𝓝 x] fun z => u (B.y z) i)
    (hd : DifferentiableAt ℝ u (B.y x)) (a) :
    O.reg a f x = pd a u (B.y x) i := by
  have g := read_reg hO.valid (hO.sub hx) hd hf a
  exact (hO.reg _ _ _ hx g.1).trans g.2

include hu

lemma reg₁ (i a) :
    O.reg a (h i) x = pd a u (B.y x) i :=
  reg_eq hO hx (hu.eq i) (hu.c2.diff (by decide)) _

lemma reg₂ (i a b) :
    O.reg a (O.reg b (h i)) x = pd a (pd b u) (B.y x) i := by
  refine reg_eq hO hx ?_ (hu.c2.pd b (by decide)).diff1 _
  have hcont := (ChartCalc.diff hO.valid (hO.sub hx)).continuousAt
  filter_upwards [hO.isOpen.mem_nhds hx, (hu.eq i).eventuallyEq_nhds,
    hcont.eventually (hu.c2.ev (by decide))] with z hz hf hc
  exact reg_eq hO hz hf (hc.diff (by decide)) b

def fieldJet (u : X 4 → ι → V) (p : X 4) := jet (u p) (grad4 u p)

lemma at_circJet (d i) :
    O.eval h (circJet d i) x = fieldJet u (B.y x) d i := by
  cases d with
  | none =>
    change O.eval h (var i) x = _
    rw [Ops.eval_var]
    exact (hu.eq i).self_of_nhds
  | some a =>
    change O.eval h ((ops ι).reg a (var i)) x = _
    rw [Ops.eval_reg, Ops.eval_var]
    exact reg₁ hO hx hu ..

lemma at_act [DecidableEq ι] (F : Action ι κ Coef) (i) :
    O.eval h (act F i) x =
      ∑ d, ∑ j, eval hO.valid (hO.sub hx) (probe F d i j) • fieldJet u (B.y x) d j := by
  simp only [act, Ops.eval_sum, Ops.eval_mul, Finset.sum_apply]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← at_circJet hO hx hu, hO.mul _ _ hx]
  rfl

end

section Complex

def ofReal : ℝ →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ ℝ ℂ

lemma at_complex [DecidableEq ι] [Fintype ι] {O : Ops (X 4 → ℂ)}
    (hO : O.On B U) (hx : x ∈ U) {u : X 4 → ι → ℂ} {h} (hu : Rel B x u h)
    {F : Action ι κ Coef} {G}
    (hc : Carries (ofReal.comp (eval hO.valid (hO.sub hx))) F G) (i) :
    O.eval h (act F i) x = G (fieldJet u (B.y x)) i := by
  rw [at_act hO hx hu, ← run_probe hc.linear]
  simp only [← hc.probe_eq, Complex.real_smul]
  rfl

lemma eval_sample_complex (hB : B.Valid) (hx : x ∈ B.dom) :
    background.map (ofReal.comp (eval hB hx)) = (sample B x).map ofReal := by
  rw [← eval_sample hB hx]; rfl

end Complex

section Physical
open Wave

lemma low_sample (B : Box) (x) (k) :
    probe ((sample B x).low k) = (B.wave k (B.y x)).low := by
  let t := B.wave k (B.y x)
  have e : t.lower = (sample B x).low k := by
    funext v
    have l : t.lower (lo (val v) (grad v)) = (sample B x).low k v := by
      let j := (sample B x).j
      cases k with
      | red => exact j.eCoeff_lower _ _
      | c => exact j.cCoeffWith_lower _ _ _
      | x => exact j.xCoeffWith_lower _ _ _ _
    rwa [show lo (val v) (grad v) = v by funext d; cases d <;> rfl] at l
  funext d i j
  change _ = t.low d i j
  rw [probe, ← e]
  simp [Coeff.lower, spike, Pi.single_apply, ite_apply, -Fintype.sum_option]

lemma wave_p (B : Box) (x) (k) :
    (B.wave k (B.y x)).p = wp (B.g (B.y x)) := by cases k <;> rfl

lemma jet_eq [Fintype ι] (u : X 4 → ι → V) (p) :
    Wave.jet u (pd 0 u) p = fieldJet u p := by
  funext d; cases d with
  | none => rfl
  | some a => cases a using Fin.cases <;> rfl

variable {O : Ops (X 4 → V)} (hO : O.On B U) (hx : x ∈ U)
include hO hx

lemma at_principal [Fintype ι] {u : X 4 → ι → V} {h} (hu : Rel B x u h) (i) :
    O.eval h (principal i) x = pds [0, 0] u (B.y x) i -
      (wp (B.g (B.y x))).acc u (B.y x) i := by
  let p := wp (B.g (B.y x))
  let v := eval hO.valid (hO.sub hx)
  have ell (a b) : p.ell a b = v (invTime * contra a b) := by
    let g := tensor B.g (B.y x)
    have entry (i j) : -(-g.inv i j / g.inv 0 0) = v (invTime * contra i j) := by
      dsimp only [v]
      rw [map_mul, eval_invTime, eval_contra, mul_comm, ← neg_div, neg_neg, div_eq_mul_inv]
    cases a using Fin.cases <;> cases b using Fin.cases
    · rw [mul_comm, time_unit, map_one]; rfl
    · exact entry ..
    · rw [g_pair.symm_inv]; exact entry ..
    · exact entry ..
  rw [pds_cons, pds_cons, pds_nil, ← Pi.sub_apply, p.acc_eq_trace hu.c2]
  simp only [principal, Ops.eval_sum, Ops.eval_mul, Ops.eval_reg, Ops.eval_var,
    Finset.sum_apply, Pi.smul_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [← reg₂ hO hx hu, hO.mul _ _ hx, ell]
  rfl

lemma at_couple {k : Shape} {u : X 4 → k.Idx → V} {h} (hu : Rel B x u h)
    (A : LinearEq k.Idx) (i) :
    O.couple A h i x = (A x).acc u (B.y x) i := by
  have e (d : Option I) (j) :
      (d.elim (h j) (fun a => O.reg a (h j))) x = fieldJet u (B.y x) d j := by
    cases d
    · exact (hu.eq j).self_of_nhds
    · exact reg₁ hO hx hu ..
  simp only [Ops.couple, reg₂ hO hx hu, Coeff.acc, Coeff.vel, Coeff.lower,
    WP.vel, jet_eq, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, e]
  rfl

end Physical

open Wave in
lemma realization : kit.Realization where
  phys {k} {P} hp := by
    intro _ _ _ _ O B U hO x hx u h hu i
    rw [Plan.phys, hp]
    change O.eval _ (principal i - act _ _) x = _
    rw [Ops.eval_sub, Pi.sub_apply, at_principal hO hx hu, at_act hO hx hu]
    have hc := background.low_map (eval hO.valid (hO.sub hx)) k
    rw [eval_sample] at hc
    simp only [hc.probe_eq, low_sample, Twin.single, Coeff.acc, Coeff.vel,
      Coeff.lower, wave_p, jet_eq, Pi.sub_apply, Pi.add_apply]
    exact sub_sub ..
  c {O B U} hO _ hx _ _ hu i := by
    have hc := background.constraint_map (ofReal.comp (eval hO.valid (hO.sub hx)))
    rw [eval_sample_complex] at hc
    exact at_complex hO hx hu hc i
  lie {O B U} hO _ hx _ _ hu i := by
    have hc := background.gauge_map (ofReal.comp (eval hO.valid (hO.sub hx)))
    rw [eval_sample_complex] at hc
    exact at_complex hO hx hu hc i

end

/-! ## Background in the exact model -/

open ER Coef Model
variable (M : Type) [AddCommGroup M] [Module Coef M]

def actual : Bg (Ext M) := background.map (base M)

local notation "φ" => base M
local notation "∂ᵣ" => PDE M
local notation "j₀" => Bg.j (actual M)
local notation "u₀" => Bg.u (actual M)
local notation "r₀" => Bg.r (actual M)
local notation "σ₂" => (base M) (sigma^2)
local notation "τ₂" => (base M) (invSigma^2)

section

open Circuit
variable {ι κ : Type}

lemma g_def (i j) : unpack (j₀).g i j = φ (cov i j) := rfl

lemma u_def (i j) : unpack u₀ i j = φ (contra i j) := by
  rw [← background_u]; rfl

lemma r_def : r₀ = φ invTime := rfl

lemma inverse : Raw.IsInv (j₀).g u₀ := by
  intro i j
  simp only [g_def, u_def]
  xtens (M) [g_pair.mul]

lemma time : unpack u₀ 0 0 * r₀ = 1 := by
  rw [u_def, r_def, ← map_mul, time_unit, map_one]

lemma lam_eq : (j₀).lam = 0 := map_zero φ

lemma f_eq : (j₀).f = 0 := funext fun _ => map_zero φ

lemma scale_unit : σ₂ * τ₂ = 1 := by rw [← map_mul, sigma2_unit, map_one]

variable {M}

lemma C_zero (hv : Ghost M defects) : (j₀).C u₀ = 0 := by
  funext i
  exact (background.C_map φ i).symm.trans (base_zero (hv _ (defect_C i)))

lemma F_zero (hv : Ghost M defects) : (j₀).F u₀ r₀ = 0 := by
  funext i
  exact (background.F_map φ i).symm.trans (base_zero (hv _ (defect_F i)))

variable (M) [Model M]

lemma exact_bg : (j₀).Exact ∂ᵣ where
  p := funext fun _ => funext fun i => (pde_base M _ (covariant i)).symm
  q := by
    funext a b i
    change φ (diff a (diff b (covariant i))) = ∂ᵣ a (∂ᵣ b (φ (covariant i)))
    rw [pde_base, pde_base]
  da := funext fun _ => funext fun i => (pde_base M _ (aux i)).symm

lemma scaled : (j₀).Scaled ∂ᵣ σ₂ τ₂ where
  mul := scale_unit M
  grad i := by
    rw [pde_base, diff_sigma2]
    simp only [map_mul, map_ofNat]
    rfl

/-! ## Reading in the exact model -/

variable {M}

def lift (x : ι → M) := fun i => embed (x i)

def modelJet (x : ι → M) := jet (lift x) (d4 ∂ᵣ (lift x))

lemma emb_circJet (x : ι → M) (d i) :
    embed (ev x (circJet d i)) = modelJet x d i := by
  cases d
  · simp [circJet, jet, ev, modelJet, lift]
  · simp [circJet, jet, ev, modelJet, lift, d4, pde_embed]

lemma emb_act [DecidableEq ι] [Fintype ι] {F : Action ι κ Coef} {G}
    (hc : Carries φ F G) (x) (i) :
    embed (ev x (act F i)) = G (modelJet x) i := by
  rw [← run_probe hc.linear]
  simp only [act, ev, Ops.eval_sum, Ops.eval_mul, ops_mul, map_sum, embed_smul,
    hc.probe_eq, emb_circJet]

lemma lift_J (x : I → M) : lift (kit.J x) = (j₀).J ∂ᵣ (lift x) :=
  funext (emb_act (background.gauge_map φ) x)

lemma lift_C (h : Ten M) :
    lift (kit.C h) = (j₀).linC u₀ (Inp.metricInput ∂ᵣ (lift h)) :=
  funext (emb_act (background.constraint_map φ) h)

def fixup (y : I → M) : Ten M := fun i => ev y (kit.correction i)

lemma lift_fixup (y : I → M) :
    lift (fixup y) = (2 : Ext M) • Raw.rev (j₀).g u₀ ((j₀).B ∂ᵣ u₀ (lift y)) :=
  funext (emb_act (background.correction_map φ) y)

lemma emb_principal (x : ι → M) (i) :
    embed (ev x (principal i)) = r₀ * Raw.wave u₀ (dd4 ∂ᵣ (lift x)) i := by
  simp only [ev, principal, Ops.eval_sum, Ops.eval_mul, Ops.eval_reg, Ops.eval_var,
    ops_mul, ops_reg, map_sum, embed_smul, map_mul, Raw.wave, dd4, lift, pde_embed,
    u_def, r_def, Finset.mul_sum, mul_assoc]

lemma lift_wave (k) (x : Physical k M) :
    lift (kit.wave k x) = r₀ • Raw.wave u₀ (dd4 ∂ᵣ (lift x)) -
      (actual M).low k (modelJet x) := by
  funext i
  change embed (ev x (principal i - act _ _)) = _
  rw [ev, Ops.eval_sub, map_sub, ← ev, emb_principal, emb_act (background.low_map φ k)]
  rfl

lemma lift_red (h : Ten M) :
    lift (kit.wave .red h) = (j₀).linF u₀ r₀ (Inp.metricInput ∂ᵣ (lift h)) := by
  rw [lift_wave, Inp.linF_decomp (inverse M)]
  simp only [Bg.low]
  rw [← sub_add, neg_smul, sub_neg_eq_add, ← smul_add]
  rfl

lemma lift_c (y : I → M) :
    lift (kit.wave .c y) = (j₀).cAux ∂ᵣ u₀ r₀ (lift y) := by
  rw [lift_wave]
  simp only [Bg.low, neg_smul, sub_neg_eq_add, ← smul_add]
  rfl

lemma lift_x (y : I → M) :
    lift (kit.wave .x y) = (j₀).xAux ∂ᵣ u₀ r₀ (lift y) := by
  rw [lift_wave]
  simp only [Bg.low, neg_smul, sub_neg_eq_add, ← smul_add]
  rfl

end

/-!
# Change of frame and geometric identities

In the scalar extension, we read the physical metric (G, inverse U).
We relate all intrinsic operators to geometry of this metric, using
the normalization F to convert between physical components and frame
components as in `Extract`.

This gives the geometric part of the bridge, by Einstein-reduction
and Bianchi identities.
-/

local notation "F" => (base M) spacetime.factor
local notation "G" => unpack (σ₂ • Inp.g j₀)
local notation "U" => unpack (τ₂ • u₀)

section

lemma G_eq (i j) : G i j = φ (spacetime.g i j) := by
  change σ₂ * unpack (j₀).g i j = φ (_ * _)
  rw [g_def, map_mul]

lemma U_eq (i j) : U i j = φ (spacetime.gi i j) := by
  change τ₂ * unpack u₀ i j = φ (_ * _)
  rw [u_def, map_mul]

lemma pair : Diff.Pair G U where
  symm := unpack_swap _
  symm_inv := unpack_swap _
  mul i j := by
    simp only [G_eq, U_eq]
    xtens (M) [spacetime.pair.mul]

lemma contraction (i j) :
    ∑ a, ∑ b, φ (η a b) * φ (frame a i) * φ (frame b j) = F * U i j := by
  rw [U_eq]
  xtens (M) [spacetime.gi_frames]

lemma cancel_F {x y} (h : F * x = F * y) : x = y := by
  calc
    x = φ spacetime.over * (F * x) := by xtens (M) [spacetime.unit]
    _ = φ spacetime.over * (F * y) := by rw [h]
    _ = y := by xtens (M) [spacetime.unit]

variable [Model M]

lemma Gamma_def (k i j) : (∂ᵣ).christ G U k i j = φ (spacetime.gamma k i j) := by
  unfold Geometry.gamma Diff.christ
  simp only [G_eq, U_eq, pde_base, map_sum, map_mul, map_sub, map_add, AlgHom.commutes]

variable {M}

def dir (a) (x : Ext M) := ∑ i, φ (frame a i) * ∂ᵣ i x

lemma dir_mul (a) (x y : Ext M) : dir a (x*y) = dir a x * y + x * dir a y := by
  unfold dir; simp only [Diff.mul]; tens_ring

lemma dir_sum (a) (v : I → Ext M) : dir a (∑ i, v i) = ∑ i, dir a (v i) := by
  unfold dir; simp only [Diff.sum]; tens_ring

lemma dir_embed (a) (x : M) : dir a (embed x) = embed (Model.der a x) := by
  simp only [dir, der_eq, pde_embed, map_sum, embed_smul]

lemma dir_base (a x) : dir a (φ x) = φ (Coef.der a x) := by
  simp only [dir, Coef.der, pde_base, map_sum, map_mul]

lemma dir_def (a) (x : Ext M) :
    dir a x = ∑ i, φ (frame a i) * ∂ᵣ i x := rfl

/-! ## Rank two -/

/-- Normalized frame components of T. -/
def Framed (h : Pairing M) (T : Pairing (Ext M)) : Prop :=
  ∀ a b, F * embed (h a b) =
    ∑ i, ∑ j, φ (frame a i) * φ (frame b j) * T i j

/-- Unnormalized frame components, doubled (for the two parts of source). -/
def Doubled (h : Pairing M) (T : Pairing (Ext M)) : Prop :=
  ∀ a b, embed (h a b) =
    ∑ i, ∑ j, φ (frame a i) * φ (frame b j) * (2 * T i j)

variable {h : Pairing M} {T : Pairing (Ext M)}

lemma Framed.first (hh : Framed h T) (a b c) :
    F * embed (Null.first h a b c) =
    ∑ i, ∑ j, ∑ k, φ (frame a i) * φ (frame b j) * φ (frame c k) * (∂ᵣ).nabla2 G U T i j k := by
  unfold Framed at hh
  have hd := congrArg (dir a) (hh b c)
  simp only [dir_mul, dir_base, dir_embed, dir_sum] at hd
  unfold dir at hd
  unfold Null.first Null.corr Diff.nabla2
  xtens (M) [hd, spacetime.log, hh, spacetime.frame_der, Gamma_def M]

lemma Framed.second (hh : Framed h T) (a b c d) :
    F * embed (Null.second h a b c d) =
    ∑ i, ∑ j, ∑ k, ∑ l,
      φ (frame a i) * φ (frame b j) * φ (frame c k) * φ (frame d l) *
      (∂ᵣ).nabla3 G U ((∂ᵣ).nabla2 G U T) i j k l := by
  have hd := congrArg (dir a) (hh.first b c d)
  simp only [dir_mul, dir_base, dir_embed, dir_sum] at hd
  unfold dir at hd
  rw [Null.second, Null.first]
  unfold Null.corr Diff.nabla3
  xtens (M) [hd, spacetime.log, hh.first, spacetime.frame_der, Gamma_def M]

lemma Framed.ric (hh : Framed h T) (sh : ∀ i j, h i j = h j i)
    (st : Diff.Symm T) : Doubled (Null.ric h) ((∂ᵣ).dRic G U T) := by
  intro a b
  unfold Null.ric
  apply cancel_F M
  -- Reorder mixed terms to match dRic_nabla.
  have swap i j :
      Null.second h i a j b + Null.second h i b j a =
      Null.second h i a b j + Null.second h i b a j := by
    rw [Null.second_symm sh i a j b, Null.second_symm sh i b j a]
  simp only [swap]
  simp only [Diff.dRic_nabla _ (pair M) st]
  xtens (M) [hh.second, contraction M]

def reverseTrace (T : Pairing (Ext M)) :=
  T - (ER.half * Diff.trace U T) • G

lemma div_sub (A B : Pairing (Ext M)) (i) :
    (∂ᵣ).div2 G U (A-B) i = (∂ᵣ).div2 G U A i - (∂ᵣ).div2 G U B i := by
  unfold Diff.div2 Diff.nabla2
  simp only [Pi.sub_apply, Diff.sub]
  tens_ring

/-- Divergence test on unnormalized equations. Input framed, doubled. -/
lemma emb_test (hh : Doubled h T) (i) :
    embed (test h i) = F * (2 * (∂ᵣ).div2 G U (reverseTrace T) i) := by
  unfold Doubled at hh
  let z := spacetime.over • h
  let S := fun a b => 2 * T a b
  have hz : Framed z S := by
    intro a b
    simp only [z, Pi.smul_apply, S]
    xtens (M) [hh, spacetime.unit]
  have hn (a b c) : (∂ᵣ).nabla2 G U S a b c = 2 * (∂ᵣ).nabla2 G U T a b c := by
    unfold Diff.nabla2
    simp only [S, Diff.mul, Diff.ofNat]
    tens_ring
  rw [reverseTrace, div_sub, Diff.div2_smul_metric _ (pair M),
    Diff.mul, ER.half, Diff.rat, Diff.trace_nabla _ (pair M)]
  unfold test Null.gauge Diff.trace Diff.div2
  xtens (M) [hz.first, hn, contraction M, dual_frame]

/-! ## Covectors and scalars -/

omit [Model M] in
lemma down_emb (v : I → M) (a) :
    F * embed (down v a) =
      ∑ i, φ (frame a i) * Diff.mv G (lift v) i := by
  unfold down Diff.mv lift
  simp only [G_eq]
  xtens (M) [← spacetime.metric, dual_frame]

lemma grad_emb (v : I → M) (a b) :
    F * embed (Null.grad (down v) a b + spacetime.rate a • down v b) =
      ∑ i, ∑ j, φ (frame a i) * φ (frame b j) *
        (∂ᵣ).nabla1 G U (Diff.mv G (lift v)) i j := by
  have hd := congrArg (dir a) (down_emb v b)
  simp only [dir_mul, dir_base, dir_embed, dir_sum] at hd
  unfold dir at hd
  unfold Null.grad Diff.nabla1
  xtens (M) [hd, spacetime.log, down_emb v, spacetime.frame_der, Gamma_def M]

lemma framed_lie (v : I → M) :
    Framed (Null.lie (down v)) ((∂ᵣ).lie (lift v) G) := by
  intro a b
  rw [Null.lie, map_add, mul_add, grad_emb, grad_emb]
  simp only [Diff.nabla1_lower _ (pair M), Diff.lie_nablaV _ (pair M)]
  tens_ring [(pair M).symm]

lemma wave_emb (x : M) :
    embed (Null.wave x) = F * (∂ᵣ).box G U (embed x) := by
  have h (a b) := congrArg (dir a)
    ((dir_embed b x).symm.trans (dir_def b (embed x)))
  simp only [dir_embed, dir_sum, dir_mul, dir_base] at h
  unfold dir at h
  have hx (c) := (dir_embed c x).symm.trans (dir_def c (embed x))
  unfold Null.wave Geometry.trace Diff.box Diff.trace Diff.hess Diff.nabla1
  xtens (M) [h, hx, spacetime.frame_der, contraction M, Gamma_def M]

/-! ## Physical variations -/

def variation (x : Ten M) := unpack (σ₂ • lift x)

omit [Model M] in
lemma variation_framed (x : Ten M) :
    Framed (toFrame x) (variation x) := by
  intro a b
  unfold toFrame fr variation lift unpack
  simp only [Pi.smul_apply, smul_eq_mul]
  have h : spacetime.factor * invDepth = sigma^2 := by
    change (_ * depth) * _ = _
    tens_ring [depth_unit]
  xtens (M) [h]

lemma variation_J (v : I → M) :
    variation (kit.J v) = (∂ᵣ).lie (lift v) G := by
  rw [variation, lift_J]
  exact (exact_bg M).J_eq (inverse M) (scaled M) _

variable (M) in
lemma lie_ok : kit.LieOK M := by
  intro v
  have h := variation_framed (kit.J v)
  rw [variation_J] at h
  funext a b
  apply emb_inj
  apply cancel_F M
  rw [h a b, framed_lie v a b]

lemma ric_emb (x : Ten M) : Doubled (Null.ric (toFrame x)) ((∂ᵣ).dRic G U (variation x)) :=
  (variation_framed x).ric (toFrame_symm x) (unpack_swap _)

lemma couple_emb (y : I → M) :
    Doubled (kit.couple y) (unpack (Raw.rev (j₀).g u₀ ((j₀).B ∂ᵣ u₀ (lift y)))) := by
  intro a b
  change embed (fr (unpack (fixup y)) a b) = _
  have e (i) := congrFun (lift_fixup y) i
  unfold lift at e
  simp only [fr, unpack, map_sum, embed_smul, map_mul, e]
  rfl

omit [Model M] in
lemma reverse_packed (x : Ten (Ext M)) :
    reverseTrace (unpack x) = unpack (Raw.rev (j₀).g u₀ x) := by
  funext i j
  simp only [reverseTrace, Raw.rev, Diff.trace, Raw.tr, unpack, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  tens_ring [scale_unit M]

omit [Model M] in
lemma mulAux_r : φ Model.mulAux * r₀ = -φ depth := by
  rw [r_def]
  unfold mulAux
  xtens (M) [time_unit]

lemma c_test (y : I → M) : test (kit.couple y) = kit.wc y := by
  funext i
  apply emb_inj
  rw [emb_test (couple_emb y), reverse_packed, (inverse M).rev_rev,
    Kit.wc, Pi.smul_apply, embed_smul]
  change _ = _ * lift _ i
  rw [lift_c, (exact_bg M).cAux_eq (inverse M),
    (exact_bg M).divergence_eq (inverse M) (scaled M), Pi.smul_apply, Pi.smul_apply]
  have e : F = σ₂ * φ depth := map_mul ..
  tens_ring [mulAux_r (M := M), e]

lemma x_C (v : I → M) : toX (kit.C (kit.J v)) = kit.wx v := by
  funext i
  apply emb_inj
  rw [Kit.wx, Pi.smul_apply, embed_smul]
  change _ = _ * lift _ i
  rw [lift_x, (exact_bg M).xAux_eq (inverse M) (scaled M).closed,
    ← lift_J, ← lift_C, Pi.smul_apply]
  simp only [Raw.mv, lift, toX, u_def]
  xtens (M) [mulAux_r (M := M)]

omit [Model M] in
lemma trace_zero (A : Pairing (Ext M)) : Diff.trace A 0 = 0 := by simp [Diff.trace]

omit [Model M] in
lemma read_source {f : Ten M} {R : Pairing (Ext M)} {Y : Ten (Ext M)}
    {r y : Pairing M} (hr : Doubled r R) (hy : Doubled y (unpack Y))
    (s : Diff.Symm R) (hf : lift f = (-2 * r₀) • (pack R + Y)) :
    source f = r + y := by
  rw [r_def] at hf
  have e (i j) : embed (unpack f i j) =
      (-2 * φ invTime) * (R i j + unpack Y i j) := by
    rw [← unpack_pack_eq s]
    exact congrArg (fun x => unpack x i j) hf
  funext a b
  apply emb_inj
  rw [Pi.add_apply, Pi.add_apply, map_add, hr a b, hy a b]
  simp only [source, fr, Pi.smul_apply]
  xtens (M) [e, time_unit]

/-! ## Vacuum -/

variable (hv : Ghost M defects)
include hv

lemma vacuum : (∂ᵣ).ric G U = 0 := by
  rw [(exact_bg M).ric_vacuum (inverse M) (scaled M) (time M)
    (F_zero hv) (C_zero hv) (f_eq M), lam_eq, zero_smul]
  rfl

lemma vacuum_ein : (∂ᵣ).ein G U = 0 := by
  funext i j
  rw [Diff.ein, Diff.scal, vacuum hv]
  rw [trace_zero, zero_mul, zero_mul, sub_zero]

lemma reverse_dRic : reverseTrace ((∂ᵣ).dRic G U T) = (∂ᵣ).dEin G U T := by
  funext i j
  rw [Diff.dEin, Diff.dScal, Diff.scal, vacuum hv]
  rw [trace_zero, trace_zero, zero_mul, zero_mul, sub_zero, zero_add,
    mul_comm (Diff.trace ..)]
  rfl

lemma bianchi (x : Ten M) : test (Null.ric (toFrame x)) = 0 := by
  funext i
  apply emb_inj
  rw [emb_test (ric_emb x), reverse_dRic hv,
    Diff.dEin_bianchi _ (pair M) (show Diff.Symm (variation x) from unpack_swap _),
    vacuum_ein hv]
  simp [Diff.dDiv2, Diff.nabla2]

lemma ric_J (v : I → M) : Null.ric (toFrame (kit.J v)) = 0 := by
  funext a b
  apply emb_inj
  rw [ric_emb _ a b, variation_J, Diff.dRic_lie _ (pair M), vacuum hv]
  simp [Diff.lie]

lemma red (x : Ten M) :
    source (kit.wave .red x) = Null.ric (toFrame x) + kit.couple (kit.C x) := by
  apply read_source (ric_emb x) (couple_emb (kit.C x))
    ((∂ᵣ).dRic_symm (pair M) (unpack_swap _))
  rw [lift_red, (exact_bg M).linF_vacuum (inverse M) (scaled M) (time M)
    (F_zero hv) (C_zero hv) (f_eq M), lam_eq, zero_smul, sub_zero, ← lift_C]
  rfl

end

/-!
# Classification of the auxiliary waves

Each auxiliary after normalization equals negative frame wave
plus a d first-order matrix and s zeroth-order matrix, in a model
satisfying the defect assumptions. Indeed the charge C vanishes,
so the tension arguments in first and zeroth order can be dropped,
and the (contracted) connection adjustment can be read from prescribed
data without derivatives of the metric. We explicitly classify the
remaining terms using their polynomial weights.
-/

section

variable {R S : Type} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]

namespace Bg
variable (b : Bg R)

def tracePart (dx : Four (Four R)) : Four R :=
  ∑ k, Raw.trConn b.u b.j.a 0 k • dx k

def cDrift : Action I I R := fun x =>
  b.tracePart (grad x) +
    (Raw.cFirst b.j.g b.u b.j.a 0 (grad x) + Raw.cPot b.j.g b.u b.j.p b.j.a b.j.da (val x))

def xDrift : Action I I R := fun x =>
  b.tracePart (grad x) +
    (Raw.xFirst b.u b.j.a 0 (grad x) + Raw.xPot b.u b.j.a b.j.da 0 (val x))

variable (f : R →ₐ[ℚ] S)

lemma cDrift_map : Carries f b.cDrift (b.map f).cDrift where
  linear := by unfold cDrift grad val tracePart; polylinear
  natural _ _ := by unfold cDrift grad val tracePart; polygraph f

lemma xDrift_map : Carries f b.xDrift (b.map f).xDrift where
  linear := by unfold xDrift grad val tracePart; polylinear
  natural _ _ := by unfold xDrift grad val tracePart; polygraph f

end Bg

/-! Weights of drift coefficients. -/

/-- Rough degree; degree one allows a single s factor. -/
def p : PolyRel Unit Coef Coef := JustLinear.poly {
  base _ y := Tag 0 .d y
  linear _ y := Tag 0 .s y
  zero := .zero
  zero_linear := .zero
  rat := .rat
  add := Tag.add
  add_linear := Tag.add
  mul := Tag.mul
  mul_linear := Tag.mul
}

abbrev good (d : ℤ) (x) := p.rel d (fun _ => x) x

def weight (d : Option I) : ℤ := d.elim 1 (fun _ => 0)

/-- Grade allowance for drift coefficients: one for values,
none for derivative slots. -/
def Nice (A : Action I I Coef) : Prop := ∀ d i j, good (weight d) (probe A d i j)

lemma spike_good (d) (j : I) (e i) : good 0 (spike d j e i) := by
  simp only [spike, Pi.single_apply, ite_apply, Pi.zero_apply]
  unfold good
  polyrel

lemma spike_weight (d) (j : I) (e i) : good (weight d) (spike d j e i) := by
  cases d
  · exact Tag.relax (spike_good ..)
  · exact spike_good ..

lemma bothNice : Nice background.cDrift ∧ Nice background.xDrift := by
  -- Prepare the weights for polynomial transfer.
  have hu (i) : good 0 (background.u i) := by
    induction i using Sym2.inductionOn with
    | _ k l =>
        change good _ (unpack _ k l)
        rw [background_u]
        exact Tag.contra ..
  have ha (i) : good 0 (background.j.a i) := Tag.aux _
  have hgrad (d) (j : I) (k i) : good (weight d) (grad (spike d j) k i) := spike_weight ..
  constructor
  · -- The potential here can cost a derivative of the metric. Unfold cPot
    -- for a more refined count, slotting dg, da and the conformal term z
    -- at degree one. Put values one degree below target (OK at weight 0
    -- because then we're probing first-order coefficients, with value zero).
    have hg (i) : good 0 (background.j.g i) := Tag.covariant _
    have hp (i j) : good 1 (background.j.p i j) := Tag.dg ..
    have hd (i j) : good 1 (background.j.da i j) := Tag.relax (Tag.daux ..)
    have hz (i) : good 1 (Raw.z background.j.a i) := Tag.relax (ha _)
    have hv (d) (j : I) (i) : good (weight d - 1) (val (spike d j) i) := by
      cases d
      · exact spike_good ..
      · simpa [spike, val] using p.zero _
    intro d i j
    unfold good at *
    simp only [probe, Bg.cDrift, Bg.tracePart, Raw.cPot]
    polyrel
  · have hd (i j) : good 0 (background.j.da i j) := Tag.daux ..
    have hv (d) (j : I) (i) : good (weight d) (val (spike d j) i) := spike_weight ..
    intro d i j
    unfold good at *
    simp only [probe, Bg.xDrift, Bg.tracePart]
    polyrel

lemma depthDual (k a) : Tag 0 .d (depth * dual k a) := by
  rw [dual, ← mul_assoc, depth_unit, one_mul]
  exact .sum fun _ => .mul (.eta ..) (.sum fun _ => .mul (.cov ..) (.frame ..))

def Nice.aux {A} (h : Nice A) : Model.Aux I where
  first i j a := -∑ k, probe A (some k) i j * (depth * dual k a)
  pot i j := -(depth * probe A none i j)
  d _ _ _ := .raise (.neg (.sum fun _ => .mul (h (some _) _ _) (depthDual ..))) (Nat.zero_le _)
  s _ _ := .raise (.neg (.mul .depth (h none _ _))) (Nat.zero_le _)

variable {M} [Model M]

lemma run_aux {A} (h : Nice A) {B} (hc : Carries φ A B) (y : I → M) (i) :
    embed (h.aux.run y i) = -embed (Null.wave (y i)) -
      φ depth * B (modelJet y) i := by
  rw [← run_probe hc.linear, Fintype.sum_option]
  simp only [← hc.probe_eq, modelJet, jet, Option.elim_none, Option.elim_some, d4, lift,
    pde_embed, Model.Aux.run, Nice.aux, der_eq]
  xtens (M) [dual_frame]

variable (hv : Ghost M defects)
include hv

lemma trace_eq (k) :
    Raw.trConn u₀ (j₀).a 0 k = ∑ i, ∑ j, unpack u₀ i j * (∂ᵣ).christ G U k i j := by
  rw [← C_zero hv, Inp.C, Raw.trConn_C (inverse M), Raw.tr,
    ← (exact_bg M).Gamma_eq (inverse M) (scaled M)]
  rfl

lemma principal_eq (y : I → M) (i) :
    embed (Null.wave (y i)) =
      φ depth * (Raw.wave u₀ (dd4 ∂ᵣ (lift y)) i -
        (actual M).tracePart (d4 ∂ᵣ (lift y)) i) := by
  have e (a b) : F * U a b = φ depth * unpack u₀ a b := by
    change φ (_ * depth) * (τ₂ * _) = _
    xtens! (M) [sigma2_unit]
  rw [wave_emb]
  unfold Diff.box Diff.trace Diff.hess Diff.nabla1 Raw.wave dd4 Bg.tracePart
  simp only [Finset.sum_apply, Pi.smul_apply, d4, lift]
  tens_ring [e, trace_eq hv]

lemma dC_zero : (j₀).dC u₀ = 0 := by
  rw [(exact_bg M).dC_eq (inverse M), C_zero hv]
  funext a i; exact (∂ᵣ).zero _

lemma runs {A} (h : Nice A) {B} (hc : Carries φ A B) (y : I → M)
    (z : I → M) (low : I → Ext M)
    (hLow : B (modelJet y) = (actual M).tracePart (d4 ∂ᵣ (lift y)) + low)
    (hz : lift z = r₀ • (Raw.wave u₀ (dd4 ∂ᵣ (lift y)) + low)) :
    h.aux.run y = mulAux • z := by
  funext i
  apply emb_inj
  rw [run_aux h hc, principal_eq hv, hLow, Pi.add_apply, Pi.smul_apply, embed_smul]
  change _ = _ * lift z i
  rw [hz, Pi.smul_apply, Pi.add_apply]
  tens_ring [mulAux_r (M := M)]

lemma c_aux : bothNice.1.aux.run = kit.wc (M := M) := by
  funext y
  refine runs hv bothNice.1 (background.cDrift_map φ) y _ _ ?_ (lift_c y)
  rw [Inp.cLow, C_zero hv]; rfl

lemma x_aux : bothNice.2.aux.run = kit.wx (M := M) := by
  funext y
  refine runs hv bothNice.2 (background.xDrift_map φ) y _ _ ?_ (lift_x y)
  rw [Inp.xLow, C_zero hv, dC_zero hv]; rfl

lemma bridge : kit.Bridge M where
  red := red hv
  bianchi := bianchi hv
  pure := ric_J hv
  c := c_test
  x := x_C
  aux_c := ⟨_, c_aux hv⟩
  aux_x := ⟨_, x_aux hv⟩

end
end Regular
end

-- end internal

open ER

public section

/-- A universal axial reduction. This packages a plan for each shape,
certificates of compatibility, and identities describing the encoding. -/
def reduction : Reduction design := /-impl-/
  Classical.choice (Classical.epsilon_spec
    (Model.assemble Regular.kit Regular.realization Regular.lie_ok (fun _ => Regular.bridge)))

/-- Agreement for two copies. -/
theorem Represents.pair {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {O : Ops (X 4 → V)} {B U}
    {k} {P : Plan k} (hP : Represents P) (hO : O.On B U)
    {x} (hx : x ∈ U) {T : Twin k.Idx} {A : Wave.LinearEq k.Idx}
    (diag : T.diag (B.y x) = B.wave k (B.y x)) (off : A x = T.off (B.y x))
    {u : Twin.Field k.Idx V} {h} (hh : Rel B x u h) (i) :
    P.phys2 O (O.couple A) h i x = T.act u (B.y x) i := /-impl-/ by
  have hr (b) : Rel B x (Twin.row b u) (physicalCopy h b) :=
    ⟨CAt.pi_iff.mpr (fun _ => CAt.pi_iff.mp hh.c2 _), fun _ => hh.eq _⟩
  have h₁ (b i) : P.phys O (physicalCopy h b) i x =
      Twin.single T.diag (Twin.row b u) (B.y x) i := by
    rw [hP hO hx (hr b)]
    simp only [Twin.single, diag]
  rcases i with ⟨_ | _, i⟩
  · exact h₁ false i
  · change (P.phys _ _ i - O.couple A _ i) x = _
    rw [Pi.sub_apply, h₁, Regular.at_couple hO hx (hr false), off]
    rfl

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial
