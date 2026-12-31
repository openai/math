module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcImplicit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SmallFix
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcX
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Simple
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Variation
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Box
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEJoint
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDot
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# A short Hamilton–Jacobi solver

Deterministic graph computed by local inversion of characteristics.
**Anisotropic** sharp joint estimates for tiny Hamiltonian on fixed
boxes (also auxiliary high-order mode). Used with Hamiltonians lifted
to periodic envelope space.

The main results are PDE and estimates for `HJ.graph` under
`HJ.Tube` hypotheses.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Warp

set_option autoImplicit false

open scoped Dominance Est
open scoped Accelerate FastAdditive

open Set Function Filter Topology Ode Gauge

/-! ## Anisotropic tiny flow estimates -/

variable {G : Gauge}
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E I] [Fintype I]
  {x : ℋ E} {c : ℋ (I → ℝ)} {s t M τ ε : ℋ ℝ} {k l : ℕ∞}

omit [Fintype I] in
public lemma scale_drift {f : ℋ (E → ℝ)} (hf : G.Drift k f x c s)
    (t : ℋ ℝ) : G.Drift k (fun y => t * f y) x c (t * s) :=
  hf.map (L := t • ContinuousLinearMap.id ℝ ℝ) (by est; dominance)

namespace Tiny
open scoped Price

variable {v : ℋ (ℝ → E → E)}

/-- Isotropic first: velocity tiny at order k (time cost τ), and
extra drift control at order l (boxes shrunk by factor M).
Then the flow displacement has the same properties.
Use `short_flow` to get both sharp results and linear propagator
control. The latter then permits the higher-order `drift_of_prop`.
-/
lemma iso (hk : 1 ≤ k) (hl : 1 ≤ l) (he : ¬ G.Dom (1 : ℋ ℝ) ε)
    (ht : G.Dom (t - s) 1) (hτ : G.Dom (1 : ℋ ℝ) τ) (hM : G.Dom (1 : ℋ ℝ) M)
    (hv : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) → ∀ y : ℋ E, G.Dom (y - x) 1 →
      G.Sym k (uncurry v) (r, y) (Sum.elim (fun _ => τ) fun _ => 1) ε ∧
      G.Drift l (uncurry v) (r, y) (Sum.elim (fun _ => τ * M) fun _ => M) M⁻¹) :
    Ev (Flows v s t x) ∧
      G.Sym k (fun z : ℝ × E => flow v s z.1 z.2 - z.2) (t, x)
        (Sum.elim (fun _ => τ) fun _ => 1) ε ∧
      G.Drift l (fun z : ℝ × E => flow v s z.1 z.2 - z.2) (t, x)
        (Sum.elim (fun _ => τ * M) fun _ => M) M⁻¹ := by
  have h := short_flow (G := G) (s := s) (t := t) (R := 1) (V := ε)
    (τ := τ) (v := v) (x := x) hk (d := 1) (Ev.all one_ne_zero)
    (fun r hr z hz => (hv r hr z (by dominance only [hz])).1)
    (by dominance only [he, hτ]) (by dominance only [he, ht]) (by dominance only [he, ht])
  refine ⟨h.flows, ?_, ?_⟩
  · exact (h.joint ε (by dominance only [ht]) (by dominance only [hτ])).comp
      ((Fits.const s).prodMk Fits.id)
  have hm : Ev (M ≠ 0) := by dominance only [hM]
  refine Drift.sub ?_ (Fits.id.snd.drift hm)
  refine (drift_of_prop (τ := τ * M) hl h.flows hm
    (Mass.const (B := 1) (by dominance only [ht])) ?_ h.prop
    t (.all right_mem_uIcc)).comp ((Fits.const s).prodMk Fits.id)
  intro r hr
  obtain ⟨hs, hd⟩ := hv r hr _ ((h.path r hr).trans (by dominance only [he, ht]))
  refine ⟨(hd.mono (by dominance only [hτ, hM])).sym ?_, ?_⟩
  · exact hs.val.trans (by dominance only [he, hτ, hM])
  · exact (hd.comp ((Fits.const r).prodMk Fits.id)).mono (by dominance only)

omit [Axes E I] [Fintype I] in
lemma pull (L : E ≃L[ℝ] E) (v w : ℝ → E → E) (e : ∀ s x, v s x = L.symm (w s (L x)))
    (s t : ℝ) (x : E) (h : Flows w s t (L x)) :
    Flows v s t x ∧ L (flow v s t x) = flow w s t (L x) := by
  have hreg (r : ℝ) (y : E) (hw : Regular w r (L y)) : Regular v r y := by
    have e' : uncurry v = L.symm ∘ uncurry w ∘ (fun p => (p.1, L p.2)) :=
      funext (fun _ => e _ _)
    constructor
    · have c (p : ℝ × E) : ContinuousAt (fun q : ℝ × E => (q.1, L q.2)) p := by fun_prop
      rw [e']
      filter_upwards [(c (r, y)).eventually hw.1] with p hp
      exact L.symm.continuous.continuousAt.comp (hp.comp (x := p) (c p))
    · obtain ⟨B, hB⟩ := hw.2
      refine ⟨‖L.symm.toContinuousLinearMap‖ * |B| * ‖L.toContinuousLinearMap‖, ?_⟩
      have c : ContinuousAt (fun p : ℝ × E × E => (p.1, L p.2.1, L p.2.2)) (r, y, y) :=
        by fun_prop
      filter_upwards [c.eventually hB] with p hp
      rw [e, e]
      refine (L.symm.toContinuousLinearMap.dist_le_opNorm _ _).trans ?_
      have hh : dist (L p.2.1) (L p.2.2) ≤ ‖L.toContinuousLinearMap‖ * dist p.2.1 p.2.2 :=
        L.toContinuousLinearMap.dist_le_opNorm _ _
      price
  have hz : Sol v (fun r => L.symm (flow w s r (L x))) (uIcc s t) := by
    intro r hr
    obtain ⟨hr, hd⟩ := h.sol r hr
    refine ⟨hreg _ _ (by simpa), ?_⟩
    rw [e, L.apply_symm_apply]
    exact L.symm.hasFDerivAt.comp_hasDerivWithinAt r hd
  exact ⟨by simpa [flow_self] using hz.flows,
    by simpa [flow_self] using congrArg L hz.flow_eq⟩

open Axes (coord)

lemma diagonal (c : I → ℝ) (hn : ∀ i, c i ≠ 0) :
    ∃ L : E ≃L[ℝ] E, ∀ i x, coord i (L x) = c i * coord i x := by
  let A : (I → ℝ) ≃L[ℝ] (I → ℝ) :=
    .piCongrRight (fun i => ContinuousLinearEquiv.smulLeft (Units.mk0 _ (hn i)))
  refine ⟨(Axes.repr E).trans (A.trans (Axes.repr E).symm), fun i x => ?_⟩
  exact congrFun ((Axes.repr E).apply_symm_apply (A (Axes.repr E x))) i

lemma fits_diag {L : ℋ (E ≃L[ℝ] E)} {d e : ℋ (I → ℝ)}
    (hL : Ev (∀ i x, coord i (L x) = d i * coord i x))
    (hn : ∀ i, Ev (c i ≠ 0))
    (he : ∀ i, G.Dom (d i * e i) (c i)) :
    G.Fits k L x c e := by
  refine Fits.of_coord fun i => ⟨d i * (c i)⁻¹, ?_, by dominance [he i, hn i]⟩
  have hi : G.Drift k (fun y => coord i y) x c (c i)⁻¹ :=
    .coord_self _ (by dominance [hn i])
  exact (scale_drift hi (d i)).congr (by evt [hL] with h; exact .of_forall (h i))

/-- Anisotropic version. Each component of the velocity has its own
smallness scale (width for that component × ε), likewise for drift.
Normalize by a diagonal equivalence L on state space. -/
lemma short (hk : 1 ≤ k) (hl : 1 ≤ l) (he : ¬ G.Dom (1 : ℋ ℝ) ε)
    (ht : G.Dom (t - s) 1) (hτ : G.Dom (1 : ℋ ℝ) τ) (hM : G.Dom (1 : ℋ ℝ) M)
    {d : ℋ (I → ℝ)} (hd : Ev (∀ i, d i = c i * M)) (hc : Ev (∀ i, c i ≠ 0))
    (hv : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) → ∀ y : ℋ E, G.Box c (y - x) 1 → ∀ i,
      G.Sym k (fun z => coord i (uncurry v z)) (r, y) (Sum.elim (fun _ => τ) c) (ε / c i) ∧
      G.Drift l (fun z => coord i (uncurry v z)) (r, y)
        (Sum.elim (fun _ => τ * M) d) (d i)⁻¹) :
    Ev (Flows v s t x) ∧ ∀ i,
      G.Sym k (fun z : ℝ × E => coord i (flow v s z.1 z.2 - z.2))
        (t, x) (Sum.elim (fun _ => τ) c) (ε / c i) ∧
      G.Drift l (fun z : ℝ × E => coord i (flow v s z.1 z.2 - z.2))
        (t, x) (Sum.elim (fun _ => τ * M) d) (d i)⁻¹ := by
  have cn (i) : Ev (c i ≠ 0) := hc.mono fun h => h i
  have di (i) : Ev (d i = c i * M) := hd.mono fun h => h i
  obtain ⟨L, hL⟩ : ∃ L : ℋ (E ≃L[ℝ] E), Ev (∀ i x, coord i (L x) = c i * coord i x) :=
    Ev.exists_iff.mp (hc.mono (diagonal c))
  have hL' : Ev (∀ i x, coord i (L.symm x) = (c i)⁻¹ * coord i x) := by
    evt [hc, hL] with hc hL
    intro i x
    rw [← L.apply_symm_apply x, hL, L.symm_apply_apply, inv_mul_cancel_left₀ (hc i)]
  let w : ℋ (ℝ → E → E) := fun r y => L (v r (L.symm y))
  -- Pass the velocity estimates to w and apply the isotropic result.
  obtain ⟨hf, hs, hh⟩ := iso (v := w) (x := L x) hk hl he ht hτ hM (by
    intro r hr y hy
    have h := hv r hr (L.symm y) (fun i => by
      have : Ev (c i * coord i (L.symm y - x) = coord i (y - L x)) := by
        evt [hL] with h
        rw [← h, map_sub, L.apply_symm_apply]
      dominance! only [this, hy.clm (coord i)])
    constructor
    · refine Sym.of_coord fun i => ?_
      refine ((Sym.mul (.const (a := c i) .refl) ((h i).1.comp
        (f := fun z : ℝ × E => (z.1, L.symm z.2)) ?_)).mono ?_).congr ?_
      · exact Fits.id.fst.prodMk ((fits_diag hL' (fun _ => by dominance only)
          (fun _ => by dominance only)).comp Fits.id.snd)
      · dominance only
      · exact hL.mono fun h => .of_forall fun z => h i _
    · refine Drift.of_coord fun i => ?_
      refine ((scale_drift ((h i).2.comp (f := fun z : ℝ × E => (z.1, L.symm z.2)) ?_)
        (c i)).mono ?_).congr (hL.mono fun h => .of_forall fun z => h i _)
      · exact Fits.id.fst.prodMk ((fits_diag hL' (fun _ => by dominance only [hM])
          (fun i => by dominance only [di i])).comp Fits.id.snd)
      · dominance only [di i])
  -- Pull back both existence and joint estimates for the flow.
  have e [Cur] (s x) : v s x = L.symm (w s (L x)) := by simp [w]
  refine ⟨hf.mono fun h => (pull L v w e _ _ _ h).1, fun i => ?_⟩
  have eg : Ev (∀ᶠ z : ℝ × E in 𝓝 (t, x), coord i (flow v s z.1 z.2 - z.2) =
      (c i)⁻¹ * coord i (flow w s z.1 (L z.2) - L z.2)) := by
    evt [hf, hL'] with h hL'
    let : FiniteDimensional ℝ E := Axes.finiteDimensional
    let : CompleteSpace E := FiniteDimensional.complete ℝ E
    have ct : ContinuousAt (fun z : ℝ × E => (s, z.1, L z.2)) (t, x) := by fun_prop
    filter_upwards [ct.eventually h.eventually] with z hz
    rw [← (pull L v w e _ _ _ hz).2, ← map_sub, ← hL', L.symm_apply_apply]
  constructor
  · refine ((Sym.mul (.const (a := (c i)⁻¹) .refl) ((hs.coord i).comp
      (f := fun z : ℝ × E => (z.1, L z.2)) ?_)).mono ?_).congr (by exact eg)
    · exact Fits.id.fst.prodMk ((fits_diag hL cn (fun _ => by dominance only)).comp Fits.id.snd)
    · dominance only
  · refine ((scale_drift ((hh.coord i).comp (f := fun z : ℝ × E => (z.1, L z.2)) ?_) (c i)⁻¹).mono
      ?_).congr (by exact eg)
    · exact Fits.id.fst.prodMk ((fits_diag hL (fun i => by dominance only [cn i, di i, hM])
        (fun i => by dominance only [di i])).comp Fits.id.snd)
    · dominance only [di i]

end Tiny

/-! ## Hamilton–Jacobi characteristics -/

namespace HJ
open Extensions

@[expose] public section

abbrev Y := X 2
abbrev Param := ℝ × ℝ × ℝ
/-- Coordinates `(q,y,z,p)`: parameters, screen position, graph value, gradient.
Base coordinates are `(t,q,y)`; full coordinates `(t,q,y,z,p)`. -/
abbrev State := Param × Y × ℝ × Y
abbrev Base := ℝ × Param × Y
abbrev Full := ℝ × State
abbrev Ham := Full → ℝ

abbrev PIx := Unit ⊕ Unit ⊕ Unit
abbrev SIx := PIx ⊕ Fin 2 ⊕ Unit ⊕ Fin 2
abbrev FIx := Unit ⊕ SIx

abbrev yIx (i : Fin 2) : FIx := .inr (.inr (.inl i))
abbrev zIx : FIx := .inr (.inr (.inr (.inl ())))
abbrev pIx (i : Fin 2) : FIx := .inr (.inr (.inr (.inr i)))

def Hp (H : Ham) (w : Full) : Y := fun i => pd (pIx i) H w
def Hy (H : Ham) (w : Full) : Y := fun i => pd (yIx i) H w
def Hz (H : Ham) (w : Full) : ℝ := pd zIx H w

/-- Characteristic velocity for `∂t φ = H(t,q,y,φ,∇φ)`. -/
def vel (H : Ham) (w : Full) : State :=
  let p := w.2.2.2.2
  (0, -Hp H w, H w + p ⬝ᵥ (-Hp H w), Hy H w + Hz H w • p)

abbrev path (H : Ham) := flow (Function.curry (vel H))

def start (q : Param) (y : Y) : State := (q, y, 0, 0)

def lift (a : Base × Y) : Full :=
  (a.1.1, start a.1.2.1 (a.1.2.2 + a.2))

def displace (H : Ham) (s : ℝ) (w : Full) : State :=
  path H s w.1 w.2 - w.2

def error (H : Ham) (s : ℝ) (a : Base × Y) : Y :=
  -(displace H s (lift a)).2.1

/-- Shift from target to initial point on the screen. Deterministic
rule by iteration, not depending on box widths. To hit the target,
the correction must cancel the flow displacement. This is just
the fixed-point equation. -/
def foot (H : Ham) (s : ℝ) : Base → Y :=
  SmallFix.solve (error H s)

def seed (H : Ham) (s : ℝ) (x : Base) : State :=
  (lift (x, foot H s x)).2

def arrival (H : Ham) (s : ℝ) (x : Base) : State :=
  path H s x.1 (seed H s x)

/-- Graph solution for zero initial data. -/
def graph (H : Ham) (s : ℝ) (x : Base) : ℝ :=
  (arrival H s x).2.2.1

end

section Contact

variable {H : Ham} {s t : ℝ} {Z : State}

lemma expand (H : Ham) (w : Full) (V : State) (hv : V.1 = 0) :
    fderiv ℝ H w (0, V) =
      V.2.1 ⬝ᵥ Hy H w + (V.2.2.1 * Hz H w + V.2.2.2 ⬝ᵥ Hp H w) := by
  rw [fderiv_eq_sum]
  simp [Fintype.sum_sum_type, hv, Hz, Hy, Hp, dotProduct]

/-- The 1-form `dz − p·dy` on (fixed-parameter) state space.
Its Lie derivative along velocity is Hz times that same form. -/
def contact (Z V : State) := V.2.2.1 - Z.2.2.2 ⬝ᵥ V.2.1

lemma lie (V : State) (hv : V.1 = 0) (hc : CAt 1 H (t, Z)) (hd : CAt 1 (vel H) (t, Z)) :
    let W := fderiv ℝ (Function.curry (vel H) t) Z V
    let P := (vel H (t, Z)).2.2.2
    W.2.2.1 - (P ⬝ᵥ V.2.1 + Z.2.2.2 ⬝ᵥ W.2.1) = Hz H (t, Z) * contact Z V := by
  intro W P
  let z := fun r : ℝ => Z + r • V
  have dz : HasDerivAt z V 0 := hasDerivAt_affine ..
  have z0 : z 0 = Z := by simp [z]
  have df : HasDerivAt (fun r => H (t, z r)) (fderiv ℝ H (t, Z) (0, V)) 0 :=
    hc.diff1.along_path ((hasDerivAt_const _ t).prodMk dz) (by simp [z0])
  let v := Function.curry (vel H) t
  have dv : DifferentiableAt ℝ v Z := hd.diff1.comp (f := Prod.mk t) Z (by fun_prop)
  have dw : HasDerivAt (fun r => v (z r)) W 0 := dv.along_line V
  -- Use (velocity).z = H + p · (velocity).y
  have h := dw.snd_val.snd_val.fst_val.unique
    (df.add (dz.snd_val.snd_val.snd_val.dotProd dw.snd_val.fst_val))
  rw [h, expand _ _ _ hv, z0]
  change _ + (V.2.2.2 ⬝ᵥ (-Hp H (t, Z)) + _) - ((Hy H (t, Z) + Hz H (t, Z) • Z.2.2.2)
    ⬝ᵥ V.2.1 + _) = _
  rw [dotProduct_neg, add_dotProduct, smul_dotProduct, dotProduct_comm (Hy H _), smul_eq_mul]
  unfold contact
  ring

lemma param : (path H s t Z).1 = Z.1 := by
  by_cases h : Flows (Function.curry (vel H)) s t Z
  · have eq := ftc_uIcc (f' := fun _ => (0 : Param)) (s := s) (t := t)
      (f := fun r => (path H s r Z).1)
      (fun _ hr => (h.mono hr).hasDerivAt.fst_val.hasDerivWithinAt)
      intervalIntegrable_const
    simpa [path, flow_self, sub_eq_zero] using eq.symm
  · simp [path, flow, h]

variable (hf : Flows (Function.curry (vel H)) s t Z)
include hf

/-- Starting on the contact hyperplane, remain there. -/
lemma preserve (hc : ∀ r ∈ uIcc s t,
      CAt 1 H (r, path H s r Z) ∧ CAt 1 (vel H) (r, path H s r Z))
    (V : State) (hv : V.1 = 0) (hc0 : contact Z V = 0) :
    contact (path H s t Z) (fderiv ℝ (path H s t) Z V) = 0 := by
  let z := fun r => path H s r Z
  let v := fun r => fderiv ℝ (path H s r) Z V
  -- v is a variation with zero parameter component.
  have hj (r) (hr : r ∈ uIcc s t) :
      ∀ u ∈ uIcc s r, Joint 1 (Function.curry (vel H)) u (z u) := fun u hu =>
    joint_of_contDiffAt (hc u (uIcc_subset_uIcc left_mem_uIcc hr hu)).2
  have hp (r) (hr : r ∈ uIcc s t) : (v r).1 = 0 := by
    have hd : CAt 1 (path H s r) Z := (hf.mono hr).contDiffAt_x (hj r hr)
    have hd' := hd.diff1.hasFDerivAt.fst
    rw [show (fun y => (path H s r y).1) = Prod.fst from funext fun _ => param] at hd'
    exact (DFunLike.congr_fun (hd'.unique hasFDerivAt_fst) V).trans hv
  -- Propagate contact via the scalar ODE with coefficient Hz.
  have hA : Coeff (fun r => Hz H (r, z r) • ContinuousLinearMap.id ℝ ℝ) s t := by
    intro r hr
    have cz : CAt 1 z r := ((hf.mono hr).contDiffAt
      (fun u hu => (hc u (uIcc_subset_uIcc left_mem_uIcc hr hu)).2)).comp
      (f := fun x => (s, x, Z)) r (by fun_prop)
    have ch : CAt 0 (Hz H) (r, z r) := (hc r hr).1.pd _ le_rfl
    exact (ch.comp r (contDiffAt_id.prodMk (cz.lower (by decide)))).smul
      (contDiffAt_const (c := ContinuousLinearMap.id ℝ ℝ))
  have vs : v s = V := by
    have e : path H s s = id := funext fun _ => flow_self
    simp [v, e]
  have hs : contact (z s) (v s) = 0 := by simpa [vs, z, path, flow_self]
  refine (hA.eq_prop_apply (f := fun u => contact (z u) (v u)) ?_).trans (by rw [hs, map_zero])
  intro r hr
  have dz : HasDerivAt z (vel H (r, z r)) r := (hf.mono hr).hasDerivAt
  have dv : HasDerivAt v (fderiv ℝ (Function.curry (vel H) r) (z r) (v r)) r := by
    simpa only [map_zero, add_zero] using!
      ((hf.mono hr).hasDerivAt_fderiv (hj r hr)).clm_apply (hasDerivAt_const _ V)
  change HasDerivWithinAt _ (Hz H (r, z r) * contact (z r) (v r)) _ _
  rw [← lie _ (hp r hr) (hc r hr).1 (hc r hr).2]
  exact (dv.snd_val.snd_val.fst_val.sub
    (dz.snd_val.snd_val.snd_val.dotProd dv.snd_val.fst_val)).hasDerivWithinAt

lemma path_joint (hc : ∀ r ∈ uIcc s t, CAt k (vel H) (r, path H s r Z)) :
    CAt k (uncurry (path H s)) (t, Z) :=
  (hf.contDiffAt hc).comp (f := Prod.mk s) _ (by fun_prop)

lemma path_diff (hd : DifferentiableAt ℝ (uncurry (path H s)) (t, Z)) (τ : ℝ) (V : State) :
    fderiv ℝ (uncurry (path H s)) (t, Z) (τ, V) =
      fderiv ℝ (path H s t) Z V + τ • vel H (t, path H s t Z) := by
  have dy := (hd.hasFDerivAt.comp _ (hasFDerivAt_prodMk_right _ _)).fderiv
  have dt := hd.along_left.unique hf.hasDerivAt
  rw [show (τ, V) = (0, V) + τ • ((1, 0) : Full) by simp, map_add, map_smul]
  exact congrArg₂ (· + ·) (DFunLike.congr_fun dy V).symm (congrArg (τ • ·) dt)

end Contact

lemma hit (H : Ham) (s : ℝ) (x : Base) (z : Y) :
    z = error H s (x, z) ↔ (path H s x.1 (lift (x, z)).2).2.1 = x.2.2 := by
  simp only [error, displace, lift, start, Prod.snd_sub, Prod.fst_sub]
  constructor <;> intro h <;> linear_combination (norm := abel) h

/-- Derivative in arbitrary fixed-parameter direction. The contact form
is 0 on the variation with fixed final time (`W` in the proof), by
preservation; and evaluates to H on the velocity. -/
lemma equation {H : Ham} {s : ℝ} {x : Base}
    (hg : DifferentiableAt ℝ (foot H s) x)
    (ha : ∀ᶠ w in 𝓝 x, (arrival H s w).2.1 = w.2.2)
    (hf : Flows (Function.curry (vel H)) s x.1 (seed H s x))
    (hc : ∀ r ∈ uIcc s x.1, CAt 1 H (r, path H s r (seed H s x)) ∧
      CAt 1 (vel H) (r, path H s r (seed H s x)))
    (τ : ℝ) (v : Y) :
    fderiv ℝ (graph H s) x (τ, 0, v) =
      τ * H (x.1, arrival H s x) + (arrival H s x).2.2.2 ⬝ᵥ v := by
  let D : Base := (τ, 0, v)
  let V := start 0 (v + fderiv ℝ (foot H s) x D)
  let L := fderiv ℝ (uncurry (path H s)) (x.1, seed H s x)
  let W := fderiv ℝ (path H s x.1) (seed H s x) V
  have hd := (path_joint hf fun r hr => (hc r hr).2).diff1
  have hi := (hasFDerivAt_id (𝕜 := ℝ) x)
  have ds := hi.snd.fst.prodMk ((hi.snd.snd.add hg.hasFDerivAt).prodMk
    (hasFDerivAt_const (0 : ℝ × Y) x))
  have ar := hd.hasFDerivAt.comp (f := fun w : Base => (w.1, seed H s w)) x
    (hi.fst.prodMk ds)
  have dz : fderiv ℝ (graph H s) x (τ, 0, v) = (L (τ, V)).2.2.1 :=
    DFunLike.congr_fun ar.snd.snd.fst.fderiv D
  have dy : (L (τ, V)).2.1 = v :=
    DFunLike.congr_fun (ar.snd.fst.unique (hi.snd.snd.congr_of_eventuallyEq ha)) D
  have cp := preserve hf hc V rfl (by simp [contact, V, seed, lift, start])
  change W.2.2.1 - (arrival H s x).2.2.2 ⬝ᵥ W.2.1 = 0 at cp
  rw [dz, ← dy, show L (τ, V) = W + τ • vel H (x.1, arrival H s x) from path_diff hf hd _ _]
  simp only [vel, Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst,
    dotProduct_add, dotProduct_smul, smul_eq_mul]
  linear_combination cp

/-! ## Box estimates

A Tube is anchored to a basepoint x. The region extends from initial
time s to target time x.1; the state box has fixed center, namely
`(x.q,x.y,0,0)`. These are *dominance* boxes, so include all bounded
multiples of widths (more precisely, offsets dominated in the
background gauge).

* Tiny Hamiltonian ⇒ tiny velocity ⇒ tiny flow displacement.
* In particular tiny change in screen position. The `SmallFix` equation
  is well-conditioned and the graph estimates follow by composition.
* If extra high bounds are given on the velocity, they propagate to
  graph estimates too. This is how we handle coarse bounds to higher
  order than in our sharp analysis.
-/

@[expose] public section

/-- Costs on each block (reciprocal widths). -/
structure Frame where
  t : ℝ
  q : PIx → ℝ
  y : ℝ
  z : ℝ
  p : ℝ

namespace Frame

abbrev state (d : Frame) : SIx → ℝ :=
  Sum.elim d.q (Sum.elim (fun _ => d.y) (Sum.elim (fun _ => d.z) fun _ => d.p))

abbrev full (d : Frame) : FIx → ℝ := Sum.elim (fun _ => d.t) d.state

abbrev base (d : Frame) : Unit ⊕ PIx ⊕ Fin 2 → ℝ :=
  Sum.elim (fun _ => d.t) (Sum.elim d.q fun _ => d.y)

def shrink (d : Frame) (M : ℝ) : Frame :=
  ⟨d.t * M, fun i => d.q i * M, d.y * M, d.z * M, d.p * M⟩

end Frame

def Region (G : Gauge) (s : ℋ ℝ) (x : ℋ Base) (d : ℋ Frame) (w : ℋ Full) : Prop :=
  Ev (w.1 ∈ uIcc s x.1) ∧ G.Box d.state (w.2 - start x.2.1 x.2.2) 1

/-- Hamiltonian small in its box. -/
structure Tube (G : Gauge) (k : ℕ∞) (H : ℋ Ham) (s : ℋ ℝ) (x : ℋ Base)
    (d : ℋ Frame) (ε : ℋ ℝ) : Prop where
  order : 1 ≤ k
  pos : Ev (∀ i, 0 < d.full i)
  dual : Ev (d.p = d.z / d.y)
  tiny : ¬ G.Dom (1 : ℋ ℝ) ε
  time : G.Dom (1 : ℋ ℝ) d.t
  duration : G.Dom (x.1 - s) 1
  small (w : ℋ Full) : Region G s x d w → G.Sym (k + 1) H w d.full (ε / d.z)

/-- Extra positive-derivative bounds on smaller boxes. -/
structure High (G : Gauge) (H : ℋ Ham) (s : ℋ ℝ) (x : ℋ Base) (d : ℋ Frame)
    (l : ℕ∞) (M : ℋ ℝ) : Prop where
  order : 1 ≤ l
  rate : G.Dom (1 : ℋ ℝ) M
  drift (w : ℋ Full) : Region G s x d w → ∀ i,
    G.Drift l (fun u => Axes.coord i (vel H u)) w (d.shrink M).full ((d.shrink M).state i)⁻¹

end

variable {x : ℋ Base} {H : ℋ Ham} {d : ℋ Frame} {w : ℋ Full}

lemma shrink_state (d : Frame) (M : ℝ) (i) : (d.shrink M).state i = d.state i * M := by
  rcases i with _ | _ | _ | _ <;> rfl

public lemma shrink_full (d : Frame) (M : ℝ) (i) : (d.shrink M).full i = d.full i * M := by
  cases i with
  | inl => rfl
  | inr i => exact shrink_state _ _ i

namespace Tube
open scoped EO
variable (hf : Tube G k H s x d ε)
include hf

lemma py : Ev (0 < d.y) := hf.pos.mono fun h => h (yIx 0)
lemma pz : Ev (0 < d.z) := hf.pos.mono fun h => h zIx
lemma pp : Ev (0 < d.p) := hf.pos.mono fun h => h (pIx 0)
lemma ps : Ev (∀ i, d.state i ≠ 0) := hf.pos.mono fun h i => (h (.inr i)).ne'

open scoped EstAuto in
public lemma velocity (hw : Region G s x d w) (i) :
    G.Sym k (fun u => Axes.coord i (vel H u)) w d.full (ε / d.state i) := by
  have h := hf.small w hw
  have hp : G.Sym k (Hp H) w d.full (ε / d.z * d.p) :=
    .pi fun i => h.pd (pIx i) le_rfl
  have hy : G.Sym k (Hy H) w d.full (ε / d.z * d.y) :=
    .pi fun i => h.pd (yIx i) le_rfl
  have hz : G.Sym k (Hz H) w d.full (ε / d.z * d.z) := h.pd zIx le_rfl
  have hm : G.Sym k (fun u => u.2.2.2.2) w d.full d.p⁻¹ := by
    have hn : Ev (d.p ≠ 0) := hf.pp.mono fun h => h.ne'
    apply (Fits.id.snd.snd.snd.snd.drift hn).sym
    simpa [start] using (Box.iso hn).mp hw.2.snd.snd.snd
  rcases i with i | i | _ | i
  · change G.Sym k (fun _ => Axes.coord i (0 : Param)) _ _ _
    simp only [map_zero]
    exact .const .zero
  · change G.Sym k _ _ _ (ε / d.y)
    exact (hp.neg.apply i).mono (by dominance [hf.py, hf.dual])
  · change G.Sym k (fun u => H u + u.2.2.2.2 ⬝ᵥ (-Hp H u)) _ _ (ε / d.z)
    est
  · change G.Sym k _ _ _ (ε / d.p)
    apply Sym.apply (f := fun u => Hy H u + Hz H u • u.2.2.2.2) _ i
    est [hf.py, hf.dual, hf.pp]

lemma high : High G H s x d k 1 where
  order := hf.order
  rate := .refl
  drift w hw i := by
    have hlo := (hf.velocity hw i).drift
    simp only [shrink_state, mul_one]
    exact (hlo.cost (fun j => by simp only [shrink_full, mul_one]; exact .refl)).mono
      (by dominance [hf.tiny])

lemma flow (hh : High G H s x d l M) (hw : Region G s x d w) :
    Ev (Flows (Function.curry (vel H)) s w.1 w.2) ∧ ∀ i,
      G.Sym k (fun u => Axes.coord i (displace H s u)) w d.full (ε / d.state i) ∧
      G.Drift l (fun u => Axes.coord i (displace H s u)) w (d.shrink M).full
        ((d.shrink M).state i)⁻¹ := by
  have hle : Ev (|w.1 - s| ≤ |x.1 - s|) := hw.1.mono abs_sub_left_of_mem_uIcc
  refine Tiny.short (t := w.1) hf.order hh.order hf.tiny (by dominance [hf.duration]) hf.time
    hh.rate (by evt []; exact shrink_state d M) hf.ps ?_
  intro r hr z hz i
  have h : Region G s x d (r, z) :=
    ⟨by evt [hw.1, hr] with hw hr; exact uIcc_subset_uIcc left_mem_uIcc hw hr,
      (hz.add hw.2).congr (by evt []; exact sub_add_sub_cancel ..)⟩
  exact ⟨hf.velocity h i, hh.drift _ h i⟩

lemma region (hw : Region G s x d w) :
    Region G s x d (w.1, path H s w.1 w.2) := by
  have h : G.Box d.state (path H s w.1 w.2 - w.2) 1 := fun i => by
    change G.Dom (d.state i * Axes.coord i (displace H s w)) 1
    dominance! only [((hf.flow hf.high hw).2 i).1.val, hf.tiny]
  exact ⟨hw.1, (h.add hw.2).congr (by evt []; exact sub_add_sub_cancel ..)⟩

lemma start_region (z : ℋ Y) (hz : G.Dom z d.y⁻¹) : Region G s x d (lift (x, z)) := by
  refine ⟨by evt []; exact right_mem_uIcc, ?_⟩
  simp only [lift, start, Prod.mk_sub_mk, sub_self, add_sub_cancel_left]
  exact Box.zero.prodMk (((Box.iso (hf.py.mono fun h => h.ne')).mpr (by simpa)).prodMk Box.zero)

omit hf in
lemma fits_lift (hy : Ev (d.y ≠ 0)) (a : ℋ (Base × Y)) :
    G.Fits k lift a (Sum.elim d.base fun _ => d.y) d.full :=
  Fits.id.fst.fst.prodMk (Fits.id.fst.snd.fst.prodMk
    (((Fits.id.fst.snd.snd.drift hy).add (Fits.id.snd.drift hy)).fits_inv.prodMk (.const 0)))

lemma small_err (z : ℋ Y) (hz : G.Dom z d.y⁻¹) :
    G.Sym k (error H s) (x, z) (Sum.elim d.base fun _ => d.y) (ε / d.y) := by
  have h := hf.flow hf.high (hf.start_region z hz)
  refine Sym.neg (.pi fun i => ?_)
  exact (h.2 (.inr (.inl i))).1.comp (f := lift) (fits_lift (by dominance [hf.py]) _)

/-- The footpoint correction is well-defined. -/
lemma good : Ev (SmallFix.Good (error H s) x d.y⁻¹) := by
  have hp := hf.py
  have ht := hf.tiny
  refine (hp.and ?_).mono fun ⟨hp, h⟩ => ⟨by positivity, h⟩
  refine Ev.forall_iff.mpr fun z => Ev.imp_iff.mpr fun hz => ?_
  simp only [Metric.mem_closedBall, dist_zero_right] at hz
  have hs := hf.small_err z (by dominance)
  have hd : G.Drift k (fun y => error H s (x, y)) z (fun _ => d.y) (ε / d.y) :=
    hs.drift.comp ((Fits.const x).prodMk Fits.id)
  exact (hs.uc 1 hf.order).and (Ev.and (by dominance! [hs.val])
    (by dominance! [(hd.fderiv_iso (l := 0) hf.order).val]))

lemma small_foot : Ev (‖foot H s x‖ < d.y⁻¹) := hf.good.mono fun h => h.norm_lt

lemma seed_region : Region G s x d (x.1, seed H s x) :=
  hf.start_region (foot H s x) (by dominance [hf.small_foot])

public lemma arrival_region : Region G s x d (x.1, arrival H s x) :=
  hf.region hf.seed_region

public lemma graph_high (hh : High G H s x d l M) :
    G.Drift l (graph H s) x (d.shrink M).base (d.shrink M).z⁻¹ := by
  have h := hf.flow hh hf.seed_region
  have hy : Ev ((d.shrink M).y ≠ 0) := by
    change Ev (d.y * M ≠ 0); dominance [hf.py, hh.rate]
  have footDrift : G.Drift l (foot H s) x (d.shrink M).base (d.shrink M).y⁻¹ := by
    refine SmallFix.drift hy hf.good (Drift.neg (.pi fun i => ?_))
    exact (h.2 (.inr (.inl i))).2.comp (f := lift) (fits_lift hy _) (x := (x, foot H s x))
  refine ((h.2 (.inr (.inr (.inl ())))).2.comp (f := fun z => lift (z, foot H s z))
    ((fits_lift hy _).comp (f := fun z => (z, foot H s z))
      (Fits.id.prodMk footDrift.fits_inv))).congr ?_
  evt []
  exact .of_forall fun _ => (sub_zero _).symm

public lemma graph_sym :
    G.Sym k (graph H s) x d.base d.z⁻¹ := by
  have hd : G.Drift k (graph H s) x d.base d.z⁻¹ := by
    simpa [Frame.shrink] using hf.graph_high hf.high
  have hz := hf.arrival_region.2.snd.snd.fst
  apply hd.sym
  simpa [start, graph] using (Box.iso (hf.pz.mono fun h => h.ne')).mp hz

omit hf in
lemma vel_smooth {H : Full → ℝ} {w} (h : CAt (k + 1) H w) :
    CAt k (vel H) w := by
  have hp (i) : CAt k (pd i H) w := h.pd _ le_rfl
  have hh := h.lower (show k ≤ k+1 by enat_omega)
  delta vel Hz Hp Hy dotProduct
  dsimp
  unfold CAt at *
  fun_prop

lemma along (r : ℋ ℝ) (hr : Ev (r ∈ uIcc s x.1)) :
    Region G s x d (r, path H s r (seed H s x)) :=
  hf.region (w := (r, seed H s x)) ⟨hr, hf.seed_region.2⟩

public lemma smooth (hc : ∀ w : ℋ Full, Region G s x d w → Ev (CAt ⊤ H w)) :
    Ev (CAt ⊤ (graph H s) x) := by
  have hd : Ev (∀ r ∈ uIcc s x.1, CAt ⊤ (vel H) (r, path H s r (seed H s x))) := by
    refine Ev.forall_iff.mpr fun r => Ev.imp_iff.mpr fun hr =>
      (hc _ (hf.along r hr)).mono fun h => vel_smooth (by simpa)
  evt [(hf.flow hf.high hf.seed_region).1, hd, hf.good] with hf hd hg
  have cl (x) : CAt ⊤ lift x := by
    unfold CAt lift start
    fun_prop
  have hp := path_joint hf hd
  have ce : CAt ⊤ (error H s) (x, foot H s x) :=
    (((hp.sub contDiffAt_snd).comp (f := lift) (x, foot H s x) (cl _)).snd.fst).neg
  have cf : CAt ⊤ (foot H s) x := hg.smooth le_top ce
  have cle := (cl _).comp x (contDiffAt_id.prodMk cf)
  exact (hp.comp (f := fun z => lift (z, foot H s z)) x cle).snd.snd.fst

lemma c2 (hw : Region G s x d w) : Ev (CAt (1+1) H w) :=
  (hf.small _ hw).uc 2 (by have := hf.order; enat_omega)

public lemma pde :
    Ev ((arrival H s x).1 = x.2.1 ∧ (arrival H s x).2.1 = x.2.2 ∧
      ∀ τ v, fderiv ℝ (graph H s) x (τ, 0, v) =
        τ * H (x.1, arrival H s x) + (arrival H s x).2.2.2 ⬝ᵥ v) := by
  have hd : Ev (∀ r ∈ uIcc s x.1, CAt (1+1) H (r, path H s r (seed H s x))) :=
    Ev.forall_iff.mpr fun r => Ev.imp_iff.mpr fun hr => hf.c2 (hf.along _ hr)
  evt [hd, (hf.flow hf.high hf.seed_region).1, hf.good] with hd hf hg
  have cf := hg.smooth le_rfl (hg.small _ hg.mem).1
  have ha : ∀ᶠ z in 𝓝 x, (arrival H s z).2.1 = z.2.2 :=
    hg.germ.mono fun z hz => (hit H s z _).mp hz
  exact ⟨param, ha.self_of_nhds, equation cf.diff1 ha hf fun r hr =>
    ⟨(hd r hr).lower (by decide), vel_smooth (hd r hr)⟩⟩

/-- Read graph from any characteristic arriving at x with small foot shift. -/
lemma read (Z : ℋ (ℝ → State)) (f : ℋ Y) (h : Ev (‖f‖ < d.y⁻¹))
    (sol : Ev (Z s = (lift (x, f)).2 ∧
      (Z x.1).2.1 = x.2.2 ∧
      ∀ r ∈ uIcc s x.1, HasDerivAt Z (vel H (r, Z r)) r)) :
    Ev (graph H s x = (Z x.1).2.2.1) := by
  have hi := hf.start_region f (by dominance)
  evt [h, sol, (hf.flow hf.high hi).1, hf.good] with h sol hf hg
  have hp : path H s x.1 (lift (x, f)).2 = Z x.1 :=
    hf.flow_of_sol (fun r hr => (sol.2.2 r hr).hasDerivWithinAt) sol.1
  have e : f = foot H s x :=
    hg.unique (by simpa using h.le) ((hit ..).mpr (hp.symm ▸ sol.2.1))
  rw [e] at hp
  exact congrArg (fun z => z.2.2.1) hp

public lemma zero
    (hv : Ev (∀ r ∈ uIcc s x.1, vel H (r, start x.2.1 x.2.2) = 0)) :
    Ev (graph H s x = 0) := by
  refine hf.read (fun _ => start x.2.1 x.2.2) 0 (hf.good.mono fun h => by simpa using h.pos) ?_
  evt [hv] with hv
  exact ⟨by simp [lift], rfl, fun r hr => by rw [hv r hr]; exact hasDerivAt_const _ _⟩

omit hf in
lemma change_vel {H H' : Ham} {r : ℝ} {q q' : Param} {z}
    (hc : DifferentiableAt ℝ H (r, q, z)) (hc' : DifferentiableAt ℝ H' (r, q', z))
    (he : ∀ᶠ y in 𝓝 z, H (r, q, y) = H' (r, q', y)) :
    vel H (r, q, z) = vel H' (r, q', z) := by
  have h := hc.hasFDerivAt.comp (f := fun y => (r, q, y)) z
    ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_prodMk_right _ _))
  have h' := hc'.hasFDerivAt.comp (f := fun y => (r, q', y)) z
    ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_prodMk_right _ _))
  have hd (i) : pd (.inr (.inr i)) H (r, q, z) = pd (.inr (.inr i)) H' (r, q', z) :=
    DFunLike.congr_fun (h.unique (h'.congr_of_eventuallyEq he)) (axis _ i)
  delta vel Hp Hz Hy yIx zIx pIx
  simp only [hd, he.self_of_nhds]

/-- Glue two graph solutions by equality of Hamiltonians on the region,
with parameters frozen. -/
public lemma glue {H' : ℋ Ham} {q : ℋ Param} {c : ℋ (PIx → ℝ)}
    (hf' : Tube G k H' s (x.1, q, x.2.2) (Frame.mk d.t c d.y d.z d.p) ε)
    (he : ∀ w : ℋ Full, Region G s x d w → Ev (w.2.1 = x.2.1) →
      Ev (∀ᶠ y in 𝓝 w.2.2, H (w.1, w.2.1, y) = H' (w.1, q, y))) :
    Ev (graph H s x = graph H' s (x.1, q, x.2.2)) := by
  let Z : ℋ (ℝ → State) := fun r => path H s r (seed H s x)
  have hv : Ev (∀ r ∈ uIcc s x.1, vel H (r, Z r) = vel H' (r, q, (Z r).2)) := by
    refine Ev.forall_iff.mpr fun r => Ev.imp_iff.mpr fun hr => ?_
    have h := hf.along r hr
    have h' : Region G s (x.1, q, x.2.2) (Frame.mk d.t c d.y d.z d.p) (r, q, (Z r).2) :=
      ⟨hr, by
        simp only [start, Prod.mk_sub_mk, sub_self]
        exact Box.zero.prodMk h.2.snd⟩
    evt [he _ h (by evt []; exact param), hf.c2 h, hf'.c2 h'] with he hc hc'
    exact change_vel (q := (Z r).1) (hc.diff (by decide)) (hc'.diff (by decide)) he
  -- Thus Z with parameter changed is also a characteristic; foot shift is small.
  have h := hf'.read (fun r => (q, (Z r).2)) (foot H s x) hf.small_foot (by
    evt [hv, (hf.flow hf.high hf.seed_region).1, hf.pde] with hv hf ha
    refine ⟨by simp [Z, path, flow_self, lift, seed, start], ha.2.1, fun r hr => ?_⟩
    rw [← hv _ hr]
    exact (hasDerivAt_const _ q).prodMk (hf.mono hr).hasDerivAt.snd_val)
  exact h.mono Eq.symm

end Tube
end HJ

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Warp
