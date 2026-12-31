module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcXSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Joint
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorMatDeriv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EnergyQuad
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Ric.TransportRicSeed
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportPathDefs

/-!
# Raw Riccati seeds

Starting point for both qualitative and quantitative diagonalization.

* Identify left symbols of the model with the wave symbols.
* From `Calm`, get periodicity, symbol bounds through many derivatives
  on all seed primitives. Also on Hamiltonian `p` and transport generator `B`.
  If coefficient bounds have through k+1 derivatives, then through k derivatives
  we can use D as amplitude (times the usual order weight) and per-derivative cost
  for the primitives; the key estimate is `Calm.gaps`.
* Works for any positive mass radius R. In particular, for homogeneous ray symbols
  off zero one can take R smaller than the frequency (see `Semi`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Ric

set_option autoImplicit false

open scoped Accelerate FastAdditive FastMat

@[expose] public section
noncomputable section

open scoped Dominance
open Torus Ray PDO HF
open scoped Matrix.Norms.Elementwise

variable {ι : Type}

/-! ## Identifying the left symbols

Prove the raw seed encodes the intended wave symbols. In detail:
use that the frequency polynomials (up to mass) `M, N`
have divergence giving exactly the symbol correction in μ, ν.
-/

private theorem poly (q : WP) (ξ : X 3) :
    q.quad ξ = (∑ i, ∑ j, q.c i j * ξ i * ξ j) + (q.d ⬝ᵥ ξ)^2 := by
  rw [dotProduct, sq, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  unfold WP.a
  exact Finset.sum_congr rfl fun j _ => by ring

section
open Extensions

-- Compute the mixed derivative on a symbol by going vertical first.

private theorem mixed {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : Symb 3 ℝ} {x ξ : X 3} {k : Fin 3} (v : X 3 → ℝ) {w : ℝ} {u : E}
    (ha : ∀ z, CAt 2 a z)
    (hv : ∀ y, HasDerivAt (fun s : ℝ => a (y, ξ+s • axis _ k)) (v y) 0)
    (hw : HasDerivAt (fun s : ℝ => v (x+s • axis _ k)) w 0) :
    dv k (dx k (fun z => a z • u)) (x, ξ) = w • u := by
  have ha z : CAt 2 (fun z => a z • u) z := (ha z).smul contDiffAt_const
  have eq y : pd (.inr k) (fun z => a z • u) (y, ξ) = v y • u := by
    exact (((ha (y, ξ)).diff (by decide)).along_path
      ((hasDerivAt_const (0:ℝ) y).prodMk (hasDerivAt_affine ξ (axis _ k) _))
      (by simp)).unique ((hv y).smul_const u)
  rw [dv, dx, pd_comm _ _ (ha _)]
  have d := ((ha (x, ξ)).pd (.inr k) le_rfl).diff1
  refine (d.along_path
    ((hasDerivAt_affine x (axis _ k) 0).prodMk (hasDerivAt_const _ ξ)) (by simp)).unique ?_
  simpa only [eq] using hw.smul_const u

private theorem spatial {t : ℝ} {x : X 3} {f : X 4 → ℝ}
    (hf : DifferentiableAt ℝ f (X.cons t x)) (k : Fin 3) :
    HasDerivAt (fun s : ℝ => f (X.cons t (x+s • axis _ k))) (pd k.succ f (X.cons t x)) 0 := by
  have e : axis (X 4) k.succ = X.cons 0 (axis _ k) := by
    ext i; cases i using Fin.cases <;> simp [Ne.symm]
  rw [pd, e]
  exact hf.along_path ((hasDerivAt_const 0 t).xcons (hasDerivAt_affine ..)) (by simp)

private theorem vertical {q : Mat 3} (h : q.Symm) (ξ : X 3) (k : Fin 3) :
    HasDerivAt (fun s : ℝ => q.bil (ξ+s • axis _ k) (ξ+s • axis _ k))
      (2 * q.mv ξ k) 0 := by
  simpa only [zero_smul, add_zero, Mat.bil_axis_left] using
    (hasDerivAt_affine ξ (axis _ k) 0).matQuad h

variable {R : ℝ} {L : LinearEq ι} {t : ℝ}
  (hc : ∀ x, CAt 2 L.prin (X.cons t x))
  (hg : ∀ x, (L.prin (X.cons t x)).Good) (hR : 0 < R)

include hc in
private theorem principal (z : Phase 3) :
    CAt 2 (fun w => L.prin (X.cons t w.1)) z :=
  CAt.chain (f := fun w => X.cons t w.1) (x := z) (hc z.1) (by unfold CAt; fun_prop)

variable [DecidableEq ι]

private theorem exprN (z : Phase 3) :
    (seed R L).N t z = shiftDot L t z • ((2*Complex.I) • (1 : EndMat ι)) := by
  change (-Complex.I * ↑(-2 * shiftDot L t z : ℝ)) • (1 : EndMat ι) = _
  rw [← Complex.coe_smul, smul_smul]
  congr 1; push_cast; ring

include hg hR in
private theorem exprM (z : Phase 3) :
    (seed R L).M t z =
      (-Mat.bil (L.prin (X.cons t z.1)).c z.2 z.2 - mass R z.2) • (1 : EndMat ι) := by
  simp only [Seed.M, seed, Pi.sub_apply, Pi.mul_apply, shiftDot, gap, event]
  rw [Real.mul_self_sqrt (disc_pos (hg _) hR).le, poly]
  unfold Mat.bil
  congr 1
  ring

variable [Fintype ι]
include hc

private theorem mixedN (x ξ : X 3) (k : Fin 3) :
    dv k (dx k ((seed R L).N t)) (x, ξ) =
      pd k.succ (fun y => (L.prin y).d k) (X.cons t x) • ((2*Complex.I) • (1 : EndMat ι)) := by
  rw [funext exprN]
  refine mixed (fun y => (L.prin (X.cons t y)).d k) ?_ ?_ ?_
  · intro z
    exact contDiff_dot.contDiffAt.comp z ((principal hc z).snd.prodMk contDiffAt_id.snd)
  · intro y
    simp only [shiftDot, event, dotProduct_add, dotProduct_smul, axis_pi, dotProduct_single_one]
    exact hasDerivAt_affine ..
  · exact spatial (CAt.diff (contDiffAt_pi.mp (hc x).snd k) (by decide)) k

include hg hR in
private theorem mixedM (x ξ : X 3) (k : Fin 3) :
    dv k (dx k ((seed R L).M t)) (x, ξ) =
      (-(2 * ∑ j, pd k.succ (fun y => (L.prin y).c k j) (X.cons t x) * ξ j)) • (1 : EndMat ι) := by
  rw [funext (exprM hg hR)]
  refine mixed (fun y => -(2 * Mat.mv (L.prin (X.cons t y)).c ξ k) - pd k (mass R) ξ)
    ?_ ?_ ?_
  · intro z
    have zm : CAt 2 (fun w => mass R w.2) z :=
      (cAt_mass hR z.2).comp _ contDiffAt_id.snd
    exact (CAt.bil (principal hc z).fst contDiffAt_id.snd contDiffAt_id.snd).neg.sub zm
  · intro y
    exact (vertical (hg y).1 ξ k).neg.sub ((cAt_mass hR ξ).diff1.along_line (axis _ k))
  · have d := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
      (spatial ((CAt.mat_iff.mp (hc x).fst k j).diff (by decide)) k).mul_const (ξ j)
    exact (d.const_mul 2).neg.sub_const _

omit hc [DecidableEq ι] in
private theorem J_apply (a : TM ι) (z) :
    J a t z = (Complex.I/2) • ∑ i, dv i (dx i (a t)) z := by
  simp only [J, rebaseTerm, Pi.smul_apply, Finset.sum_apply]
  push_cast
  congr 1; ring

theorem seed_nl : (seed R L).nl t = nLeft L t := by
  funext ⟨x, ξ⟩
  let div := ∑ k, pd k.succ (fun y => (L.prin y).d k) (X.cons t x)
  have hJ : J (seed R L).N t (x, ξ) = -(div • (1 : EndMat ι)) := by
    simp only [J_apply, mixedN hc, ← Finset.sum_smul]
    rw [smul_comm, smul_smul,
      show Complex.I/2 * (2*Complex.I) = -1 by rw [← Complex.I_sq]; ring,
      neg_one_smul, smul_neg]
  simp only [Seed.nl, Seed.lowN, Pi.add_apply, Pi.sub_apply, exprN, hJ, nLeft]
  congr 1
  · rw [← Complex.coe_smul, smul_smul, mul_comm]
  · change embed (nu L t (x, ξ)) - _ = _
    rw [nu, map_sub, map_smul, embed_one, sub_neg_eq_add]
    exact sub_add_cancel _ _

include hg hR in
theorem seed_ml : (seed R L).ml t = mLeft R L t := by
  funext ⟨x, ξ⟩
  let div j := ∑ k, pd k.succ (fun y => (L.prin y).c k j) (X.cons t x)
  have hJ : J (seed R L).M t (x, ξ) =
      -(Complex.I • ((∑ j, div j * ξ j) • (1 : EndMat ι))) := by
    simp only [J_apply, mixedM hc hg hR, ← Finset.sum_smul, Finset.sum_neg_distrib, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul]
    rw [neg_smul, smul_neg, mul_smul, ← Complex.coe_smul 2, smul_smul,
      Complex.ofReal_ofNat, div_mul_cancel₀ _ (by norm_num)]
  simp only [Seed.ml, Seed.lowM, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
  rw [exprM hg hR, hJ, ← add_assoc, sub_neg_eq_add, ← smul_add]
  unfold mLeft
  congr 2
  change Complex.I • (embed (mu L t (x, ξ)) + _) = _
  rw [mu, map_sum, Finset.sum_smul, ← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [event, div]
  rw [map_smul, map_sub, map_smul, embed_one, mul_comm _ (ξ j), mul_smul,
    ← smul_add, sub_add_cancel, mul_smul]
  rfl

end

/-! ## Shifts of the coefficients -/

open Filter Topology

-- Spatial and/or temporal periods: local equality around the point.

theorem local_shift {L : LinearEq ι} {I : Set ℝ} (ho : IsOpen I)
    (hp : ∀ t ∈ I, Per (slice L t)) {a : ℝ} (ha : Function.Periodic L (X.cons a 0))
    {x : X 4} (hx : x 0 ∈ I) (n : Z 3) :
    (fun y => L (y + X.cons a (step n))) =ᶠ[𝓝 x] L := by
  filter_upwards [(continuous_apply (0 : Fin 4)).continuousAt.eventually (ho.mem_nhds hx)] with y hy
  calc
    _ = L (X.cons (y 0) (X.tail y + step n) + X.cons a 0) := by
      rw [← X.cons_add, add_zero, X.cons_add, X.cons_tail]
    _ = L y := by rw [ha]; simpa [slice, X.cons_tail] using hp _ hy (X.tail y) n

theorem shift_mu_nu [DecidableEq ι] {L : LinearEq ι} {x ξ : X 3} {t a : ℝ} {v : X 3}
    (h : (fun y => L (y + X.cons a v)) =ᶠ[𝓝 (X.cons t x)] L) :
    mu L (t+a) (x+v, ξ) = mu L t (x, ξ) ∧ nu L (t+a) (x+v, ξ) = nu L t (x, ξ) := by
  have d (F : Coeff ι → ℝ) (i) : pd i (F ∘ L) (X.cons t x + X.cons a v) =
      pd i (F ∘ L) (X.cons t x) := by
    exact (congrFun (pd_comp_add_right i _ _) _).symm.trans (pd_congr i (h.fun_comp F))
  have dc i j := d (fun y => y.p.c i j)
  have dd i := d (fun y => y.p.d i)
  dsimp only [Function.comp_def] at dc dd
  constructor
  · simp only [mu, event, X.cons_add, LinearEq.prin, dc, h.eq_of_nhds]
  · simp only [nu, event, X.cons_add, LinearEq.prin, dd, h.eq_of_nhds]

/-! ## Sharp bounds -/

abbrev fine {n : ℕ} (D r : ℝ) : Letter n → ℝ :=
  Sum.elim (fun _ => D) (fun _ => D / r)

abbrev joint {n : ℕ} (D r : ℝ) : Unit ⊕ Letter n → ℝ :=
  Sum.elim (fun _ => D) (fine D r)

/-- Sharp bounds (amplitude and per-derivative cost `D`). -/
structure Est {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : Gauge) (k : ℕ∞) (D R : ℋ ℝ) (I : ℋ (Set ℝ)) (m : ℝ) (a : ℋ (TSy E)) : Prop where
  per : Ev (∀ t ∈ I, ∀ ξ, Per fun x => a t (x, ξ))
  sym (t : ℋ ℝ) (ht : Ev (t ∈ I)) (z : ℋ (Phase 3)) :
    G.Sym k (Function.uncurry a) (t, z) (joint D (brR R z.2)) (D * brR R z.2 ^ m)

variable [Fintype ι]

/-- Input coefficient estimates with a margin: b⁴ fits D.
Time set open and coefficients periodic in space. -/
structure Calm (G : Gauge) (k : ℕ∞) (b D R : ℋ ℝ) (L : ℋ (LinearEq ι)) (I : ℋ (Set ℝ)) : Prop where
  radius : Ev (0 < R)
  op : Ev (IsOpen I)
  backdrop : Ev (L.Backdrop 2 I)
  size : Ev (1 ≤ b)
  margin : G.Dom (b^4) D
  coeff (x : ℋ (X 4)) (hx : Ev (x 0 ∈ I)) : G.Sym (k+1) L x (fun _ => b) b
  lo (x : ℋ (X 4)) (hx : Ev (x 0 ∈ I)) (ξ : ℋ (X 3)) :
    G.Dom (‖ξ‖^2) (b * (L.prin x).quad ξ)

variable {G : Gauge}

theorem joint_cost' {n : ℕ} {d r D s : ℋ ℝ} (h : G.Dom d D) (k : G.Dom (d/r) (D/s))
    (i : Unit ⊕ Letter n) : G.Dom (joint d r i) (joint D s i) := by
  rcases i with _|(_|_)
  · exact h
  · exact h
  · exact k

theorem joint_cost {n : ℕ} {D d r : ℋ ℝ} (h : G.Dom d D) (i : Unit ⊕ Letter n) :
    G.Dom (joint d r i) (joint D r i) := by
  exact joint_cost' h (by dominance only [h]) i

private abbrev Ω := ℝ × Phase 3

private theorem sqrt_sym
    {n : ℕ∞} {x : ℋ Ω} {f : ℋ (Ω → ℝ)} {b r D : ℋ ℝ} (hb : Ev (1 ≤ b)) (hr : Ev (0 < r))
    (hd : G.Dom (b^4) D)
    (h : G.Sym n f x (joint b r) (b^2*r^2)) (hp : Ev (0 < f x))
    (hl : G.Dom (r^2) (b * f x)) :
    G.Sym n (fun y => Real.sqrt (f y)) x (joint D r) (D*r) ∧
    G.Sym n (fun y => (Real.sqrt (f y))⁻¹) x (joint D r) (D*r⁻¹) := by
  -- At least one derivative: amplitude b²r² can be replaced with point value
  -- by paying b³ on that derivative (use D-costs).
  have drift : G.Drift n f x (joint D r) (f x) := by
    refine ⟨h.uc, ?_⟩
    rintro (_ | ⟨i, w⟩) hn hw -
    · contradiction
    refine (h.bound _ hw).trans ?_
    simp only [List.map_cons, List.prod_cons, ← mul_assoc]
    apply Gauge.Dom.mul
    · rcases i with _ | (_ | _) <;> simp only [joint, fine, Sum.elim_inl, Sum.elim_inr]
        <;> dominance only [hl, hd]
    · exact Gauge.Dom.list_prod w fun i _ => joint_cost (by dominance only [hb, hd]) i
  have hs := drift.sqrt .refl hp
  have he : Ev ((Real.sqrt (f x))^2 = f x) := hp.mono fun h => Real.sq_sqrt h.le
  constructor
  · exact hs.mono (by dominance only [h.val, he, hd, hb])
  · exact (hs.inv (by dominance only)
      (hp.mono fun h => (Real.sqrt_pos.mpr h).ne')).mono
      (by dominance only [hl, hb, hr, he, hd])

private theorem event_fit {n} {x : ℋ Ω} {b r : ℋ ℝ} :
    G.Fits n (Function.uncurry event) x (joint b r) (fun _ => b) := by
  have h : G.Fits n (fun y => y) x (joint b r) (joint b r) := .id
  exact .xcons (h.coord (.inl ())) (.pi fun i => h.coord (.inr (.inl i)))

private theorem disc_lower {b R : ℋ ℝ} {q : ℋ WP} {ξ : ℋ (X 3)}
    (hb : Ev (1 ≤ b)) (hR : Ev (0 < R)) (hg : Ev q.Good)
    (lo : G.Dom (‖ξ‖^2) (b * q.quad ξ)) :
    G.Dom (brR R ξ ^ 2) (b * (q.quad ξ + mass R ξ)) := by
  have hl : G.Dom (len ξ) ‖ξ‖ := Gauge.Dom.of_const
    (C := Real.sqrt (Fintype.card (Fin 3))) (by evt []; simpa [abs_len] using len_le ξ)
  have q0 := hg.mono fun h => h.quad_nonneg ξ
  have m0 := Ev.all (nonneg_mass R ξ)
  -- R dominated by either length or the square root of mass.
  rcases Ev.or_iff.mp (Ev.all (le_total R (len ξ))) with hi | low
  · have w := dom_br (G := G) (ξ := ξ) (S := R) (by dominance only [hi, hR]) .refl
    dominance only [lo, hl, w, q0, m0]
  · have e : Ev (mass R ξ = R^2) := by
      evt [hR, low] with hp hle; exact mass_low hp hle
    have w := dom_br (G := G) (ξ := ξ) (S := R) .refl
      (by dominance only [low, Ev.all (len_nonneg ξ)])
    dominance only [hb, q0, m0, e, w]

namespace Calm
variable {k : ℕ∞} {b D R : ℋ ℝ} {I : ℋ (Set ℝ)} {L : ℋ (LinearEq ι)}
  (h : Calm G k b D R L I)
include h

private theorem bD : G.Dom b D := by dominance only [h.size, h.margin]
private theorem b2D : G.Dom (b^2) D := by dominance only [h.size, h.margin]

section
variable {t : ℋ ℝ} (ht : Ev (t ∈ I)) (z : ℋ (Phase 3))

local notation "ρ" => (brR R (Prod.snd z))

private theorem pos : Ev (0 < ρ) := h.radius.mono fun hp => hp.trans_le (le_brR ..)

private theorem fiber (i) :
    G.Sym k (fun y => y.2.2 i) (t, z) (joint b ρ) ρ := by
  have c : G.Dom (1 : ℋ ℝ) (ρ*(b/ρ)) := by dominance only [h.size, h.pos z]
  change G.Sym k (fun y => Axes.coord (.inr (.inr i)) y) (t, z) _ _
  exact Gauge.Drift.sym (.coord_self _ c) (.of_le (Ev.all (
    (norm_apply_le_len z.2 i).trans ((len_le_brR ..).trans (le_abs_self _)))))

include ht
omit h in
private theorem wt : Ev (event t z 0 ∈ I) := by simpa [event, X.cons_zero] using! ht

private theorem whole :
    G.Sym k (fun y => L (event y.1 y.2)) (t, z) (joint b ρ) b :=
  ((h.coeff _ (wt ht z)).lower le_self_add).comp
    (f := Function.uncurry event) (x := (t, z)) event_fit

private theorem shift_fine :
    G.Sym k (Function.uncurry (shiftDot L)) (t, z) (joint b ρ) (b*ρ) :=
  Gauge.Sym.sum Finset.univ fun i _ => ((h.whole ht z).fst.snd.apply i).mul (h.fiber z i)

private theorem shift_sym :
    G.Sym k (Function.uncurry (shiftDot L)) (t, z) (joint D ρ) (D*ρ) :=
  ((h.shift_fine ht z).cost (joint_cost h.bD)).mono (h.bD.mul .refl)

theorem gaps :
    G.Sym k (Function.uncurry (gap R L)) (t, z) (joint D ρ) (D*ρ) ∧
    G.Sym k (fun y => (gap R L y.1 y.2)⁻¹) (t, z) (joint D ρ) (D*ρ⁻¹) := by
  have hg : Ev (L.prin (event t z)).Good := by
    evt [h.backdrop, wt ht z] with hb hw
    exact hb.good _ hw
  refine sqrt_sym h.size (h.pos z) h.margin ?_ ?_
    (disc_lower h.size h.radius hg (h.lo _ (wt ht z) _))
  · refine .add ?_ ?_
    · simp only [poly]
      refine .add (.sum _ fun i _ => .sum _ fun j _ => ?_) ?_
      · have cij := ((h.whole ht z).fst.fst.apply i).apply j
        exact ((cij.mul (h.fiber z i)).mul (h.fiber z j)).mono (by dominance only [h.size])
      · exact ((h.shift_fine ht z).pow 2).mono (by dominance only)
    · refine (mass_sym (v := fun y => y.2.2) (x := (t, z)) h.radius
        (.pi (h.fiber z))).mono ?_
      change G.Dom (ρ^2) (b^2*ρ^2)
      dominance only [h.size]
  · evt [h.radius, hg] with hp hg; exact disc_pos hg hp

theorem p_sym (e) :
    G.Sym k (Function.uncurry (p R L e)) (t, z) (joint D ρ) (D*ρ) :=
  ((Gauge.Sym.fixed (sign e)).mul (h.gaps ht z).1 |>.mono (by dominance only)).sub
    (h.shift_sym ht z)

private theorem mat_sym (i) :
    G.Sym k (fun y => Matrix.of ((L (event y.1 y.2)).low i)) (t, z) (joint D ρ) D := by
  -- Elementwise-norm instances on matrices agree definitionally with the function ones.
  exact (((h.whole ht z).snd.apply i).cost (joint_cost h.bD)).mono h.bD

variable [DecidableEq ι]

private theorem lower_order {f : ℋ (Fin 3 → X 4 → ℝ)}
    (hf : ∀ j, G.Sym (k+1) (f j) (event t z) (fun _ => b) b) (i) :
    G.Sym k (fun y =>
      let x := event y.1 y.2
      (L x).b i - (∑ j : Fin 3, pd j.succ (f j) x) • (1 : Matrix ι ι ℝ))
      (t, z) (joint D ρ) D := by
  refine (h.mat_sym ht z (some i)).sub ?_
  refine (Gauge.Sym.smul (s := b*b) ?_ (.fixed _)).mono (by dominance only [h.b2D])
  refine .sum _ fun j _ => ?_
  exact (((hf j).pd j.succ le_rfl).comp (f := Function.uncurry event) (x := (t, z))
    (event_fit (r := ρ))).cost (joint_cost h.bD)

private theorem nu_sym :
    G.Sym k (Function.uncurry (nu L)) (t, z) (joint D ρ) D :=
  h.lower_order ht z (fun i => (h.coeff _ (wt ht z)).fst.snd.apply i) 0

private theorem mu_sym :
    G.Sym k (Function.uncurry (mu L)) (t, z) (joint D ρ) (D*ρ) := by
  unfold Function.uncurry mu
  dsimp only
  refine .sum _ fun i _ => ?_
  exact (((h.fiber z i).cost (joint_cost h.bD)).smul
    (h.lower_order ht z (fun j => ((h.coeff _ (wt ht z)).fst.fst.apply j).apply i) i.succ)).mono
    (by dominance only)

-- B needs one fewer derivative; use joint differentiation for the Poisson term.

omit h ht [DecidableEq ι] in
private theorem phase {a : ℋ (ℝ → Symb 3 ℝ)} {c : ℋ (Unit ⊕ Letter 3 → ℝ)} {s : ℋ ℝ}
    (ha : G.Sym k (Function.uncurry a) (t, z) c s)
    {n} (hn : n+1 ≤ k) (i : Letter 3) :
    G.Sym n (fun y => pd i (a y.1) y.2) (t, z) c (s * c (.inr i)) := by
  refine (ha.pd (.inr i) hn).congr ?_
  evt [ha.uc 1 (le_trans (by simp) hn)] with h
  filter_upwards [h.ev_nat] with ⟨t, z⟩ h
  exact (pd_inr _ h.diff1).symm

omit [DecidableEq ι] in
private theorem pois_sym (e) {n} (hk : n+1 ≤ k) :
    G.Sym n (fun y => pois (shiftDot L y.1) (p R L e y.1) y.2)
      (t, z) (joint D ρ) (D^4*ρ) := by
  have u := phase z (h.shift_sym ht z) hk
  have v := phase z (h.p_sym ht z e) hk
  refine .sum _ fun i _ => .sub ?_ ?_
  · refine ((u (.inr i)).mul (v (.inl i))).mono ?_
    simp only [joint, fine, Sum.elim_inl, Sum.elim_inr]
    dominance only [h.pos z]
  · refine ((u (.inl i)).mul (v (.inr i))).mono ?_
    simp only [joint, fine, Sum.elim_inl, Sum.elim_inr]
    dominance only [h.pos z]

theorem B_sym (e) {n} (hk : n+1 ≤ k) :
    G.Sym n (Function.uncurry (B R L e)) (t, z) (joint D ρ) (D^5) := by
  have hn := le_trans le_self_add hk
  have one : G.Dom (1 : ℋ ℝ) D := by dominance only [h.bD, h.size]
  have hp := h.p_sym ht z e
  have hd : G.Sym n (Function.uncurry (dt (p R L e))) (t, z) (joint D ρ) (D^4*ρ) := by
    refine (sym_dts_joint hp 1 ?_).mono ?_
    · simpa [add_comm] using hk
    · dominance only [one]
  unfold Function.uncurry B
  simp only [denom]
  refine (Gauge.Sym.smul ((Gauge.Sym.fixed _).mul ((h.gaps ht z).2.lower hn))
    (t := D^4*ρ) ?_).mono (by dominance only [h.pos z])
  refine .add (.sub ?_ ?_) ?_
  · exact ((h.mu_sym ht z).lower hn).mono (by dominance only [one])
  · exact ((hp.smul (h.nu_sym ht z)).lower hn).mono (by dominance only [one])
  · exact ((hd.sub (h.pois_sym ht z e hk)).smul (.fixed _)).mono (by dominance only)

end

/-! ## Bounds on raw seeds -/

variable [DecidableEq ι]

theorem g : Est G k D R I 1 (seed R L).g := by
  refine ⟨h.backdrop.mono fun h t ht ξ => (h.per t ht).comp fun y =>
    Real.sqrt (y.p.quad ξ + mass R ξ), fun t ht z => ?_⟩
  simp only [Real.rpow_one]
  exact (h.gaps ht z).1

theorem inv : Est G k D R I (-1) (seed R L).inv := by
  refine ⟨h.g.per.mono fun h t ht ξ => (h t ht ξ).comp (·⁻¹), fun t ht z => ?_⟩
  simp only [Real.rpow_neg_one]
  exact (h.gaps ht z).2

theorem shift : Est G k D R I 1 (seed R L).h := by
  refine ⟨h.backdrop.mono fun h t ht ξ => (h.per t ht).comp fun y => y.p.d ⬝ᵥ ξ,
    fun t ht z => ?_⟩
  simp only [Real.rpow_one]
  exact h.shift_sym ht z

private theorem periods : Ev (∀ t ∈ I, ∀ ξ x n,
    mu L t (x+step n, ξ) = mu L t (x, ξ) ∧ nu L t (x+step n, ξ) = nu L t (x, ξ)) := by
  evt [h.op, h.backdrop] with ho hb
  intro t ht ξ x n
  have ha : Function.Periodic L (X.cons 0 0) := by simp [X.cons_zero_zero]
  simpa only [add_zero] using
    (shift_mu_nu (t := t) (ξ := ξ) (x := x) (local_shift ho hb.per ha (by simpa) n))

theorem μ : Est G k D R I 1 (seed R L).μ := by
  refine ⟨h.periods.mono fun u t ht ξ x n => congrArg embed (u t ht ξ x n).1,
    fun t ht z => ?_⟩
  simp only [Real.rpow_one]
  exact (h.mu_sym ht z).clm embed

theorem ν : Est G k D R I 0 (seed R L).ν := by
  refine ⟨h.periods.mono fun u t ht ξ x n => congrArg embed (u t ht ξ x n).2,
    fun t ht z => ?_⟩
  simp only [Real.rpow_zero, mul_one]
  exact (h.nu_sym ht z).clm embed

theorem low : Est G k D R I 0 (seed R L).low := by
  refine ⟨h.backdrop.mono fun h t ht ξ => (h.per t ht).comp fun y =>
    embed (Matrix.of (y.low none)), fun t ht z => ?_⟩
  simp only [Real.rpow_zero, mul_one]
  exact (h.mat_sym ht z none).clm embed

omit [DecidableEq ι] in
theorem backdrop1 : Ev (L.Backdrop 1 I) :=
  h.backdrop.mono fun h => ⟨fun x hx => (h.reg x hx).lower (by decide), h.per, h.good⟩

theorem invErr : Ev (Set.EqOn (seed R L).invErr 0 I) := by
  evt [h.backdrop, h.radius] with h hp
  intro t ht; funext z
  have hg : 0 < gap R L t z :=
    Real.sqrt_pos.mpr (disc_pos (h.good _ (by simpa [event, X.cons_zero])) hp)
  exact sub_eq_zero.mpr (mul_inv_cancel₀ hg.ne').symm

theorem left : Ev (Set.EqOn (seed R L).ml (mLeft R L) I ∧ Set.EqOn (seed R L).nl (nLeft L) I) := by
  evt [h.backdrop, h.radius] with h hp
  have d t (ht : t ∈ I) x : CAt 2 L.prin (X.cons t x) := (h.reg _ (by simpa)).fst
  exact ⟨fun t ht => seed_ml (d t ht) (fun x => h.good _ (by simpa)) hp,
    fun t ht => seed_nl (d t ht)⟩

end Calm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Ric
