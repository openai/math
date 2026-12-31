module

public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tiles.BridgeDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportPath
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportSemi
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra.Mono
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Flow
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Simple

/-!
# The short Hamiltonian evolution

Integrate jointly with displacement transport from the unit frequency band,
then use homogeneity. Proves symbol estimates (`short_flight`) in terms of
rescaled frequency. For use generating tile test symbols in `Tube` and also
for `Bridge`. Also some shared helpers for the ray and tile arguments.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tiles

open scoped Accelerate FastAdditive

noncomputable section
set_option autoImplicit false

@[expose] public section

open scoped Dominance

open Fourth.Ultra Wave.Semi Filter Topology
open Ray (freq)
open scoped Matrix Matrix.Norms.Elementwise

variable {k : Scale}

local notation "K[" x "]" => (k.val ^ (x : ℝ))

section Hamilton
open scoped Price

lemma drift_id {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E I] [Fintype I]
    {g : Gauge} {m : ℕ∞} {c : ℋ (I → ℝ)} {d : ℋ ℝ} {x : ℋ E}
    (h : ∀ i, g.Dom (1 : ℋ ℝ) (d * c i)) :
    g.Drift m (fun y => y) x c d :=
  .of_coord (fun i => .coord_self i (h i))

abbrev MatR (ι : Type) := Matrix ι ι ℝ

variable {ι : Type} [Fintype ι]

/-- Instance shortcut under Elementwise, like Wave.FastMat but for real matrices. -/
abbrev matSpace : NormedSpace ℝ (Matrix ι ι ℝ) := inferInstance
attribute [local instance 2000] matSpace

local instance matAxes : Axes (MatR ι) (Fin (Module.finrank ℝ (MatR ι))) :=
  Axes.ofBasis (Module.finBasis ℝ _)

def wind (s : Setup ι) (e : Bool) (x : Node) :=
  Ray.hamil (Wave.ham (eqn s).prin e x.1) x.2

variable {s : ℋ (Setup ι)}

lemma backdrop (hs : Mild k δ s) : Wave.Semi.Quiet k (eqn s) where
  reg := by
    evt [hs.hyper.wave] with h
    exact {
      reg := fun _ _ => s.base.smooth.contDiffAt
      per := fun t _ => (Slab.slice t s.base).periodic
      good := fun _ _ => h _
    }
  derivatives := hs.quiet
  gap := hs.hyper.gap

lemma wind_sym (hs : Mild k δ s) (e : Bool) (x : ℋ Node) (hz : Ev (0 < freq x.2)) :
    k.g.Sym ⊤ (fun y => (wind s e y).1) x (fineCap (cost k) (freq x.2))
      (k.val ^ (0.002 : ℝ)) ∧
    k.g.Sym ⊤ (fun y => (wind s e y).2) x (fineCap (cost k) (freq x.2))
      (k.val ^ (0.002 : ℝ) * freq x.2) := by
  have h := (backdrop hs).ham_sym e x.1 x.2 (hz.mono fun h => Ray.freq_pos.mp h)
  have p (i : Fin 3 ⊕ Fin 3) :
      k.g.Sym ⊤ (fun y => pd i (Wave.ham (eqn s).prin e y.1) y.2) x
        (fineCap (cost k) (freq x.2))
        (cost k * freq x.2 * fineCap (cost k) (freq x.2) (.inr i)) := by
    refine (h.pd (.inr i) le_top).congr ?_
    evt [h.uc.ev_one le_top] with h
    filter_upwards [h.ev (by simp)] with y hy
    exact (pd_inr i (hy.diff le_rfl)).symm
  constructor
  · refine .pi fun i => (p (.inr i)).mono ?_
    dsimp [fineCap, cost]
    dominance only [hz]
  · refine .pi fun i => (p (.inl i)).neg.mono ?_
    dsimp [fineCap, cost]
    dominance only

variable [DecidableEq ι]

/-- Phase and transport matrix. -/
abbrev Aug (ι : Type) := Phase × MatR ι

def velocity (s : Setup ι) (e : Bool) (t : ℝ) (x : Aug ι) : Aug ι :=
  (wind s e (t, x.1), Wave.bmat (eqn s) e t x.1 * x.2)

omit [DecidableEq ι] in
def mulL : MatR ι →L[ℝ] MatR ι →L[ℝ] MatR ι :=
  (LinearMap.mul ℝ _).toContinuousBilinearMap

lemma velocity_sym (hs : Mild k δ s) (e : Bool) (t : ℋ ℝ) (y : ℋ (Aug ι))
    (hy : Ev (0 < freq y.1)) (hm : k.Mag 0 (freq y.1)) (hM : k.Bd 0 y.2) :
    k.g.Sym ⊤ (Function.uncurry (velocity s e)) (t, y) (fun _ => K[0.003]) K[0.003] := by
  have h := wind_sym hs e (t, y.1) hy
  have b := (backdrop hs).bmat_sym e t y.1 (hy.mono fun h => Ray.freq_pos.mp h)
  have d : k.g.Drift ⊤ (fun x => x) (t, y) (fun _ => K[0.003]) K[-0.003] :=
    drift_id fun _ => by dominance only
  have f : k.g.Fits ⊤ (fun x => (x.1, x.2.1)) (t, y) (fun _ => K[0.003])
      (fineCap (cost k) (freq y.1)) := by
    refine (d.fst.prodMk d.snd.fst).fits ?_
    rintro (_|_|_) <;> dsimp [fineCap, cost] <;> dominance only [hm]
  have a : k.g.Sym ⊤ (fun x => x.2.2) (t, y) (fun _ => K[0.003]) 1 :=
    (d.snd.snd.mono (by dominance only)).sym (Scale.Bd.zero_iff.mp hM)
  refine .prodMk (.prodMk ((f.postSym h.1).mono (by dominance only))
    ((f.postSym h.2).mono (by dsimp; dominance only [hm]))) ?_
  exact ((f.postSym b).bilinear a mulL).mono (by unfold cost; dominance only)

lemma freq_lip (z w : Phase) : |freq z - freq w| ≤ 2 * ‖z - w‖ := by
  have h := (abs_len_sub_len_le z.2 w.2).trans (len_le _)
  norm_num only [Fintype.card_fin, Nat.cast_ofNat] at h
  refine h.trans (mul_le_mul ?_ ?_ (norm_nonneg _) (by norm_num))
  · price
  · exact norm_snd_le (z - w)

omit [DecidableEq ι] in
lemma close_unit {y : Aug ι} {z : Phase} (hz : freq z = 1)
    (M : MatR ι) (hy : ‖y - (z, M)‖ ≤ |(1/4 : ℝ)|) :
    1/2 ≤ freq y.1 ∧ freq y.1 ≤ 2 ∧ ‖y.2‖ ≤ ‖M‖+1 := by
  have a : ‖y.1 - z‖ ≤ |(1/4 : ℝ)| := (norm_fst_le _).trans hy
  have b : ‖y.2 - M‖ ≤ |(1/4 : ℝ)| := (norm_snd_le _).trans hy
  price! only [a, b, hz, freq_lip y.1 z, norm_sub_norm_le y.2 M]

variable {t T : ℋ ℝ} {z : ℋ Phase}

lemma velocity_near (hs : Mild k δ s) (e : Bool) (hz : Ev (freq z = 1))
    (r : ℋ ℝ) (y : ℋ (Aug ι)) (hy : Ev (‖y - (z, 1)‖ ≤ |(1/4 : ℝ)|)) :
    k.g.Sym ⊤ (Function.uncurry (velocity s e)) (r, y)
      (Sum.elim (fun _ => K[0.006]) (fun _ => K[0.003])) K[0.003] := by
  have h : Ev (1/2 ≤ freq y.1 ∧ freq y.1 ≤ 2 ∧ ‖y.2‖ ≤ ‖(1 : MatR ι)‖ + 1) := by
    evt [hz, hy] with a b
    exact close_unit a 1 b
  obtain ⟨a, b⟩ := Ev.and_iff.mp h
  obtain ⟨b, c⟩ := Ev.and_iff.mp b
  have p : Ev (0 < freq y.1) := a.mono (fun h => by price only [h])
  refine (velocity_sym hs e r y p (by dominance only [a, b, p]) (by dominance only [c])).cost ?_
  rintro (_|_) <;> dsimp <;> dominance only

abbrev Calm (s : Setup ι) := (eqn s).Backdrop ⊤ Set.univ

section
variable {s : Setup ι} {t T : ℝ} {e : Bool} {z : Phase}

omit [DecidableEq ι] in
lemma Calm.track (hs : Calm s) (hz : 0 < freq z) (e : Bool) (t T : ℝ) :
    Wave.Track (eqn s) e t T z :=
  Wave.LinearEq.Backdrop.track hs le_top (Set.subset_univ _) (Ray.freq_pos.mp hz) e

/-- Endpoint after rescaling momentum, together with displacement transport.
Identify it locally with the flow of `velocity` on rescaled input. -/
def result (s : Setup ι) (e : Bool) (T ρ : ℝ) (x : Node) : Aug ι :=
  (Ray.dil ρ⁻¹ (flow s e x.1 T x.2), transfer s e x.1 T x.2)

lemma identify (hs : Calm s) (hz : 0 < freq z)
    (h : Ode.Flows (velocity s e) t T (z, 1)) :
    Ode.flow (velocity s e) t T (z, 1) = (flow s e t T z, transfer s e t T z) := by
  refine h.flow_of_sol (z := fun r => (flow s e t r z, transfer s e t r z)) ?_ ?_
  · intro r _
    have tr := hs.track hz e t r
    exact HasDerivAt.hasDerivWithinAt (tr.toRayPath.deriv.prodMk tr.transport_deriv)
  · exact Prod.ext (Wave.traj_self ..) (Wave.transport_self ..)

lemma identify_scaled (hs : Calm s) {x : Node} (hz : 0 < freq x.2)
    {ρ : ℝ} (hr : 0 < ρ) (h : Ode.Flows (velocity s e) x.1 T (Ray.dil ρ⁻¹ x.2, 1)) :
    Ode.flow (velocity s e) x.1 T (Ray.dil ρ⁻¹ x.2, 1) = result s e T ρ x := by
  have tr := hs.track hz e x.1 T
  have hi := inv_pos.mpr hr
  have hz' := Ray.freq_pos.mpr (tr.dil hi).toRayPath.start_ne
  exact (identify hs hz' h).trans (Prod.ext
    (tr.toRayPath.traj_dil hi) (tr.transport_dil hi))

lemma identify_near (hs : Calm s) {x : Node} (hz : 0 < freq x.2)
    {ρ : ℝ} (hr : 0 < ρ) (h : Ode.Flows (velocity s e) x.1 T (Ray.dil ρ⁻¹ x.2, 1)) :
    result s e T ρ =ᶠ[𝓝 x] fun y =>
      Ode.flow (velocity s e) y.1 T (Ray.dil ρ⁻¹ y.2, 1) := by
  have c : Continuous (fun y : Node => (y.1, T, Ray.dil ρ⁻¹ y.2, (1 : MatR ι))) := by
    unfold Ray.dil
    fun_prop
  filter_upwards [c.continuousAt.eventually h.eventually,
    continuous_snd.snd.continuousAt.eventually_ne (Ray.freq_pos.mp hz)] with y hy hn
  exact (identify_scaled hs (Ray.freq_pos.mpr hn) hr hy).symm

end

/-- Flow estimates at unit input frequency. -/
lemma velocity_flow (hs : Mild k δ s) (e : Bool)
    (hz : Ev (freq z = 1)) (h : k.Bd (-1) (T-t)) :
    let v : ℋ (ℝ → Aug ι → Aug ι) := velocity s e
    Ev (Ode.Flows v t T (z, 1)) ∧
    k.g.Drift ⊤ (fun p => Ode.flow v p.1 p.2.1 p.2.2) (t, T, z, 1)
      (fun _ => K[0.006]) 1 ∧
    k.Bd (-0.99) (Ode.flow v t T (z, 1) - (z, 1)) := by
  dsimp
  obtain ⟨a, b, c, _⟩ := Ode.short_flow (s := t) (t := T) le_top (by dominance only)
    (fun r _ => velocity_near hs e hz r) (by dominance only)
    (by dominance only [h]) (by dominance only [h])
  refine ⟨a, (b.cost ?_).mono (by dominance only),
    Scale.of_dom_bd c.val (by dominance only [h])⟩
  rintro (_|_|_) <;> dsimp <;> dominance only

lemma dscale {E F I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E I]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : Gauge} {f : ℋ (E → F)}
    {x : ℋ E} {c : ℋ (I → ℝ)} {s : ℋ ℝ}
    (h : g.Drift ⊤ f x c s) (r : ℋ ℝ) :
    g.Drift ⊤ (fun y => r • f y) x c (r*s) :=
  h.map (L := r • ContinuousLinearMap.id ℝ F) (by dominance only)

lemma compressed {x : ℋ Node} {g : Gauge} {r d : ℋ ℝ}
    (hr : Ev (r ≠ 0)) (hd : Ev (d ≠ 0)) :
    g.Drift ⊤ (fun y => (y.1, Ray.dil r⁻¹ y.2)) x (fineCap d r) d⁻¹ := by
  have h : g.Drift ⊤ (fun y => y.2.2) x (fineCap d r) (d⁻¹ * r) :=
    .of_coord fun i => .coord_self (x := x) (Sum.inr (Sum.inr i))
      (by dsimp [fineCap]; dominance only [hr, hd])
  refine .prodMk (.of_coord fun i => ?_)
    (.prodMk (.of_coord fun j => ?_) ((dscale h r⁻¹).mono (by dominance only)))
  · exact Gauge.Drift.coord_self (x := x) (Sum.inl i) (by dsimp [fineCap]; dominance only [hd])
  · exact Gauge.Drift.coord_self (x := x) (Sum.inr (Sum.inl j))
      (by dsimp [fineCap]; dominance only [hd])

/-- Control through each fixed order in the starting node
(time included), at the local frequency scale; and close to identity. -/
lemma short_flight (hs : Mild k δ s) (e : Bool) {x : ℋ Node}
    (hz : Ev (0 < freq x.2)) (h : k.Bd (-1) (T-x.1)) :
    let ρ : ℋ ℝ := freq x.2
    k.g.Drift ⊤ (result s e T ρ) x (fineCap K[0.006] ρ) 1 ∧
    k.Bd (-0.99) (result s e T ρ x - (Ray.dil ρ⁻¹ x.2, 1)) := by
  intro ρ
  obtain ⟨a, b, c⟩ := velocity_flow hs e
    (show Ev (freq (Ray.dil ρ⁻¹ x.2) = 1) from hz.mono fun h =>
      (Ray.freq_dil (inv_nonneg.mpr h.le) _).trans (inv_mul_cancel₀ h.ne')) h
  have d := compressed (g := k.g) (x := x)
    (show Ev (ρ ≠ 0) from hz.mono fun h => h.ne') (d := K[0.006]) (by dominance only)
  have f : k.g.Fits ⊤ (fun y => (y.1, T, Ray.dil ρ⁻¹ y.2, (1 : MatR ι)))
      x (fineCap K[0.006] ρ) (fun _ => K[0.006]) :=
    (d.fst.prodMk ((Gauge.Drift.const T).prodMk (d.snd.prodMk (.const 1)))).fits
      (fun _ => by dominance only)
  constructor
  · refine (f.postDrift b).congr ?_
    evt [(backdrop hs).reg, hz, a] with hs hz a
    exact identify_near hs hz hz a
  · refine c.congr ?_
    evt [(backdrop hs).reg, hz, a] with hs hz a
    exact congrArg (· - _) (identify_scaled hs hz hz a)

/-- Elementary bounds on steps. -/
structure Stride (k : ℝ) (s : Setup ι) : Prop where
  calm : Calm s
  step (e : Bool) (t T : ℝ) (z : Phase) (hz : 0 < freq z) (ht : |T-t| ≤ 4/k) :
    ‖(flow s e t T z).1 - z.1‖ ≤ k ^ (-0.9 : ℝ) ∧
    |freq (flow s e t T z) / freq z - 1| ≤ k ^ (-0.9 : ℝ) ∧
    ‖transfer s e t T z‖ ≤ k ^ (0.01 : ℝ)

private lemma step_aux {k : ℝ} {z w : Phase} {M : MatR ι} (hz : 0 < freq z)
    (h : ‖(Ray.dil (freq z)⁻¹ w, M) - (Ray.dil (freq z)⁻¹ z, 1)‖ ≤ k ^ (-0.9 : ℝ)/2)
    (hk : k ^ (-0.9 : ℝ) + ‖(1 : MatR ι)‖ ≤ k ^ (0.01 : ℝ)) :
    ‖w.1-z.1‖ ≤ k ^ (-0.9 : ℝ) ∧
    |freq w / freq z - 1| ≤ k ^ (-0.9 : ℝ) ∧
    ‖M‖ ≤ k ^ (0.01 : ℝ) := by
  rw [Prod.mk_sub_mk, Prod.norm_def, max_le_iff] at h
  have hp : 0 ≤ k ^ (-0.9 : ℝ) := by price only [h.2]
  refine ⟨(norm_fst_le _).trans (h.1.trans (half_le_self hp)), ?_, ?_⟩
  · have hi := inv_nonneg.mpr hz.le
    have d := (freq_lip _ _).trans (mul_le_mul_of_nonneg_left h.1 (by norm_num))
    rwa [Ray.freq_dil hi, Ray.freq_dil hi, inv_mul_cancel₀ hz.ne', ← div_eq_inv_mul,
      mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at d
  · price! only [hk, hp, h.2, norm_sub_norm_le M (1 : MatR ι)]

lemma stride (hs : Mild k δ s) : Ev (Stride k.val s) := by
  refine Ev.mp ?_ ((backdrop hs).reg.mono fun a => Stride.mk a)
  refine Ev.forall_finite.mpr fun e => ?_
  simp only [Ev.forall_iff, Ev.imp_iff]
  intro t T z hz ht
  have h := (short_flight hs e (x := (t, z)) (T := T) hz
    (by dsimp; dominance only [ht])).2
  have h₁ : Ev (‖result s e T (freq z) (t, z) - (Ray.dil (freq z)⁻¹ z, 1)‖ ≤ K[-0.9]/2) := by
    dsimp at h
    dominance only [h]
  have h₂ : Ev (K[-0.9] + ‖(1 : MatR ι)‖ ≤ K[0.01]) := by dominance only
  evt [hz, h₁, h₂] with a b c
  exact step_aux a b c

omit [DecidableEq ι] in
lemma mv_cost (k : Scale) (ι : Type) [Fintype ι] :
    Ev (∀ (M : MatR ι) u, len (M *ᵥ u) ≤ k.val ^ (0.01 : ℝ) * ‖M‖ * len u) := by
  let B : MatR ι →L[ℝ] (ι → ℝ) →L[ℝ] (ι → ℝ) :=
    (Matrix.mulVecBilin ℝ ℝ).toContinuousBilinearMap
  have h : Ev (Real.sqrt (Fintype.card ι) * B.opNorm ≤ k.val ^ (0.01 : ℝ)) := by dominance only
  evt [h] with h
  intro M u
  calc
    _ ≤ _ := (len_le _).trans (mul_le_mul_of_nonneg_left (B.le_opNorm₂ M u) (Real.sqrt_nonneg _))
    _ ≤ _ := by
      have := k.pos
      rw [← mul_assoc, ← mul_assoc]
      gcongr
      · exact h
      · exact norm_le_len u

end Hamilton

/-! ### Helpers -/

lemma below {a b : ℝ} {x : ℋ ℝ} (h : k.Bd a x) (hab : a < b) : Ev (x ≤ k.val ^ b) :=
  (h b hab).mono (fun hx => (le_abs_self x).trans hx)

lemma exp_bound {x : ℝ} (hx : x ≤ 1/2) : Real.exp x ≤ 2 :=
  (Real.exp_le_exp.mpr hx).trans
    ((Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num))

def rel (x : Scan.Node) := rz x.freq⁻¹

open Scan.Node in
lemma atGap (x y : Phase) (t : ℝ) :
    Scan.Node.gap (t, x) (t, y) = gap x y := by
  rw [Scan.Node.gap, Prod.dist_eq, Prod.dist_eq, Real.dist_eq, ← max_assoc, gap, Prod.dist_eq]
  simp only [Scan.Node.log, pt, Ray.event, z, Scan.Node.t]
  rw [dist_eq_norm, ← X.cons_sub, X.norm_cons, sub_self, norm_zero, max_eq_right (norm_nonneg _),
    ← dist_eq_norm]
  rfl

variable {ι : Type} [Fintype ι] {s : Setup ι} {t t' : ℝ} {z : Phase} {e : Bool}

/-- Future flow curve in node space. -/
def curve (s : Setup ι) (t : ℝ) (z : Phase) (r : ℝ) : Scan.Node :=
  (r, flow s true t r z)

lemma Calm.diff (hs : Calm s) (t z r) (hz : 0 < freq z) :
    HasDerivAt (curve s t z) (speed s (curve s t z r)) r :=
  (hasDerivAt_id' r).prodMk (hs.track hz true t r).toRayPath.deriv

lemma flow_self (s : Setup ι) (e : Bool) (t z) : flow s e t t z = z :=
  Wave.traj_self ..

lemma mild {s : ℋ (Setup ι)} (hs : Mild k light s) : Mild k δ s :=
  hs.mono (by norm_num [light, δ])

lemma Flight.le {k : ℝ} (h : Flight k s e t t' z) (hk : 1 < k) : t ≤ t' :=
  sub_nonneg.mp ((one_div_pos.mpr (zero_lt_one.trans hk)).le.trans h.len.1)

/-! ## Short-time symbol estimates shared by gates and tubes -/

def Slow {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] (v : ℝ) (f : E → F) :=
  ∀ x y, ‖f x - f y‖ ≤ v ^ (0.01:ℝ) * ‖x - y‖

lemma slow {E F I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E I] [Fintype I]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℋ (E → F)}
    (h : ∀ x : ℋ E, k.g.Drift ⊤ f x (fun _ => K[0.006]) K[0.001]) :
    Ev (Slow k.val f) := by
  suffices hh : Ev (∀ x, DifferentiableAt ℝ f x ∧ ‖fderiv ℝ f x‖ ≤ K[0.01]) by
    evt [hh]
    exact fun x y => convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => (hh x).1) (fun x _ => (hh x).2) (Set.mem_univ _) (Set.mem_univ _)
  refine Ev.forall_iff.mpr fun x => Ev.and ((h x).uc.diff le_top) ?_
  dominance only [(h x).d1 le_top]

lemma quiet_sym {F : ℋ (Slab.St ℝ)} (h : Fourth.Ultra.Quiet k δ F)
    (x : ℋ (X 4)) :
    k.g.Sym ⊤ F x (fun _ => K[0.006]) K[0.001] := by
  exact .of_iso_cost (.of_ev (Ev.all F.smooth.contDiffAt)) fun w _ _ =>
    (h w x).dom.trans (by unfold δ; dominance only)

lemma quiet_slow {F : ℋ (Slab.St ℝ)} (h : Fourth.Ultra.Quiet k δ F) :
    Ev (Slow k.val F) :=
  slow fun x => (quiet_sym h x).drift

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tiles
