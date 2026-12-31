module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Seam.Short
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewExtra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Box -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Flow -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Simple -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRaySymbol

-- internal

/-!
# Short ray flow

Null flow exists over the short slab (`Short.segment`), with precise
low-order estimates (`Short.flow_move`, `Short.flow_low`) and higher
symbol bounds under high-order metric bounds (`Rich.flow_band`).

Work first at unit frequency (in `R`-gauge). Bootstrap in a tube of radius
`b.r / sqrt R`. The RHS has controlled first jet in the tube; `Ode.short_flow`
gives existence, bounded first derivatives, displacement (even differentially
at fixed times) controlled by elapsed time, so solutions stay in the tube.
For higher jets, use `Ode.drift_flow`: vector field and flow have the same
isotropic derivative cap `K^σ` (take `σ` nonnegative); already know bounded
first derivatives of subflows in R-gauge, so also in K-gauge.
Finally, transfer from R-unit to K-unit frequency by exact homogeneity:
for a jet at one phase point, rescale by a **constant**, normalizing that point.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Seam

set_option autoImplicit false
open scoped Accelerate FastAdditive

open scoped Dominance

variable {R K : Scale} {σ : ℝ} {b : ℋ Slab}
variable {s t : ℋ ℝ} {z : ℋ (Ray.Phase 3)}

open Set Filter Function Ray Gauge -- internal

namespace Short
open scoped EvRW

-- begin internal

/-- Phase point with `R`-unit momentum, strictly inside the spatial ball. -/
private structure Controlled (R : Scale) (b : ℋ Slab) (t : ℋ ℝ) (z : ℋ (Phase 3)) : Prop where
  slab : Short R b
  time : Ev (t ∈ b.I)
  near : Near b z.1
  mag : R.Mag 0 z.2

private lemma Controlled.mem (c : Controlled R b t z) : Ev (event t z ∈ b.zone) := by
  obtain ⟨_, ha, e⟩ := c.near
  evt [e, c.time, c.slab.radius] with e ht r
  simp only [Slab.zone, mem_ofPred, event, X.cons_zero, X.tail_cons]
  exact ⟨ht, e.trans (mul_le_of_le_one_left r.1.le ha.le)⟩

private lemma Controlled.temporal (c : Controlled R b t z) :
    Ev (TemporalAt 2 b.g (event t z)) := by
  evt [c.mem, c.slab.temporal] with m g; exact (g _ m).of_le le_top

private lemma Controlled.good (c : Controlled R b t z) : Ev (Good b.g 0 t z) := by
  evt [c.temporal, c.mag.lo.ne_zero] with g n
  exact good_null.mpr ⟨g, n⟩

private lemma Controlled.one (c : Controlled R b t z) :
    R.g.Sym 1 (uncurry (rhs b.g 0)) (t, z) (fun _ => 1) 1 :=
  sym_one_rhs c.temporal (by dominance! only [c.slab.size _ c.mem])
    (by dominance only [c.mag]) (by dominance only [c.mag])

private lemma duration' (h : Short R b) (hs : Ev (s ∈ b.I)) (ht : Ev (t ∈ b.I)) :
    Ev (|t-s| * R.val ≤ b.r) := by
  evt [h.duration, ht, hs] with d ht hs
  exact d _ ht _ hs

private lemma mid (h : Short R b) (hs : Ev (s ∈ b.I)) (ht : Ev (t ∈ b.I))
    {u : ℋ ℝ} (hu : Ev (u ∈ uIcc s t)) : Ev (u ∈ b.I) := by
  evt [h.interval, hs, ht, hu] with e i j k
  exact e.uIcc_subset i j k

private lemma dur (h : Short R b) (hs : Ev (s ∈ b.I)) (ht : Ev (t ∈ b.I)) :
    R.g.Dom (t-s) 1 := by
  obtain ⟨rp, ru⟩ := Ev.and_iff.mp h.radius
  dominance only [h.duration' hs ht, rp, ru]

private lemma Controlled.perturb (c : Controlled R b s z) (ht : Ev (t ∈ b.I))
    {y : ℋ (Phase 3)} (hy : R.g.Dom (y-z) (b.r / Real.sqrt R.val)) :
    Controlled R b t y := by
  obtain ⟨rp, ru⟩ := Ev.and_iff.mp c.slab.radius
  refine ⟨c.slab, ht, ?_, ?_⟩
  · obtain ⟨a, ha, e⟩ := c.near
    obtain ⟨q, hq, q1⟩ := exists_between ha
    have bound (d : ℝ) (hd : 0 < d) : Ev (‖y-z‖ ≤ d*b.r) := by
      dominance only [hy, hd, rp]
    have gap := bound _ (sub_pos.mpr hq)
    refine ⟨q, q1, ?_⟩
    evt [e, gap] with e d
    refine (dist_triangle y.1 z.1 b.x).trans ?_
    rw [dist_eq_norm y.1]
    rw [sub_mul, le_sub_iff_add_le] at d
    exact (add_le_add (norm_fst_le (y-z)) e).trans d
  · have l : R.g.Dom (y.2-z.2) _ := hy.clm (ContinuousLinearMap.snd ..)
    dominance only [l, c.mag, rp, ru]

/-- Low-order control and persistence. -/
private structure Run (R : Scale) (b : ℋ Slab) (s t : ℋ ℝ) (z : ℋ (Phase 3)) : Prop where
  ode : Ev (Ode.Flows (rhs b.g 0) s t z)
  joint : R.g.Drift 1 b.flow (s, t, z) (fun _ => 1) 1
  step : R.g.Sym 1 (fun y => flow b.g 0 s t y - y) z (fun _ => 1) (t-s)
  stop : Controlled R b t (flow b.g 0 s t z)

private lemma Controlled.run (c : Controlled R b s z) (ht : Ev (t ∈ b.I)) : Run R b s t z := by
  obtain ⟨rp, ru⟩ := Ev.and_iff.mp c.slab.radius
  have d := c.slab.duration' c.time ht
  obtain ⟨f, g, m, _⟩ := Ode.short_flow (v := rhs b.g 0) (G := R.g) (s := s) (t := t) (x := z)
    (d := 1) (τ := 1) (R := b.r / Real.sqrt R.val) (V := 1) le_rfl (Ev.all one_ne_zero)
    (fun u hu y hy => (c.perturb (c.slab.mid c.time ht hu) (Dom.of_le hy)).one.cost
      (by rintro (_ | _) <;> exact Dom.refl))
    (by dominance only)
    (by dominance only [d, rp])
    (by dominance only [d, rp, ru])
  simp only [inv_one, mul_one] at g m
  refine ⟨f, g.cost (by rintro (_ | (_ | _)) <;> exact Dom.refl), m, c.perturb ht ?_⟩
  exact m.val.trans (by dominance only [d, rp])

private lemma Controlled.segment (c : Controlled R b s z) (ht : Ev (t ∈ b.I)) :
    Ev (Segment b.g s t z b.zone) := by
  have along (u : ℋ ℝ) (hu : Ev (u ∈ uIcc s t)) :=
    (c.run (c.slab.mid c.time ht hu)).stop
  have k : Ev (∀ u ∈ uIcc s t, Good b.g 0 u (flow b.g 0 s u z) ∧
      event u (flow b.g 0 s u z) ∈ b.zone) := by
    simp only [Ev.forall_iff, Ev.imp_iff]
    exact fun u hu => (along u hu).good.and (along u hu).mem
  evt [(c.run ht).ode, k] with f k
  exact ⟨⟨fun u => flow b.g 0 s u z,
    ⟨fun u hu => (k u hu).1, fun u hu => (f.sol u hu).2⟩, flow_self⟩,
    fun u hu => (k u hu).2⟩

private lemma normalized (hp : Ev (z.2 ≠ 0)) :
    R.Mag 0 (dil ‖z.2‖⁻¹ z).2 := by
  have e : Ev (‖(dil ‖z.2‖⁻¹ z).2‖ = 1) := by
    evt [hp] with n; simp [dil, norm_smul, n]
  dominance only [e]

-- end internal

theorem segment (h : Short R b) (hs : Ev (s ∈ b.I)) (ht : Ev (t ∈ b.I))
    (hz : Near b z.1) (hp : Ev (z.2 ≠ 0)) :
    Ev (Ray.Segment b.g s t z b.zone) := /-impl-/ by
  have c : Controlled R b s (dil ‖z.2‖⁻¹ z) := ⟨h, hs, hz, normalized hp⟩
  evt [c.segment ht, hp] with f hp
  have p := norm_pos_iff.mpr hp
  simpa only [← dil_mul, mul_inv_cancel₀ p.ne', dil_one] using f.to_dil p

theorem flow_smooth (h : Short R b) (hs : Ev (s ∈ b.I)) (ht : Ev (t ∈ b.I))
    (hz : Near b z.1) (hp : Ev (z.2 ≠ 0)) :
    Ev (CAt ⊤ b.flow (s, t, z)) := /-impl-/ by
  evt [h.segment hs ht hz hp, h.temporal] with f g
  exact f.reg_of (fun x hx => (g x hx).smooth.lower le_top)

theorem flow_move (h : Short R b) (hs : Ev (s ∈ b.I)) (ht : Ev (t ∈ b.I))
    (hz : Near b z.1) (hp : Ev (z.2 ≠ 0)) :
    R.g.Dom ((Ray.flow b.g 0 s t z).1 - z.1) (t - s) ∧
    R.g.Dom ((Ray.flow b.g 0 s t z).2 - z.2) ((t - s) * ‖z.2‖) := /-impl-/ by
  have eq : Ev (flow b.g 0 s t (dil ‖z.2‖⁻¹ z) - dil ‖z.2‖⁻¹ z =
      dil ‖z.2‖⁻¹ (flow b.g 0 s t z - z)) := by
    evt [h.segment hs ht hz hp, hp] with f hp
    rw [f.flows.flow_dil (by positivity)]
    simp [dil, smul_sub]
  have c : Controlled R b s (dil ‖z.2‖⁻¹ z) := ⟨h, hs, hz, normalized hp⟩
  have m := (c.run ht).step.val
  evrw [eq] at m
  refine ⟨m.clm (ContinuousLinearMap.fst ..), ?_⟩
  have a : R.g.Dom (‖z.2‖⁻¹ • ((flow b.g 0 s t z).2-z.2)) (t-s) :=
    m.clm (ContinuousLinearMap.snd ..)
  dominance only [a, hp]

theorem flow_low (h : Short R b) (hs : Ev (s ∈ b.I)) (ht : Ev (t ∈ b.I))
    (hz : Near b z.1) (hp : R.Mag 0 z.2) :
    R.Bd 0 (fderiv ℝ b.flow (s, t, z)) ∧
    R.g.Dom (fderiv ℝ (Ray.flow b.g 0 s t) z - .id ℝ (Ray.Phase 3)) (t - s) := /-impl-/ by
  have c : Controlled R b s z := ⟨h, hs, hz, hp⟩
  have a := c.run ht
  constructor
  · dominance! only [a.joint.d1_one le_rfl]
  refine (a.step.drift.d1_one le_rfl).congr ?_
  evt [c.segment ht] with seg
  exact (seg.flows.differentiableAt.hasFDerivAt.sub (hasFDerivAt_id z)).fderiv

end Short

-- begin internal

open Short

private lemma Short.Controlled.low (c : Controlled R b s z) (ht : Ev (t ∈ b.I)) :
    R.g.Dom (fderiv ℝ (flow b.g 0 s t) z) 1 := by
  dominance! only [(c.slab.flow_low c.time ht c.near c.mag).2, c.slab.dur c.time ht]

private lemma Rich.liftDom {E : Type} [Norm E] {y : ℋ E} {d : ℋ ℝ}
    (h : Rich R K σ b) (hy : R.g.Dom y d) : K.g.Dom y d := by
  intro ε he
  evt [hy ε he, h.r_le_k] with a le
  exact a.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow R.pos.le le he.le) (abs_nonneg _))

private lemma Rich.hi_rhs (h : Rich R K σ b) (hp : 0 ≤ σ) (c : Controlled R b t z) :
    K.g.Dom (Ray.rhs b.g 0 t z) 1 ∧
      K.g.Drift ⊤ (uncurry (Ray.rhs b.g 0)) (t, z) (fun _ => K.val^σ) (K.val^σ)⁻¹ := by
  have g := (h.band.lower (show 1 ≤ 2 by decide)).drift hp _ c.mem
  have dg := (View.Band.fderiv_free (n := 1) h.band).drift hp _ c.mem
  simp only [View.of, one_mul, zero_sub] at g dg
  have a := c.temporal
  have size := c.slab.size _ c.mem
  obtain ⟨adm, dd, _⟩ := dom_of_size a (P := K.g) (h.liftDom (by dominance! only [size]))
  have q := drift_rhs (k := ⊤) (d := (K.val^σ)⁻¹)
    (by dominance only [hp]) (by evt []; have := K.pos; positivity)
    (by evt [a] with a; exact a.of_le (by norm_num)) adm
    (by simp only [inv_inv]; exact g.mono (by dominance only))
    dd
    (by simp only [inv_inv]; exact dg.mono (by dominance only))
    (h.liftDom (by dominance only [c.mag])) (h.liftDom (by dominance only [c.mag]))
  simpa only [inv_inv] using! q

private lemma Rich.unit (h : Rich R K σ b) (hσ : 0 ≤ σ)
    (c : Controlled R b s z) (ht : Ev (t ∈ b.I)) :
    K.g.Drift ⊤ b.flow (s, t, z) (fun _ => K.val^σ) (K.val^σ)⁻¹ := by
  have hs := c.time
  have mass : Ode.Mass K.g (fun _ => 1) s t :=
    .const (by simpa using h.liftDom (h.toShort.dur hs ht))
  refine (Ode.drift_flow (τ := K.val^σ) (d := K.val^σ) le_top (c.run ht).ode
    (by dominance only [hσ]) mass ?_ ?_).cost (by rintro (_ | (_ | _)) <;> exact Dom.refl)
  · intro r hr
    obtain ⟨a, d⟩ := h.hi_rhs hσ (c.run (c.slab.mid hs ht hr)).stop
    have d := d.cost (c' := Sum.elim (fun _ => K.val^σ) (fun _ => K.val^σ))
      (by rintro (_ | _) <;> exact Dom.refl)
    exact ⟨(d.mono (by dominance only [hσ])).sym (a.trans (by dominance only [hσ])),
      by simp only [one_div]; exact d.curryRight (fun _ _ => trivial)⟩
  · intro r hr u hu
    have t' := c.slab.mid hs ht hr
    exact h.liftDom ((c.run (c.slab.mid hs t' hu)).stop.low t')

private lemma drift_dil {P : Gauge} {W a : ℋ ℝ} {x : ℋ (ℝ × ℝ × Phase 3)}
    {f : ℋ (ℝ × ℝ × Phase 3 → Phase 3)}
    (h : P.Drift ⊤ f x (fun _ => W) W⁻¹) (ha : P.Dom a 1) :
    P.Drift ⊤ (fun y => dil a (f y)) x (fun _ => W) W⁻¹ := by
  have g := h.snd.map (ha.clm (ContinuousLinearMap.lsmul ℝ ℝ))
  exact h.fst.prodMk (g.mono (by dominance only))

private lemma Rich.hi (h : Rich R K σ b) (hσ : 0 ≤ σ) (hs : Ev (s ∈ b.I)) (ht : Ev (t ∈ b.I))
    (hz : Near b z.1) (hp : K.Mag 0 z.2) :
    K.g.Drift ⊤ b.flow (s, t, z) (fun _ => K.val^σ) (K.val^σ)⁻¹ := by
  have a := h.unit (z := dil ‖z.2‖⁻¹ z) hσ ⟨h.toShort, hs, hz, normalized hp.lo.ne_zero⟩ ht
  have d : K.g.Drift ⊤ (fun y => y) (s, t, z) (fun _ => K.val^σ) (K.val^σ)⁻¹ :=
    Drift.of_linear (ContinuousLinearMap.id ℝ _) (fun i => by dominance only)
  have g := d.fst.prodMk (d.snd.fst.prodMk
    (drift_dil d.snd.snd (a := ‖z.2‖⁻¹) (by dominance only [hp])))
  have r := a.comp (x := (s, t, z)) (f := fun q => (q.1, q.2.1, dil ‖z.2‖⁻¹ q.2.2))
    (g.fits (fun _ => by dominance only))
  refine (drift_dil r (a := ‖z.2‖) (by dominance only [hp])).congr ?_
  evt [h.toShort.segment hs ht hz hp.lo.ne_zero, hp.lo.ne_zero] with seg n
  refine seg.flows.eventually.mono fun q f => ?_
  simp only [comp_apply, Slab.flow]
  rw [f.flow_dil (by positivity), ← dil_mul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr n), dil_one]

private lemma Rich.bd (h : Rich R K σ b) (hs : Ev (s ∈ b.I)) (ht : Ev (t ∈ b.I))
    (hz : Near b z.1) (hp : K.Mag 0 z.2) :
    K.Bd 0 (flow b.g 0 s t z) := by
  have close : Ev (‖(flow b.g 0 s t z).1 - b.x‖ ≤ 1) := by
    evt [h.toShort.segment hs ht hz hp.lo.ne_zero, h.radius] with seg rad
    have k := seg.mem.2.trans rad.2
    rwa [event, X.tail_cons, dist_eq_norm] at k
  have A : K.g.Dom (flow b.g 0 s t z).1 1 := by dominance only [close, h.center]
  have d := h.liftDom (h.toShort.dur hs ht)
  have v := h.liftDom (h.toShort.flow_move hs ht hz hp.lo.ne_zero).2
  have B : K.g.Dom (flow b.g 0 s t z).2 1 := by dominance only [d, v, hp]
  have bd : K.g.Dom (flow b.g 0 s t z) 1 := A.prodMk B
  dominance only [bd]

-- end internal

theorem Rich.flow_band (h : Rich R K σ b) :
    (starts K b).Band 1 σ 0 b.flow := /-impl-/ by
  have h' : Rich R K (max σ 0) b := ⟨h.toShort, h.r_le_k, h.center, h.band.floor⟩
  have g : (starts K b).bare.Band 1 (max σ 0) 0 b.flow := by
    rw [View.band_one_bare (le_max_right _ _)]
    intro x hx
    obtain ⟨hs, ht, hz, hp⟩ := hx
    have a := h'.hi (le_max_right _ _) hs ht hz hp
    exact ⟨h.bd hs ht hz hp, a.mono (by dominance! only [hp])⟩
  change (starts K b).bare.Band 1 σ 0 b.flow
  simpa [View.Band, max_assoc] using g

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Seam
