module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.ThirdLensMates
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.ThirdTuneFlight
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRayTransport
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.GeoTensorSymBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Bounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRaySize

/-!
# Ordinary flights and comparisons

Bounds for model and host: short flights in metrics with ordinary estimates
to low order (`ClearAir`). And compare two such airspaces in a `K`-regime
(`InSync.compare`, `InSync.compareD`), via variation of constants.
We trade half the comparison gain for control of first derivatives.

Also helpers for value comparisons (Taylor, interpolation to first order).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

public section
noncomputable section
open scoped Dominance

open scoped Accelerate FastAdditive

open Filter Topology

/-! ## Mean value and interpolation helpers -/

section
namespace Gauge

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {P : Gauge} {x y : ℋ E} {f : ℋ (E → F)} {r s : ℋ ℝ}

alias seg_dom := Dom.segment_left

lemma dom_diff (d : P.Dom (y-x) r)
    (hf : ∀ z : ℋ E, P.Dom (z-x) r →
      Ev (DifferentiableAt ℝ f z) ∧ P.Dom (fderiv ℝ f z) s) :
    P.Dom (f y - f x) (s*r) :=
  dom_segment' fun z hz => ⟨(hf z (seg_dom d hz)).1, (hf z (seg_dom d hz)).2.eval d⟩

lemma dom_sub_linear (d : P.Dom (y-x) r) (A : ℋ (E →L[ℝ] F))
    (hf : ∀ z : ℋ E, P.Dom (z-x) r →
      Ev (DifferentiableAt ℝ f z) ∧ P.Dom (fderiv ℝ f z - A) s) :
    P.Dom (f y - f x - A (y-x)) (s*r) :=
  remainder_segment fun z hz => ⟨(hf z (seg_dom d hz)).1, (hf z (seg_dom d hz)).2.eval d⟩

variable {ι : Type} [Axes E ι] [Fintype ι] {k l : ℕ∞}

/-- Alias here for `Drift.fderiv_bound`. -/
lemma Drift.D_shift {c : ℋ (ι → ℝ)} (h : P.Drift k f x c s) (hl : l+1 ≤ k)
    (d : ∀ i, P.Dom (s * c i) r) : P.Sym l (fderiv ℝ f) x c r :=
  h.fderiv_bound hl d

lemma Sym.D_one (h : P.Sym k f x (fun _ => 1) s) (l : ℕ∞)
    (hl : l+1 ≤ k := by decide) :
    P.Sym l (fderiv ℝ f) x (fun _ => 1) s :=
  h.drift.fderiv_one hl

lemma mates_one (d : P.Dom (x-y) r)
    (hf : ∀ z : ℋ E, P.Dom (z-y) r → P.Sym k f z (fun _ => 1) 1)
    (hk : 1 ≤ k := by decide) : P.Mates r (f x) (f y) := by
  refine ⟨(hf _ d).val, (hf _ (.self_pair _)).val, ?_⟩
  refine (dom_diff (s := 1) d ?_).congr_right (Ev.all (one_mul _))
  exact fun z dz => ⟨(hf z dz).uc.diff hk, (hf z dz).drift.d1_one hk⟩

lemma dom_taylor2 (d : P.Dom (y-x) r)
    (hf : ∀ z : ℋ E, P.Dom (z-x) r → P.Sym 2 f z (fun _ => 1) 1) :
    P.Dom (f y - f x - fderiv ℝ f x (y-x)) (r*r) :=
  dom_sub_linear d _ fun z dz =>
    ⟨(hf _ dz).uc.diff (by decide), (mates_one dz fun _ du => (hf _ du).D_one 1).diff⟩

lemma dom_D2 (hr : Ev (r ≠ 0))
    (hf : ∀ z : ℋ E, P.Dom (z-x) r → P.Sym 2 f z (fun _ => 1) 1)
    (hv : ∀ z : ℋ E, P.Dom (z-x) r → P.Dom (f z) (r*r)) :
    P.Dom (fderiv ℝ f x) r := by
  refine (Dom.of_clm_scaled (a := r*r) hr ?_).trans (by dominance)
  intro v dv
  have d : P.Dom ((x+v)-x) r := by simpa using dv
  have u := (hv _ d).sub (hv x (.self_pair _))
  exact (u.sub (dom_taylor2 d hf)).congr (by evt []; simp)

/-- Error r² at values throughout a radius-r region → error r at first derivative. -/
lemma mates_D2 {g : ℋ (E → F)} (hr : Ev (r ≠ 0))
    (hf : ∀ z : ℋ E, P.Dom (z-x) r → P.Sym 2 f z (fun _ => 1) 1)
    (hg : ∀ z : ℋ E, P.Dom (z-x) r → P.Sym 2 g z (fun _ => 1) 1)
    (hv : ∀ z : ℋ E, P.Dom (z-x) r → P.Dom (f z - g z) (r*r)) :
    P.Mates r (fderiv ℝ f x) (fderiv ℝ g x) := by
  have d : P.Dom (x-x) r := .self_pair _
  refine ⟨((hf x d).D_one 0).val, ((hg x d).D_one 0).val,
    (dom_D2 hr (fun z dz => (hf z dz).sub (hg z dz)) hv).congr ?_⟩
  evt [(hf x d).uc.diff (by decide), (hg x d).uc.diff (by decide)] with a b
  exact (a.hasFDerivAt.sub b.hasFDerivAt).fderiv

end Gauge
end

namespace Lens
open scoped Est
open Gauge Ep

lemma unit_drift {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
    (P : Gauge) (k : ℕ∞) (x : ℋ E) : P.Drift k (fun v => v) x (fun _ => 1) 1 :=
  .of_linear (.id ℝ E) (by intro; dominance)

lemma dom_interval {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : Gauge} {f : ℋ (ℝ → F)} {s t r : ℋ ℝ}
    (hf : ∀ u : ℋ ℝ, Ev (u ∈ Set.uIcc s t) → ∃ v : ℋ F, Ev (HasDerivAt f v u) ∧ P.Dom v r) :
    P.Dom (f t - f s) (r*‖t-s‖) :=
  (Dom.mvt_gap hf).trans (by dominance)

/-! ## Short flights -/

section

/-- Pose of ordinary size with momentum away from zero. -/
structure SoundPose (z : ℋ Pose) : Prop where
  bd : ordinary.Dom z 1
  lo : ordinary.Dom (1 : ℋ ℝ) ‖z.2‖

/-- Start time and shot (end time and launch pose). -/
abbrev Query := ℝ × Shot

/-- Short: also duration ordinarily bounded. -/
structure Short (q : ℋ Query) : Prop where
  span : ordinary.Dom (q.2.1-q.1) 1
  sound : SoundPose q.2.2

variable {q q' : ℋ Query} {z z' : ℋ Pose}

lemma SoundPose.ne (h : SoundPose z) : Ev (z.2 ≠ 0) := by dominance only [h.lo]

lemma SoundPose.close (h : SoundPose z) (d : ¬ K.Lo 0 (z'-z)) : SoundPose z' := by
  constructor
  · dominance only [d, h.bd]
  · have e : ¬ K.Lo 0 (z'.2-z.2) := by
      change ¬ K.Lo 0 (z'-z).2
      dominance only [d]
    dominance only [e, h.lo]

lemma Short.close (h : Short q) (d : ¬ K.Lo 0 (q'-q)) : Short q' := by
  refine ⟨?_, h.sound.close ?_⟩
  · have d' : ¬ K.Lo 0 ((q'.2.1-q'.1)-(q.2.1-q.1)) := by
      conv => arg 1; arg 3; ext; rw [sub_sub_sub_comm]
      change ¬ K.Lo 0 ((q'-q).2.1-(q'-q).1)
      dominance only [d]
    dominance only [d', h.span]
  · change ¬ K.Lo 0 (q'-q).2.2
    dominance only [d]

/-- Pose and transport matrix. -/
abbrev Report := Pose × Mat 4

@[expose] def shoot (g : Field) (q : Query) : Report :=
  (Ray.flow g 0 q.1 q.2.1 q.2.2, Ray.transport g 0 q.1 q.2.1 q.2.2)

/-- Airspace bounds: globally good ray-tracing and ordinary bounds through three
derivatives on the metric. -/
structure ClearAir (g : ℋ Field) : Prop where
  regular : ∃ C : ℝ, Ev (Ray.Regular g C)
  low (x : ℋ (X 4)) : ordinary.Sym 3 g x (fun _ => 1) 1

variable {g : ℋ Field}

namespace ClearAir
variable (h : ClearAir g)
include h

lemma temporal (x : ℋ (X 4)) : Ev (TemporalAt 2 g x) :=
  (Ray.dom_of_regular (P := ordinary) h.regular x).1

lemma flows (s t : ℋ ℝ) (hz : SoundPose z) : Ev (Ray.Flows g 0 s t z) := by
  obtain ⟨_, hh⟩ := h.regular
  evt [hh, hz.ne] with r ne
  exact r.flows s t ne

lemma good (s : ℋ ℝ) (hz : SoundPose z) : Ev (Ray.Good g 0 s z) :=
  (h.flows s s hz).mono fun d => d.start

lemma size (x : ℋ (X 4)) : ordinary.Dom (Ray.size g x) 1 :=
  (Ray.dom_of_regular h.regular x).2

lemma adm (x : ℋ (X 4)) : ordinary.Adm (g x) := by
  refine ⟨(h.temporal x).mono fun d => d.eventually_temporal.self_of_nhds, ?_⟩
  have sz := h.size x
  unfold Ray.size at sz
  dominance only [sz, show Ev (0 ≤ temporalSize (g x)) from Ev.all (temporalSize_nonneg _)]

lemma safe (hq : Short q) : Safe g q.1 q.2.1 q.2.2 := by
  have f := hq.sound.bd.snd
  have l := hq.sound.lo
  refine Tuneful.safe ⟨f.len, ?_⟩ (fun x => ⟨h.temporal x, h.size x⟩) hq.span
  exact l.trans (Dom.of_len (x := q.2.2.2) .refl).norm

/-- Global ordinary bounds, by flow estimates. -/
lemma tame (hq : Short q) :
    ordinary.Sym 2 (shoot g) q (fun _ => 1) 1 ∧ SoundPose (shoot g q).1 := by
  have s := h.safe hq
  have f := s.low (k := 2) (by decide) (fun _ _ => h.low _)
  have b : ordinary.Dom (Ray.flow g 0 q.1 q.2.1 q.2.2) 1 := by
    dominance only [hq.sound.bd, s.move, hq.span]
  exact ⟨((f.pose.mono (by dominance only)).sym b).prodMk f.par,
    b, s.tune.hi⟩

lemma sym (hq : Short q) :
    K.g.Sym 2 (shoot g) q (fun _ => 1) 1 := .of_ordinary (h.tame hq).1

lemma sound (hq : Short q) : SoundPose (shoot g q).1 := (h.tame hq).2

lemma vary {r : ℋ ℝ} (hq : Short q) (hr : ¬ K.Lo 0 r) (d : K.g.Dom (q'-q) r) :
    K.g.Mates r (shoot g q') (shoot g q) :=
  mates_one d fun _ d' => h.sym (hq.close (by dominance only [hr, d']))

lemma varyD {r : ℋ ℝ} (hq : Short q) (hr : ¬ K.Lo 0 r) (d : K.g.Dom (q'-q) r) :
    K.g.Mates r (fderiv ℝ (shoot g) q') (fderiv ℝ (shoot g) q) :=
  mates_one d fun _ d' => (h.sym (hq.close (by dominance only [hr, d']))).D_one 1

end ClearAir

end

/-! ## Variation of constants

Extend the ray flow with a transported matrix as further variables.
`rayV`: generator (including ticking); `carry`: evolve from a varying start time
to a fixed end time.
-/

/-- Pose rate and transport rate at identity. -/
@[expose] def rateRay (g : Field) (t : ℝ) (z : Pose) : Report :=
  (Ray.rhs g 0 t z, -conn g (Ray.event t z) (Ray.event 1 (Ray.rhs g 0 t z)))

@[expose] def carry (g : Field) (t : ℝ) (p : ℝ × Report) : Report :=
  let v := shoot g (p.1, t, p.2.1)
  (v.1, v.2.mm p.2.2)

@[expose] def rayV (g : Field) (t : ℝ) (p : Report) : ℝ × Report :=
  let a := rateRay g t p.1
  (1, a.1, a.2.mm p.2)

section
variable {g : Field} {s u t : ℝ} {z : Pose}

lemma shoot_self : shoot g (s, s, z) = (z, Mat.one 4) := by simp [shoot, Ray.flow_self]

lemma shoot_rate (d : Ray.Flows g 0 s u z) :
    HasDerivAt (fun v => shoot g (s, v, z))
      (let p := shoot g (s, u, z); let a := rateRay g u p.1; (a.1, a.2.mm p.2)) u := by
  dsimp only [rateRay, shoot]; rw [Mat.neg_mm]
  exact d.hasDerivAt.prodMk d.transport_deriv

lemma mm_D {p q : ℝ → Mat 4} {v w} (dp : HasDerivAt p v t) (dq : HasDerivAt q w t) :
    HasDerivAt (fun u => (p u).mm (q u)) (v.mm (q t) + (p t).mm w) t := by
  simp only [hasDerivAt_pi, Pi.add_apply, Mat.mm, ← Finset.sum_add_distrib]
  simp only [hasDerivAt_pi] at dp dq
  exact fun _ _ => HasDerivAt.fun_sum fun _ _ => (dp _ _).mul (dq _ _)

lemma carry_null {p : Report} (d : Ray.Flows g 0 s t p.1)
    (f : DifferentiableAt ℝ (carry g t) (s, p)) :
    fderiv ℝ (carry g t) (s, p) (rayV g s p) = 0 := by
  let path (u : ℝ) : ℝ × Report :=
    let w := shoot g (s, u, p.1)
    (u, w.1, w.2.mm p.2)
  have init : path s = (s, p) := by simp [path, shoot_self]
  have pd : HasDerivAt path (rayV g s p) s := by
    have m := shoot_rate d.start.flows
    simp only [shoot_self, Mat.mm_one] at m
    have mat := mm_D m.snd (hasDerivAt_const s p.2)
    rw [Mat.mm_zero, add_zero] at mat
    exact (hasDerivAt_id' s).prodMk (m.fst.prodMk mat)
  have c := f.hasFDerivAt
  rw [← init] at c ⊢
  have D := c.comp_hasDerivAt _ pd
  refine D.unique ((hasDerivAt_const s (carry g t (s, p))).congr_of_eventuallyEq ?_)
  have ev : ∀ᶠ u in 𝓝 s, Ray.Flows g 0 s u p.1 :=
    (continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const)).eventually
      d.start.flows.eventually
  filter_upwards [ev] with u du
  dsimp only [Function.comp_apply, carry, shoot, path]
  rw [du.flow_change d, ← Mat.mm_assoc, du.transport_change d]

/-- Vary crossover time: run first in `g'`, then in `g`. -/
lemma carry_cross {g' : Field} (d' : Ray.Flows g' 0 s u z)
    (d : Ray.Flows g 0 u t (shoot g' (s, u, z)).1)
    (f : DifferentiableAt ℝ (carry g t) (u, shoot g' (s, u, z))) :
    HasDerivAt (fun v => carry g t (v, shoot g' (s, v, z)))
      (let p := shoot g' (s, u, z)
       fderiv ℝ (carry g t) (u, p) (rayV g' u p - rayV g u p)) u := by
  dsimp only
  rw [map_sub, carry_null d f, sub_zero]
  have a : HasDerivAt (fun v => (v, shoot g' (s, v, z)))
      (rayV g' u (shoot g' (s, u, z))) u :=
    (hasDerivAt_id' u).prodMk (shoot_rate d')
  exact f.hasFDerivAt.comp_hasDerivAt _ a

end

variable {q : ℋ Query} {z : ℋ Pose} {g : ℋ Field}

private local instance : Axes (Mat 4) (Fin (Module.finrank ℝ (Mat 4))) :=
  Axes.ofBasis (Module.finBasis ℝ (Mat 4))

private lemma ClearAir.carry_sym {p : ℋ Report} {u t : ℋ ℝ}
    (h : ClearAir g) (hq : Short (u, t, p.1)) (bd : K.g.Dom p.2 1) :
    K.g.Sym 2 (carry g t) (u, p) (fun _ => 1) 1 := by
  have d := unit_drift K.g 2 (u, p)
  have fit : K.g.Fits 2 (fun v => (v.1, t, v.2.1)) (u, p) (fun _ => 1) (fun _ => 1) :=
    (d.fst.prodMk (.prodMk (.const _) d.snd.fst)).fits_one
  have a := (h.sym hq).comp (f := fun v : ℝ × Report => (v.1, t, v.2.1)) fit
  exact a.fst.prodMk ((a.snd.mm (d.snd.snd.sym bd)).mono (by dominance))

/-! ## Flight comparisons -/

/-- Clear airspaces with first-order metric match. -/
structure InSync (g g' : ℋ Field) (r : ℋ ℝ) : Prop where
  left : ClearAir g
  right : ClearAir g'
  field (x : ℋ (X 4)) :
    K.g.Sym 1 (fun y => g y - g' y) x (fun _ => 1) r

variable {g' : ℋ Field} {r : ℋ ℝ}

lemma ClearAir.admK (h : ClearAir g) (x : ℋ (X 4)) : K.g.Adm (g x) :=
  ⟨(h.adm x).temporal, .of_ordinary (h.adm x).size⟩

lemma mates_christ {x y : ℋ (X 4)}
    (mi : K.g.Mates r (g x).inv (g' y).inv)
    (mg : K.g.Mates r (fderiv ℝ g x) (fderiv ℝ g' y)) :
    K.g.Mates r (christ g x) (christ g' y) := by
  unfold christ pd
  simp only [div_eq_mul_inv]
  est

namespace InSync
variable (h : InSync g g' r)
include h

lemma metric (x : ℋ (X 4)) : K.g.Mates r (g x) (g' x) :=
  ⟨.of_ordinary (h.left.low x).val, .of_ordinary (h.right.low x).val, (h.field x).val⟩

lemma D (x : ℋ (X 4)) : K.g.Mates r (fderiv ℝ g x) (fderiv ℝ g' x) := by
  refine ⟨.of_ordinary ((h.left.low x).D_one 0).val,
    .of_ordinary ((h.right.low x).D_one 0).val,
    ((h.field x).D_one 0).val.congr ?_⟩
  evt [(h.left.low x).uc.diff (by decide), (h.right.low x).uc.diff (by decide)] with a b
  exact (a.hasFDerivAt.sub b.hasFDerivAt).fderiv

lemma gamma (x : ℋ (X 4)) : K.g.Mates r (christ g x) (christ g' x) :=
  mates_christ ((h.metric x).inv_adm (h.left.admK x) (h.right.admK x)) (h.D x)

lemma rhs (t : ℋ ℝ) (hz : SoundPose z) : K.g.Mates r (Ray.rhs g 0 t z) (Ray.rhs g' 0 t z) := by
  refine ((h.metric (Ray.event t z)).rhsJet (h.left.admK _) (h.right.admK _)
    (.refl (.of_ordinary hz.bd.snd)) (.of_ordinary hz.lo) (.of_ordinary hz.lo)
    (h.D (Ray.event t z))).congr ?_ ?_
  · evt [h.left.good t hz] with a
    rw [a.rhs_eq]; simp
  · evt [h.right.good t hz] with a
    rw [a.rhs_eq]; simp

lemma v (t : ℋ ℝ) {p : ℋ Report} (hz : SoundPose p.1) (bd : K.g.Dom p.2 1) :
    K.g.Mates r (rayV g t p) (rayV g' t p) := by
  dsimp only [rayV, rateRay, Ray.event]
  unfold conn
  est [h.gamma (X.cons t p.1.1), h.rhs t hz, Mates.refl (r := r) bd]

private lemma variation {s t : ℋ ℝ} (hz : SoundPose z) (d : ordinary.Dom (t-s) 1) :
    K.g.Dom (shoot g' (s, t, z) - shoot g (s, t, z)) r := by
  let f : ℋ (ℝ → Report) := fun u => carry g t (u, shoot g' (s, u, z))
  have e : Ev (f t - f s = shoot g' (s, t, z) - shoot g (s, t, z)) := by
    evt []; simp [f, carry, shoot_self]
  refine ((dom_interval (r := r) ?_).trans ?_).congr e
  · intro u hu
    have ds : ordinary.Dom (u-s) 1 :=
      seg_dom d (by simpa only [segment_eq_uIcc] using hu)
    have dt := d.via ds.switch
    have q : Short (s, u, z) := ⟨ds, hz⟩
    have y := h.right.sound q
    have b := (h.right.sym q).val.snd
    have cs := h.left.carry_sym ⟨dt, y⟩ b
    refine ⟨_, ?_, ((cs.D_one 1).val.eval (h.v u y b).symm.diff).trans (by dominance only)⟩
    evt [h.right.flows s u hz, h.left.flows u t y, cs.uc.diff (by decide)] with a l D
    exact carry_cross a l D
  · dominance only [d]

/-- Pose and transport comparison. -/
lemma compare (hq : Short q) : K.g.Mates r (shoot g q) (shoot g' q) :=
  ⟨(h.left.sym hq).val, (h.right.sym hq).val, (h.variation hq.sound hq.span).switch⟩

/-- First-order comparison by interpolation. -/
lemma compareD {s : ℋ ℝ} (hq : Short q) (hs : ¬ K.Lo 0 s)
    (hn : Ev (s ≠ 0)) (hr : K.g.Dom r (s*s)) :
    K.g.Mates s (fderiv ℝ (shoot g) q) (fderiv ℝ (shoot g') q) := by
  have near (p : ℋ Query) (d : K.g.Dom (p-q) s) : Short p :=
    hq.close (by dominance only [d, hs])
  exact mates_D2 hn (fun _ d => h.left.sym (near _ d)) (fun _ d => h.right.sym (near _ d))
    (fun _ d => (h.compare (near _ d)).diff.trans hr)

end InSync
end Lens

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
