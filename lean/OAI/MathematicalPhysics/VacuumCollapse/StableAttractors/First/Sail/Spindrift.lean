module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Sail.Harbor
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Sail.Wake
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Sail.Quad
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CohPrelude
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CovSpectrumAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.ChartAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.RunAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi

/-!
# Transport of the short-line tests (D13.1)

The atoms are punctured-coordinate normalized jets of the increment,
evaluated through the chart. Their averages on a stick (single and
paired) are predicted by the spectral tests, up to tiny errors. We can
translate the stick by any tiny amount and have individual offsets up
to N^(-.56) times subpowers.

Then we use linear combinations of these atoms with coefficients smooth
on unit scale (`Spray`). These include the cylinder-coordinate normalized
jets we want, and inherit tests:
* osc on tiny translates (`Spray.osc`);
* pair mean stable under tiny translation (in Reef), without offsets;
* good differentiated product estimate (`Spray.good_pair`), even with
  individual offsets as above.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Sail

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Dominance EO
open Stage Ride Cylinder
open scoped Accelerate

attribute [local instance] Run.curr

/-! ## Tagged mean vs integral -/

variable [Run]

theorem mean_error_tiny [GaugeLine] {f : ℋ (I → ℝ)} {g : ℋ (ℝ → ℝ)}
    (hg : Ev (ContinuousOn g unitInterval))
    (h : ∀ s t : ℋ I, N.Bd (-20) (Subtype.val s - t) → Tiny (f s - g t)) :
    Tiny (GaugeLine.q.mean f - ∫ t in (0 : ℝ)..1, g t) := by
  have a := hg.mono fun h => GaugeLine.q.near_integral f h
  simp only [Ev.exists_iff, Ev.and_iff] at a
  obtain ⟨s, t, hd, e⟩ := a
  exact (h s t (by dominance only [hd, GaugeLine.mesh])).mono e

theorem Tiny.mul_diff {a b c d : ℋ ℝ}
    (e : Tiny (a-c)) (f : Tiny (b-d)) (ha : Bound a) (hb : Bound b) :
    Tiny (a*b-c*d) := by
  have j : Tiny (a*(b-d)) := by dominance
  have k : Tiny ((a-c)*d) := by dominance
  exact (j.add k).congr (Ev.all (by intro; ring))

/-! ## Some pointwise estimates for the actual and shadow jets -/

variable [Ride] [Cylinder]
open Gauge

/-- Normalization on a stick: reference length at its start, divided
by frequency. We keep this fixed even on translating. -/
def wavelength : ℋ ℝ := knot / N.val

/-- Wavelength-scaled probe in punctured coordinates. -/
def probe [Cur] (u : Met) (p : JetProbe) (y : X 4) :=
  wavelength ^ p.w.length * pds p.w u y p.i p.j

theorem probe_sym {p : JetProbe} {y : ℋ (X 4)} {k l : ℕ∞} {d : ℋ ℝ} {u : ℋ Met}
    (h : N.g.Sym k u y (fun _ => wavelength⁻¹) d)
    (hl : l + p.w.length ≤ k) :
    N.g.Sym l (probe u p) y (fun _ => wavelength⁻¹) d := by
  refine ((Sym.const (a := wavelength ^ p.w.length) .refl).mul
    (((h.pds _ hl).apply _).apply _)).mono ?_
  simp only [List.map_const', List.prod_replicate, inv_pow]
  dominance only

/-- Length comparable to the reference, from below. -/
def Wet (y : ℋ (X 4)) := N.g.Dom knot (len y)

section
variable {x y : ℋ (X 4)}

theorem wet_pun (hx : Halo x) : Wet (pun side x) := dom_span hx

theorem Wet.ne (h : Wet y) : Ev (y ≠ 0) := by
  unfold Wet at h
  have t : Ev (len y ≠ 0) := by dominance only [h, Ev.all knot_pos]
  exact t.mono fun h e => h (e ▸ by simp)

theorem Wet.cost (h : Wet y) : N.g.Dom (N.val / len y) wavelength⁻¹ := by
  unfold Wet at h
  unfold wavelength
  dominance only [h, Ev.all knot_pos]

/-- Perturbing by much less than a wavelength. -/
theorem Wet.move (h : Wet x) (e : Tiny (wavelength⁻¹ • (x-y))) : Wet y := by
  unfold Wet at *
  have a : N.g.Dom knot ‖x‖ := h.trans Dom.self_norm.len
  unfold wavelength at e
  dominance only [a, e, Ev.all knot_pos, Ev.all (norm_le_len y)]

end

variable [Cut] [Stage]

/-- Actual atom: probe of the total increment through the chart. -/
def grain (p : JetProbe) : ℋ (X 4 → ℝ) :=
  fun x => probe punch p (pun side x)

section
variable {p : JetProbe} {x y : ℋ (X 4)} (hp : p.w.length < high)

private theorem wet_wave (p : JetProbe) (hy : Wet y) :
    N.g.Sym ⊤ (probe wave p) y (fun _ => wavelength⁻¹) 1 :=
  probe_sym ((wave_sym hy.ne).cost fun _ => hy.cost) le_top

include hp

private theorem wet_punch (hy : Wet y) :
    N.g.Sym 1 (probe punch p) y (fun _ => wavelength⁻¹) 1 :=
  probe_sym ((punch_sym hy.ne).cost fun _ => hy.cost) (by enat_omega)

theorem grain_bound (hx : Halo x) : Bound (grain p x) :=
  Scale.Bd.zero_iff.mpr (wet_punch hp (wet_pun hx)).val

theorem grain_cAt (hx : Halo x) : Ev (CAt 1 (grain p) x) := by
  evt [(wet_punch hp (wet_pun hx)).uc.ev_one le_rfl] with h
  exact h.comp _ (pun_cAt _ _ _)

private theorem probe_match (hy : Wet y) :
    Tiny (probe punch p y - probe wave p y) := by
  obtain ⟨e, he, h⟩ := match_wave hy.ne
  have t := probe_sym (p := p) (l := 0) (h.cost fun _ => hy.cost) (by enat_omega)
  have k : Tiny (probe (punch-wave) p y) := by dominance only [t.val, he]
  refine k.congr ?_
  evt [(wave_sym hy.ne).uc p.w.length le_top,
    (punch_sym hy.ne).uc p.w.length (by enat_omega)] with hw hp
  unfold probe
  rw [show punch-wave = fun y => punch y-wave y from rfl,
    pds_sub _ hp hw, Pi.sub_apply, Pi.sub_apply, mul_sub]

-- Compare our actual probe at x (through punctured chart)
-- with a shadow probe at y (within much less than a wavelength).

private theorem grain_near (hx : Halo x)
    (e : Tiny (wavelength⁻¹ • (pun side x - y))) :
    Tiny (grain p x - probe wave p y) := by
  have wx := wet_pun hx
  have wy := wx.move e
  have d : Tiny (probe wave p (pun side x) - probe wave p y) := by
    have wz (z : ℋ (X 4)) (hz : Ev (z ∈ segment ℝ y (pun side x))) : Wet z :=
      wy.move (by dominance only [e, segment_bound hz, Ev.all (norm_sub_rev y z)])
    have h := dom_diff (x := y) (y := pun side x) fun z hz =>
      (wet_wave p (wz z hz)).lower le_top
    dominance only [e, h]
  exact ((probe_match hp wx).add d).congr (Ev.all (sub_add_sub_cancel ..))

end

/-! ## Testing atoms

Allow an arbitrary tiny common shift b, individual offset w. Use Taylor
to straighten the test through the chart, and the previous section to
switch to shadow jets there; adjust also for a change of reference length.
This puts us in a position to use short-line tests.
-/

section

private def rootPt (b : ℋ (X 4)) : ℋ (X 4) := path 0 + b
private def origin (b : ℋ (X 4)) : ℋ (X 4) := pun side (rootPt b)
private def offset (b w : ℋ (X 4)) : ℋ (X 4) := beam (rootPt b) w
private def seg (b : ℋ (X 4)) : ℋ (X 4) := beam (rootPt b) Ride.step

private def point (b w : ℋ (X 4)) : ℋ (ℝ → X 4) :=
  fun t => origin b + (len (origin b) / N.val) • (offset b w + t • seg b)

variable {b w : ℋ (X 4)}
variable (hb : Tiny b) (hw : N.Bd (-0.56) w)
include hb hw

section
omit [Cut] [Stage]
omit [Cylinder] in
private theorem here (s : ℋ I) : Halo (path s+b+w) :=
  ((halo s).add hb).add (by dominance only [hw])

-- Through the chart, at mesh-neighbors: much closer than a wavelength
-- to the point on the straight segment.

private theorem here_close {s t : ℋ I} (h : N.Bd (-20) (Subtype.val s - t)) :
    Tiny (wavelength⁻¹ • (pun side (path s+b+w) - point b w t)) := by
  have hx : Halo (rootPt b) := (halo 0).add hb
  have e : Tiny ((N.val / len (origin b)) • (pun side (path s+b+w) - point b w t)) := by
    have d : Tiny ((Subtype.val s - t) • seg b) := by
      have : N.Mag 0.001 (seg b) := beam_step hx
      dominance only [this, h]
    have err : Tiny ((N.val / len (origin b)) • (pun side (path s+b+w) - origin b)
        - (offset b w + (s : ℝ) • seg b)) := beam_close hb hw s
    refine (err.add d).congr ?_
    evt []
    have eq : (N.val / len (origin b)) * (len (origin b) / N.val) = 1 := by
      have h₁ : len (origin b) ≠ 0 := (span_pos _).ne'
      have h₂ : N.val ≠ 0 := freq_pos.ne'
      field_simp
    rw [point, ← sub_sub (pun side _) (origin b), smul_sub _ (_ - _),
      smul_smul, eq, one_smul, sub_smul]
    abel
  have : N.g.Dom (len (origin b)) knot := span_dom hx
  unfold wavelength
  have ne : Ev (len (origin b) ≠ 0) := Ev.all (span_pos _).ne'
  dominance only [e, this, ne]

end

private def read (p : JetProbe) (b w : ℋ (X 4)) : ℋ (ℝ → ℝ) :=
  fun t => p.read N.val wave (origin b) (offset b w + t • seg b)

omit hb hw in
private theorem read_eq [Cur] (p : JetProbe) (t : ℝ) :
    read p b w t =
      (len (origin b) / knot)^p.w.length * probe wave p (point b w t) := by
  have r : len (origin b) / knot * wavelength = len (origin b) / N.val := by
    unfold wavelength; field_simp [knot_pos.ne']
  rw [probe, ← mul_assoc, ← mul_pow, r]; rfl

variable {p : JetProbe} (hp : p.w.length < high)

include hp in
private theorem read_near {s t : ℋ I} (h : N.Bd (-20) (Subtype.val s - t)) :
    Tiny (grain p (path s+b+w) - read p b w t) := by
  have err := grain_near hp (here hb hw s) (here_close hb hw h)
  have d : Tiny ((len (origin b) / knot)^p.w.length - 1) := by
    have e := span_ratio ((halo 0).add hb)
    have t := tiny_sub_smooth (S := Set.univ) (.const (Set.mem_univ (1 : ℝ)))
      (u := fun x : ℝ => x^p.w.length) (fun _ _ => contDiffAt_id.pow _) e
    simpa only [one_pow] using! t
  have minus := d.neg.congr (Ev.all (neg_sub ..))
  have e := minus.mul_diff err (bounded 1) (grain_bound hp (here hb hw s))
  simpa only [one_mul, ← read_eq] using e

private theorem read_cont (p : JetProbe) : Ev (ContinuousOn (read p b w) unitInterval) := by
  suffices Ev (∀ t : I, ContinuousAt (read p b w) (t : ℝ)) from
    this.mono fun ht t h => (ht ⟨t, h⟩).continuousWithinAt
  rw [Ev.forall_iff]
  intro t
  have wy := (wet_pun (here hb hw t)).move (here_close (t := t) hb hw (by
    simp only [sub_self]; dominance only))
  evt [(wet_wave p wy).uc.continuous] with c
  rw [show read p b w = _ from funext (fun t => read_eq p t)]
  apply continuousAt_const.mul
  exact c.comp (by unfold point; fun_prop)

end

/-! Now apply the given tests. -/

section

private def pool : ℋ Spectrum := spectrum deck

variable {b : ℋ (X 4)}

private theorem disc (hb : Tiny b) {k : ℕ}
    (p : Fin k → JetProbe) (c : ℋ (Fin k → X 4))
    (hc : ∀ i, N.Bd 0.44 (c i)) :
    Tiny (Spectrum.discrepancy N.val pool wave (origin b) (seg b) p c) := by
  have hline : Spectrum.HasLine N pool wave := ok.line
  have hy : N.Mag 0.001 (seg b) := beam_step ((halo 0).add hb)
  have d := hline p (origin b) (seg b) c (Ev.all (pun_ne_zero _ _))
    (by dominance only [hy]) (by apply Scale.Bd.pi; intro i; dominance only [hc i])
  dominance only [hy, d]

section
omit [Run] [Ride] [Cylinder] [Cut] [Stage]

private theorem moment_one (s : Spectrum) (x : X 4) (p : Fin 1 → JetProbe) (c : Fin 1 → X 4) :
    s.moment x p c = 0 := by
  simp [Spectrum.moment, List.finRange, Stat.PairMom_cons]

private theorem moment_two (s : Spectrum) (x : X 4) (p : Fin 2 → JetProbe) (c : Fin 2 → X 4) :
    s.moment x p c = s.cov x (p 0) (c 0) (p 1) (c 1) := by
  simp [Spectrum.moment, List.finRange, Stat.PairMom_cons]

end

variable [GaugeLine] {p q : JetProbe} {v w : ℋ (X 4)}

private theorem osc_one (hb : Tiny b) (hp : p.w.length < high) (hw : N.Bd (-0.56) w) :
    Osc (fun t => grain p (path t+b+w)) := by
  refine ⟨fun t => grain_bound hp (here hb hw t), ?_⟩
  have d := disc hb (fun _ : Fin 1 => p) (fun _ => offset b w)
    (fun _ => beam_offset ((halo 0).add hb) hw)
  have e : Tiny (∫ t in (0 : ℝ)..1, read p b w t) := by
    simpa only [Spectrum.discrepancy, Fin.prod_univ_one, moment_one, sub_zero] using! d
  have err := mean_error_tiny (f := fun t => grain p (path t+b+w)) (read_cont hb hw p)
    (fun _ _ h => read_near hb hw hp h)
  exact (err.add e).congr (Ev.all (sub_add_cancel ..))

/-- The single-atom test. -/
theorem grain_osc (hp : p.w.length < high) (hb : Tiny b) :
    Osc (fun t => grain p (path t+b)) := by
  simpa only [add_zero] using osc_one (w := 0) hb hp (by dominance only)

-- Pair test: compare mean of product with predicted value (covariance).

private theorem pair_delta (hb : Tiny b) (hp : p.w.length < high) (hq : q.w.length < high)
    (hv : N.Bd (-0.56) v) (hw : N.Bd (-0.56) w) :
    Tiny (GaugeLine.q.mean (fun t => grain p (path t+b+v) * grain q (path t+b+w))
      - pool.cov (origin b) p (offset b v) q (offset b w)) := by
  have d := disc hb ![p, q] ![offset b v, offset b w] (by
    intro i; fin_cases i
    · exact beam_offset ((halo 0).add hb) hv
    · exact beam_offset ((halo 0).add hb) hw)
  have e : Tiny ((∫ t in (0 : ℝ)..1, read p b v t * read q b w t)
      - pool.cov (origin b) p (offset b v) q (offset b w)) := by
    simpa only [Spectrum.discrepancy, Fin.prod_univ_two, moment_two] using! d
  refine ((mean_error_tiny (g := fun t => read p b v t * read q b w t) ?_ ?_).add e).congr
    (Ev.all (sub_add_sub_cancel ..))
  · evt [read_cont hb hv p, read_cont hb hw q] with p q; exact p.mul q
  · exact fun s _ h => (read_near hb hv hp h).mul_diff (read_near hb hw hq h)
      (grain_bound hp (here hb hv s)) (grain_bound hq (here hb hw s))

private theorem pair_zero (hb : Tiny b) (hp : p.w.length < high) (hq : q.w.length < high) :
    Tiny (GaugeLine.q.mean (fun t => grain p (path t+b) * grain q (path t+b))
      - pool.cov (origin b) p 0 q 0) := by
  simpa only [add_zero, offset, beam, map_zero, smul_zero] using
    pair_delta (v := 0) (w := 0) hb hp hq (by dominance only) (by dominance only)

omit [GaugeLine] in
private theorem still_cov (p q : JetProbe) :
    Still (fun x => pool.cov (pun side x) p 0 q 0) := by
  have hs : Spectrum.Regular N pool := spectrum_regular (wheel_background knob_ok)
  intro x hx
  apply via_pun hx.room .refl (f := fun y => pool.cov y p 0 q 0)
  simp only [one_div]
  exact hs.cov_sym (Ev.all (pun_ne_zero _ _)) p q

/-- Stability of paired mean: both means are predicted by covariances,
which differ by only a tiny amount. -/
theorem grain_pair_shift (hp : p.w.length < high) (hq : q.w.length < high) (hb : Tiny b) :
    Osc (fun t => grain p (path t+b) * grain q (path t+b) -
                  grain p (path t) * grain q (path t)) := by
  have ea := pair_zero hb hp hq
  have eb := pair_zero (b := 0) tiny_zero hp hq
  simp only [add_zero, origin, rootPt] at eb
  have ec := (still_cov p q).diff (halo 0) ((halo 0).add hb)
  refine ⟨fun t => ?_, ((ea.sub eb).add ec).congr ?_⟩
  · dominance only [grain_bound hp ((halo t).add hb), grain_bound hq ((halo t).add hb),
      grain_bound hp (halo t), grain_bound hq (halo t)]
  evt []
  simp only [origin, rootPt, Quad.mean, Finset.sum_sub_distrib, smul_sub]
  abel

def pre (i : Fin 4) (p : JetProbe) := {p with w := i :: p.w}

variable (hp : p.w.length + 1 < high) (hq : q.w.length + 1 < high)

include hp hq in
/-- Even with individual offsets, differentiating in common translation
(in punctured coordinates, adding a slot to the probe) gives prediction zero. -/
theorem grain_cancel (i : Fin 4) (hv : N.Bd (-0.56) v) (hw : N.Bd (-0.56) w) :
    Osc (fun t => grain (pre i p) (path t+v) * grain q (path t+w) +
                  grain p (path t+v) * grain (pre i q) (path t+w)) := by
  have hp' : (pre i p).w.length < high := hp
  have hq' : (pre i q).w.length < high := hq
  replace hp : p.w.length < high := by omega
  replace hq : q.w.length < high := by omega
  have ha := pair_delta tiny_zero hp' hq hv hw
  have hb := pair_delta tiny_zero hp hq' hv hw
  simp only [add_zero] at ha hb
  refine ⟨fun t => ?_, (ha.add hb).congr ?_⟩
  · have y := (halo t).add (show Tiny v by dominance only [hv])
    have z := (halo t).add (show Tiny w by dominance only [hw])
    dominance only [grain_bound hp' y, grain_bound hp y, grain_bound hq z, grain_bound hq' z]
  evt []
  rw [mean_add]
  unfold pre
  rw [Spectrum.cov_cons]
  abel

end

/-! ## The derivative of an atom -/

theorem grain_pd {p : JetProbe} (hp : p.w.length < high) (i : Fin 4) :
    Ev (∀ x, N.val⁻¹ * pd i (grain p) x =
      ∑ j, column i x j * grain (pre j p) x) := by
  rw [Ev.forall_iff]
  intro x
  have h := ((punch_sym (x := pun side x) (Ev.all (pun_ne_zero _ _))).uc.pds
    (l := 1) p.w (by enat_omega)).diff le_rfl
  evt [h]
  have d := (pun_cAt side 1 x).diff1
  have c := h.comp _ d
  rw [Function.comp_def] at c
  unfold grain probe
  rw [pd_scale, pd_apply i (differentiableAt_pi.mp c _), pd_apply i c,
    pd_comp i h d, Finset.sum_apply, Finset.sum_apply,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [pre, List.length_cons, column, pow_succ, pds_cons, Pi.smul_apply, smul_eq_mul]
  have e : knot⁻¹ * wavelength = N.val⁻¹ := by
    rw [wavelength, div_eq_mul_inv, inv_mul_cancel_left₀ knot_pos.ne']
  rw [← e, Axes.coord_pi]
  ring

/-! ## Cylinder-coordinate jets

Rather than Faà di Bruno, close the atoms under linear combination
with still coefficients and observe this class admits scaled
differentiation. The tests (including the simultaneous-translation
derivative test) play well with this algebra.
-/

abbrev Scalar := X 4 → ℝ

open Filter

/-- Agreement on the halo. -/
def Same (f g : ℋ Scalar) : Prop :=
  ∀ ⦃x : ℋ (X 4)⦄, Halo x → Ev (f x = g x)

omit [Cut] [Stage] [Cylinder] in
theorem Same.germ {f g : ℋ Scalar} (e : Same f g) {x : ℋ (X 4)} (hx : Halo x) :
    Ev (f =ᶠ[nhds x] g) := by
  have a : Ev (∀ y, ‖y-x‖ < N.val⁻¹ → f y = g y) := by
    simp only [Ev.forall_iff, Ev.imp_iff]
    intro y hy
    exact e (hx.move (by dominance only [hy]))
  evt [a]
  exact Metric.eventually_nhds_iff.mpr ⟨_, inv_pos.mpr freq_pos,
    fun y hy => a y (by simpa only [dist_eq_norm] using! hy)⟩

/-- Local linear combination of grains with still coefficients.
Allows `k` scaled derivatives remaining (for the osc test). -/
inductive Spray (k : ℕ) : (f : ℋ Scalar) → Prop where
  | single (p : JetProbe) (hp : p.w.length + k < high) : Spray k (grain p)
  | add {f g : ℋ Scalar} : Spray k f → Spray k g → Spray k (fun x => f x + g x)
  | scale {a f : ℋ Scalar} : Still a → Spray k f → Spray k (fun x => a x * f x)
  | congr {f g : ℋ Scalar} : Spray k f → Same f g → Spray k g

variable {k : ℕ} {f g : ℋ Scalar}

theorem Spray.mono {k' : ℕ} (h : Spray k @f) (hk : k' ≤ k) : Spray k' f := by
  induction h with
  | single p hp => exact .single p (by omega)
  | add _ _ a b => exact a.add b
  | scale a _ b => exact .scale a b
  | congr _ e b => exact b.congr e

theorem Spray.sum {α : Type} [Fintype α] [Nonempty α] {f : ℋ (α → Scalar)}
    (h : ∀ i, Spray k (f i)) : Spray k (fun x => ∑ i, f i x) := by
  refine fixed_sum _ (Spray k) ?_ Spray.add (fun i _ => h i)
  refine (Spray.scale (Still.const (bounded (0 : ℝ))) (h Classical.ofNonempty)).congr ?_
  exact fun _ _ => Ev.all (zero_mul _)

theorem Spray.diff (h : Spray k @f) {x : ℋ (X 4)} (hx : Halo x) :
    Ev (DifferentiableAt ℝ f x) := by
  induction h with
  | single p hp => exact (grain_cAt (by omega) hx).mono fun c => c.diff1
  | add _ _ h g => evt [h, g]; exact h.add g
  | scale a _ h => evt [(a hx).uc.diff le_top, h] with a h; exact a.mul h
  | congr _ e h => evt [e.germ hx, h] with e h; exact h.congr_of_eventuallyEq e.symm

theorem Spray.der (h : Spray (k+1) @f) (i : Fin 4) :
    Spray k (fun x => N.val⁻¹ * pd i f x) := by
  induction h with
  | single p hp =>
    have h : Spray k (fun x => ∑ j, column i x j * grain (pre j p) x) :=
      Spray.sum fun j =>
        .scale ((still_column i).apply j) (.single _ (by simp only [pre, List.length_cons]; omega))
    refine h.congr fun _ _ => ?_
    evt [grain_pd (p := p) (by omega) i] with e
    exact (e _).symm
  | add f g a b =>
    refine (a.add b).congr fun _ hx => ?_
    evt [f.diff hx, g.diff hx] with f g
    rw [pd_add i f g, mul_add]
  | scale a f g =>
    have m := (Still.const (a := N.val⁻¹) (by dominance only)).mul (a.pd i)
    refine ((Spray.scale m (f.mono (Nat.le_succ k))).add (.scale a g)).congr fun x hx => ?_
    evt [(a hx).uc.diff le_top, f.diff hx] with a f
    rw [pd_mul i a f]
    ring
  | congr _ e a =>
    refine a.congr fun x hx => ?_
    evt [e.germ hx] with e
    rw [pd_congr i e]

theorem Spray.osc [GaugeLine] (h : Spray k @f) {a : ℋ (X 4)} (ha : Tiny a) :
    Osc (fun t => f (path t + a)) := by
  induction h with
  | single _ hp => exact grain_osc (by omega) ha
  | add _ _ h g => exact h.add g
  | scale b _ h =>
    exact (b.flat (a := fun t => path t+a) (fun t => (halo t).add ha)).mul_osc h
  | congr _ e h =>
    exact h.congr fun t => e ((halo t).add ha)

theorem Spray.bound (h : Spray k @f) {x : ℋ (X 4)} (hx : Halo x) : Bound (f x) := by
  induction h with
  | single _ hp => exact grain_bound (by omega) hx
  | add _ _ h g => exact Bound.add h g
  | scale b _ h => dominance only [b.bound hx, h]
  | congr _ e h => exact h.congr (e hx)

/-- Double induction on a pair. -/
theorem Spray.both (P : (ℋ Scalar) → (ℋ Scalar) → Prop)
    (sym : ∀ {a b : ℋ Scalar}, P a b → P b a)
    (add : ∀ {a b c : ℋ Scalar}, P a c → P b c → P (fun x => a x+b x) c)
    (scale : ∀ {a b c : ℋ Scalar}, Still a → P b c → P (fun x => a x*b x) c)
    (congr : ∀ {a b c : ℋ Scalar}, P a c → Same a b → P b c)
    (atom : ∀ p q : JetProbe, p.w.length + k < high → q.w.length + k < high → P (grain p) (grain q))
    (h : Spray k f) (j : Spray k g) : P f g := by
  have half (a c : ℋ Scalar) (ha : Spray k @a)
      (hc : ∀ p : JetProbe, p.w.length + k < high → P (grain p) c) : P a c := by
    induction ha with
    | single _ hp => exact hc _ hp
    | add _ _ h g => exact add h g
    | scale b _ h => exact scale b h
    | congr _ e h => exact congr h e
  exact half _ _ h fun _ hp => sym (half _ _ j fun _ hq => atom _ _ hq hp)

/-! ## Gentle differentiated product -/

section lift
omit [Cylinder] [Cut] [Stage]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℋ (X 4 → E)}

private theorem world_reg (h : ∀ t : ℋ I, Ev (DifferentiableAt ℝ f (path t))) :
    Reg (fun z => f z.1) :=
  fun t => (h t).mono fun h => h.comp (f := Prod.fst) (z t) differentiableAt_fst

theorem Still.soft (h : Still f) : Soft (fun z => f z.1) := by
  have d := fun t => (h (halo t)).uc.diff le_top
  refine ⟨world_reg d, h.flat (a := path) halo, ?_⟩
  rintro (i|i)
  · simp only [pd_x]
    exact ((h.pd i).flat (a := path) halo).mild
  · simp only [pd_p]
    exact fine_zero.mild

theorem Still.shift (h : Still f) {a : ℋ (X 4)} (ha : Tiny a) :
    Still (fun x => f (x+a)) :=
  fun _ hx => (h (hx.add ha)).translate

end lift

section
omit [Cylinder] [Cut] [Stage]

-- Good after multiplying by N⁻¹.

theorem scaled_good [GaugeLine]
    (m : Mild (fun t => f (path t)))
    (d : ∀ t : ℋ I, Ev (DifferentiableAt ℝ f (path t)))
    (o : ∀ i, Osc (fun t => N.val⁻¹ * pd i f (path t))) :
    Good (fun z => N.val⁻¹ * f z.1) := by
  have e : Fine (fun _ => N.val⁻¹) := fun _ => by dominance only
  refine good_multiplied (world_reg d) (e.mul m) (fun i => ?_) (fun i => ?_)
  · simp only [pd_x]; exact o i
  · simp only [pd_p, mul_zero]; exact fine_zero

end

variable {v w : ℋ (X 4)}

private theorem diff_shift (h : Spray k f) (hv : Tiny v) (t : ℋ I) :
    Ev (DifferentiableAt ℝ (fun x => f (x+v)) (path t)) := by
  evt [h.diff ((halo t).add hv)] with h
  exact h.comp (f := fun x => x+v) _ (differentiableAt_id.add_const _)

section
variable [GaugeLine]

/-- After scaling by 1/N, good even when translated. -/
theorem Spray.good (h : Spray 1 f) (hv : Tiny v) :
    Good (fun z => N.val⁻¹ * f (z.1 + v)) := by
  apply scaled_good (f := fun x => f (x+v)) (h.osc hv).mild (diff_shift h hv)
  intro i
  simp only [pd_shift]
  exact (h.der i).osc hv

section
variable {p q : JetProbe} (hp : p.w.length + 1 < high) (hq : q.w.length + 1 < high)
variable (hv : N.Bd (-0.56) v) (hw : N.Bd (-0.56) w)
include hp hq hv hw

-- `grain_cancel` after combining with the Jacobian factors. Use
-- flatness on the stick and even between any two halo points.

private theorem grain_pair_term (i j : Fin 4) :
    Osc (fun t =>
      column i (path t+v) j * grain (pre j p) (path t+v) * grain q (path t+w) +
      grain p (path t+v) * (column i (path t+w) j * grain (pre j q) (path t+w))) := by
  have tv : Tiny v := by dominance only [hv]
  have tw : Tiny w := by dominance only [hw]
  have c := (still_column i).apply j
  have a := (c.shift tv).flat (a := path) halo
  have b : Fine (fun t => column i (path t+w) j - column i (path t+v) j) :=
    fun t => c.diff ((halo t).add tv) ((halo t).add tw)
  have m := (grain_osc (p := p) (by omega) tv).mild.mul (grain_osc (p := pre j q) hq tw).mild
  refine ((a.mul_osc (grain_cancel hp hq j hv hw)).add (b.mul m).osc).congr fun t => ?_
  evt []; ring

private theorem grain_good_pair :
    Good (fun z => N.val⁻¹ * (grain p (z.1+v) * grain q (z.1+w))) := by
  have hp' : p.w.length < high := by omega
  have hq' : q.w.length < high := by omega
  have tv : Tiny v := by dominance only [hv]
  have tw : Tiny w := by dominance only [hw]
  have dp := diff_shift (.single p hp) tv
  have dq := diff_shift (.single q hq) tw
  apply scaled_good (f := fun x => grain p (x+v) * grain q (x+w))
  · exact (grain_osc hp' tv).mild.mul (grain_osc hq' tw).mild
  · intro t; evt [dp t, dq t] with dp dq; exact dp.mul dq
  intro i
  refine (Osc.sum Finset.univ (fun j _ => grain_pair_term hp hq hv hw i j)).congr fun t => ?_
  evt [dp t, dq t, grain_pd hp' i, grain_pd hq' i] with dp dq ep eq
  rw [pd_mul i dp dq, pd_shift, pd_shift, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, ← ep, ← eq]
  ring

end

/-- After scaling by 1/N, product good even with separate offsets.
Use cancellation for grains, and promote by double induction. -/
theorem Spray.good_pair (h : Spray 1 f) (j : Spray 1 g) :
    ∀ v w : ℋ (X 4), N.Bd (-0.56) v → N.Bd (-0.56) w →
      Good (fun z => N.val⁻¹ * (f (z.1+v) * g (z.1+w))) := by
  refine Spray.both (fun f g => ∀ v w : ℋ (X 4), N.Bd (-0.56) v → N.Bd (-0.56) w →
      Good (fun z => N.val⁻¹ * (f (z.1+v) * g (z.1+w)))) ?_ ?_ ?_ ?_ ?_ h j
  · intro _ _ e _ _ p q
    refine (e _ _ q p).congr fun _ _ => ?_
    evt []; ring
  · intro _ _ _ a b _ _ p q
    simp only [add_mul, mul_add]
    exact (a _ _ p q).add (b _ _ p q)
  · intro _ _ _ a b v _ p q
    have tv : Tiny v := by dominance only [p]
    refine ((b _ _ p q).mul (a.shift tv).soft).congr fun _ _ => ?_
    evt []; ring
  · intro a b c e r v w p q
    refine (e _ _ p q).congr fun y hy => ?_
    evt [r (hy.halo.add (show Tiny v by dominance only [p]))] with r
    rw [r]
  · intro _ _ a b _ _ p q
    exact grain_good_pair a b p q

end

/-! ## The cylinder jets -/

/-- Components of the localized increment. -/
def splash (i j : Fin 4) : ℋ Scalar := fun x => swell x i j

theorem spray_high (i j : Fin 4) : Spray 2 (fun x => N.val * splash i j x) := by
  have m : Still (trim 1.2) := fun _ hx => trim_sym (by norm_num) hx.room
  have fr := fun i j => (still_frame.apply i).apply j
  have a : Spray 2 (fun x => ∑ l, frame x l i *
      (∑ k, frame x k j * grain ⟨[], l, k⟩ x)) :=
    Spray.sum fun _ => .scale (fr _ _) (.sum fun _ =>
      .scale (fr _ _) (.single _ (lt_of_lt_of_le (by simp) high_large)))
  refine (Spray.scale m a).congr fun x _ => ?_
  evt []
  have J : jump x = ((actual-deck.g) (pun side x)).pull (frame x) := by
    rw [jump, hull, base, ← pair_sub, pair_eq]
  simp only [grain, probe, List.length_nil, pds_nil, pow_zero, one_mul,
    punch, Pi.smul_apply, smul_eq_mul, splash, swell, J, Mat.pull, Mat.tp, Mat.mm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem spray_splash (i j : Fin 4) : Spray 1 (fun x => N.val * splash i j x) :=
  (spray_high i j).mono (by decide)

theorem spray_pd (d i j : Fin 4) : Spray 1 (pd d (splash i j)) := by
  refine ((spray_high i j).der d).congr fun _ _ => ?_
  evt []
  rw [pd_scale, inv_mul_cancel_left₀ (show N.val ≠ 0 from freq_pos.ne')]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Sail
