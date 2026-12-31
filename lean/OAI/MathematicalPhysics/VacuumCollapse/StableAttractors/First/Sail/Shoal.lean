module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Sail.Reef
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Sail.Loom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort

/-!
# Good errors after dyadic multipliers

* Kernel testing lemma for line means (`test_osc`).
* Application on single jets; differentiated product tests (the
  `castoff_key` to consistency when the correction hits another rough factor).
* Application on stable Ricci divergence (`torrent_good`), and
  commutators against macro coefficients (`snag_good`).
* End estimates (`low_pass`, `high_pass`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Sail

set_option autoImplicit false
set_option synthInstance.maxSize 512
@[expose] public section
noncomputable section

open scoped Dominance
open scoped Accelerate
attribute [local instance] Run.curr

/-! ## Testing

Global bound with power 4 is a convenient crude polynomial bound.
-/

open Ride Rack
variable [Run] [Ride] [Rack]
variable {L : ℋ Web}

theorem foam_flat (h : Weave L) (b : ℂ) (v : ℋ (X 4)) :
    Flat (fun t => foam b L v (z t)) := by
  have k {x : ℋ W} (hx : Beach x) :
      N.g.Sym ⊤ (foam b L v) x cost 1 := by simpa using foam_sym h hx b v 0
  refine ⟨fun t => Scale.Bd.zero_iff.mpr (k (beach t)).val, fun s t => ?_⟩
  have d := dom_diff (x := z t) (y := z s) (fun _ hu =>
    ((k ((beach t).seg (beach s) hu)).lower le_top).cost cost_le)
  dominance only [d, width_lo, (beach s).sub (beach t)]

open Torus (br)

private theorem foam_far (h : Weave L) (b : ℂ) {x : ℋ W} (hx : Beach x)
    {v : ℋ (X 4)} (hv : ¬Bound v) {a : ℋ ℝ} (ha : N.g.Dom a (N.val^4)) :
    Tiny (br v ^ 5 * (foam b L v x * a)) := by
  have nb : ¬Bound (br v) := fun h => hv (by dominance only [h, Ev.all (Torus.norm_le_br v)])
  obtain ⟨c, hc, rise⟩ := Scale.not_bd_iff.mp nb
  obtain ⟨n, hn⟩ := exists_nat_gt (5 / c)
  have low : N.Lo 5 (br v ^ n) := (rise.pow n).mono ((div_lt_iff₀' hc).mp hn).le
  have p := foam_val h hx b v (n+5)
  simp only [pow_add] at p
  dominance only [p, ha, low]

omit [Ride] [Rack] in
private theorem br_bound {v : ℋ (X 4)} (h : Bound v) : Bound (br v) := by
  dominance only [h, Ev.all (Torus.br_le_norm v), Ev.all (Torus.br_nonneg v)]

variable {k : ℕ∞}

theorem test_bound (h : Weave L) (b : ℂ) {x : ℋ W} (hx : Beach x) {f : ℋ Scalar}
    (g : Fabric k f (N.val^4))
    (q : ∀ v : ℋ (X 4), Bound v → Bound (f (x.1 + A v))) :
    Bound (castoff b L f x) := by
  refine (integral_bound ?_).congr ((castoff_eq h g hx b).mono Eq.symm)
  intro v
  by_cases hv : Bound v
  · unfold reeds
    dominance only [foam_val h hx b v 5, q v hv]
  · exact (foam_far h b hx hv (g _).val).bound

theorem test_tiny (h : Weave L) (b : ℂ) {x : ℋ W} (hx : Beach x) {f : ℋ Scalar}
    (g : Fabric k f (N.val^4))
    (q : ∀ v : ℋ (X 4), Bound v → Tiny (f (x.1 + A v))) :
    Tiny (castoff b L f x) := by
  refine (integral_tiny ?_).congr ((castoff_eq h g hx b).mono Eq.symm)
  intro v
  by_cases hv : Bound v
  · unfold reeds
    dominance only [foam_val h hx b v 5, q v hv]
  · exact foam_far h b hx hv (g _).val

/-- Kernel test on a line; the input field may itself depend on line parameter. -/
theorem test_osc [GaugeLine] (h : Weave L) (b : ℂ) {f : ℋ (I → Scalar)}
    (g : ∀ t : ℋ I, Fabric k (f t) (N.val^4))
    (q : ∀ v : ℋ (X 4), Bound v → Osc (fun t => f t (path t + A v))) :
    Osc (fun t => castoff b L (f t) (z t)) := by
  refine (integral_osc (g := fun t => reeds b L (f t) (z t))
    (fun t => reeds_int h (g t) (beach t) b) ?_).congr
      fun t => (castoff_eq h (g t) (beach t) b).mono Eq.symm
  intro v
  by_cases hv : Bound v
  · exact (flat_const (show Bound (br v ^ 5) by dominance only [br_bound hv])).mul_osc
      ((foam_flat h b v).mul_osc (q v hv))
  · exact Fine.osc fun t => foam_far h b (beach t) hv (g t _).val

variable {f : ℋ Scalar}

omit [Ride] [Rack] in
theorem Fabric.bound (g : Fabric k f 1) (y : ℋ (X 4)) : Bound (f y) :=
  Scale.Bd.zero_iff.mpr (g y).val

omit [Ride] [Rack] in
theorem Fabric.poly (g : Fabric k f 1) : Fabric k f (N.val^4) :=
  g.mono (by dominance only)

theorem castoff_bound (h : Weave L) (g : Fabric k f 1) {x : ℋ W} (hx : Beach x) (b : ℂ) :
    Bound (castoff b L f x) :=
  test_bound h b hx g.poly (fun _ _ => g.bound _)

theorem castoff_mild (h : Weave L) (g : Fabric k f 1) (b : ℂ) :
    Mild (fun t => castoff b L f (z t)) :=
  fun t => castoff_bound h g (beach t) b

theorem castoff_diff {s : ℋ ℝ} (h : Weave L) (g : Fabric 1 f s) (b : ℂ) :
    Reg (castoff b L f) :=
  fun t => (castoff_reg h g (beach t) b 1 le_rfl).mono fun c => c.diff1

theorem castoff_pd_dom (h : Weave L) (j : Fabric 1 f 1) (b : ℂ) (i : Fin 4)
    {x : ℋ W} (hx : Beach x) :
    N.g.Dom (castoff b L (pd i f) x) P := by
  dominance only [exchange h j hx b le_rfl i,
    castoff_bound (h.toothed i) j hx (b * Complex.I)]

theorem pd_castoff_dom (h : Weave L) (j : Fabric 1 f 1) (b : ℂ)
    {x : ℋ W} (hx : Beach x) (i : Stem) :
    N.g.Dom (pd i (castoff b L f) x) P := by
  have a := castoff_bound (h.tilted i) j hx b
  rcases i with i|i
  · dominance! only [a, plo, castoff_left h j hx b le_rfl i, castoff_pd_dom h j b i hx]
  · dominance! only [a, freq_width, castoff_right h j hx b le_rfl i]

private theorem castoff_flat (h : Weave L) (j : Fabric 1 f 1) (b : ℂ) (lo : N.Bd 0.99 P) :
    Flat (fun t => castoff b L f (z t)) := by
  refine ⟨castoff_mild h j b, fun s t => ?_⟩
  have d := Gauge.dom_segment (x := z t) (y := z s) fun _ hu =>
    have k := (beach t).seg (beach s) hu
    ⟨(castoff_reg h j k b 1 le_rfl).mono fun d => d.diff1, pd_castoff_dom h j b k⟩
  dominance only [lo, d, (beach s).sub (beach t)]

private theorem scaled_val (h : Weave L) (j : Fabric 1 f 1) (b : ℂ) :
    Fine (fun t => N.val⁻¹ * castoff b L f (z t)) :=
  fun t => by dominance only [castoff_bound h j (beach t) b]

private theorem scaled_right (h : Weave L) (j : Fabric 1 f 1) (b : ℂ) (i : Fin 3) :
    Fine (fun t => N.val⁻¹ * pd (.inr i) (castoff b L f) (z t)) := by
  intro t
  dominance only [castoff_right h j (beach t) b le_rfl i, width_lo,
    castoff_bound (h.tilted (.inr i)) j (beach t) b]

/-! ## Action on jets -/

omit [Ride] [Rack] in
theorem derivative_fabric (h : Fabric 1 f 1) (i : Fin 4) :
    Fabric 0 (fun x => N.val⁻¹ * pd i f x) 1 :=
  fun y => ((Gauge.Sym.const .refl).mul (h.pd i le_rfl y)).mono (by dominance only)

section
variable [Cut] [Stage] [Cylinder] [GaugeLine]
variable {g : ℋ Scalar}

/-- A tiny correction good even across products against first-order jets. -/
structure Key (g : ℋ (W → ℝ)) : Prop where
  good : Good g
  pair {f : ℋ Scalar} : Spray 1 f → Good (fun y => g y * f y.1)

omit [Rack] in
theorem Spray.key (h : Spray 1 f) : Key (fun y => N.val⁻¹ * f y.1) := by
  constructor
  · simpa only [add_zero] using h.good tiny_zero
  · intro g j
    simpa only [add_zero, mul_assoc] using h.good_pair j 0 0
      (by dominance only) (by dominance only)

omit [Rack] in
private theorem pair_der (j : Spray 1 f) (k : Spray 1 g) (i : Fin 4) {w : ℋ (X 4)}
    (hw : N.Bd (-0.56) w) :
    Osc (fun t => g (path t) * (N.val⁻¹ * pd i f (path t+w))
      + (N.val⁻¹ * pd i g (path t)) * f (path t+w)) := by
  have h : Good (fun y => N.val⁻¹ * (f (y.1 + w) * g y.1)) := by
    simpa only [add_zero] using j.good_pair k
      w 0 hw (by dominance only)
  refine (h.dx i).congr fun t => ?_
  evt [j.diff ((halo t).add (show Tiny w by dominance only [hw])), k.diff (halo t)] with J K
  have a : DifferentiableAt ℝ (fun x => f (x+w)) (path t) :=
    J.comp (path t) (f := fun x => x+w) (differentiableAt_id.add_const _)
  unfold path at K a ⊢
  rw [pd_scale, pd_x (fun x => f (x+w)*g x), pd_mul _ a K, pd_shift]
  ring

variable (h : Weave L) (F : Fabric 1 f 1) (j : Spray 1 f)
include h F j

theorem castoff_osc (b : ℂ) :
    Osc (fun t => castoff b L f (z t)) :=
  test_osc h b (fun _ => F.poly)
    (fun _ hv => j.osc (shift_tiny hv))

theorem jet_der (b : ℂ) (i : Fin 4) :
    Osc (fun t => N.val⁻¹ * castoff b L (pd i f) (z t)) := by
  have a := derivative_fabric F i
  refine (test_osc (f := fun _ y => N.val⁻¹ * pd i f y) h b
    (fun _ => a.poly) ?_).congr fun _ =>
    Ev.all (op_feed_scale ..)
  exact fun _ hv => (j.der i).osc (shift_tiny hv)

/-- Horizontal product derivative, excluding derivative of symbol. -/
private theorem both_pair (k : Spray 1 g) (b : ℂ) (i : Fin 4) :
    Osc (fun t => N.val⁻¹ * castoff b L (pd i f) (z t) * g (path t)
      + N.val⁻¹ * pd i g (path t) * castoff b L f (z t)) := by
  -- Lower frequencies: flat and slow in the castoff factor.
  by_cases lo : N.Bd 0.99 P
  · refine Osc.add (Fine.osc fun t => ?_) (Osc.mul ?_ (castoff_flat h F b lo))
    · dominance only [castoff_pd_dom h F b i (beach t), k.bound (halo t), lo]
    · simpa only [add_zero] using (k.der i).osc tiny_zero
  -- Higher frequencies: kernel test on differentiated product.
  let s : ℋ (I → Scalar) := fun t y => g (path t)*(N.val⁻¹ * pd i f y)
    + (N.val⁻¹ * pd i g (path t)) * f y
  have a := derivative_fabric F i
  have u := test_osc (f := s) h b
    (fun t => Fabric.poly (k := 0) fun y => by
      have v := Scale.Bd.zero_iff.mp (k.bound (halo t))
      have w := Scale.Bd.zero_iff.mp ((k.der i).bound (halo t))
      have A := (Gauge.Sym.const v).mul (a y)
      have D := (Gauge.Sym.const w).mul ((F y).lower zero_le_one)
      simpa only [one_mul] using A.add D)
    (fun v hv => pair_der j k i (by dominance only [shift_dom v, hv, wide, lo, ppos]))
  refine u.congr fun t => ?_
  evt []
  unfold castoff s
  rw [op_feed_add, op_feed_scale, op_feed_scale, op_feed_scale, mul_comm (g _)]

theorem castoff_key (b : ℂ) :
    Key (fun y => N.val⁻¹ * castoff b L f y) := by
  have V := scaled_val h F b
  have L' (i : Fin 4) := scaled_val (h.tilted (.inl i)) F b
  have R := scaled_right h F b
  have d := castoff_diff h F b
  refine ⟨good_multiplied d V (fun i => ?_) R, ?_⟩
  · refine ((L' i).osc.add (jet_der h F j b i)).congr fun t => ?_
    evt [castoff_left h F (beach t) b le_rfl i] with e
    rw [e, mul_add]
  intro g k
  have m : Mild (fun t => g (path t)) := fun t => k.bound (halo t)
  have u : Reg (fun y => g y.1) :=
    fun t => (k.diff (halo t)).mono fun d => d.comp (z t) (f := Prod.fst) differentiableAt_fst
  simp only [mul_assoc]
  refine good_multiplied ?_ ?_ ?_ ?_
  · intro t; evt [d t, u t] with d u; exact d.mul u
  · simp only [← mul_assoc]; exact V.mul m
  · intro i
    refine (((L' i).mul m).osc.add (both_pair h F j k b i)).congr fun t => ?_
    evt [castoff_left h F (beach t) b le_rfl i, d t, u t] with e d u
    rw [pd_mul _ d u, e, pd_x]
    dsimp only [path]
    ring
  · intro i
    refine ((R i).mul m).congr fun t => ?_
    evt [d t, u t] with d u
    rw [pd_mul _ d u, pd_p, mul_zero, add_zero, mul_assoc]; rfl

end

/-! ## Ricci divergence -/

section
variable [GaugeLine]

variable (h : Weave L) (g : Fabric 1 f N.val) (s : Stoic f)
include h g s

private theorem flux_bound {x : ℋ W} (hx : Beach x) (b : ℂ) : Bound (castoff b L f x) :=
  test_bound h b hx (g.mono (by dominance only))
    (fun _ hv => s.bound (hx.halo.add (shift_tiny hv)))

private theorem teeth_osc (i : Fin 4) (b : ℂ) :
    Osc (fun t => castoff b (teeth i L) f (z t)) := by
  have a := test_osc (h.toothed i) b (f := fun t y => f y - f (path t))
    (fun t y => ((g y).sub (.const (g (path t)).val)).mono (by dominance only))
    (fun _ hv => s.move (shift_tiny hv))
  refine a.congr fun t => ?_
  evt [(h.toothed i).spool (beach t)] with k
  unfold castoff
  rw [op_feed_sub, op_const k]
  simp [teeth]

theorem flux_good (b : ℂ) :
    Good (fun y => P⁻¹ * castoff b L f y) := by
  refine good_multiplied (castoff_diff h g b) ?_ ?_ ?_
  · intro t; dominance only [flux_bound h g s (beach t) b, plo]
  · intro i
    have k : Fine (fun t => P⁻¹ * castoff b (tilt (.inl i) L) f (z t)) := fun t => by
      dominance only [flux_bound (h.tilted (.inl i)) g s (beach t) b, plo]
    refine (k.osc.add (teeth_osc h g s i (b*Complex.I))).congr fun t => ?_
    evt [castoff_left h g (beach t) b le_rfl i,
      exchange h g (beach t) b le_rfl i, ppos] with e a p
    rw [e, a, mul_add, inv_mul_cancel_left₀ p.ne']
  · intro i t
    dominance only [castoff_right h g (beach t) b le_rfl i, width_gain,
      flux_bound (h.tilted (.inr i)) g s (beach t) b]

end

/-! ## Commutator -/

/-- The commutator with multiplication by a. -/
def snag (b : ℂ) (L : Web) (a f : Scalar) (x : W) :=
  a x.1 * castoff b L f x - castoff b L (fun y => a y * f y) x

variable {a : ℋ Scalar}

namespace Slack
omit [Rack] [Ride]

theorem pd (h : Slack a) (i) : Slack (pd i a) := by
  intro x
  simpa only [one_mul] using (h x).pd i le_top

theorem diff (h : Slack a) (x : ℋ (X 4)) :
    Ev (DifferentiableAt ℝ a x) := (h x).uc.diff le_top

theorem fabric (h : Slack a) : Fabric k a 1 :=
  fun x => ((h x).lower le_top).cost (fun _ => by dominance only)

theorem product (h : Slack a) (j : Fabric k f 1) :
    Fabric k (fun y => a y * f y) 1 :=
  fun y => ((h.fabric y).mul (j y)).mono (by dominance only)

end Slack

private theorem Slack.gap (h : Slack a) {v : ℋ (X 4)} (hv : Bound v) :
    Flat (fun t => P * width * (a (path t) - a (path t + A v))) := by
  have d : Still (fderiv ℝ a) := fun _ _ => (h _).drift.fderiv_one le_top
  have lin := d.flat (a := fun t => path t + A v) (fun t => (halo t).add (shift_tiny hv))
  have u : Bound ((P * width) • (- A v)) := by dominance only [shift_dom v, hv]
  have rem : Fine (fun t => P * width *
      (a (path t) - a (path t + A v) - fderiv ℝ a (path t + A v) (- A v))) := by
    intro t
    have q := dom_taylor (x := path t + A v) (y := path t) fun _ _ => (h _).lower le_top
    simp only [sub_add_cancel_left, norm_neg] at q
    dominance! only [q, shift_dom v, hv, shift_tiny hv]
  simpa only [map_smul, smul_eq_mul, ← mul_add, sub_add_cancel] using
    rem.flat.add (lin.eval (flat_const u))

section
variable (h : Weave L) (s : Slack a) (F : Fabric 1 f 1)
include h s F

private theorem pd_snag (b : ℂ) (t : ℋ I) :
    Ev (DifferentiableAt ℝ (snag b L a f) (z t) ∧
      ∀ i, pd i (snag b L a f) (z t) =
      drip i a (path t) * castoff b L f (z t) +
      a (z t).1 * pd i (castoff b L f) (z t) -
      pd i (castoff b L (fun y => a y * f y)) (z t)) := by
  evt [s.diff (z t).1, castoff_diff h F b t, castoff_diff h (s.product F) b t]
    with d g k
  have r : DifferentiableAt ℝ (fun y : W => a y.1) (z t) := d.comp _ differentiableAt_fst
  refine ⟨(r.mul g).sub k, fun i => ?_⟩
  unfold snag
  rw [pd_sub _ (r.fun_mul g) k, pd_mul _ r g, pd_drip]; rfl

variable [GaugeLine] [Cut] [Stage] [Cylinder] (j : Spray 1 f)
include j

theorem snag_osc (b : ℂ) :
    Osc (fun t => P * width * snag b L a f (z t)) := by
  refine (test_osc (k := 1) h b (f := fun t y => P*width*(a (path t)-a y)*f y) ?_
    (fun _ hv => (s.gap hv).mul_osc
      (j.osc (shift_tiny hv)))).congr ?_
  · intro t y
    exact (((Gauge.Sym.const (a := P*width) .refl).mul
      ((Gauge.Sym.const (s (path t)).val).sub (s.fabric y))).mul (F y)).mono
        (by dominance only [phi, narrow])
  · intro t; evt []
    unfold snag castoff
    simp only [mul_assoc, sub_mul]
    rw [op_feed_scale, op_feed_scale, op_feed_sub, op_feed_scale]
    rfl

private theorem snag_fine (b : ℂ) : Fine (fun t => snag b L a f (z t)) := by
  intro t
  dominance only [(snag_osc h s F j b).mild t, width_gain, ppos, wpos]

theorem snag_good (b : ℂ) :
    Good (fun y => width * snag b L a f y) := by
  have w := flat_const narrow
  refine good_multiplied (fun t => (pd_snag h s F b t).mono And.left)
    (w.mild.mul_fine (snag_fine h s F j b)) ?_ ?_
  · intro i
    have m : Flat (fun t => pd i a (path t)) :=
      Still.flat (fun _ _ => s.pd i _) halo
    have v := snag_fine (h.tilted (.inl i)) s F j b
    have q := snag_osc (h.toothed i) s F j (b*Complex.I)
    refine ((w.mul_osc ((m.mul_osc (castoff_osc h F j b)).add v.osc)).add q).congr fun t => ?_
    have g := s.product F
    evt [pd_snag h s F b t,
      castoff_left h F (beach t) b le_rfl i,
      castoff_left h g (beach t) b le_rfl i,
      exchange h F (beach t) b le_rfl i,
      exchange h g (beach t) b le_rfl i] with e p q l r
    rw [e.2, p, q, l, r]
    simp only [snag, drip, Sum.elim_inl]
    ring
  · intro i
    refine (snag_fine (h.tilted (.inr i)) s F j b).congr fun t => ?_
    evt [pd_snag h s F b t, castoff_right h F (beach t) b le_rfl i,
      castoff_right h (s.product F) (beach t) b le_rfl i, wpos]
      with e r l w
    rw [e.2, r, l]
    simp only [snag, drip, Sum.elim_inr, zero_mul, zero_add]
    field_simp

end

/-! ## Ricci flux application and input bounds -/

section
variable [Cut] [Stage] [Cylinder]
omit [Ride] [Rack]

theorem splash_fabric (i j : Fin 4) : Fabric high (splash i j) N.val⁻¹ :=
  fun x => ((swell_sym x).apply i).apply j

theorem scaled_splash_fabric (i j : Fin 4) : Fabric 1 (fun x => N.val * splash i j x) 1 := by
  intro x
  exact ((Gauge.Sym.const (a := N.val) .refl).mul
    ((splash_fabric i j x).lower le_high)).mono (by dominance only)

theorem pd_splash_fabric (d i j : Fin 4) : Fabric 2 (pd d (splash i j)) 1 :=
  ((splash_fabric i j).pd d le_high).mono (by dominance only)

theorem churn_fabric (i j l : Fin 4) : Fabric 2 (churn i j l) 1 :=
  fun x => ((pd_splash_fabric i j l x).add (pd_splash_fabric j i l x)).sub (pd_splash_fabric l i j x)

theorem current_fabric (k i j : Fin 4) : Fabric 2 (current k i j) 1 := by
  intro x
  unfold current
  exact Gauge.Sym.sum _ fun l _ => (slack_pier k l).product (churn_fabric i j l) x

theorem torrent_fabric (i j : Fin 4) : Fabric 1 (torrent i j) N.val := by
  intro x
  have h (k a b c : Fin 4) :=
    (((current_fabric k b c).pd a (l := 1) le_rfl).mono (r := N.val) (by dominance only)) x
  unfold torrent
  exact Gauge.Sym.sum _ fun _ _ => (h ..).sub (h ..)

end

theorem torrent_good [GaugeLine] [Cut] [Stage] [Cylinder]
    (h : Weave L) (b : ℂ) (i j : Fin 4) :
    Good (fun y => P⁻¹ * castoff b L (torrent i j) y) :=
  flux_good h (torrent_fabric i j) (torrent_stoic i j) b

/-! ## The two ends of the frequency decomposition -/

section
variable [GaugeLine]

theorem low_pass_aux (h : Weave L) (g : Fabric 1 f 1) (b : ℂ)
    (p : N.Bd 0.4 P) :
    Good (fun y => (P * N.val⁻¹) * castoff b L f y) := by
  have k (i : Stem) : Fine (fun t => (P * N.val⁻¹) * pd i (castoff b L f) (z t)) :=
    fun t => by dominance only [pd_castoff_dom h g b (beach t) i, p]
  refine good_multiplied (castoff_diff h g b) (fun t => ?_) (fun i => (k _).osc) (fun i => k _)
  dominance only [castoff_bound h g (beach t) b, p]

theorem low_pass [Cut] [Stage] [Cylinder] (h : Weave L) (b : ℂ) (p : N.Bd 0.4 P)
    (i j k : Fin 4) :
    Good (castoff b L (pd k (splash i j))) := by
  refine (low_pass_aux (h.toothed k) (scaled_splash_fabric i j) (b*Complex.I) p).congr ?_
  intro y hy
  evt [exchange h (splash_fabric i j) hy b le_high k] with e
  rw [e]
  unfold castoff
  rw [op_feed_scale, mul_assoc, inv_mul_cancel_left₀ N.pos.ne']

end

omit [Run] [Ride] [Rack] in
theorem op_zero (b : ℂ) (f : Scalar) (y : X 4) :
    op b (fun _ => 0) f y = 0 := by simpa using op_scale b f f y 0

section
variable {r : ℋ Scalar} (h : Weave (fun _ => r)) (m : Ev (r 0 = 1))
  (p : N.Lo 2.2 (P*width))
include h m p

private theorem top_gap (g : Fabric 1 f N.val) {x : ℋ W} (hx : Beach x) :
    Tiny (f x.1 - op 1 r f x.1) := by
  refine (test_tiny h 1 hx (f := fun y => f x.1 - f y)
    (fun y => ((Gauge.Sym.const (g x.1).val).sub (g y)).mono (by dominance only)) ?_).congr ?_
  · intro v hv
    have a := dom_diff (x := x.1+A v) (y := x.1) (fun y _ => g y)
    simp only [sub_add_cancel_left, norm_neg] at a
    dominance only [a, p, shift_dom v, hv]
  evt [h.spool hx, m] with h m
  unfold castoff
  rw [op_feed_sub, op_const h, m, Complex.one_re, one_mul, one_mul]

theorem high_pass [GaugeLine] (g : Fabric 2 f 1) :
    Good (fun y => f y.1 - op 1 r f y.1) := by
  have a := g.lower (show (1 : ℕ∞) ≤ 2 by decide)
  have d : Ev (Differentiable ℝ (fun y : W => f y.1)) :=
    (a.differentiable le_rfl).mono fun d => d.comp differentiable_fst
  have b := castoff_diff h a 1
  let q : ℋ (W → ℝ) := fun y => f y.1 - op 1 r f y.1
  have j : Reg q := by
    intro t; evt [d, b t] with d b; exact (d _).sub b
  refine Good.mk j
    (fun t => top_gap h m p (a.mono (by dominance only)) (beach t)) ?_ ?_
  · intro i
    refine Fine.osc fun t => ?_
    have u : Fabric 1 (pd i f) N.val := by
      simpa only [one_mul] using g.pd i (l := 1) le_rfl
    refine (top_gap h m p u (beach t)).congr ?_
    evt [d, b t, castoff_left h a (beach t) 1 le_rfl i] with d b e
    change _ = pd (.inl i) (fun y : W => f y.1 - castoff 1 (fun _ => r) f y) (z t)
    rw [pd_sub _ (d _) b, pd_x, e]
    unfold castoff
    have n : tilt (.inl i) (fun _ => r) (z t) = fun _ => 0 := by
      funext; rw [tilt, pd_const, mul_zero]
    rw [n, op_zero, zero_add]
  · intro i
    exact fine_zero.congr fun _ => Ev.all (pd_p (fun x => f x - op 1 r f x) _ i).symm

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Sail
