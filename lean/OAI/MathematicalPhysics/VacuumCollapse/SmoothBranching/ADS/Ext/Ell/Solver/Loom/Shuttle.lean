module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Solver.Loom.Furnace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.TieRaw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.ReducedMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.ReducedWeak
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Transport.Low
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.TransportRaw
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reg.Fatou

/-!
# Supported stress tying

Following the gauge-and-waste strategy, we treat Y as the contraction
space but also recover smoothness and isotropic price estimates. We do the
tie including the nonlinear effect of changing the metric itself. We work
here in real variables, as needed for final sealing.

* Low iteration and connection shuttle.
* High iteration and scale crossing.

Main theorem `makeTieRawTheory` at the end.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Solver.Loom

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix Ultra.Grow

open Ultra Transport Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-!
## Connection shuttle and low stress iteration

Picard step `castOff` in a single unknown stress B. Iterate (`weave`)
only among smooth sources.

* Low shuttle estimate in Y. Gain smallness from cancellation by
  differentiating *differences* in the stamp slot; this needs only
  X control through two derivatives.
* Contraction and sharp estimate in Y.
* Limit and recovery (`sew`), conditional only on uniform high bounds,
  for each fixed problem, on the sequence (`Wool`). One cannot
  just take the low-norm limit: even the solver and transport contracts
  are on smooth sources. The high estimates come separately by a
  scale-crossing argument.
* Set the threshold for the compact solvers, accounting here for the
  various low-estimate and smallness demands of different users.
-/

section Low
open EE.Spot
open scoped Real

open Cal hiding stamp

local notation "α" => (0.01 : ℝ)

theorem diffConn_apply (g g' S : FieldM) (x : V 4) :
    diffConn g g' S x = (lower g x - lower g' x) (S x) := by
  funext i
  change _ + lower g x (S x) i - (_ + lower g' x (S x) i) = _
  rw [add_sub_add_left_eq_sub]
  rfl

/-- A metric close enough to reference for all-domain shuttle estimates. -/
structure Spool (ε h : ℝ) (g : FieldM) : Prop extends Body g where
  close : X α h ε (g - Kerr.bl 0)

/-- A spool paid for every safe input, also small caps on spin and Λ. -/
structure Rack [Respond] (ε h : ℝ) : Prop extends RawOK h where
  little : h ^ α ≤ 1/2
  yard {a Λ S H} : Safe h a Λ S H → Spool ε h (cr h a Λ S H)

theorem beltNice {g : FieldM} (h : ∀ x ∈ belt, IsMetricAt g x) : BeltNice g :=
  fun x hx => niceM_real.mp (h x hx).nice

theorem bl0 [Kerr.BLTheory] (x : V 4) (hx : x ∈ belt) : IsMetricAt (Kerr.bl 0) x :=
  bl_metric hx (by norm_num)

theorem alpha_small {c : ℝ} (hc : 0 < c) :
    ∀ᶠ h in 𝓝[>] 0, h ^ α ≤ c :=
  (Real.continuous_rpow_const (q := α) (by norm_num)).continuousWithinAt
    (ge_mem_nhds (by simpa only [Real.zero_rpow (show α ≠ 0 by norm_num)] using hc))

theorem racks [Kerr.BLTheory] [Respond] [RawTheory] [MoreTheory] {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ h in 𝓝[>] 0, Rack ε h := by
  obtain ⟨b, bh, c, cp, mix⟩ := MoreTheory.mixed (by norm_num) le_rfl
  filter_upwards [RawTheory.eventually_ok, alpha_small bh, alpha_small (div_pos he cp),
    alpha_small (c := 1/2) (by norm_num)] with h ok bb cc lit
  refine ⟨ok, lit, fun {a Λ S H} v => ?_⟩
  have g := ok.sol v
  have bg := ok.sol (Allowed.zero.mono v.nonneg)
  refine ⟨⟨g.metric, g.toric, g.rev⟩, ?_⟩
  have mx := mix h ⟨ok.pos, ok.lt_one.le⟩ (v.mono bb) bb (a' := 0) (Λ' := 0) .zero .zero
  simp only [sub_zero] at mx
  have w := (mx v.spin v.cosmo v.boundS v.boundH).mono ((le_div_iff₀' cp).mp cc)
  exact w.congr (fun x hx => congrArg (_ - ·) (ok.zero 0 (by simpa using v.nonneg) hx))
    ((beltNice g.metric).sub (beltNice bg.metric))
    ((beltNice g.metric).sub (beltNice bl0))

theorem Rack.furnace [Respond] {ε h a Λ : ℝ} {S : FieldM} {H : FieldV}
    (r : Rack ε h) (v : Safe h a Λ S H) :
    Furnace ε h a Λ S H (cr h a Λ S H) :=
  ⟨r.sol v, v.sourceS, v.sourceH, r.pos, v.spin.trans r.little,
    v.cosmo.trans (r.little.trans (by norm_num)), _, _, (r.yard v).close, fun _ _ => rfl⟩

/-! ## Y estimate for a change-of-connection term -/

section
variable {x y : Hy (V 4)} {h A : Hy ℝ} {g g' : Hy FieldM} {ε : ℝ}

structure Nib (h A : Hy ℝ) (g : Hy FieldM) (x : Hy (V 4)) : Prop where
  first : JetAt .base 1 A g x
  second : JetAt .base 2 (A * (radius h x)⁻¹) g x

private theorem pdD (i : Fin 4) (f : FieldM) : pd i f = D i f :=
  funext fun x => (D_real i f x).symm

theorem nib_of_X (hh : Ev (h ∈ Set.Ioc 0 1)) (hx : Ev (x ∈ belt))
    (hc : Ev (ContDiffAt ℝ ∞ g x)) (v : Ev (X α h A g)) : Nib h A g x := by
  have rb := radius_bound hh hx
  have rp := YCost.rad (hh.mono fun a => a.1) x
  constructor
  · refine JetAt.of_pds (hc.mono fun c => c.of_le (WithTop.coe_le_coe.mpr le_top)) (fun l hl => nb_le ?_) (.const _)
    filter_upwards [v, hx, hl] with _ v hx hl
    match l, hl with
    | [], _ => exact v.bound _ hx
    | [i], _ =>
      rw [pds_cons, pds_nil, pdD]
      exact (v.der i).bound _ hx
    | _::_::_, hl => simp at hl
  · refine JetAt.of_pds (hc.mono fun c => c.of_le (WithTop.coe_le_coe.mpr le_top)) (fun l hl => ?_) (.const _)
    refine (nb_le (B := max A (A / √(radius h x))) ?_).trans ?_
    · filter_upwards [v, hx, hl, rp] with _ v hx hl rp
      match l, hl with
      | [], _ => exact le_max_of_le_left (v.bound _ hx)
      | [i], _ =>
        rw [pds_cons, pds_nil, pdD]
        exact le_max_of_le_left ((v.der i).bound _ hx)
      | [i, j], _ =>
        rw [pds_cons, pds_cons, pds_nil, pdD, pdD]
        exact le_max_of_le_right ((le_div_iff₀' (by positivity)).mpr
          (((v.der j).der i).bound _ hx))
      | _::_::_::_, hl => simp at hl
    · exact .max (by ugrow [rb, rp]) (by ugrow [rb, rp])

theorem spooled_nib [Kerr.BLTheory] (hh : Ev (h ∈ Set.Ioc 0 1))
    (hx : Ev (x ∈ belt)) (hg : Ev (Spool ε h g)) : Nib h 1 g x := by
  have b := (kerr_halo halfGood 2 hx (a := 0) (.of_forall (by norm_num))).1.jet (.refl _)
  have d := nib_of_X hh hx ((hg.and hx).mono fun p =>
    (metric_cd (p.1.metric _ p.2)).sub (metric_cd (bl0 _ p.2))) (hg.mono Spool.close)
  have rb := radius_bound hh hx
  have rp := YCost.rad (hh.mono fun a => a.1) x
  have eq : Ev (g =ᶠ[𝓝 x] (g - Kerr.bl 0) + Kerr.bl 0) := .of_forall (by
    intro; rw [sub_add_cancel])
  exact ⟨((d.first.mono (.const _)).add (b.of_le (.of_forall (Nat.le_succ _)))).congr eq,
    ((d.second.mono (.mul (.const _) .rfl)).add (b.mono (by ugrow [rb, rp]))).congr eq⟩

theorem Nib.val (p : Nib h A g x) : ‖stamp g x‖ ≲[.base] A :=
  p.first.val.max (JetAt.fderiv (k := 0) p.first).val

theorem Nib.der (p : Nib h A g x) :
    ‖fderiv ℝ (stamp g) x‖ ≲[.base] A * (radius h x)⁻¹ :=
  (JetAt.fderiv (k := 0) ((p.second.of_le (.of_forall (Nat.le_succ _))).prodMk
    (JetAt.fderiv (k := 1) p.second))).val

theorem stamp_near [Kerr.BLTheory] (lit : Lit ε) (hh : Ev (h ∈ Set.Ioc 0 1))
    (hx : Ev (x ∈ belt)) (hg : Ev (Spool ε h g)) :
    ∃ p : Stamp, Near (𝓝 p) (stamp g x) ∧ ContDiffAt ℝ ∞ connect p := by
  obtain ⟨p, hp⟩ := near_of_nb (spooled_nib hh hx hg).val
  obtain ⟨m, f, hm⟩ := lit x (g x) ((hg.and hx).mono fun h => ⟨h.2, h.1.close.bound _ h.2⟩)
  have e := tendsto_nhds_unique (hp.map continuousAt_fst).tendsto hm.tendsto
  exact ⟨p, hp, connect_cd (e ▸ f.nd)⟩

private theorem stamp_delta {x} {g g' : FieldM} (i : IsMetricAt g x) (j : IsMetricAt g' x) :
    stamp g x - stamp g' x = stamp (g-g') x ∧
    fderiv ℝ (stamp g) x - fderiv ℝ (stamp g') x = fderiv ℝ (stamp (g-g')) x := by
  have e : stamp g - stamp g' =ᶠ[𝓝 x] stamp (g-g') := by
    filter_upwards [i.nice.eventually, j.nice.eventually] with y i j
    exact Prod.ext rfl (fderiv_sub
      ((stamp_cd i).fst.differentiableAt (by simp))
      ((stamp_cd j).fst.differentiableAt (by simp))).symm
  exact ⟨e.self_of_nhds, (fderiv_sub
    ((stamp_cd i.nice).differentiableAt (by simp))
    ((stamp_cd j.nice).differentiableAt (by simp))).symm.trans e.fderiv_eq⟩

private theorem lower_deriv {g : FieldM} {x} (m : IsMetricAt g x) :
    fderiv ℝ (lower g) x =
      (fderiv ℝ connect (stamp g x)).comp (fderiv ℝ (stamp g) x) :=
  (lower_connect_ev m.nice).fderiv_eq.trans (fderiv_comp x
    ((connect_cd (p := stamp g x) m.det_ne).differentiableAt (by simp))
    ((stamp_cd m.nice).differentiableAt (by simp)))

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

structure Thread (h A : Hy ℝ) (p : Hy (V 4 → E)) (x : Hy (V 4)) : Prop where
  val : ‖p x‖ ≲[.base] A
  diff : Ev (DifferentiableAt ℝ p x)
  der : ‖fderiv ℝ p x‖ ≲[.base] A * (radius h x)⁻¹

theorem thread_lower [Kerr.BLTheory] (lit : Lit ε)
    (hh : Ev (h ∈ Set.Ioc 0 1)) (hx : Ev (x ∈ belt))
    (hg : Ev (Spool ε h g)) (hg' : Ev (Spool ε h g'))
    (d : Ev (X α h A (g - g'))) :
    Thread h A (lower g - lower g') x := by
  obtain ⟨p, hp, cp⟩ := stamp_near lit hh hx hg
  obtain ⟨q, hq, cq⟩ := stamp_near lit hh hx hg'
  have m := (hg.and hx).mono fun i => i.1.metric _ i.2
  have n := (hg'.and hx).mono fun i => i.1.metric _ i.2
  have e := (m.and n).mono fun i => stamp_delta i.1 i.2
  have nib := nib_of_X hh hx ((m.and n).mono fun i => (metric_cd i.1).sub (metric_cd i.2)) d
  have gap := nb_eq (e.mono And.left) nib.val
  have d₁ := m.mono fun i => (lower_cd i).differentiableAt (by simp)
  have d₂ := n.mono fun i => (lower_cd i).differentiableAt (by simp)
  refine ⟨?_, (d₁.and d₂).mono fun i => i.1.sub i.2, ?_⟩
  · exact ((Twin.post_near hp hq gap cp cq.continuousAt).congr
      (m.mono fun i => lower_connect i.nice)
      (n.mono fun i => lower_connect i.nice)).gap
  · have dt : Twin .base A (radius h x)⁻¹
        (fderiv ℝ (stamp g) x) (fderiv ℝ (stamp g') x) :=
      ⟨by simpa only [one_mul] using (spooled_nib hh hx hg).der,
        by simpa only [one_mul] using (spooled_nib hh hx hg').der,
        nb_eq (e.mono And.right) nib.der⟩
    have dc := Twin.post_near hp hq gap (cp.fderiv_right (by simp))
      ((cq.fderiv_right (m := ∞) (by simp)).continuousAt)
    have df := ((dc.map (ContinuousLinearMap.compL ℝ (V 4) _ _)).apply dt).congr
      (m.mono lower_deriv) (n.mono lower_deriv)
    exact nb_eq ((d₁.and d₂).mono fun i => fderiv_sub i.1 i.2) df.diff

open YCost

theorem thread_twin {p : Hy (V 4 → E)}
    (hh : Ev (h ∈ Set.Ioc 0 1))
    (hp : ∀ z : Hy (V 4), Ev (z ∈ belt) → Thread h A p z)
    (hx : Ev (x ∈ belt)) (hy : Ev (y ∈ belt))
    (hd : dist x y ≺[.base] pairRad h x y)
    (hm : Ev (x ∈ sourceAnn) ∨ Ev (y ∈ sourceAnn)) :
    Twin .base ((dist x y / pairRad h x y) ^ α) A (p x) (p y) := by
  let r : Hy ℝ := pairRad h x y
  have rp := pr (hh.mono fun i => i.1) x y
  have rx : r ≲[.base] radius h x :=
    .of_le (rp.mono le_of_lt) (.of_forall (min_le_left ..))
  have rb : r ≲[.base] 1 := rx.trans (radius_bound hh hx)
  rw [show (fun [UIdx] => dist x y) = (fun [UIdx] => ‖x - y‖) from
    funext fun _ => dist_eq_norm _ _] at hd
  refine ⟨(hp x hx).val, (hp y hy).val,
    (nb_mean (A := A * r⁻¹) ?_).trans ?_⟩
  · intro z hz
    have gap := segment_gap hz
    have bz : Ev (z ∈ belt) := by
      rcases hm with m|m
      · exact into_belt m (by ugrow [gap, hd, rb])
      · refine into_belt m ?_
        have gap' := segment_gap (x := y) (y := x) (hz.mono fun h => (segment_symm ..).subset h)
        replace gap' := gap'.trans (.of_ev_eq (.of_forall (norm_sub_rev y x)))
        ugrow [gap', hd, rb]
    exact ⟨(hp z bz).diff, (hp z bz).der.trans
      (by ugrow [radius_gap h x z, gap, hd, rp, rx])⟩
  · simp only [dist_eq_norm]
    have tiny : ‖x-y‖ / r ≺[.base] 1 := by ugrow [hd]
    have pow : Ev (‖x-y‖ / r ≤ (‖x-y‖ / r) ^ α) := by
      filter_upwards [tiny.strict.lt, rp] with _ ht rp
      exact Real.self_le_rpow_of_le_one (div_nonneg (norm_nonneg _) rp.le)
        ((le_abs_self _).trans (ht.le.trans_eq (abs_one))) (by norm_num)
    ugrow [pow, rp]

theorem shuttle {p : Hy (V 4 → E →L[ℝ] G)} {B : Hy ℝ} {S : Hy (V 4 → E)} {f : Hy (V 4 → G)}
    (hh : Ev (h ∈ Set.Ioc 0 1)) (hp : ∀ z : Hy (V 4), Ev (z ∈ belt) → Thread h A p z)
    (hs : Ev (Function.support S ⊆ sourceAnn)) (v : Ev (Y α h B S))
    (eq : Ev (∀ x, f x = p x (S x))) :
    YCost .base α h (A * B) f := by
  have pos := hh.mono fun i => i.1
  have zero (x : Hy (V 4)) (m : ¬Ev (x ∈ sourceAnn)) : Ev (f x = 0) := by
    filter_upwards [hs, eq, ev_not.mpr m] with _ hs e m
    rw [e, show S x = 0 from by_contra fun n => m (hs n), map_zero]
  refine of_twin pos (by norm_num) (fun x y hx hy hd => ?_)
  by_cases m : Ev (x ∈ sourceAnn) ∨ Ev (y ∈ sourceAnn)
  · have rp := pr pos x y
    simp only [mul_div_assoc]
    exact ((thread_twin hh hp hx hy hd m).eval
      ((of_ev v).twin pos (by norm_num) hx hy rp
        (.of_le (rp.mono le_of_lt) (.of_forall (min_le_left ..)))
        (.of_le (rp.mono le_of_lt) (.of_forall (min_le_right ..)))
        (.of_forall dist_nonneg) .rfl)).congr (eq.mono fun i => i _) (eq.mono fun i => i _)
  · exact Twin.zero.congr (zero x (m <| .inl ·)) (zero y (m <| .inr ·))

end

abbrev solverTax (h : ℝ) := h ^ (-0.001 : ℝ)
abbrev jTax (h : ℝ) := h ^ (-0.0001 : ℝ)
abbrev iTax (θ : ℝ) := θ ^ (-(tieLoss : ℝ) / 2)
abbrev fee (h A B : ℝ) := solverTax h * (A * B)

/-- Connection multiplication panel. -/
def Panel (ε h : ℝ) : Prop :=
  ∀ (g g' S : FieldM) (A B : ℝ),
    Spool ε h g → Spool ε h g' → SourceM S →
    X α h A (g - g') → Y α h B S →
    Y α h (fee h A B) (diffConn g g' S)

private theorem tiny {h : Hy ℝ} (v : Near (𝓝[>] 0) h) : h ≺ 1 := by
  have u : Near (𝓝 0) h := v.tendsto.mono_right nhdsWithin_le_nhds
  have w : dist h 0 ≺ 1 := (Reg.halo_std ..).mpr u
  simp only [Real.dist_eq, sub_zero] at w
  ugrow [w]

theorem panels [Kerr.BLTheory] {ε : ℝ} (lit : Lit ε) :
    ∀ᶠ h in 𝓝[>] 0, Panel ε h := by
  refine eventually_iff_near.mpr (fun h v => ?_)
  have pos := v.ev self_mem_nhdsWithin
  change Ev (0 < h) at pos
  have hh : Ev (h ∈ Set.Ioc 0 1) := v.ev (Ioc_mem_nhdsGT (by norm_num))
  unfold Panel
  simp only [ev_forall, ev_imp]
  intro g g' S A B u u' hs a b
  obtain ⟨C, hc, hY⟩ := shuttle hh
    (fun _ hx => thread_lower lit hh hx u u' a) (hs.mono SourceM.support) b
    (.of_forall (diffConn_apply g g' S))
  have le : Ev (C ≤ fee h A B) := by
    unfold fee solverTax
    ugrow [hc, tiny v, pos, a.mono X.nonneg, b.mono Y.nonneg]
  exact (hY.and le).mono fun p => p.1.mono p.2

abbrev cap (θ : ℝ) := θ ^ (10 * tieLoss) / θ ^ tieLoss
abbrev short (θ : ℝ) := θ ^ (5 * tieLoss)

/-- Numerical comparison panel: force budget, inverse cost, feedback. -/
structure Marks (h θ : ℝ) : Prop where
  fits : cap θ ≤ h ^ α / 2
  hfits : cap θ ≤ h
  save (C : ℝ) : 0 ≤ C → iTax θ * C ≤ (C / θ ^ tieLoss) / 2
  pay (C : ℝ) : 0 ≤ C →
    iTax θ * (fee h (solverTax h * C) (short θ + cap θ) +
      fee h (solverTax h * cap θ + short θ) C) +
    jTax h * fee h (solverTax h * C) (h ^ α) ≤ C / 2

theorem marks : ∀ᶠ h in 𝓝[>] 0, ∀ θ, 0 < θ → θ ≤ h ^ 10 → Marks h θ := by
  refine eventually_iff_near.mpr (fun h v =>
    ev_forall.mpr fun θ => ev_imp.mpr fun p => ev_imp.mpr fun l => ?_)
  have pos : Ev (0 < h) := v.ev self_mem_nhdsWithin
  have sm := tiny v
  have b : Ev (cap θ ≤ h ^ α / 2 ∧ cap θ ≤ h) := by
    unfold cap
    rw [show tieLoss = 1000000 from rfl, show 10 * 1000000 = 10000000 from rfl]
    ugrow [p, l, pos, sm]
  have c : Ev (∀ C : ℝ, 0 ≤ C →
      iTax θ * C ≤ (C / θ ^ tieLoss) / 2 ∧
      iTax θ * (fee h (solverTax h * C) (short θ + cap θ) +
        fee h (solverTax h * cap θ + short θ) C) +
      jTax h * fee h (solverTax h * C) (h ^ α) ≤ C / 2) := by
    refine ev_forall.mpr fun C => ev_imp.mpr fun hc => ?_
    unfold iTax fee jTax solverTax short cap
    rw [show tieLoss = 1000000 from rfl, show 10 * 1000000 = 10000000 from rfl,
      show 5 * 1000000 = 5000000 from rfl,
      show ((1000000 : ℕ) : ℝ) = 1000000 by norm_num]
    exact Ev.and (by ugrow [p, l, pos, sm, hc]) (by ugrow [p, l, pos, sm, hc])
  exact (b.and c).mono fun ⟨⟨f, g⟩, z⟩ =>
    ⟨f, g, fun C h => (z C h).1, fun C h => (z C h).2⟩

variable [Respond]

structure Tune (ε : ℝ) (k : Kit) (h : ℝ) : Prop extends Rack ε h where
  seat : h < k.cutoff
  panel : Panel ε h
  marks' : ∀ θ, 0 < θ → θ ≤ h ^ 10 → Marks h θ

section
variable [Nozzle] [TransportTheory] [Kerr.BLTheory] [Kerr.BLExtraTheory] [RegTheory]

@[instance_reducible] def makeThreshold : Threshold where
  Fine h := Nozzle.warm h ∧ Tune exists_lit.choose TransportTheory.exists_good.choose h

attribute [local instance] makeThreshold

theorem makeFed [RawTheory] [MoreTheory] : @Fed _ _ makeThreshold where
  enough := by
    have lit := exists_lit.choose_spec
    have k := TransportTheory.exists_good.choose_spec
    filter_upwards [Nozzle.enough, racks lit.1, panels lit.2, marks,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds k.pos)] with _ a b c d e
    exact ⟨a, b, e, c, d⟩
  pass _ t := ⟨t.2.toRawOK, t.1⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Ell.Solver.Loom.makeThreshold SmoothBranching.ADS.Ext.Ell.Solver.Loom.makeFed

/-! ## Stress Picard map -/

open Tie

structure Ready [Threshold] (ε : ℝ) (k : Kit) (d : Data) : Prop extends
    Tune ε k d.h, Valid d where
  good : Good k

structure Stress (W : Set (V 4)) (S : FieldM) : Prop where
  source : SourceM S
  supp : Function.support S ⊆ W

structure Force (W : Set (V 4)) (f : FieldV) : Prop where
  source : SourceV f
  supp : Function.support f ⊆ W

omit [Respond] in section

variable {W W' : Set (V 4)} {u v : FieldV} {S T : FieldM}

theorem Stress.add (s : Stress W S) (t : Stress W T) : Stress W (S + T) :=
  ⟨s.source.add t.source, (Function.support_add _ _).trans (Set.union_subset s.supp t.supp)⟩

theorem Force.sub (s : Force W u) (t : Force W v) : Force W (u - v) :=
  ⟨s.source.sub t.source, (Function.support_sub _ _).trans (Set.union_subset s.supp t.supp)⟩

theorem Force.neg (s : Force W u) : Force W (-u) :=
  ⟨s.source.neg, by simpa using s.supp⟩

theorem stress_diffConn [EE.Theory] (s : Stress W S) {g g' : FieldM}
    (m : Body g) (m' : Body g') : Force W (diffConn g g' S) :=
  ⟨(m.source_div s.source).sub (m'.source_div s.source),
    fun x hx => s.supp fun e => hx (by rw [diffConn_apply, e, map_zero])⟩

end

/-- Invariant ball. Rather than entering a fixed-radius ball and sharpening
later, record from the start a bound in terms of the size of the force. -/
structure Bobbin (d : Data) (B : FieldM) : Prop extends Stress d.W B where
  bound {C : ℝ} : Y α d.h C d.f → Y α d.h (C / d.θ ^ tieLoss) B

def path (d : Data) (B : FieldM) : FieldV :=
  d.f - diffConn (d.corrected B) d.anchor d.P - diffConn (d.corrected B) d.gd B

def vert (d : Data) (B : FieldM) : FieldV :=
  -diffConn (d.corrected B) d.anchor d.Vt

def castOff (k : Kit) (d : Data) (B : FieldM) : FieldM :=
  k.I d.h d.θ d.W d.D d.gd (path d B) + k.J d.gd (vert d B)

/-- Picard sequence. -/
def weave (k : Kit) (d : Data) (n : ℕ) : FieldM :=
  (castOff k d)^[n] 0

variable {d : Data} {B R : FieldM} {k : Kit}

theorem weave_next (n : ℕ) : weave k d (n+1) = castOff k d (weave k d n) :=
  Function.iterate_succ_apply' _ _ _

theorem castOff_zero : castOff k d 0 = k.I d.h d.θ d.W d.D d.gd d.f := by
  have a : d.corrected 0 = d.anchor := by rw [Data.corrected, add_zero]; rfl
  have z : diffConn d.anchor d.gd 0 = 0 := funext fun x => by rw [diffConn_apply]; exact map_zero _
  simp only [castOff, path, vert, a, z]
  simp [diffConn]

namespace Ready

variable [Threshold] {ε : ℝ} (r : Ready ε k d)
include r

theorem clear : 0 < d.θ := r.basin.clearance

theorem marks : Marks d.h d.θ := r.marks' _ r.clear r.basin.small

theorem zeroB : Bobbin d 0 :=
  ⟨⟨.zero, by simp⟩, fun y =>
    Y.zero.mono (div_nonneg y.nonneg (pow_nonneg r.clear.le _))⟩

theorem small (b : Bobbin d B) : Y α d.h (cap d.θ) B := b.bound r.smallF

theorem safe (b : Bobbin d B) : Safe d.h d.a d.Λ (d.T + B) d.H := by
  have le := r.anchor.nonneg
  have k' : d.h ^ α / 2 ≤ d.h ^ α := by linarith only [le]
  exact ⟨r.anchor.sourceS.add b.source, r.anchor.sourceH, r.anchor.spin.trans k',
    r.anchor.cosmo.trans k', (r.anchor.boundS.add (r.small b)).mono
      ((add_le_add le_rfl r.marks.fits).trans_eq (add_halves _)), r.anchor.boundH.mono k'⟩

theorem safe0 : Safe d.h d.a d.Λ d.T d.H := by simpa only [add_zero] using r.safe r.zeroB

theorem turn (b : Bobbin d B) : Spool ε d.h (d.corrected B) := r.yard (r.safe b)
theorem base : Spool ε d.h d.anchor := r.yard r.safe0
theorem nominalMetric : SafeMetric d.h d.gd :=
  ⟨d.a, r.nominal.safe⟩

theorem orig : Spool ε d.h d.gd :=
  let ⟨_, _, _, v, e⟩ := r.nominal.safe
  e.symm ▸ r.yard v

theorem iWorks : Transport.Works d.h (iTax d.θ) d.W d.gd (k.I d.h d.θ d.W d.D d.gd) :=
  (r.good.low r.pos r.seat).path r.basin r.nominal

theorem jWorks : Transport.Works d.h (jTax d.h) d.D d.gd (k.J d.gd) :=
  (r.good.low r.pos r.seat).vertical r.basin.terminal r.nominalMetric

variable {C : ℝ}

theorem turn_diff (b : Bobbin d B) (q : Bobbin d R) (y : Y α d.h C (B - R)) :
    X α d.h (solverTax d.h * C) (d.corrected B - d.corrected R) :=
  r.lip (r.safe b) (r.safe q)
    (by rw [sub_self, abs_zero]; exact y.nonneg)
    (by rwa [add_sub_add_left_eq_sub]) (by rw [sub_self]; exact Y1.zero.mono y.nonneg)

theorem orig_diff (b : Bobbin d B) :
    X α d.h (solverTax d.h * cap d.θ + short d.θ) (d.corrected B - d.gd) := by
  have i := beltNice r.base.metric
  have u := r.turn_diff b r.zeroB (by rw [sub_zero]; exact r.small b)
  have e : d.corrected 0 = d.anchor := by simp [Data.corrected, Data.anchor]
  rw [e] at u
  rw [← sub_add_sub_cancel _ d.anchor]
  exact u.add r.close ((beltNice (r.turn b).metric).sub i)
    (i.sub (beltNice r.orig.metric))

theorem path_diff (b : Bobbin d B) (q : Bobbin d R) (y : Y α d.h C (B - R)) :
    Y α d.h
      (fee d.h (solverTax d.h * C) (short d.θ + cap d.θ) +
        fee d.h (solverTax d.h * cap d.θ + short d.θ) C)
      (path d B - path d R) := by
  have p := r.panel _ _ _ _ _ (r.turn b) (r.turn q) (r.sourceP.add q.source)
    (r.turn_diff b q y) (r.smallP.add (r.small q))
  have z := r.panel _ _ _ _ _ (r.turn b) r.orig (b.source.sub q.source) (r.orig_diff b) y
  refine (p.add z).neg.congr (fun x _ => ?_)
  simp only [path, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, diffConn_apply,
    sub_apply, map_add, map_sub]
  abel

theorem vert_diff (b : Bobbin d B) (q : Bobbin d R) (y : Y α d.h C (B - R)) :
    Y α d.h (fee d.h (solverTax d.h * C) (d.h ^ α)) (vert d B - vert d R) := by
  have v := r.panel _ _ _ _ _ (r.turn b) (r.turn q) r.sourceVt (r.turn_diff b q y) r.smallVt
  have eq : vert d B - vert d R = -diffConn (d.corrected B) (d.corrected R) d.Vt := by
    unfold vert diffConn; abel
  exact eq ▸ v.neg

variable [EE.Theory]

theorem forceP (b : Bobbin d B) : Force d.W (path d B) :=
  (Force.sub ⟨r.sourceF, r.supportF⟩
    (stress_diffConn ⟨r.sourceP, r.supportP⟩ (r.turn b).toBody r.base.toBody)).sub
    (stress_diffConn b.toStress (r.turn b).toBody r.orig.toBody)

theorem forceV (b : Bobbin d B) : Force d.D (vert d B) :=
  (stress_diffConn ⟨r.sourceVt, r.supportVt⟩ (r.turn b).toBody r.base.toBody).neg

theorem contracts (b : Bobbin d B) (q : Bobbin d R) (y : Y α d.h C (B - R)) :
    Y α d.h (C / 2) (castOff k d B - castOff k d R) := by
  have p := (r.forceP b).sub (r.forceP q)
  have v := (r.forceV b).sub (r.forceV q)
  rw [castOff, castOff, add_sub_add_comm, ← map_sub, ← map_sub]
  exact ((r.iWorks.bound p.source p.supp (r.path_diff b q y)).add
    (r.jWorks.bound v.source v.supp (r.vert_diff b q y))).mono
      (r.marks.pay _ y.nonneg)

omit r [Threshold] [Respond] [EE.Theory] in
theorem div_add (g : FieldM) (b : SourceM B) (q : SourceM R) :
    divDen g (B+R) = divDen g B + divDen g R := by
  funext x
  rw [Pi.add_apply,
    div_eq g (niceM_real.mpr (.of_contDiff (b.add q).cd)),
    div_eq g (niceM_real.mpr (.of_contDiff b.cd)),
    div_eq g (niceM_real.mpr (.of_contDiff q.cd)), Pi.add_apply,
    fderiv_add (b.cd.contDiffAt.differentiableAt (by simp))
      (q.cd.contDiffAt.differentiableAt (by simp)), map_add, map_add, add_add_add_comm]

theorem cast (b : Bobbin d B) :
    Stress d.W (castOff k d B) ∧ divDen d.gd (castOff k d B) = path d B + vert d B := by
  obtain ⟨m,h,e⟩ := r.iWorks.solves (r.forceP b).source (r.forceP b).supp
  obtain ⟨n,l,f⟩ := r.jWorks.solves (r.forceV b).source (r.forceV b).supp
  exact ⟨Stress.add ⟨m, h⟩ ⟨n, l.trans r.basin.sub⟩,
    by rw [castOff, div_add _ m n, e, f]⟩

theorem nextB (b : Bobbin d B) : Bobbin d (castOff k d B) := by
  refine ⟨(r.cast b).1, fun {C} y => ?_⟩
  have e := r.contracts b r.zeroB (by rw [sub_zero]; exact b.bound y)
  have a : Y α d.h ((C / d.θ ^ tieLoss) / 2) (castOff k d 0) :=
    castOff_zero ▸ (r.iWorks.bound r.sourceF r.supportF y).mono (r.marks.save _ y.nonneg)
  simpa only [add_halves, sub_add_cancel] using e.add a

theorem woven (n : ℕ) : Bobbin d (weave k d n) := by
  induction n with
  | zero => exact r.zeroB
  | succ n ih => rw [weave_next]; exact r.nextB ih

theorem late (n j : ℕ) : Y α d.h ((1/2)^n * cap d.θ)
    (weave k d (n+j) - weave k d n) := by
  induction n with
  | zero =>
    simpa only [show weave k d 0 = 0 from rfl, sub_zero, Nat.zero_add,
      pow_zero, one_mul] using r.small (r.woven j)
  | succ n ih =>
    rw [Nat.succ_add, weave_next, weave_next, pow_succ', mul_assoc,
      one_div_mul_eq_div]
    exact r.contracts (r.woven _) (r.woven _) ih

theorem goal (b : Bobbin d B) (e : castOff k d B = B) : Goal d B := by
  refine ⟨b.source, b.supp, b.bound, r.safe b, ?_⟩
  have f := (r.cast b).2
  rw [e, path, vert, diffConn, diffConn, diffConn] at f
  rw [diffConn, div_add _ r.sourceP r.sourceVt, div_add _ r.sourceP r.sourceVt]
  apply add_right_cancel (b := divDen d.gd B)
  nth_rw 1 [f]
  abel

end Ready

/-! ## Smooth limit and closing the low norm contraction -/

open Ell.Reg Ax

/-- The high uniform bounds needed in the real step; a consequence of
the no-crossing argument. -/
def Wool (k : Kit) (d : Data) : Prop :=
  ∀ (x : Hy (V 4)) (n : Hy ℕ) (j : ℕ), JetAt .base j 1 (weave k d n) x

structure Sewn (k : Kit) (d : Data) (B : FieldM) : Prop extends Goal d B where
  replay (x : V 4) (j : ℕ) (C : ℝ) :
    (∀ n : ℕ, ‖iteratedFDeriv ℝ j (weave k d n) x‖ ≤ C) →
    ‖iteratedFDeriv ℝ j B x‖ ≤ 4^j * C

def sew (k : Kit) (d : Data) : FieldM :=
  Classical.epsilon (Sewn k d)

omit [Respond] in section

variable {F : Hy FieldM}

theorem limiting_Y {h C : ℝ} (v : ∀ x, Near (𝓝 (B x)) (F x)) (y : Ev (Y α h C F)) :
    Y α h C B where
  bound x hx := le_of_tendsto (tendsto_const_nhds.mul (v x).tendsto.norm)
    (y.mono fun i => i.bound x hx)
  holder x hx z hz :=
    le_of_tendsto (tendsto_const_nhds.mul ((v x).tendsto.sub (v z).tendsto).norm)
      (y.mono fun i => i.holder x hx z hz)

theorem limiting_B (v : ∀ x, Near (𝓝 (B x)) (F x)) (cd : ContDiff ℝ ∞ B)
    (b : Ev (Bobbin d F)) : Bobbin d B := by
  have mul (a : Four) (x : V 4) (c : Four) :
      Near (𝓝 (a * B x * c)) (a * F x * c) :=
    (v x).map (f := fun z => a * z * c) (ContinuousAt.tendsto (by fun_prop))
  have support (s : Set (V 4)) (w : Ev (Function.support F ⊆ s)) :
      Function.support B ⊆ s := fun x hx => by
    by_contra n
    exact hx (tendsto_nhds_unique_of_eventuallyEq (v x).tendsto tendsto_const_nhds
      (w.mono fun i => by_contra fun h => n (i h)))
  refine ⟨⟨⟨⟨?_, ?_, ?_⟩, cd, support _ (b.mono fun i => i.source.support)⟩,
    support _ (b.mono fun i => i.supp)⟩, fun y => limiting_Y v (b.mono fun i => i.bound y)⟩
  · intro x
    exact tendsto_nhds_unique_of_eventuallyEq
      ((v x).map (f := Matrix.transpose) (ContinuousAt.tendsto (by fun_prop))).tendsto
      (v x).tendsto (b.mono fun i => i.source.symm x)
  · intro x
    exact ⟨fun t => tendsto_nhds_unique_of_eventuallyEq (v _).tendsto (v _).tendsto
      (b.mono fun i => (i.source.toric x).time t),
      fun z => tendsto_nhds_unique_of_eventuallyEq (v _).tendsto (mul _ _ _).tendsto
        (b.mono fun i => (i.source.toric x).axial z)⟩
  · intro x
    exact tendsto_nhds_unique_of_eventuallyEq (v _).tendsto (mul _ _ _).tendsto
      (b.mono fun i => i.source.rev x)

end

namespace Ready

variable [Threshold] [EE.Theory] {ε : ℝ} (r : Ready ε k d)
include r

theorem seal_off (b : Bobbin d B)
    (tail : ∀ n : ℕ, Y α d.h ((1/2)^n * cap d.θ) (B - weave k d n)) :
    Goal d B := by
  apply r.goal b
  by_contra ne
  obtain ⟨x, hx⟩ := Function.ne_iff.mp ne
  have ann : x ∈ sourceAnn :=
    ((r.nextB b).source.sub b.source).support (show _ - B x ≠ 0 from sub_ne_zero.mpr hx)
  have est (n : ℕ) : Y α d.h ((1/2)^n * cap d.θ) (castOff k d B - B) := by
    have f := r.contracts b (r.woven _) (tail n)
    have z := (tail (n+1))
    rw [pow_succ', mul_assoc, one_div_mul_eq_div, weave_next] at z
    simpa only [sub_sub_sub_cancel_right, add_halves] using f.sub z
  have lim : Tendsto (fun n : ℕ => (1/2)^n * cap d.θ) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).mul_const (cap d.θ)
  have z := ge_of_tendsto lim (.of_forall fun n => (est n).bound x (ann_belt ann))
  have pos := r.pos
  exact not_lt.mpr z (mul_pos (by unfold radius; positivity)
    (norm_pos_iff.mpr (sub_ne_zero.mpr hx)))

theorem finish (w : Wool k d) : Sewn k d (sew k d) := by
  obtain ⟨n, hn, _⟩ := overspill (fun _ => True) (fun _ => .of_forall trivial)
  let F : Hy FieldM := weave k d n
  let B := shadow F
  have hat (x : V 4) (j : ℕ) : HAt (1/2) j x F :=
    HC.of_jet (Set.Ioo_subset_Icc_self halfGood) (.halo _) (fun _ _ => w _ n _)
  have v (x) : Near (𝓝 (B x)) (F x) :=
    (hat x 0).near_shadow_pds halfGood.1 (.refl _) [] le_rfl
  have cd : ContDiff ℝ ∞ B :=
    contDiff_infty.mpr fun j => contDiff_iff_contDiffAt.mpr
      fun x => (hat x j).contDiffAt_shadow halfGood.1
  have b := limiting_B v cd (.of_forall (r.woven n))
  refine Classical.epsilon_spec ⟨B, r.seal_off b ?_, ?_⟩
  · intro m
    refine limiting_Y (F := F - weave k d m)
      (fun x => (v x).tendsto.sub tendsto_const_nhds) ?_
    exact (near_atTop.mp hn m).mono fun [_] le => by
      simpa only [Nat.add_sub_cancel' le] using r.late m (n-m)
  · intro x j C e
    have bound (l : List (Fin 4)) (len : l.length = j) : ‖pds l B x‖ ≤ C := by
      subst j
      exact le_of_tendsto ((hat x _).near_shadow_pds halfGood.1 (.refl _) l le_rfl).tendsto.norm
        (Ev.of_forall ((norm_pds_le ((r.woven n).source.cd.contDiffAt.of_le
          (WithTop.coe_le_coe.mpr le_top))).trans (e n)))
    simpa using norm_iteratedFDeriv_le_of_pds ((contDiff_infty.mp cd j).contDiffAt) bound

end Ready

end Low

/-!
## High Picard bounds for stress tying

The transport estimates offer gains at *positive* derivative orders.
A single step preserves the simultaneous box of bounds through an
arbitrary fixed order; by internal induction a runaway across any
face is impossible.

The key gain for the connection is from ellipticity. At a putative
crossing width t, use a slightly **larger** spatial scale (width r<t)
in the local elliptic estimate on the metric. We can afford the
degradation in the unknown stress slot by dimensional slack.
This gives strong control of the differentiated metric in the zoom
chart even at this larger scale.

A second key is in the form of the Picard map. Path transport sees the
unknown stress directly, but has a regularizing gain. Vertical transport
has no regularizing gain, but sees the new metric only.
-/

open ZoomCalc Ell.Reg Tie Ax

section
variable [Zoom] {x : Hy (V 4)} {n : ℕ} {w r t : ℝ}

def Front (x : Hy (V 4)) : Prop :=
  Ev (srad x ∈ Set.Ioo 2.35 5.05) ∧
  (Ev (srad x ∈ Set.Icc 2.4 5) ∨ srad x - 2.4 ≺[thin] 1 ∨ srad x - 5 ≺[thin] 1)

theorem front_iff [AxK.Theory] {X : KV 4} (hx : Reads X x) :
    Front x ↔ X ∈ kBelt := by
  have z := AxK.model_srad (Set.mem_univ _) hx
  have a : Reads (2.4 : K) (fun [UIdx] => (2.4 : ℝ)) := reads_decimal ..
  have b : Reads (5 : K) (fun [UIdx] => (5 : ℝ)) := .ofNat _
  change _ ↔ AxK.srad X ∈ Set.Icc 2.4 5 ∨ _
  constructor
  · rintro ⟨-, y⟩
    simp only [(z.sub a).high_iff, (z.sub b).high_iff, stepR_zero]
    exact y.imp_left fun e => ⟨a.le z (e.mono fun i => i.1), z.le b (e.mono fun i => i.2)⟩
  · intro m
    refine ⟨kBelt_raw hx m, ?_⟩
    suffices Ev (srad x ∈ Set.Icc 2.4 5) ∨
        High 0 (AxK.srad X - 2.4) ∨ High 0 (AxK.srad X - 5) by
      simpa only [(z.sub a).high_iff, (z.sub b).high_iff, stepR_zero] using this
    rcases m with ⟨l,u⟩|m
    · rcases l.eq_or_lt with e|l
      · exact .inr (.inl (by rw [← e, sub_self]; exact .zero))
      rcases u.eq_or_lt with e|u
      · exact .inr (.inr (by rw [e, sub_self]; exact .zero))
      exact .inl (((a.ev_lt z l).and (z.ev_lt b u)).mono fun i => ⟨i.1.le, i.2.le⟩)
    · exact .inr m

theorem Front.belt (h : Front x) : Ev (x ∈ belt) := h.1.mono fun i => ⟨i.1.le, i.2.le⟩
theorem Front.inside (h : Front x) : Ev (SmoothBranching.ADS.Ext.Ell.belt ∈ 𝓝 x) :=
  h.1.mono fun i => continuous_srad.continuousAt (Icc_mem_nhds i.1 i.2)

theorem front_ann {y : Hy (V 4)} (hx : Ev (x ∈ sourceAnn)) (hy : Halo x y) : Front y := by
  have s := srad_gap y x
  rw [Halo] at hy; simp only [dist_eq_norm] at hy
  have e : Ev (|srad y - srad x| < 0.1) := by ugrow [s, hy]
  have m : Ev (srad y ∈ Set.Icc 2.4 5) :=
    (hx.and e).mono fun ⟨h,a⟩ => by
      have l := h.1; have u := h.2
      rw [abs_lt] at a
      constructor <;> linarith only [l, u, a.1, a.2]
  exact ⟨m.mono (fun i => ⟨lt_of_lt_of_le (by norm_num) i.1,
    lt_of_le_of_lt i.2 (by norm_num)⟩), .inl m⟩

abbrev Slice (n : ℕ) (t : ℝ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Hy (V 4 → E)) (x : Hy (V 4)) :=
  Scaled thin n t 0 f x

section
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f g : Hy (V 4 → E)}

namespace Slice

theorem mono (h : Slice n r f x) (e : r ≤ t) : Slice n t f x :=
  ⟨h.cd, fun j le => (h.bound j le).trans (stepR_thin_iff.mpr
    (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left e j.cast_nonneg)))⟩

theorem bound' (h : Slice n t f x) (j : ℕ) (le : j ≤ n) :
    ‖iteratedFDeriv ℝ j f x‖ ≲[thin] stepR (-j*t) := by
  simpa only [zero_sub, neg_mul] using h.bound j le

theorem chart :
    Slice n t f x ↔ JetAt thin n 1 (f ∘ zoom x (stepR t)) 0 := by
  simp only [Slice, Scaled.center_iff, stepR_zero]

theorem add (h : Slice n t f x) (k : Slice n t g x) :
    Slice n t (f+g) x :=
  chart.mpr ((chart.mp h).add (chart.mp k))

theorem sub (h : Slice n t f x) (k : Slice n t g x) :
    Slice n t (f-g) x :=
  chart.mpr ((chart.mp h).sub (chart.mp k))

theorem neg (h : Slice n t f x) : Slice n t (-f) x :=
  chart.mpr (chart.mp h).neg

theorem apply {l : Hy (V 4 → E →L[ℝ] G)} (h : Slice n t l x)
    (k : Slice n t f x) :
    Slice n t (fun x => l x (f x)) x :=
  chart.mpr (((chart.mp h).clm_apply (chart.mp k) (.const _)).mono (.const _))

theorem congr (h : Slice n t f x) (e : Ev (g =ᶠ[𝓝 x] f)) :
    Slice n t g x :=
  ⟨(h.cd.and e).mono fun p => p.1.congr_of_eventuallyEq p.2,
    fun j le => nb_eq (e.mono fun i => (EventuallyEq.iteratedFDeriv ℝ i j).self_of_nhds) (h.bound j le)⟩

theorem post (h : Slice n t f x) {p : E} (m : Near (𝓝 p) (f x)) {q : E → G}
    (c : ContDiffAt ℝ ∞ q p) :
    Slice n t (q ∘ f) x :=
  chart.mpr ((chart.mp h).comp_left
    (JetAt.of_near (c.of_le (WithTop.coe_le_coe.mpr le_top))
      (by simpa only [Function.comp_apply, zoom_zero] using m))
    (.const _))

theorem off (u : Ev (Function.support f ⊆ sourceAnn))
    (hx : ¬ Ev (x ∈ sourceAnn)) : Slice n t f x := by
  have z : Slice n t (fun [UIdx] => (0 : V 4 → E)) x := chart.mpr (JetAt.const (.const _))
  refine z.congr ((u.and (ev_not.mpr hx)).mono fun [_] i => ?_)
  have m : IsClosed sourceAnn := isClosed_Icc.preimage continuous_srad
  exact (m.isOpen_compl.eventually_mem i.2).mono fun _ hy =>
    by_contra fun e => hy (i.1 e)

theorem plain : Slice n 0 f x ↔ JetAt thin n 1 f x := by
  constructor
  · intro h
    refine JetAt.of_iter h.cd (fun j le => ?_)
    obtain ⟨i, ei⟩ := std_zero_iff.mp ((Std.const _).of_le le)
    have m : i ≤ n := ev_const.mp ((ei.and le).mono fun h => h.1 ▸ h.2)
    simpa only [mul_zero, sub_self, stepR_zero] using
      (Budget.Bound.of_ev_eq (ei.mono fun [_] e => congrArg (fun k : ℕ => ‖iteratedFDeriv ℝ k f x‖) e)).trans
        (h.bound i m)
  · exact fun h => ⟨h.cd, fun j le => by
      simpa only [mul_zero, sub_self, stepR_zero] using h.iter (.of_forall le)⟩

theorem gain (h : Slice n r f x) (rt : r < t) (j : ℕ) (pos : 1 ≤ j) (le : j ≤ n) :
    ‖iteratedFDeriv ℝ j f x‖ ≺[thin] stepR (-j*t) :=
  fun e => not_le.mpr
    (mul_lt_mul_of_neg_left rt (neg_neg_of_pos (by exact_mod_cast pos)))
    (stepR_thin_iff.mp (e.trans (h.bound' j le)))

theorem fits (h : ∀ x : Hy (V 4), Slice n t f x) : Fits n t f :=
  fun x => (h x).bound'

theorem wins (h : ∀ x : Hy (V 4), Slice n r f x) (rt : r < t) : Wins n t f :=
  ⟨fits fun x => (h x).mono rt.le, fun x => (h x).gain rt⟩

end Slice

/-- Data-rate condition, measured only on the front, at any (even unbounded) time. -/
def Yard (w : ℝ) (f : Hy (V 4 → E)) : Prop :=
  ∀ x : Hy (V 4), Front x → ∀ n : ℕ, Slice n w f x

theorem Yard.rate [AxK.Theory] (h : Yard w f) : RateZ f kBelt 0 w :=
  fun _ m x hx n =>
    let s := h x ((front_iff hx).mpr m) n
    ⟨s.cd, s.bound n le_rfl⟩

theorem win_add (hf : Wins n t f) (hg : Wins n t g)
    (cf : Ev (ContDiff ℝ ∞ f)) (cg : Ev (ContDiff ℝ ∞ g)) :
    Wins n t (f+g) := by
  have e (x : Hy (V 4)) (j : ℕ) :
      ‖iteratedFDeriv ℝ j (f+g) x‖ ≲[thin]
        ‖iteratedFDeriv ℝ j f x‖ + ‖iteratedFDeriv ℝ j g x‖ := nb_le (by
    filter_upwards [cf, cg] with _ a b
    rw [iteratedFDeriv_add_apply
      (a.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
      (b.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
    exact norm_add_le ..)
  exact ⟨fun x j m => (e x j).trans ((hf.1 x j m).add (hg.1 x j m)),
    fun x j l m => by ugrow [e x j, hf.2 x j l m, hg.2 x j l m]⟩

/-- The slightly larger scale for recovering the connection can be afforded
when the stress slots enter the elliptic estimate. -/
def room (n : ℕ) (r t : ℝ) : Prop :=
  ∀ j ≤ n, (r - 2*r) - j*r < 0 - j*t

theorem Slice.discount (h : Slice n t f x) (d : room n r t) :
    Scaled .base n r (r - 2*r) f x :=
  h.toBase d

theorem Slice.honor (h : Slice n w f x) (p : ‖f x‖ ≲[.base] 1) (m : w < r) :
    Scaled .base n r (r-r) f x := by
  refine ⟨h.cd, fun j le => ?_⟩
  rcases j with _|j
  · simpa only [norm_iteratedFDeriv_zero, Nat.cast_zero, zero_mul, sub_self, stepR_zero] using p
  exact thin_bnd (h.bound _ le) (by
    rw [sub_self]
    exact sub_lt_sub_left (mul_lt_mul_of_pos_left m (by positivity)) _)

end

omit [Zoom] in
theorem find_room (hw : 0 ≤ w) (ht : w < t) (n : ℕ) :
    ∃ r, w < r ∧ r < t ∧ room n r t := by
  have h : ∀ᶠ r in 𝓝 t, (n:ℝ) * (t-r) < r :=
    (continuous_const.mul (continuous_const.sub continuous_id)).continuousAt.eventually_lt
      continuousAt_id (by simpa using hw.trans_lt ht)
  have v : ∀ᶠ r in 𝓝[<] t, w < r ∧ r < t ∧ room n r t := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds h,
      mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht), self_mem_nhdsWithin] with r a b c
    refine ⟨b, c, fun j le => ?_⟩
    have l : (j:ℝ) * (t-r) < r :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast le)
        (sub_nonneg.mpr (le_of_lt c))) a
    linarith only [l]
  exact v.exists

variable [Respond] [Threshold]

/-- The regime for ruling out runaway: a derivative budget on the
compact front, and no price cost from the clearance. -/
structure Rush (ε : ℝ) (k : Kit) (d : Hy Data) (w : ℝ) : Prop where
  lit : Lit ε
  ready : Ev (Ready ε k d)
  clear : 1 ≲[thin] d.θ
  nonneg : 0 ≤ w
  orig : Yard 0 d.gd
  sT : Yard w d.T
  sH : Yard w d.H
  sP : Yard w d.P
  sV : Yard w d.Vt
  sF : Yard w d.f

omit [Zoom] in
theorem Ready.tiny {ε k d} (v : Ready ε k d) {B} (b : Bobbin d B) (x : V 4) :
    ‖B x‖ ≤ 1 := by
  by_cases z : B x = 0
  · simp [z]
  have lo : d.h ≤ Real.sqrt (radius d.h x) := by
    refine Real.le_sqrt_of_sq_le ?_
    unfold radius
    refine (((le_add_of_nonneg_right (abs_nonneg _)).trans
      (le_add_of_nonneg_right (abs_nonneg _)))).trans' ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge v.pos v.lt_one.le (by norm_num)
  apply le_of_mul_le_mul_left _ (v.pos.trans_le lo)
  rw [mul_one]
  exact ((v.small b).bound _ (ann_belt (b.source.support z))).trans
    (v.marks.hfits.trans lo)

def Crate [UIdx] (n : ℕ) (t : ℝ) (B : FieldM) : Prop :=
  ∀ j ≤ n, ∀ x, ‖iteratedFDeriv ℝ j B x‖ ≤ stepR (0 - j*t)

namespace Rush

variable {ε : ℝ} {k : Kit} {d : Hy Data} {B : Hy FieldM} (v : Rush ε k d w)
include v

theorem good : Good k := ev_const.mp (v.ready.mono fun r => r.good)

theorem spans : Ev (d.h ∈ Set.Ioc 0 1) :=
  v.ready.mono fun r => ⟨r.pos, r.lt_one.le⟩

theorem fat (x : Hy (V 4)) : 1 ≲[thin] radius d.h x := by
  refine v.clear.trans (.of_le (v.ready.mono fun i => i.clear.le) ?_)
  filter_upwards [v.ready] with _ i
  unfold radius
  refine i.basin.small.trans (((le_add_of_nonneg_right (abs_nonneg _)).trans
    (le_add_of_nonneg_right (abs_nonneg _))).trans' ?_)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge i.pos i.lt_one.le (by norm_num)

theorem slot_H (wr : w < r) (hx : Front x) (n : ℕ) :
    Scaled .base n r (r-r) d.H x :=
  (v.sH x hx n).honor (nb_le ((v.ready.and hx.belt).mono fun i =>
    (i.1.safe0.boundH.bound _ i.2).trans
      (Real.rpow_le_one i.1.pos.le i.1.lt_one.le (by norm_num)))) wr

omit v [Respond] [Threshold] in
theorem zoom_front (hx : Ev (x ∈ sourceAnn)) (rp : 0 < r)
    {z : Hy (V 4)} (hz : Halo 0 z) : Front (zoom x (stepR r) z) := by
  refine front_ann hx (by
    simp only [Halo, zoom, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    have t : Ev (0 < stepR r ∧ stepR r < 1) :=
      by simpa only [stepR_zero] using Ev.and (.of_forall (stepR_pos _)) (stepR_lt rp)
    have p : ‖z‖ ≺ 1 := by simpa only [Halo, dist_zero_right] using hz
    ugrow [t, p])

theorem ignite_turn (rp : 0 < r) (hx : Ev (x ∈ sourceAnn)) (b : Ev (Bobbin d B)) :
    Hearth ε d.h d.a d.Λ (d.T+B) d.H (d.corrected B) x (stepR r) (stepR r) :=
  ignite (x := x) v.lit ((v.ready.and b).mono fun i => i.1.furnace (i.1.safe i.2))
    rp.le le_rfl (fun z hz => ⟨(zoom_front hx rp hz).inside, fun e => by
      have le := (v.fat _).trans e
      have le : stepR 0 ≲[thin] stepR (-(r - 2*r) + -(r - 2*r)) := by simpa only [stepR_zero]
      linarith only [stepR_thin_iff.mp le, rp]⟩)

variable [Kerr.BLTheory]

theorem slice_lower {g : Hy FieldM} (hx : Ev (x ∈ sourceAnn))
    (m : Ev (Spool ε d.h g)) (s : Slice n r (stamp g) x) :
    Slice n r (lower g) x := by
  have h := hx.mono ann_belt
  obtain ⟨p, a, c⟩ := stamp_near v.lit v.spans h m
  exact (s.post a c).congr ((m.and h).mono fun i =>
    lower_connect_ev (i.1.metric _ i.2).nice)

theorem orig_lower (hx : Ev (x ∈ sourceAnn)) (rp : 0 ≤ r) (n : ℕ) :
    Slice n r (lower d.gd) x := by
  have F := front_ann hx (.refl _)
  refine v.slice_lower hx (v.ready.mono fun i => i.orig) (Slice.mono ?_ rp)
  exact Slice.plain.mpr ((Slice.plain.mp (v.orig x F n)).prodMk
    (Slice.plain.mp (v.orig x F (n+1))).fderiv)

omit [Kerr.BLTheory] in
theorem slow (n : ℕ) (tp : 0 < t) : SlowMetric n t d.gd :=
  fun x hx j hj _ e =>
    have b := (v.orig x (front_ann hx (.refl _)) (j+1)).bound' _ le_rfl
    have c := stepR_thin_iff.mp (e.trans b)
    by
      rw [mul_zero] at c
      exact (not_le.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos (by exact_mod_cast hj)) tp)) c

variable [RegTheory] [GaugeTheory]

theorem turn_lower (hx : Ev (x ∈ sourceAnn)) (b : Ev (Bobbin d B))
    (wr : w < r) (rt : r < t) (cost : room (n+1) r t)
    (sb : ∀ y : Hy (V 4), Slice (n+1) t B y) :
    Slice (n+1) r (lower (d.corrected B)) x := by
  have rp := v.nonneg.trans_lt wr
  obtain ⟨g, a⟩ := (v.ignite_turn rp hx b).quench
    (fun _ hz => v.slot_H wr (zoom_front hx rp hz) _)
    (fun _ hz => (((v.sT _ (zoom_front hx rp hz) _).mono
      (wr.trans rt).le).add (sb _)).discount cost)
  simp only [sub_self, stepR_zero] at a
  have s : Cell (n+1) (stamp (d.corrected B) ∘ zoom x (stepR r)) 1 := by
    refine (g.lower (Nat.le_succ _)).prodMk
      (g := fderiv ℝ (d.corrected B) ∘ zoom x (stepR r)) (HC.clm fun u => ?_)
    simp only [Function.comp_apply, fderiv_apply_eq_sum_pd]
    refine HC.sum (f := fun i y => u i • pd i (d.corrected B)
      (zoom x (stepR r) y)) (fun i _ => ?_)
    exact ((a i).const_smul (.const (u i))).of_one_mul
  exact v.slice_lower hx ((v.ready.and b).mono fun i => i.1.turn i.2)
    (Slice.chart.mpr ((s.jet (.refl _)).mono_budget (Budget.base_le _)))

theorem anchor_lower (hx : Ev (x ∈ sourceAnn))
    (wr : w < r) (rt : r < t) (cost : room (n+1) r t) :
    Slice (n+1) r (lower d.anchor) x := by
  simpa only [Data.corrected, add_zero, Data.anchor] using
    v.turn_lower hx (v.ready.mono fun i => i.zeroB) wr rt cost
      (fun _ => Slice.chart.mpr (JetAt.const (.const _)))

omit v [Respond] [Threshold] [Kerr.BLTheory] [RegTheory] [GaugeTheory] in
theorem conn_slice {g h S : Hy FieldM} (a : Slice n t (lower g) x)
    (b : Slice n t (lower h) x) (s : Slice n t S x) :
    Slice n t (diffConn g h S) x :=
  ((a.sub b).apply s).congr (.of_forall (.of_forall (diffConn_apply _ _ _)))

variable [EE.Theory]

theorem path_fits (b : Ev (Bobbin d B))
    (wr : w < r) (rt : r < t) (cost : room (n+1) r t)
    (sb : ∀ y : Hy (V 4), Slice (n+1) t B y) :
    Fits (n+1) t (path d B) := by
  refine Slice.fits (fun x => ?_)
  by_cases h : Ev (x ∈ sourceAnn)
  · have a := (v.anchor_lower h wr rt cost).mono rt.le
    have g := (v.turn_lower h b wr rt cost sb).mono rt.le
    have e := front_ann h (.refl _)
    have wt := (wr.trans rt).le
    exact ((v.sF x e _).mono wt).sub (conn_slice g a ((v.sP x e _).mono wt))
      |>.sub (conn_slice g (v.orig_lower h (v.nonneg.trans wt) _) (sb x))
  · exact Slice.off ((v.ready.and b).mono fun i => (i.1.forceP i.2).source.support) h

theorem vert_wins (b : Ev (Bobbin d B))
    (wr : w < r) (rt : r < t) (cost : room (n+1) r t)
    (sb : ∀ y : Hy (V 4), Slice (n+1) t B y) :
    Wins (n+1) t (vert d B) := by
  refine Slice.wins (fun x => ?_) rt
  by_cases h : Ev (x ∈ sourceAnn)
  · exact (conn_slice (v.turn_lower h b wr rt cost sb) (v.anchor_lower h wr rt cost)
      ((v.sV x (front_ann h (.refl _)) _).mono wr.le)).neg
  · exact Slice.off ((v.ready.and b).mono fun i => (i.1.forceV i.2).source.support) h

variable [AxK.Theory]

theorem winner (wt : w < t) (b : Ev (Bobbin d B))
    (sb : ∀ y : Hy (V 4), Slice (n+1) t B y) :
    Wins (n+1) t (castOff k d B) := by
  obtain ⟨r, wr, rt, cost⟩ := find_room v.nonneg wt (n+1)
  have tp := v.nonneg.trans_lt wt
  unfold castOff
  refine win_add
    (v.good.path (a := d.a) ?_ tp v.clear v.orig.rate (v.path_fits b wr rt cost sb))
    (v.good.vertical (h := d.h) (D := d.D) ?_ tp (v.slow _ tp)
      (v.vert_wins b wr rt cost sb)) ?_ ?_
  all_goals
    filter_upwards [v.ready, b] with _ i b
    have p := i.forceP b
    have q := i.forceV b
  · exact ⟨i.pos, i.seat, i.basin, i.nominal, p.source, p.supp⟩
  · exact ⟨i.pos, i.seat, i.basin.terminal, i.nominalMetric, q.source, q.supp⟩
  · exact (i.iWorks.solves p.source p.supp).1.cd
  · exact (i.jWorks.solves q.source q.supp).1.cd

/-- The box is internal and the Picard step cannot take us across a face. -/
theorem stays (wt : w < t) (b : Ev (Bobbin d B))
    (c : Ev (Crate (n+1) t B)) :
    Ev (Crate (n+1) t (castOff k d B)) := by
  have y := v.winner (n := n) wt b (fun _ =>
    ⟨b.mono (fun i => i.source.cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)),
      fun j hj => nb_le (c.mono fun h => h j hj _)⟩)
  refine ev_forall.mpr fun i => ev_imp.mpr fun le => ev_forall.mpr fun x => ?_
  obtain ⟨j, e⟩ := std_zero_iff.mp ((Std.const _).of_le le)
  have jl := ev_const.mp ((e.and le).mono fun p => p.1 ▸ p.2)
  cases j with
  | zero =>
    filter_upwards [v.ready, b, e] with _ r b e
    rw [e, norm_iteratedFDeriv_zero, Nat.cast_zero, zero_mul, sub_zero, stepR_zero]
    exact r.tiny (r.nextB b) x
  | succ j =>
    filter_upwards [(y.2 x (j+1) (Nat.succ_pos _) jl).strict.lt, e] with _ h e
    rw [e, zero_sub, ← neg_mul, ← abs_of_pos (stepR_pos _)]
    exact (le_abs_self _).trans h.le

theorem all (wt : w < t) (n : ℕ) :
    Ev (∀ i, Crate (n+1) t (weave k d i)) := by
  have step : Ev (∀ B, Bobbin d B → Crate (n+1) t B → Crate (n+1) t (castOff k d B)) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun b => ev_imp.mpr (v.stays wt b)
  filter_upwards [v.ready, step] with _ r h i
  induction i with
  | zero =>
    change Crate _ _ 0
    intro j _ x
    rw [iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
    exact (stepR_pos _).le
  | succ i ih => rw [weave_next]; exact h _ (r.woven _) ih

theorem weave_bound (i : Hy ℕ) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (weave k d i) x‖ ≲[thin] stepR (0 - j*w) :=
  thin_close_width j (fun _ wt => nb_le ((v.all wt j).mono fun h => h i j (Nat.le_succ _) _))

theorem sew_bound (s : Ev (Sewn k d B)) (j : ℕ) :
    ‖iteratedFDeriv ℝ j B x‖ ≲[thin] stepR (0 - j*w) :=
  thin_close_width j (fun _ wt => (nb_le ((s.and (v.all wt j)).mono
    (fun p => p.1.replay _ j _ fun i => p.2 i j (Nat.le_succ _) _))).trans
      (.mul_left (.const _) .rfl))

end Rush
end

/-! ## Resetting the zoom

Needed both for fixed real data and for tame data with no single rate.
A derivative that defies the entire budget can itself set the zoom.
-/

theorem test_reset (b : Budget) (x : Hy ℝ)
    (h : ∀ [Zoom], 1 ≺[b] Zoom.big → x ≲[thin] 1) : x ≲[b] 1 := by
  by_contra n
  let : Zoom := ⟨(1+|x|)⁻¹, by intro; positivity, by ugrow [n]⟩
  have e [UIdx] : Zoom.big = 1+|x| := inv_inv _
  have m := h (by simp only [e]; ugrow [n])
  suffices g : stepR (-1) ≲[thin] stepR 0 by
    exact absurd (stepR_thin_iff.mp g) (by norm_num)
  simpa only [stepR, neg_neg, Real.rpow_one, neg_zero, Real.rpow_zero, e] using
    (Budget.Bound.refl (fun [UIdx] => (1:ℝ))).add m.abs

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : Hy (V 4 → E)} {x : Hy (V 4)}

def Bolt (u : V 4 → E) : Prop :=
  ∀ x ∈ belt, ContDiffAt ℝ ∞ u x ∧ StationaryAt u x

theorem Bolt.metric {g} (h : Body g) : Bolt g :=
  fun x hx => ⟨metric_cd (h.metric x hx), (h.toric x hx).time⟩

theorem Bolt.matrix {f} (h : SourceM f) : Bolt f :=
  fun x _ => ⟨h.cd.contDiffAt, (h.toric x).time⟩

theorem Bolt.vec {f} (h : SourceV f) : Bolt f :=
  fun x _ => ⟨h.cd.contDiffAt, h.time x⟩

theorem Bolt.now_eq {f : V 4 → E} (b : Bolt f) {x} (h : belt ∈ 𝓝 x) (n : ℕ) :
    iteratedFDeriv ℝ n f x = iteratedFDeriv ℝ n f (now x) := by
  have e : (fun y => f (shiftT (-x 0) y)) =ᶠ[𝓝 x] f :=
    mem_of_superset h fun y hy => (b y hy).2 _
  simp only [shiftT_eq_add_smul] at e
  rw [now_shift, shiftT_eq_add_smul, ← iteratedFDeriv_comp_add_right]
  exact (e.iteratedFDeriv ℝ n).self_of_nhds.symm

theorem spooled_yard [Zoom] {w : ℝ} (b : Ev (Bolt f))
    (h : ∀ x : Hy (V 4), Front x → ∀ n : ℕ,
      ‖iteratedFDeriv ℝ n f (now x)‖ ≲[thin] stepR (0 - n*w)) :
    Yard w f := fun x hx _ =>
  ⟨(b.and hx.belt).mono fun i => (i.1 _ i.2).1.of_le (WithTop.coe_le_coe.mpr le_top),
    fun n _ => nb_eq ((b.and hx.inside).mono fun i => i.1.now_eq i.2 n) (h x hx n)⟩

theorem fixed_yard [Zoom] {u : V 4 → E} (b : Bolt u) : Yard 0 u := by
  refine spooled_yard (.of_forall b) (fun x hx n => ?_)
  have j : JetAt thin n 1 u (now x) :=
    .of_compact stripe_compact
      (fun y hy => (b y hy.2).1.of_le (WithTop.coe_le_coe.mpr le_top))
      (hx.belt.mono fun h => by rw [now_shift]; exact stripe_mem h)
  simpa only [mul_zero, sub_zero, stepR_zero] using j.iter (.of_forall le_rfl)

variable [Z₀ : Zoom] [AxK.Theory]

theorem front_reads (h : Front x) : ∃ X ∈ kBelt, Reads X (now x) := by
  have m : Moderate ‖now x‖ := (now_bound h.belt).mono (Budget.base_le _)
  obtain ⟨X, r⟩ := m.exists_norm_value (A := KV 4)
  refine ⟨X, (front_iff r).mp ?_, r⟩
  simpa only [Front, now_shift, srad_shiftT] using h

theorem rate_yard {w : ℝ} (b : Ev (Bolt f)) (h : RateZ f kBelt 0 w) :
    Yard w f :=
  spooled_yard b fun _ hx n =>
    let ⟨_, m, r⟩ := front_reads hx
    (h m r n).2

omit [AxK.Theory] in
theorem front_mono (Z : Zoom) (g : @wide Z₀ ≤ @thin Z) (h : @Front Z x) : @Front Z₀ x :=
  have l := le_trans (@thin_le_wide Z₀) g
  ⟨h.1, h.2.imp_right (Or.imp (fun p e => p (e.mono l)) (fun p e => p (e.mono l)))⟩

theorem reset_yard (b : Ev (Bolt f)) (h : TameZ f kBelt) :
    ∀ Z : Zoom, @wide Z₀ ≤ @thin Z → @Yard Z _ _ _ 0 f := by
  have aux (x : Hy (V 4)) (hx : Front x) (n : ℕ) :
      ‖iteratedFDeriv ℝ n f (now x)‖ ≲[wide] 1 :=
    let ⟨_, m, r⟩ := front_reads hx
    (h m r n).2
  intro Z g
  refine @spooled_yard _ _ _ _ Z _ b (fun x hx n => ?_)
  simp only [mul_zero, sub_zero, stepR_zero]
  exact (aux x (front_mono (Z₀ := Z₀) Z g hx) n).mono g

end

section
variable [Respond] [Threshold] {ε : ℝ} {k : Kit}

theorem ready_fixed [Zoom] (lit : Lit ε) {d} (r : Ready ε k d) :
    Rush ε k d 0 :=
  ⟨lit, .of_forall r, by ugrow [r.clear], le_rfl,
    fixed_yard (.metric r.orig.toBody), fixed_yard (.matrix r.anchor.sourceS),
    fixed_yard (.vec r.anchor.sourceH), fixed_yard (.matrix r.sourceP),
    fixed_yard (.matrix r.sourceVt), fixed_yard (.vec r.sourceF)⟩

variable [Kerr.BLTheory] [RegTheory] [GaugeTheory] [EE.Theory] [AxK.Theory]

theorem sewn (lit : Lit ε) {d} (r : Ready ε k d) : Sewn k d (sew k d) := by
  refine r.finish (fun x i n => JetAt.of_iter
    (.of_forall ((r.woven i).source.cd.contDiffAt.of_le
      (WithTop.coe_le_coe.mpr le_top))) (fun j le => test_reset _ _ (fun _ => ?_)))
  obtain ⟨m, e⟩ := std_zero_iff.mp ((Std.const _).of_le le)
  have b := (ready_fixed lit r).weave_bound (x := x) i m
  simp only [mul_zero, sub_zero, stepR_zero] at b
  exact (Budget.Bound.of_ev_eq (e.mono fun h => by rw [h])).trans b

theorem sew_works (lit : Lit ε) (guard : ∀ d, Valid d → Ready ε k d) :
    Tie.Works (sew k) where
  goal d dgood := (sewn lit (guard d dgood)).toGoal
  rate d w dgood θ gd nonneg st sh p v f := by
    have r : Ev (Ready ε k d) := dgood.mono (guard d)
    have s := r.mono (sewn lit)
    have clear : 1 ≲[thin] d.θ := by
      obtain ⟨_, rd, e⟩ := θ
      simpa only [stepR_zero] using (rd.exactPrice_iff.mp e).2
    have rush : Rush ε k d w :=
      ⟨lit, r, clear, nonneg,
        rate_yard (r.mono fun i => .metric i.orig.toBody) gd,
        rate_yard (r.mono fun i => .matrix i.anchor.sourceS) (st.mono (Set.subset_univ _)),
        rate_yard (r.mono fun i => .vec i.anchor.sourceH) (sh.mono (Set.subset_univ _)),
        rate_yard (r.mono fun i => .matrix i.sourceP) (p.mono (Set.subset_univ _)),
        rate_yard (r.mono fun i => .matrix i.sourceVt) (v.mono (Set.subset_univ _)),
        rate_yard (r.mono fun i => .vec i.sourceF) (f.mono (Set.subset_univ _))⟩
    exact fun _ _ _ _ n =>
      ⟨s.mono fun i => i.source.cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top),
        rush.sew_bound s n⟩
  tame := by
    intro Z₀ d dgood θ gd st sh p v f _ _ x _ n
    have r : Ev (Ready ε k d) := dgood.mono (guard d)
    have s := r.mono (sewn lit)
    refine ⟨s.mono fun i => i.source.cd.contDiffAt.of_le
      (WithTop.coe_le_coe.mpr le_top), ?_⟩
    have clear : 1 ≲[wide] d.θ := by
      obtain ⟨_, rd, nz⟩ := θ
      by_contra h
      exact nz (rd.flat_iff.mp h)
    have a := reset_yard (r.mono fun i => .metric i.orig.toBody) gd
    have b := reset_yard (r.mono fun i => .matrix i.anchor.sourceS) (st.mono (Set.subset_univ _))
    have c := reset_yard (r.mono fun i => .vec i.anchor.sourceH) (sh.mono (Set.subset_univ _))
    have l := reset_yard (r.mono fun i => .matrix i.sourceP) (p.mono (Set.subset_univ _))
    have m := reset_yard (r.mono fun i => .matrix i.sourceVt) (v.mono (Set.subset_univ _))
    have o := reset_yard (r.mono fun i => .vec i.sourceF) (f.mono (Set.subset_univ _))
    apply test_reset
    intro Z sep
    have g : @wide Z₀ ≤ @thin Z :=
      (Zoom.huge.le_subpow_iff (Budget.poly_powers _ _)).mpr sep
    have rush : Rush ε k d 0 :=
      ⟨lit, r, clear.mono g, le_rfl, a Z g, b Z g, c Z g, l Z g, m Z g, o Z g⟩
    simpa only [mul_zero, sub_zero, stepR_zero] using rush.sew_bound (x := x) s n

end

attribute [local instance] makeThreshold

theorem makeTieRawTheory [Respond] [Nozzle] [TransportTheory] [Kerr.BLTheory]
    [Kerr.BLExtraTheory] [RegTheory] [GaugeTheory] [EE.Theory] [AxK.Theory] :
    TieRawTheory where
  raw := ⟨_, sew_works exists_lit.choose_spec.2
    (fun _ v => ⟨v.fine.2, v, TransportTheory.exists_good.choose_spec⟩)⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Ell.Solver.Loom.makeTieRawTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Solver.Loom
