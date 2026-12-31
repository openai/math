module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge.ReplayAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumBothAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.SoftToast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge.RayAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge.Emit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumCoreAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.SoftPays
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.Average
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar

/-!
# Patching with replay

Cf. Cl4. Pass frequency errors across wave operators. Fill out
the local/finite-jet replay into a global comparison field.

This file contains one half of replay: stitching and comparison.
It ends with the tests needed on a raw replay packet in the other
half (the construction).

`conduct` reduces the desired comparison to pages in a local
`Studio`. This uses:

* The transfer rule (`handler`): wave tests where the coefficients
  are slow.
* `splice`: once a finite-regularity sum solves the replay equation
  through suitable costs and agrees with soft at an overlap seam
  (and is sufficiently low-frequency), extend it, low-pass it,
  and low-pass the mismatch with soft to get the actual comparison.
* Two tests by page. `Echo` ensures the replay equation;
  `Framed` ensures seam matching. The former is deduced from a
  value bill at the effective pitch (`Resonant`) plus control
  in spatial frequencies.
* For matching (`contact`), use the true stationary picture in
  the window, and compare on spatial slices with the replay packet at
  seam frequencies. Pay for the high tail in value, including the part
  past the end of the book: its support fits in a subpower number
  of pages (`overlay_few`), and we can estimate individual pages
  monotonically even if the flight is too long for scaling costs by
  themselves to be moderate (`hot_exp`). Low pages don't contribute
  at all by spatial pseudolocality. In the capture band we compare
  the message directly; in the construction this happens entirely
  after the write interval of that page.

Thus `Rehearsal` here is the specification on raw pages in the
construction stage. In particular we don't need a construction
producing smooth, bounded global fields.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge

set_option autoImplicit false
noncomputable section
open scoped Ultra.Grow Ultra.UPar

section
open scoped VacuumCollapse.Extensions.Matrix

open Ultra Param WJ Low Cal
open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ### Transfer -/

section

variable [FocusTheory] [Scale]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : Hy (V 4 → E)} {x k : Hy (V 4)} {d r : Hy ℝ}
private lemma of_j2 (ok : Scale.Ok) (h : FoundR 0 (j2 f) x k d)
    (fr : Freq k r) (cd : ∀ y : Hy (V 4), Mic 0 x y → Ev (ContDiffAt ℝ 2 f y)) :
    FoundR 0 f x k (d + 2*r) := by
  have pos := fr.nonneg ok
  rcases foundK_prod_iff.mp h with s | s
  · rcases foundK_prod_iff.mp s with t | t
    · exact t.mono ok (by upar [pos])
    obtain ⟨i, g⟩ := (foundK_pi_iff ok).mp t
    change FoundR 0 (pd i f) x k d at g
    exact (g.of_pd ok (.const _) (.of_forall le_rfl)
      (fun y m => (cd y m).mono fun a => a.of_le (by norm_num)) pos fr.bound).mono ok (by upar [pos])
  · obtain ⟨i, t⟩ := (foundK_pi_iff ok).mp s
    obtain ⟨j, g⟩ := (foundK_pi_iff ok).mp t
    change FoundR 0 (pds [i,j] f) x k d at g
    simpa using g.of_pds ok (.const _) (.of_forall le_rfl) (.const _) cd pos fr.bound

end

public lemma handler [Device] [DeviceOK] [Drum] [DrumOK] [CbLow] [FocusTheory] :
    Handler := by
  constructor
  intro inst n f x k r v a hn hx fr gt sv jets _ pays d sd hit
  let := hx.ok.fact
  have ty (y : Hy (V 4)) (m : Mic 0 x y) := hn.ch_lc.typed (hx.mic m)
  have tm : MicTyped 0 b0 (lc n) x := ⟨0, .const _, ty⟩
  have jm (y : Hy (V 4)) (m : Mic 0 x y) := (jets y m).j2_zero (k := 0)
  have mm : MicMod 0 (j2 f) x := ⟨fun y m => (jm y m).cd.mono fun h => h.continuousAt,
    fun y m => ((jm y m).val.mono sub_le_powb).trans (scaleOk.powb_rpow sv).1⟩
  change FoundR 0 (fun y => LC.residL _ _ (lc n y) (j2 f y)) x k d at hit
  obtain ⟨l,c,sc,lhs,rhs⟩ := hit.of_bilinear scaleOk (.const _) (.of_forall le_rfl) sd
    (.const _) tm mm (.const _)
  have price := lhs.price scaleOk (.const _) sc (.const _) tm.cont fun y m => (ty y m).val
  have size := lhs.freq scaleOk (.const _) (.of_forall le_rfl) sc (.const _) tm
  simp only [max_eq_right (show 0 ≤ b0 from by unfold b0; positivity)] at size rhs
  have near : ‖k-l-k‖ ≲[sub] hh ^ (-b0) := by simpa using size
  have fr' := fr.perturb_of_bound scaleOk (.const _) gt near
  have at_k := of_j2 scaleOk rhs fr' fun y m => (jets y m).cd
  have cost := pays _ near _ (by ustd [sd,sc,fr.std]) at_k
  upar [price,cost]

open Metric Filter Topology

private lemma wipe {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : V 4 → E) {d : ℝ} (hd : 0 < d) :
    ∃ g : V 4 → E, (Continuous g ∧ ∀ x, ‖g x‖ ≤ 1) ∧
      ∀ x, (∀ y, dist x y ≤ d → ContinuousAt f y ∧ ‖f y‖ ≤ 1) → g x = f x := by
  let s := {x | ¬ (ContinuousAt f x ∧ ‖f x‖ ≤ 1)}
  by_cases h : s.Nonempty
  swap
  · have a (x) : ContinuousAt f x ∧ ‖f x‖ ≤ 1 := by_contra fun n => h ⟨x,n⟩
    exact ⟨f,⟨continuous_iff_continuousAt.mpr (fun x => (a x).1),fun x => (a x).2⟩, fun _ _ => rfl⟩
  let φ (x) := max 0 (min 1 (2 * infDist x s / d - 1))
  have c : Continuous φ :=
    continuous_const.max (continuous_const.min
      (((continuous_const.mul (continuous_infDist_pt s)).div_const d).sub continuous_const))
  have a (x) : ContinuousAt (fun y => φ y • f y) x ∧ ‖φ x • f x‖ ≤ 1 := by
    by_cases e : ContinuousAt f x ∧ ‖f x‖ ≤ 1
    · refine ⟨c.continuousAt.smul e.1,?_⟩
      rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ φ x from le_max_left ..)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (max_le zero_le_one (min_le_left ..))).trans e.2
    · have t : infDist x s < d/2 := by
        rw [infDist_zero_of_mem (show x ∈ s from e)]
        positivity
      have z : (fun y => φ y • f y) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [(continuous_infDist_pt s).continuousAt.eventually (gt_mem_nhds t)] with y t
        have : φ y = 0 := max_eq_left ((min_le_right ..).trans
          (sub_nonpos.mpr ((div_le_iff₀ hd).mpr (by linarith))))
        rw [this, zero_smul]
      exact ⟨continuousAt_const.congr_of_eventuallyEq z,
        by rw [show φ x • f x = 0 from z.self_of_nhds, norm_zero]; norm_num⟩
  refine ⟨_,⟨continuous_iff_continuousAt.mpr (fun x => (a x).1), fun x => (a x).2⟩,fun x e => ?_⟩
  have t : d ≤ infDist x s := (le_infDist h).mpr fun {y} hy => le_of_not_gt (fun g => hy (e y g.le))
  have : φ x = 1 := by
    unfold φ
    rw [min_eq_left (le_sub_iff_add_le.mpr ((le_div_iff₀ hd).mpr (by linarith))), max_eq_right zero_le_one]
  rw [this, one_smul]

variable [Device] [Scale]

private structure Clear (g : Hy Fld) : Prop where
  c : Ev (Continuous g)
  v : Ev (∀ x, ‖g x‖ ≤ 1)

variable {c : Hy ℝ} {f g : Hy Fld} {x k : Hy (V 4)} {r : Hy ℝ}

private lemma extend [DeviceOK] (ok : Scale.Ok)
    (h : WindowJet c 2 0 1 f) :
    ∃ g : Hy Fld, Clear g ∧ ∀ x : Hy (V 4), InCh x → NearTime c (x 0) → Ev (g x = f x) := by
  obtain ⟨g,e⟩ := ev_exists.mp (ok.pos.mono (fun p => wipe f p))
  simp only [ev_and] at e
  obtain ⟨⟨c,v⟩,e⟩ := e
  refine ⟨g,⟨c,v⟩,fun x hx hc => ?_⟩
  refine ev_imp.mp (ev_forall.mp e x) (ev_forall.mpr fun y => ev_imp.mpr fun d => ?_)
  simp only [dist_eq_norm'] at d
  have m : Mic 0 x y := by
    constructor <;> ugrow [d,level_le_sub,ok.strict]
  have j := h.mic hx hc y m
  refine ev_and.mpr ⟨j.cd.mono (fun h => h.continuousAt),?_⟩
  have v := j.val
  simp only [Real.rpow_one] at v
  ugrow [v,ok.strict]

variable [Drum]
omit [Device] [Drum] in
public lemma slide (ok : Scale.Ok) (hk : Freq (sp k) r) (gt : Ev (b0 < r))
    {l : Hy (V 4)} (near : ‖l - k‖ ≲[sub] hh ^ (-b0)) :
    Freq (sp l) r :=
  hk.perturb_of_bound ok (by upar) gt
    (.trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_sp_le (l-k)))) near)

omit [Scale] in
public lemma wave_sub [UIdx] (n f g : Fld) (y : V 4)
    (cf : ContDiffAt ℝ 2 f y) (cg : ContDiffAt ℝ 2 g y) :
    lWave n (f - g) y = (lWave n f - lWave n g) y := by
  unfold lWave
  rw [(j2_sub_germ cf cg).eq_of_nhds]
  exact map_sub (LC.residL _ _ (lc n y)) _ _

private lemma compare [Handler]
    {a : Hy ℝ} {n : Hy Fld} (hn : ValidN n) (hx : InCh x) (hk : Freq k r) (gt : Ev (b0 < r))
    (jf : ∀ y : Hy (V 4), Mic 0 x y → Jet 2 0 (-2) f y)
    (jg : ∀ y : Hy (V 4), Mic 0 x y → Jet 2 0 (-2) g y)
    (sa : Std YY a)
    (e : ∀ l : Hy (V 4), ‖l - k‖ ≲[sub] hh ^ (-b0) → Freq l r → Pays (f - g) x l (a + 1 + 2*r)) :
    Pays (lWave n f - lWave n g) x k a := by
  have := hx.ok.fact
  have p := Handler.pays_lWave hn hx hk gt (.const _) (fun y m => (jf y m).sub (jg y m))
    (a := a + 1 + 2*r) (by ustd [sa,hk.std]) (fun l h => e l h
      (hk.perturb_of_bound hx.ok (by upar) gt h))
  simp only [add_sub_cancel_right] at p
  refine p.congr fun y m => ?_
  filter_upwards [(jf y m).cd,(jg y m).cd] with _ f g
  exact wave_sub _ _ _ _ f g

public section

/-- The local replay objectives except for overlap matching. -/
structure Echo (n f g : Hy Fld) (x : Hy (V 4)) : Prop where
  jets : ∀ y : Hy (V 4), Mic 0 x y → Jet 2 0 1 f y
  high {k : Hy (V 4)} {r a : Hy ℝ} :
    Freq (sp k) r → Ev (1 ≤ r) → Pays f x k a
  solves {k : Hy (V 4)} {r : Hy ℝ} :
    Freq k r → Freq (sp k) r → Ev (3*b ≤ r) →
    Pays (lWave n f - g) x k (r*S + 1.80*A)

section
variable [Servo] [Playback] [RedRead] [Low.Program] [Pulse]

/-- Local packet sum before frequency splicing. -/
structure Raw (R f : Hy Fld) (x : Hy (V 4)) : Prop extends
    Echo (softN R) f (launch (softN R)) x where
  overlap {k : Hy (V 4)} {r : Hy ℝ} :
    Freq k r → Freq (sp k) r → Ev (r = 3*b) →
    Pays (f - Bsoft R) x k (r*S + 1.84*A)

lemma splice [DeviceOK] [CbLow] [Soft] [Sent] [FocusTheory] [Handler]
    (ok : Scale.Ok)
    {R : Hy Fld} (hR : Force A R)
    (hf : ∀ x : Hy (V 4), InCh x → NearTime c (x 0) → Raw R f x) :
    ∃ B : Hy Fld, Comparison c R B := by
  have jf : WindowJet c 2 0 1 f := fun x hx hc => (hf x hx hc).jets x (.refl _)
  obtain ⟨g,hg,e⟩ := extend ok jf
  have soft := Soft.law hR
  let d : Hy ℝ := 3*b
  have sd : Std YY d := by upar
  have pd : Ev (0 < d) := by upar
  have s : Ch 1 0 (Bsoft R) := soft.bound.mono_p (by upar)
  let P : Hy Fld := low 1 g
  have cp : Ch 1 0 P := ch_low (.const _) (.of_forall zero_lt_one)
    (fun _ _ => hg.c.mono (fun c => c.continuousAt))
    (fun _ _ => by
      simp only [Real.rpow_zero]
      exact .of_le (.of_forall (norm_nonneg _)) (hg.v.mono (fun h => h _)))
  let u : Hy Fld := P - Bsoft R
  have cu : Ch 1 0 u := cp.sub s
  let B : Hy Fld := P - low d u
  have cl := cu.low sd pd
  have cb : Ch 1 0 B := cp.sub (cl.mono_p (by upar))
  have lo {x k : Hy (V 4)} {r a : Hy ℝ} (hx : InCh x) (hk : Freq k r) (lt : Ev (r < d)) :
      Pays (B - Bsoft R) x k a := by
    have h : Pays (low d u - u) x k a := pays_low_residual sd pd hx
      (cu.mic_mod hx (.const _)) hk fun ge => by
        obtain ⟨_,f,g⟩ := (lt.and ge).exists
        exact (f.not_ge g).elim
    exact h.neg.congr_ev (.of_forall (by intro; dsimp only [B,u]; abel))
  refine ⟨B,cb,fun hx _ hk hr => lo hx hk (by upar [hr]),?_⟩
  intro x k r hx hc hk ge test
  let a : Hy ℝ := r*S + 1.80*A
  have sa : Std YY a := by
    have ss : Std YY S := by upar
    have sA : Std YY A := by upar
    exact (hk.std.map₂ ss (· * ↑·)).map₂ sA (· + 1.80 * ↑·)
  have jets {v : Hy Fld} (h : Ch 1 0 v) : DiskJet 2 0 (-2) v :=
    (h.disk_jet (.const _)).mono_top (by upar)
  have gt : Ev (b0 < r) := by upar [ge]
  by_cases lt : Ev (r < d)
  · have wave := compare soft.valid hx hk gt ((jets cb).mic hx) ((jets s).mic hx) sa
      (fun _ _ hl => lo hx hl lt)
    have n : DiskJet kReader 0 0 (softN R) :=
      (soft.valid.2.of_le (by upar)).mono_cost (by upar)
    have send (y : Hy (V 4)) (m : Mic 0 x y) := Sent.sends n (hx.mic m)
    refine Pays.sub (wave.trans ((soft.wave_pays hx hk (by upar [ge,lt])).mono (by upar)))
      (Pays.of_value ok sa (fun y m => (send y m).continuous)
        (fun y m => (send y m).value.trans (ok.rpow_le (by upar [lt]))))
  have dr : Ev (d ≤ r) := (ev_not.mpr lt).mono le_of_not_gt
  have high : Freq (sp k) r := test.resolve_left (fun l => by
    have : Ev (r < r) := by upar [l,dr]
    obtain ⟨_,v⟩ := this.exists
    exact v.false)
  have jf' : WindowJet c 2 0 (-2) f := jf.mono_cost (by upar)
  have wave : Pays (lWave (softN R) B - lWave (softN R) f) x k a := by
    refine compare soft.valid hx hk gt ((jets cb).mic hx) (jf'.mic hx hc) sa ?_
    intro l near hl
    have sp' := slide ok high gt near
    have gm : MicMod 0 g x :=
      ⟨fun _ _ => hg.c.mono (fun c => c.continuousAt),
        fun _ _ => .of_le (.of_forall (norm_nonneg _)) (hg.v.mono (fun v => v _))⟩
    have eg (y : Hy (V 4)) (m : Mic 0 x y) :=
      e y (hx.mic m) (hc.trans (.of_mic ok m.time))
    have pf : Pays (P - f) x l (a+1+2*r) :=
      (pays_low_residual (.const _) (.of_forall zero_lt_one) hx gm hl (fun ge =>
        ((hf x hx hc).high sp' ge).congr fun y m => (eg y m).mono Eq.symm)).congr
        fun y m => (eg y m).mono fun h => congrArg (_ - ·) h
    have pu : Pays (low d u) x l (a+1+2*r) := by
      by_cases eq : Ev (r = d)
      · have pu : Pays u x l (a+1+2*r) :=
          pf.trans (((hf x hx hc).overlap hl sp' eq).mono (by upar [eq]))
        exact pu.low sd pd hx (cu.mic_mod hx (.const _))
      · exact .of_high ok sd (by upar) (cl.mic_typed hx (.const _)) hl
          ((dr.and (ev_not.mpr eq)).mono fun h => h.1.lt_of_ne (Ne.symm h.2))
    exact (pf.sub pu).congr_ev (.of_forall (by intro; dsimp only [B]; abel))
  have pR : Pays R x k a :=
    .of_high ok (by upar) (by upar) (hR.1.mic_typed hx (by upar)) hk (by upar [dr])
  exact ((wave.trans ((hf x hx hc).solves hk high dr)).sub pR).congr_ev
    (.of_forall (by intro; abel))

end

omit [Scale] in
lemma wave_sum [UIdx] (n : Fld) (y : V 4) {I : Type} (s : Finset I) (f : I → Fld)
    (h : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) y) :
    lWave n (∑ i ∈ s, f i) y = ∑ i ∈ s, lWave n (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using wave_sub n 0 0 y contDiffAt_const contDiffAt_const
  | insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih h.2]
    have c : ContDiffAt ℝ 2 (∑ j ∈ s, f j) y := by
      rw [show ∑ j ∈ s, f j = fun y => ∑ j ∈ s, f j y from funext (fun _ => Finset.sum_apply ..)]
      exact ContDiffAt.sum h.2
    rw [← sub_eq_iff_eq_add]
    simpa using (wave_sub n (f i + _) _ y (h.1.add c) c).symm

variable {n : Hy Fld}

lemma Echo.sum (ok : Scale.Ok) {I : Type} [Nonempty I] {s : Hy (Finset I)}
    (hs : ↑s.card ≲[sub] 1) (f g : Hy (I → Fld))
    (h : ∀ i : Hy I, Ev (i ∈ s) → Echo n (f i) (g i) x) :
    Echo n (fun y => ∑ i ∈ s, f i y) (fun y => ∑ i ∈ s, g i y) x where
  jets y m := by
    have := ok.fact
    simpa using Jet.sum (f := f) (fun i hi => (h i hi).jets y m) (b := 0) (by simpa)
  high hk r := Pays.sum ok hs fun i hi => (h i hi).high hk r
  solves hk sp r := by
    refine (Pays.sum ok hs (v := fun i => lWave n (f i) - g i)
      fun i hi => (h i hi).solves hk sp r).congr fun y m => ?_
    have c : Ev (∀ i ∈ s, ContDiffAt ℝ 2 (f i) y) :=
      ev_forall.mpr fun i => ev_imp.mpr fun hi => ((h i hi).jets y m).cd
    filter_upwards [c] with _ c
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, ← wave_sum _ _ _ _ c]
    rw [show ∑ j ∈ s, f j = fun y => ∑ j ∈ s, f j y from funext (fun _ => Finset.sum_apply ..)]

lemma Echo.congr {g' : Hy Fld} (h : Echo n f g x)
    (e : ∀ y : Hy (V 4), Mic 0 x y → Ev (g y = g' y)) :
    Echo n f g' x :=
  ⟨h.jets,h.high,fun hk sp r => (h.solves hk sp r).congr fun y m =>
    (e y m).mono (congrArg (lWave n f y - ·))⟩

omit [Device] [Drum] in
lemma Stripe.absent [FocusTheory] (ok : Scale.Ok) {q a d : Hy ℝ}
    (sq : Std YY q) (nn : Ev (0 ≤ q)) (sa : Std YY a)
    (h : ∀ y : Hy (V 4), Mic 0 x y → Stripe f y q a)
    (hk : Freq (sp k) r) (lt : Ev (q < r)) :
    Pays f x k d := by
  intro _ sd hit
  filter_upwards [lt,Stripe.freq ok sq nn sa h hk sd hit] with _ lt le using (lt.not_ge le).elim

/-- Page bill at an individual effective pitch. -/
structure Resonant (n f g : Hy Fld) (x : Hy (V 4)) (q : Hy ℝ) : Prop where
  jet : Jet 2 0 1 f x
  page : Stripe f x q 0
  sent : Stripe g x q 0
  error : Ev (3*b ≤ q) →
    ‖lWave n f x - g x‖ ≲[sub] hh ^ (q*S + 1.80*A)

lemma wave_cont [DeviceOK] [DrumOK] [CbLow] (hn : ValidN n) (hx : InCh x)
    (j : Jet 2 0 1 f x) :
    Ev (ContinuousAt (lWave n f) x) := by
  have := hx.ok.fact
  filter_upwards [hn.ch_lc.1, (j.j2_zero (k := 0)).cd] with _ lc jf
  exact ((LC.residL EAlg.SymIx ℝ).continuous.continuousAt.comp lc.continuous.continuousAt).clm_apply
    jf.continuousAt

lemma Echo.of_resonant [DeviceOK] [DrumOK] [CbLow] [FocusTheory] [Handler]
    (hn : ValidN n) (hx : InCh x) {q : Hy ℝ} (sq : Std YY q) (bq : Ev (0 ≤ q ∧ q < 1))
    (h : ∀ y : Hy (V 4), Mic 0 x y → Resonant n f g y q) :
    Echo n f g x where
  jets y m := (h y m).jet
  high hk ge := Stripe.absent hx.ok sq (by upar [bq]) (.const _)
    (fun y m => (h y m).page) hk (by upar [ge,bq])
  solves {k r} hk sp ge := by
    have sa : Std YY (r*S + 1.80*A) :=
      (hk.std.map₂ (show Std YY S by upar) (· * ↑·)).map₂ (show Std YY A by upar) (· + 1.80 * ↑·)
    by_cases le : Ev (r ≤ q)
    · refine Pays.of_value hx.ok sa
        (fun y m => ((wave_cont hn (hx.mic m) (h y m).jet).and
          (h y m).sent.cont).mono (fun c => c.1.sub c.2)) ?_
      exact fun y m => ((h y m).error (by upar [ge,le])).trans (hx.ok.rpow_le (by upar [le]))
    · have lt := (ev_not.mpr le).mono lt_of_not_ge
      refine Pays.sub ?_ (Stripe.absent hx.ok sq (by upar [bq]) (.const _)
        (fun y m => (h y m).sent) sp lt)
      have gt : Ev (b0 < r) := by upar [ge]
      have sa' := sa.map₂ hk.std fun a r => a + 1 + 2*r
      have p := Handler.pays_lWave hn hx hk gt (.const _) (fun y m => (h y m).jet) sa'
        (fun _ near => Stripe.absent hx.ok sq (by upar [bq]) (.const _)
          (fun y m => (h y m).page) (slide hx.ok sp gt near) lt)
      simpa only [add_sub_cancel_right] using p

lemma Resonant.silent [Fact Scale.Ok] {q : Hy ℝ}
    (hf : Ev (f =ᶠ[𝓝 x] 0)) (hg : Ev (g =ᶠ[𝓝 x] 0)) :
    Resonant n f g x q where
  jet := Jet.zero.congr hf
  page := Stripe.hush hf
  sent := Stripe.hush hg
  error _ := .trans (.of_ev_eq (by
    filter_upwards [hf,hg] with _ f g
    unfold lWave
    rw [j2_congr f, g.eq_of_nhds]
    have : lWave n 0 x = 0 := by simpa using wave_sub n 0 0 x contDiffAt_const contDiffAt_const
    change ‖lWave n 0 x - 0‖ = _
    rw [this, sub_zero,norm_zero])) .zero

omit [Device] [Drum] in
lemma Stripe.mono_cost [Fact Scale.Ok] {q a d : Hy ℝ}
    (h : Stripe f x q a) (e : Ev (d ≤ a)) : Stripe f x q d :=
  ⟨h.cont,h.space.mono_cost e⟩

end
end

section

open Ultra Param Cal Low SmoothBranching.Frame Ultra.Frame Weyl
open Filter Topology
open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

public section
open SmoothBranching.Extensions
/-! ### Reading a snapshot -/

variable [Scale]

lemma Tag.promote {M N : Type} [Fintype M] [Fintype N]
    {d : Length} {a : Hy ℝ} {X : Hy (WOp M N)} (h : Tag d a X) :
    Tag uncut a X := ⟨h.shallow,h.cost⟩

variable [Device] [Playback]

lemma Band.tag_cam [RatesOk]
    {d : Length} {s : Hy Plate} {T t q a r : Hy ℝ} {W : Hy Shell}
    (bq : Band s T t q) (h : Tag d a W) (on : Ev (W.On (high s r))) :
    Tag d (a + q*r) (cam s (T-t) W) := by
  have := bq.ok.fact
  exact h.moveIn (SpotPrice.gain bq.ok (RatesOk.valid bq.alive) bq.amp bq.nn on)

omit [Device] [Scale] in
lemma high_mono {M N : Type} {W : Hy (WOp M N)} {s : Hy Plate} {a b : Hy ℝ}
    (h : Ev (W.On (high s a))) (e : Ev (b ≤ a)) :
    Ev (W.On (high s b)) :=
  (h.and e).mono fun ⟨h,e⟩ => h.mono (fun _ w => e.trans w)

omit [Device] [Scale] in
lemma high_patch {M N : Type} {W U : Hy (WOp M N)} {s : Hy Plate} {a : Hy ℝ}
    (h : Ev ((W-U).On (high s a))) (g : Ev (U.On (high s a))) :
    Ev (W.On (high s a)) := by
  filter_upwards [h,g] with _ h g
  simpa using h.add g

variable [Motor]

omit [Device] in
lemma Calibrated.on {s : Hy Plate} (h : Calibrated s) (t : Hy ℝ) :
    Ev ((Motor.center s t).On (high s 0)) :=
  high_patch (high_mono (h.center_high.mono fun e => e t) (by upar))
    (.of_forall (WOp.on_single (by simp [high])))

omit [Device] in
lemma Calibrated.tag {s : Hy Plate} (h : Calibrated s) (t : Hy ℝ) :
    Tag brief 0 (Motor.center s t) :=
  ⟨(show Std brief.1 ellDepth from by upar).of_le (h.center_depth.mono fun e => e t),
    (h.center_jet t).val⟩

variable [RedRead]
variable {s : Hy Plate} {bk : Hy Book} {C D : Hy (ℝ → Shell)}
    {shade : Hy (V 4 → ℝ)} {x : Hy (V 4)} {p : Hy ℤ}

section
omit [Motor]

/-- No bound on flight is needed for angular localization. -/
lemma overlay_ann [FilmOk] (hs : AlivePlate s)
    (nz : Ev (overlay s bk C D shade p x ≠ 0)) :
    ‖angt (finger s (cal.time p) x)‖ ≐[sub] 1 := by
  let y : Hy (V 3) := finger s (cal.time p) x
  have e : Ev (∃ t : ℝ, putV y t ∈ tsupport (vertHat (film s))) := by
    filter_upwards [nz,(FilmOk.good hs).mom] with _ nz hm
    by_contra! h
    have a (W : Shell) : W.act (film s) y = 0 := by
      have hv (t : ℝ) : vertHat (W.act (film s)) (putV y t) = 0 :=
        by_contra fun g => h t (W.tsupport_vertHat_act (hm _) (subset_tsupport _ g))
      funext j
      simp only [Pi.zero_apply]
      apply Complex.ofReal_injective
      rw [vertInversion]
      simp [hv]
    apply nz
    dsimp only [y] at a
    simp [overlay, packet_open, body, a]
  obtain ⟨t,g⟩ := ev_exists.mp e
  have e [UIdx] : angt (putV y t) = angt y := funext fun i => putV_ne _ _ i.succ_ne_zero
  simpa only [e] using ((FilmOk.good hs).band' _ g).2

omit [Device] [Playback] [Scale] [RedRead] in
lemma angt_le (y : V 3) : ‖angt y‖ ≤ ‖y‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg y)).mpr fun i => norm_le_pi_norm y i.succ

omit [RedRead] in
lemma ang_station [RatesOk] (hs : AlivePlate s) {Δ : Hy ℝ}
    {y : Hy (V 3)} (hy : ‖angt y‖ ≲[sub] 1)
    (h : 1 ≲[sub] ‖angt ((rates s).dil Δ * y)‖) :
    1 ≲[sub] lam s Δ := by
  by_cases e : Ev (1 ≤ lam s Δ)
  · exact .of_le (.of_forall zero_le_one) e
  let w : Hy ℝ := 0.999 * α
  have lp : Ev (0 < lam s Δ) := .of_forall (Real.exp_pos _)
  have g : 1 ≲[sub] lam s Δ ^ w := by
    refine h.trans (.trans (.of_le (.of_forall (norm_nonneg _))
      (y := lam s Δ ^ w * ‖angt y‖) ?_) (.mul_right .rfl hy))
    filter_upwards [lp, ev_not.mpr e, RatesOk.valid hs] with _ lp lt v
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    change ‖(rates s).dil Δ i.succ * angt y i‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg ((rates s).dil_pos ..).le]
    refine mul_le_mul ?_ (norm_le_pi_norm _ i) (norm_nonneg _) (by positivity)
    have gw : w ≤ (rates s).weight i.succ := (v.α_lower' 0).le.trans (v.weight_min _)
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_ge lp (lt_of_not_ge lt).le gw)
    rw [lam, ← Real.exp_mul, mul_assoc, v.κ_mul_weight]
    exact le_rfl
  have wp : Ev (0 < w) := by upar
  have t := g.rpow sub_powers ((show Std YY w by upar).map Inv.inv)
    (wp.mono (fun w => (inv_pos.mpr w).le))
    (lp.mono (fun p => (Real.rpow_pos_of_pos p _).le))
  simp only [Real.one_rpow] at t
  refine t.trans (.of_ev_eq ?_)
  filter_upwards [wp,lp] with _ wp lp
  rw [← Real.rpow_mul lp.le, mul_inv_cancel₀ wp.ne', Real.rpow_one]

end

section
omit [Playback] [Motor] [RedRead]
variable [DeviceOK]

private lemma cover (ok : Scale.Ok) (U : Hy (ℤ → Prop))
    (h : ∀ p r : Hy ℤ, Ev (U p) → Ev (U r) →
      cal.time p - cal.time r ≲[Budget.level YY] L^3) :
    ∃ F : Hy (Finset ℤ), ↑F.card ≲[sub] 1 ∧ Ev (∀ p, U p → p ∈ F) := by
  by_cases e : Ev (∃ r, U r)
  swap
  · refine ⟨∅, by simp; exact .zero, (ev_not.mpr e).mono ?_⟩
    exact fun e _ h => (e ⟨_,h⟩).elim
  obtain ⟨r,hr⟩ := ev_exists.mp e
  let N : Hy ℤ := ⌈L^4⌉
  refine ⟨Finset.Icc (r-N) (r+N),?_,ev_forall.mpr (fun p => ev_imp.mpr (fun hp => ?_))⟩
  · have v : Ev ((↑(Finset.Icc (r-N) (r+N)).card : ℝ) ≤ 2*(L^4+1)+1) := by
      refine .of_forall ?_
      intro
      have m : 0 ≤ N := Int.ceil_nonneg (by positivity)
      rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
      push_cast
      linarith [show (N : ℝ) < L^4 + 1 from Int.ceil_lt_add_one _]
    refine .trans (.of_le (.of_forall (Nat.cast_nonneg _)) v) ?_
    ugrow [ok.L_sub]
  · have v := h p r hp hr
    simp only [Calendar.time, ← sub_mul] at v
    have e : Ev ((cal.P) * cal.P⁻¹ = 1) := .of_forall (mul_inv_cancel₀ cal.P_pos.ne')
    have bnd : Ev (|(p : ℝ) - r| ≤ L^4) := by
      ugrow [v,e,ok.L_pos,ok.one_strict_L,(std_cal_P.map (fun p => p⁻¹)).level_bound]
    filter_upwards [bnd] with _ b
    have : |p-r| ≤ N := by exact_mod_cast b.trans (Int.le_ceil _)
    rw [abs_le] at this
    exact Finset.mem_Icc.mpr (by omega)

omit [DeviceOK] in
private lemma cost_of_force {c : Hy ℝ} (g : BookOk c bk)
    (h : Ev (p ∈ bk.forces)) :
    cal.time p - c ≲[Budget.level YY] L^3 :=
  .of_abs_le ((g.near p (h.mono Or.inr)).mono fun e => e.trans (le_abs_self _))

lemma forces_card {c : Hy ℝ} (g : BookOk c bk) (ok : Scale.Ok) :
    ↑bk.forces.card ≲[sub] 1 := by
  obtain ⟨F,e,j⟩ := cover ok (· ∈ bk.forces) (fun p r hp hr => by
    simpa using (cost_of_force g hp).sub (cost_of_force g hr))
  exact .trans (.of_le (.of_forall (Nat.cast_nonneg _))
    (j.mono fun v => Nat.cast_le.mpr (Finset.card_le_card (fun _ => v _)))) e

lemma force_alive {c : Hy ℝ} (g : BookOk c bk) (hc : Alive c)
    (h : Ev (p ∈ bk.forces)) :
    AliveCycle p := by
  have m : AliveCycle (cal.cycle (cal.time p)) :=
    (hc.shift (t' := cal.time p) (by
      ugrow [cost_of_force g h, hc.ok.L_sub, level_le_sub, sub_le_powb])).year
  simpa only [Calendar.cycle_time] using m

end

section
omit [Motor]

lemma overlay_few [DeviceOK] [FilmOk] [RatesOk] [FlightOk] (hs : AlivePlate s) :
    ∃ F : Hy (Finset ℤ), ↑F.card ≲[sub] 1 ∧
      Ev (∀ p, overlay s bk C D shade p x ≠ 0 → p ∈ F) := by
  have bound (p r : Hy ℤ)
      (hp : Ev (overlay s bk C D shade p x ≠ 0))
      (hr : Ev (overlay s bk C D shade r x ≠ 0)) :
      1 ≲[sub] lam s (cal.time p - cal.time r) := by
    refine ang_station hs (overlay_ann hs hr).1 ?_
    simpa only [finger, ← mul_assoc, ← Rates.dil_add, sub_add_sub_cancel]
      using (overlay_ann hs hp).2
  refine cover hs.ok _ fun p r hp hr => ?_
  have e : Ev (lam s (cal.time p - cal.time r) * lam s (cal.time r - cal.time p) = 1) :=
    .of_forall (by intro; simp only [lam, ← Real.exp_add, ← add_mul]; simp)
  have t : NearTime (cal.time r) (cal.time p) := by
    apply (FlightOk.at_plate hs).to_near
    change lam s _ ≐[powb] 1
    ugrow [bound p r hp hr, bound r p hr hp, e, sub_le_powb]
  exact Budget.Bound.trans t (by ugrow [hs.ok.one_strict_L])

lemma overlay_zero [RedOK] [FilmOk] [RatesOk]
    (hs : AlivePlate s) (hx : InCh x)
    (lo : lam s (cal.time p - x 0) ≺[sub] 1) :
    Ev (overlay s bk C D shade p x = 0) := by
  by_contra hz
  exact lo (ang_station hs (.trans
    (.of_le (.of_forall (norm_nonneg _)) (.of_forall (angt_le _)))
    ((feet_lim hs (space_lim hx)).mono level_le_sub))
    (overlay_ann hs (ev_not.mpr hz)).2)

end

@[expose, upar_def] def seam : Hy ℝ := 3*b*S + 1.85*A

omit [Motor] [RedRead] in
lemma hot_exp [RatesOk] (hs : AlivePlate s) {Δ : Hy ℝ} {W : Hy Shell}
    (hot : Ev (hh ^ (-(4*b)) ≤ lam s Δ))
    (h : Tag uncut 0 W) (on : Ev (W.On (high s (-1)))) :
    Tag uncut seam (vol s Δ • cam s Δ W) := by
  have hl : Ev (hh ≤ 1) := by ugrow [hs.ok.strict]
  have one : Ev (1 ≤ lam s Δ) := by
    filter_upwards [hot, hs.ok.pos, hl] with _ hot hp hl
    exact (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hp hl
      (by unfold b; norm_num)).trans hot
  have e : Ev (‖cam s Δ W‖ ≤ 2 * (lam s Δ * ‖W‖)) := by
    filter_upwards [one, on, RatesOk.valid hs] with _ one on v
    apply Rates.norm_moveIn_le
    intro z
    have pos : 0 ≤ lam s Δ := (Real.exp_pos _).le
    by_cases hz : W.coeff z = 0
    · rw [hz, norm_zero, mul_zero]
      positivity
    · have gain : -1 ≤ z.gain (rates s).weight := on z hz
      refine mul_le_mul ?_ (W.norm_coeff_le z) (norm_nonneg _) pos
      have a : 0 ≤ Δ * (rates s).κ := Real.one_le_exp_iff.mp one
      rw [v.moveFactor_eq, lam, Real.exp_le_exp, neg_mul]
      linarith only [mul_le_mul_of_nonneg_left gain a]
  have m : Ev (0 ≥ -(rates s).m + 1 ∧ seam ≤ -(4*b)*(-(rates s).m + 1)) := by
    upar [m_range hs]
  have v : Ev (0 < vol s Δ ∧ vol s Δ * lam s Δ ≤ hh ^ seam) := by
    filter_upwards [hot, hs.ok.pos, hl, m] with _ hot hp hl m
    have pos : 0 < lam s Δ := Real.exp_pos _
    refine ⟨Real.rpow_pos_of_pos pos _,?_⟩
    rw [vol, ← Real.rpow_add_one pos.ne']
    refine (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hp _) hot m.1).trans ?_
    rw [← Real.rpow_mul hp.le]
    exact Real.rpow_le_rpow_of_exponent_ge hp hl m.2
  have d : Std YY (cam s Δ W).depth := by simpa only [cam,Rates.depth_moveIn] using h.shallow
  refine ⟨d.of_le (.of_forall (WOp.depth_smul ..)),?_⟩
  simp only [norm_smul,Real.norm_eq_abs]
  have c := h.cost
  simp only [Real.rpow_zero] at c
  ugrow [v,e,c,one]

structure Snap (s : Hy Plate) (bk : Hy Book) (v : Hy Low.Pair) (u Y : Hy Fld)
    (C D : Hy (ℝ → Shell)) (shade : Hy (V 4 → ℝ)) (x : Hy (V 4)) : Prop
    extends Realization s bk v u Y C D shade x where
  hs : AlivePlate s
  hx : InCh x
  cali : Calibrated s
  correction : PairRead (x 0) (A - 100) v
  on : Ev ((v.2 (x 0)).On (high s (-1)))
  pages (p : Hy ℤ) : Tag brief (A - 90) (bk.pages p)

variable {v : Hy Low.Pair} {u Y : Hy Fld}

namespace Snap

variable (h : Snap s bk v u Y C D shade x)
include h

lemma tagC : Tag uncut 0 (C (x 0)) :=
  ⟨(show Std YY photoDepth from by upar).of_le (h.depth.mono And.left),
    by simpa only [Real.rpow_zero] using h.costC⟩

lemma tagD : Tag uncut 0 (D (x 0)) :=
  ⟨(show Std YY photoDepth from by upar).of_le (h.depth.mono And.right),
    by simpa only [Real.rpow_zero] using h.costD⟩

lemma onC : Ev ((C (x 0)).On (high s (-1))) :=
  high_patch (high_mono h.highC (by upar))
    (high_mono (h.cali.on _) (by upar))

lemma onD : Ev ((D (x 0)).On (high s (-1))) :=
  high_patch (high_mono h.highD (by upar)) h.on

lemma page0 (p : Hy ℤ) : Tag uncut 0 (bk.pages p) :=
  letI := h.hs.ok.fact; (h.pages p).promote.mono (by upar)

lemma shadeval : |shade x| ≲[sub] 1 := by
  simpa only [tx_sp,Real.norm_eq_abs,Real.rpow_zero] using h.shade_sp.val

variable [FilmOk]

lemma single_body (p : Hy ℤ) {P : Hy (ℝ → Shell)}
    (hot : Tag uncut seam (vol s (cal.time p - x 0) • P (x 0))) :
    ‖body s (cal.time p) P (film s) x‖ ≲[sub] hh ^ seam := by
  simpa only [WOp.act_smul, LinearMap.smul_apply, smul_apply,add_zero]
    using! ((FilmOk.good h.hs).fine.act h.hs.ok hot.shallow hot.cost).value
      (finger s (cal.time p) x)

variable [RatesOk] [RedOK]

lemma hot (hot : Ev (hh ^ (-(4*b)) ≤ lam s (cal.time p - x 0))) :
    ‖overlay s bk C D shade p x‖ ≲[sub] hh ^ seam := by
  have := h.hs.ok.fact
  have a := hot_exp h.hs hot h.tagC h.onC
  have d := hot_exp h.hs hot h.tagD h.onD
  have cut := (aperture_jet h.hs (space_lim h.hx)).val
  simp only [Real.rpow_zero] at cut
  simp only [overlay, packet_open]
  refine .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_add_le ..))) ?_
  simp only [norm_smul, Real.norm_eq_abs] at cut ⊢
  refine Budget.Bound.add (cut.mul_left (h.single_body p ?_))
    (h.shadeval.mul_left (h.single_body p a))
  simp only [cam,map_add,smul_add,← WOp.smul_mul]
  exact (a.add d).add ((a.mul (h.page0 p)).mono (by upar))

variable {q : Hy ℝ}

omit [FilmOk] [RedOK] in
lemma camC (bq : Band s (cal.time p) (x 0) q) :
    Tag uncut (-1) (cam s (cal.time p - x 0) (C (x 0))) :=
  letI := h.hs.ok.fact
  (bq.tag_cam h.tagC h.onC).mono (by upar [bq.le])

lemma stripe (bq : Band s (cal.time p) (x 0) q) :
    Typed q (-13) (fun z => overlay s bk C D shade p (tx (x 0) z)) (sp x) := by
  have := h.hs.ok.fact
  have hx := space_lim h.hx
  have a := h.camC bq
  have d := (bq.tag_cam h.tagD h.onD).mono (b := -1) (by upar [bq.le])
  have t : Tag uncut (-1) (cam s (cal.time p - x 0) (C (x 0) + D (x 0)) +
      cam s (cal.time p - x 0) (C (x 0)) * bk.pages p) := by
    simp only [cam,map_add]
    exact (a.add d).add ((a.mul (h.page0 p)).mono (by upar))
  have fine := (FilmOk.good h.hs).fine
  simp only [overlay]
  refine Typed.add ?_ ?_
  · refine Typed.mono_cost (bq.packet_sp (b := -1) hx ?_ ?_ fine) ?_
    · exact t.shallow
    · exact t.cost
    · upar [bq.nn]
  · refine Typed.mono_cost ((h.shade_sp.mono_p bq.nn).smul (bq.body_sp (b := -1) hx ?_ ?_ fine)) ?_
    · exact a.shallow
    · exact a.cost
    · upar [bq.nn]

omit [RatesOk] [RedOK] [FilmOk] in
lemma tag_ell : Tag uncut (A-100) (v.2 (x 0)) :=
  ⟨(show Std YY ellDepth from by upar).of_le h.correction.2.2,h.correction.2.1.val⟩

omit [RedOK] [FilmOk] in
lemma err_slot (bq : Band s (cal.time p) (x 0) q) (ge : Ev (3*b ≤ q)) :
    let Δ : Hy ℝ := cal.time p - x 0
    Tag uncut (1.9 * (A : ℝ))
      ((cam s Δ (C (x 0) + D (x 0)) + cam s Δ (C (x 0)) * bk.pages p) -
        (head s (cal.time p) v (x 0) + head s (cal.time p) v (x 0) * bk.pages p)) := by
  have := h.hs.ok.fact
  intro Δ
  have ec := bq.tag_cam (h.tagC.sub (h.cali.tag _).promote) h.highC
  have ed := bq.tag_cam (h.tagD.sub (h.tag_ell.mono (by upar))) h.highD
  have z := (h.pages p).promote
  refine Tag.congr (((ec.add ed).mono (by upar [ge])).add
    (((ec.mul z).mono (by upar [ge])).sub
      (((bq.tag_cam h.tag_ell h.on).mul z).mono (by upar [bq.le])))) (.of_forall ?_)
  intro
  simp only [head,Δ,cam,map_add,map_sub,WOp.add_mul,WOp.sub_mul]
  abel

lemma pay (bq : Band s (cal.time p) (x 0) q) (sq : Std YY q) (ge : Ev (3*b ≤ q)) :
    ‖overlay s bk C D shade p x -
      lamp s (cal.time p) (film s) x
        (head s (cal.time p) v (x 0) + head s (cal.time p) v (x 0) * bk.pages p)‖ ≲[sub] hh ^ seam := by
  simp only [overlay,packet_eq]
  have := h.hs.ok.fact
  have fine := (FilmOk.good h.hs).fine
  simp only [add_sub_right_comm _ (_ • _), ← map_sub]
  refine .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_add_le ..)))
    (Budget.Bound.add ?_ ?_)
  · have g := h.err_slot bq ge
    exact (bq.lamp_val (space_lim h.hx) g.shallow g.cost fine).trans
      (scaleOk.rpow_le (by upar [ge]))
  · by_cases m : Mic 0 0 (feet s x)
    · exact .trans (.of_ev_eq ((h.shade_vanish m).mono fun e => by
        rw [e,zero_smul,norm_zero])) .zero
    simp only [norm_smul, Real.norm_eq_abs]
    refine h.shadeval.mul_left (scaleOk.negl_iff.mp ?_ _ (by upar))
    by_contra e
    have pin := bq.body_pin (P := fun t => cam s (cal.time p-t) (C t)) sq
      (h.camC bq).shallow (h.camC bq).cost fine (.const _) (.const _) e
    have : Mic ρ 0 (feet s x) := .of_pos (by upar) (by upar) (by
      simpa only [sub_zero] using pin.trans (scaleOk.rpow_le (show Ev (ρ ≤ _) by upar [ge])))
    exact m (this.mono (by upar))

omit [FilmOk] [RatesOk] in
lemma cont (p : Hy ℤ) :
    Ev (ContinuousAt (fun z => overlay s bk C D shade p (tx (x 0) z)) (sp x)) := by
  have := h.hs.ok.fact
  have a := feet_sp h.hs (x 0) (space_lim h.hx)
  have b := aperture_sp h.hs (x 0) (space_lim h.hx)
  filter_upwards [(a.jet (.const 0)).cd,(b.jet (.const 0)).cd,(h.shade_sp.jet (.const 0)).cd]
    with _ a b c
  have cb (W : ℝ → Shell) : ContinuousAt
      (fun z => body s (cal.time p) W (film s) (tx (x 0) z)) (sp x) := by
    have loc : ContinuousAt (fun z => finger s (cal.time p) (tx (x 0) z)) (sp x) :=
      continuousAt_const.mul a.continuousAt
    exact (continuousAt_const (y := vol s (cal.time p - x 0))).smul
      (((W (x 0)).act (film s)).continuous.continuousAt.comp loc)
  simp only [overlay,packet_open]
  exact (b.continuousAt.smul (cb _)).add (c.continuousAt.smul (cb _))

end Snap

/-- Value tests on a replay page, sufficient to match the ray at the
overlap. In the actual proof, in the capture band the writing is
finished, so we can use exact book and post-write equations. -/
structure Framed (s : Hy Plate) (bk : Hy Book) (v : Hy Low.Pair) (p : Hy ℤ)
    (f : Hy Fld) (x : Hy (V 4)) : Prop where
  cont : Ev (ContinuousAt f x)
  quiet : lam s (cal.time p - x 0) ≺[sub] 1 → Ev (f x = 0)
  high : Ev (hh ^ (-(4*b)) ≤ lam s (cal.time p - x 0)) → ‖f x‖ ≲[sub] hh ^ seam
  low {q : Hy ℝ} : Band s (cal.time p) (x 0) q → Std YY q → Ev (q < 3*b) →
    Stripe f x q 0
  capture {q : Hy ℝ} : Band s (cal.time p) (x 0) q → Std YY q →
    Ev (3*b ≤ q ∧ q ≤ 4*b) →
    Ev (f x = lamp s (cal.time p) (film s) x
      (head s (cal.time p) v (x 0) + head s (cal.time p) v (x 0) * bk.pages p))

omit [RedRead] [Motor] in
lemma band_of_window (hs : AlivePlate s) {T t q : Hy ℝ}
    (sq : Std YY q) (hq : Ev (q ≤ 1))
    (l : 1 ≲[sub] lam s (T-t))
    (u : lam s (T-t) ≲[sub] hh ^ (-q)) :
    ∃ r : Hy ℝ, Std YY r ∧ Band s T t r ∧ Ev (r ≤ q) := by
  obtain ⟨a,sa,g⟩ := hs.ok.exists_exponent
    ⟨moderate hs.ok u (sq.map _), l.mono sub_le_powb⟩
  have ge := (hs.ok.rpow_le_rpow sa (sq.map Neg.neg)).mp (g.2.trans u)
  have nn := (hs.ok.rpow_le_rpow (.const 0) sa).mp (by
    simpa only [Real.rpow_zero] using l.trans g.1)
  refine ⟨-a,sa.map _,⟨hs,?_, by simpa only [neg_neg]⟩,by upar [ge]⟩
  change Ev (_ ∧ _)
  upar [ge,nn,hq]

omit [Motor] [RedRead] in
private lemma regions (hs : AlivePlate s) (T t : Hy ℝ) :
    (lam s (T-t) ≺[sub] 1) ∨ Ev (hh ^ (-(4*b)) ≤ lam s (T-t)) ∨
      ∃ q : Hy ℝ, Std YY q ∧ Band s T t q ∧ Ev (q ≤ 4*b) := by
  by_cases l : 1 ≲[sub] lam s (T-t)
  · right
    by_cases h : Ev (hh ^ (-(4*b)) ≤ lam s (T-t))
    · exact .inl h
    · exact .inr (band_of_window hs (by upar) (by upar) l
        (.of_le (.of_forall (Real.exp_pos _).le) ((ev_not.mpr h).mono le_of_not_ge)))
  · left; exact l

variable [FilmOk] [RedOK] [RatesOk]

private lemma framed_pay [FocusTheory]
    {f : Hy Fld} {t : Hy ℝ} {z k : Hy (V 3)} {a r : Hy ℝ} (sa : Std YY a)
    (h : ∀ y : Hy (V 3), Mic 0 z y → Snap s bk v u Y C D shade (tx t y))
    (e : ∀ y : Hy (V 3), Mic 0 z y → Framed s bk v p f (tx t y))
    (fr : Freq k r) (eq : Ev (r = 3*b))
    (hit : FoundR 0 (fun y => f (tx t y) - overlay s bk C D shade p (tx t y)) z k a) :
    Ev (seam ≤ a) := by
  have hs := (h z (.refl _)).hs
  have pay (val : ∀ y : Hy (V 3), Mic 0 z y →
      ‖f (tx t y) - overlay s bk C D shade p (tx t y)‖ ≲[sub] hh ^ seam) :
      Ev (seam ≤ a) := by
    have c : MicCont 0 (fun y => f (tx t y) - overlay s bk C D shade p (tx t y)) z := by
      intro y m
      filter_upwards [(e y m).cont,(h y m).cont p] with _ g c
      exact (g.comp (continuous_const.tx continuous_id).continuousAt).sub c
    simpa only [mul_zero, add_zero] using hit.price hs.ok (.const _) sa (by upar) c val
  rcases regions hs (cal.time p) t with l | hot | ⟨q,sq,bq,q4⟩
  · refine pay fun y m => .trans (.of_ev_eq ?_) .zero
    filter_upwards [(e y m).quiet l, overlay_zero hs (h y m).hx (p := p) l]
      with _ g c
    rw [g,c,sub_zero,norm_zero]
  · refine pay fun y m =>
      .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_sub_le ..)))
        (((e y m).high hot).add ((h y m).hot hot))
  · by_cases ge : Ev (3*b ≤ q)
    · refine pay fun y m => .trans (.of_ev_eq ((e y m).capture bq sq (ge.and q4) |>.mono ?_))
        ((h y m).pay bq sq ge)
      intro _ e; rw [e,norm_sub_rev]
    · have := hs.ok.fact
      have typed : MicTyped 0 q (fun y => f (tx t y) - overlay s bk C D shade p (tx t y)) z :=
        ⟨-13,.const _,fun y m =>
          (((e y m).low bq sq ((ev_not.mpr ge).mono lt_of_not_ge)).space.mono_cost (by upar)).sub
            ((h y m).stripe bq)⟩
      have le := hit.freq_le_of_zero hs.ok sa sq bq.nn typed fr
      exact (ge (by upar [le,eq])).elim

private lemma leftover [DeviceOK] [FlightOk] {c : Hy ℝ}
    (h : Snap s bk v u Y C D shade x) (g : BookOk c bk) (hc : NearTime c (x 0)) :
    ‖(u x + v.1 x - Y x) - ∑ p ∈ bk.forces, overlay s bk C D shade p x‖ ≲[sub] hh ^ seam := by
  classical
  obtain ⟨F,card,few⟩ := overlay_few (bk := bk) (C := C) (D := D) (shade := shade)
    (x := x) h.hs
  have cd : ↑(F \ bk.forces).card ≲[sub] 1 :=
    .trans (.of_le (.of_forall (Nat.cast_nonneg _))
      (.of_forall (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)))) card
  have tail (p : Hy ℤ) (hp : Ev (p ∈ F \ bk.forces)) :
      ‖overlay s bk C D shade p x‖ ≲[sub] hh ^ seam := by
    rcases regions h.hs (cal.time p) (x 0) with l | hot | ⟨q,sq,bq,_⟩
    · exact .trans (.of_ev_eq ((overlay_zero h.hs h.hx l).mono fun e => by rw [e,norm_zero])) .zero
    · exact h.hot hot
    · have off : Ev (p ∉ bk.forces) := hp.mono fun e => (Finset.mem_sdiff.mp e).2
      exact (ev_not.mp off (g.full p (hc.trans (bq.near sq)))).elim
  refine .trans (.of_ev_eq ?_) (Budget.Bound.norm_sum_of_card cd
    (f := fun p => overlay s bk C D shade p x) tail)
  filter_upwards [h.eqn,few] with _ e w
  rw [e,tsum_eq_sum (s := F ∪ bk.forces) (fun p hp =>
    by_contra fun g => hp (Finset.mem_union_left _ (w p g))),
    add_sub_cancel_left, ← Finset.sum_sdiff (Finset.subset_union_right (s₁ := F) (s₂ := bk.forces)),
    add_sub_cancel_right]
  rw [show (F ∪ bk.forces) \ bk.forces = F \ bk.forces by ext; simp; tauto]

variable [DeviceOK] [FlightOk] [FocusTheory]

lemma contact {c r : Hy ℝ} {k : Hy (V 4)}
    (g : BookOk c bk) (hc : NearTime c (x 0))
    (h : ∀ y : Hy (V 4), Mic 0 x y → Snap s bk v u Y C D shade y)
    (back : MicCont 0 (u + v.1) x)
    (f : Hy (ℤ → Fld))
    (frame : ∀ p : Hy ℤ, Ev (p ∈ bk.forces) →
      ∀ y : Hy (V 4), Mic 0 x y → Framed s bk v p (f p) y)
    (fr : Freq (sp k) r) (eq : Ev (r = 3*b)) :
    Pays ((fun z => ∑ p ∈ bk.forces, f p z) - (u + v.1)) x k seam := by
  intro a sa hit
  have ok := (h x (.refl _)).hs.ok
  have := ok.fact
  obtain ⟨t,mt,hk⟩ := hit.slice ok (fun y m => by
    have cf : Ev (∀ p ∈ bk.forces, ContinuousAt (f p) y) :=
      ev_forall.mpr fun p => ev_imp.mpr fun hp => (frame p hp y m).cont
    filter_upwards [cf,back y m] with _ c b using (tendsto_finsetSum _ c).sub b)
  simp only [sub_zero] at hk
  let sum : Hy (V 3 → EAlg.Ten ℝ) := fun y =>
    ∑ p ∈ bk.forces, (f p (tx t y) - overlay s bk C D shade p (tx t y))
  let tail : Hy (V 3 → EAlg.Ten ℝ) := fun y => (u + v.1) (tx t y) - Y (tx t y) -
    ∑ p ∈ bk.forces, overlay s bk C D shade p (tx t y)
  have mtx {y : Hy (V 3)} (m : Mic 0 (sp x) y) : Mic 0 x (tx t y) := by simpa using mt.tx m
  have ev : FoundR 0 (sum - (tail + (fun y => Y (tx t y)))) (sp x) (sp k) a :=
    hk.congr fun _ _ => .of_forall (by
      intro; simp only [Pi.sub_apply, Pi.add_apply,sum,tail,Finset.sum_sub_distrib]; abel)
  rcases ev.of_sub with pass | rem
  · obtain ⟨p,hp,i⟩ := pass.of_sum_small ok (forces_card g ok)
    exact framed_pay sa (fun _ m => h _ (mtx m)) (fun _ m => frame p hp _ (mtx m)) fr eq i
  rcases rem.of_add with left | base
  · have ct : MicCont 0 tail (sp x) := by
      intro y m
      have all : Ev (∀ p, ContinuousAt (fun w => overlay s bk C D shade p (tx t w)) y) :=
        ev_forall.mpr fun p => (h _ (mtx m)).cont p
      filter_upwards [all, back _ (mtx m), (h _ (mtx m)).continuous] with _ all u y
      exact ((u.sub y.1).comp (continuous_const.tx continuous_id).continuousAt).sub
        (tendsto_finsetSum _ (fun p _ => all p))
    simpa only [mul_zero, add_zero] using left.price ok (.const _) sa (by upar) ct
      (fun _ m => leftover (h _ (mtx m)) g (hc.trans (.of_mic ok mt)))
  · have cost := base.decay ok (.const _) (.of_forall le_rfl) sa (.const _)
      (by upar) (by upar) (fun _ m => (h _ (mtx m)).floor) fr.std fr.same.2
    simp only [mul_zero, add_zero, max_self, sub_zero] at cost
    upar [eq,cost]

end
end

section

open Ultra Param Low Cal Stab Weyl
open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

public section

variable [Scale] [Device] [Playback] [RedRead] [Low.Program] [Tables] [Motor] [Drum]

abbrev Operator := V 4 → WJ.LC EAlg.SymIx ℝ

structure Studio (c : Hy ℝ) (s : Hy Plate) (bk : Hy Book) (token : Hy (ℤ → EndW))
    (v : Hy Low.Pair) (u n : Hy Fld) (wave : Hy Operator) : Prop where
  hs : AlivePlate s
  close (i : Hy ℤ) : NearTime c (start i) → Ev (cal.Adj s (cal.labelStack i))
  direct : Ev (bk.pages = Direct s token)
  token_tag (k : Hy ℤ) : Tag brief (A - 80) (token k)
  nominal (i : Hy ℤ) : AliveStack i →
    ‖(∑ l ∈ active, send0 i l * row i l) - recv0 i‖ ≲[sub] hh ^ (100*A : ℝ)
  matchEq (i : Hy ℤ) : AliveStack i → NearTime c (start i) →
    ‖(∑ l ∈ active, send1 i l v.1 * row i l) - (recv1 i v + recv0 i * token (dest i))‖
      ≲[sub] hh ^ (100*A : ℝ)
  read (t : Hy ℝ) : NearTime c t → PairRead t (A - 100) v
  valid : ValidN n
  error : WindowJet c kReader 0 (90*A) (n-v.1)
  forecast (x : Hy (V 4)) : InCh x → NearTime c (x 0) →
    ‖lc n x - wave x‖ ≲[sub] hh ^ (2*nCost)
  ray : RayAt c s bk v u wave
  alive : Alive c
  book : BookOk c bk

omit [Motor] [Tables] [RedRead] [Low.Program] [Playback] [Drum] in
private lemma near_voice [DeviceOK]
    {x : Hy (V 4)} {c a : Hy ℝ} {f : Hy Fld}
    (hx : InCh x) (hc : NearTime c (x 0))
    (j : WindowJet c 2 0 a f) : Voice 0 a f x :=
  ⟨by upar, j x hx hc, fun y m =>
    (j y (m.inCh hx.alive) (hc.trans (.of_lim hx.ok m.time))).of_le (by upar)⟩

omit [Motor] [Tables] [RedRead] [Low.Program] [Playback] in
lemma studio_forecast [DeviceOK] [Cal.Program] [Annual] [Bench] [Scope] [Stock]
    [DrumForecast] [DrumClean] [DrumOK] [CbLow]
    {c : Hy ℝ} {tk : Hy Station} {n m : Hy Fld} {x : Hy (V 4)}
    (hx : InCh x) (hc : NearTime c (x 0)) (p : Forecast tk (x 0))
    (hn : ValidN n) (j : WindowJet c health 0 (A - 100) m)
    (e : WindowJet c kReader 0 (90*A) (n-m)) :
    ‖lc n x - (linT tk + dlinT tk m) x‖ ≲[sub] hh ^ (2*nCost) := by
  have := hx.ok.fact
  have z := hn.atZ hx
  have r := z.prediction p
  have pm : Prediction 0 nCost (2*nCost) tk m (Z n) x := by
    refine ⟨p,r.radius,r.price, near_voice hx hc (j.of_le (by upar)),?_⟩
    simpa only [sub_add_sub_cancel] using
      (r.error.of_le (k' := 0) (by upar)).add
        (near_voice hx hc ((e.of_le (by upar)).mono_cost (by upar)))
  exact (Budget.Bound.of_ev_eq (z.lc_germ.mono fun e => by
    simp only [Pi.sub_apply,Pi.add_apply,e.eq_of_nhds, sub_add_eq_sub_sub])).trans pm.lin.val

variable [Pulse]

@[expose] def Rehearsal (c : Hy ℝ) (s : Hy Plate) (bk : Hy Book)
    (v : Hy Low.Pair) (n : Hy Fld) (f : Hy (ℤ → Fld)) : Prop :=
  ∀ p : Hy ℤ, AliveCycle p → ∀ x : Hy (V 4), InCh x → NearTime c (x 0) →
    Echo n (f p) (fun y => ∑ k ∈ hosts p, blast (src k) p n y) x ∧
    Framed s bk v p (f p) x

variable [DeviceOK] [Servo] [Cal.Program] [Bench] [Stock] [Scope] [Annual]
  [DrumForecast] [DrumClean] [DrumOK] [CbLow]
  [Soft] [Toast] [DatesOk]
  {c : Hy ℝ} {R : Hy Fld} {bk : Hy Book} {token : Hy (ℤ → EndW)}
  (alive : Alive c) (force : Force A R) (anchor : Anchor c R bk token)

include alive force anchor

omit [Pulse] in
lemma init [AnchorOk] [Ray] :
    let s : Hy Plate := focus c
    let tk : Hy Station := ticket s
    let v : Hy Low.Pair := play s R bk
    Studio c s bk token v (uT tk) (softN R) (linT tk + dlinT tk v.1) := by
  intro s tk v
  have valid := (Soft.law force).valid
  have err := Toast.read alive force anchor.agree
  refine ⟨DatesOk.focus_alive alive,?_,anchor.direct,?_,(fun _ => AnchorOk.nominal),anchor.matchEq,
    anchor.read,valid,err,?_,Ray.read alive force anchor.ok anchor.read,alive,anchor.ok⟩
  · intro i e
    filter_upwards [DatesOk.focus_adj alive e, DatesOk.start_label] with _ adj lab
    rwa [← lab i]
  · intro k
    exact ⟨(show Std brief.1 rowDepth from by upar).of_le (anchor.depth k),anchor.small k⟩
  · intro x hx hc
    have p : Forecast tk (x 0) := (Forecast.current alive).shift (hc.moderate hx.ok)
    exact studio_forecast hx hc p valid anchor.smooth err

variable [Meter] [FilmOk] [RedOK] [RatesOk] [FlightOk] [PulseOk] [FocusTheory]
  [AnchorOk] [Ray] [MotorOK] [Sent] [Handler]

omit anchor in
lemma conduct
    (produce : ∀ {s bk token v u n wave}, Studio c s bk token v u n wave →
      ∃ f : Hy (ℤ → Fld), Rehearsal c s bk v n f) :
    ∃ B : Hy Fld, Comparison c R B := by
  obtain ⟨bk,token,h⟩ := AnchorOk.anchor alive force
  let s : Hy Plate := focus c
  let tk : Hy Station := ticket s
  let v : Hy Low.Pair := play s R bk
  have st : Studio c s bk token v (uT tk) (softN R) (linT tk + dlinT tk v.1) := init alive force h
  obtain ⟨f,hf⟩ := produce st
  have page (p : Hy ℤ) (hp : Ev (p ∈ bk.forces)) := force_alive st.book st.alive hp
  refine splice (f := fun y => ∑ p ∈ bk.forces, f p y) alive.ok force ?_
  intro x hx hc
  have hy {y : Hy (V 4)} (m : Mic 0 x y) := hc.trans (.of_mic hx.ok m.time)
  constructor
  · refine (Echo.sum hx.ok (forces_card st.book hx.ok) f
      (fun p y => ∑ k ∈ hosts p, blast (src k) p (softN R) y)
      (fun p hp => (hf p (page p hp) x hx hc).1)).congr fun y m =>
        (billing (n := softN R) ?_ (hx.mic m) page (fun p hp => st.book.full p ((hy m).trans hp))).mono Eq.symm
    exact (st.valid.2.of_le (by upar)).mono_cost (by upar)
  · intro k r hk fr eq
    obtain ⟨Y,C,D,shade,sn⟩ := st.ray.photo hx hc
    have snaps (y : Hy (V 4)) (m : Mic 0 x y) : Snap s bk v (uT tk) Y C D shade y :=
      ⟨sn y m,st.hs,hx.mic m,MotorOK.calibrated st.hs,st.read _ (hy m),
        st.ray.support (hy m), fun p =>
          ⟨(show Std brief.1 senseDepth from by upar).of_le (st.book.depth p),st.book.small p⟩⟩
    have back : MicCont 0 (uT tk + v.1) x := by
      intro y m
      have fore : Forecast tk (y 0) := (Forecast.current alive).shift ((hy m).moderate hx.ok)
      have pred := (st.valid.atZ (hx.mic m)).prediction fore
      filter_upwards [pred.clean.firm.cd, (h.smooth y (hx.mic m) (hy m)).cd] with _ a b
      exact a.continuousAt.add b.continuousAt
    have pay := contact st.book hc snaps back f
      (fun p hp y m => (hf p (page p hp) y (hx.mic m) (hy m)).2) fr eq
    have toast := Toast.pays alive force h.agree hx hc hk (by upar [eq])
    exact ((pay.mono (by upar [eq])).sub (toast.mono (by upar))).congr_ev
      (.of_forall (sub_sub_sub_cancel_right _ _ _))

end
end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Bridge.handler

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge
