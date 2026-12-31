module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BLinkCompilerPipes
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.KPulse
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tuning.Pass
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tuning.Theory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Torch
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BWidthPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair

/-!
# Tone compiler III: completion of the proof

* Vacuum axis
* The single-packet certificate
* Movement through another packet
* Symmetries
* Compiler theorem
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tuning

set_option autoImplicit false

noncomputable section

/-!
# Virtual calibration

Virtual windows have identity chart and no rails. The model metric
and model covector are *nominal*. Timelikeness on-face supplies the
divisor. In the hard regime the covector ignores mask frequency:
this makes the symbol constant on the entire ray; for modes in use
the discrepancy with the true wave covector is a lower order error.

Here we calibrate the pilot and give the local stability argument
for the vacuum axis.
-/

section
open ZoomCalc
open scoped Matrix
variable [Zoom] [Request] [Design] [Forecast] {d : Page} {s : Scene} {j : Label}

/-! ## Model data -/

theorem Proper.vol (h : Proper d s) (x) : ExactPrice 0 (Raw.vol s.metric x) := by
  have e : Raw.vol s.metric x ^ 2 = _ :=
    KC.sq_sqrt (by rw [KC.neg_re]; exact neg_pos.mpr (h.background x le_rfl).negative)
  widthprice [e, h.det x]

theorem Proper.q (h : Proper d s) (j x) :
    (window d s j).q x = (s.sq j x : KC) := by
  change vec _ ⬝ᵥ ((s.metric x)⁻¹ *ᵥ vec _) = _
  rw [h.metric_inv, ← vec_mul, ← vec_dot]
  rfl

theorem OnFace.iq_eq {x} (hf : OnFace d s j x) :
    iq d s j x = (s.sq j x)⁻¹ :=
  tame_eq (by widthprice [hf.low])

theorem OnFace.v_price (h : Proper d s) {x} (hf : OnFace d s j x) :
    Price (-d.s 11000) (v d s j x) := by
  rw [v, hf.iq_eq]
  widthprice [hf.exact, hf.low, (h.healthy x).inv_price]

theorem OnFace.setup (h : Proper d s) {x} (hf : OnFace d s j x) :
    SW.Setup (s.metric x) (s.metric x)⁻¹ (vec (s.p j x)) (vec (v d s j x)) where
  g_symm := (h.background x le_rfl).symmetric
  inv := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (h.det x).ne_zero)
  gauge := by
    rw [← vec_dot, v, hf.iq_eq, dotProduct_smul]
    change ((↑((s.sq j x)⁻¹ * s.sq j x)) : KC) = 1
    rw [inv_mul_cancel₀ hf.timelike.ne, KC.ofK_one]

omit [Request] [Design] [Forecast] in
theorem snap {ρ A R : Type} [Arcs A] [Reps A R] {r : ℝ} {f : Stage ρ → A}
    (hf : UniformZ r f) (u : ρ → K) :
    UniformZ r (fun x => f (u, x)) :=
  hf.comp (.pair (.const _) .id) fun _ _ h =>
    High.pair (by rw [sub_self]; exact .zero) h

theorem Proper.metric (h : Proper d s) : UniformZ (d.s 20) s.metric :=
  .matrix fun i j => (h.nom.entry i j).ofK

section
variable [ArcTheory]
theorem Proper.inverse (h : Proper d s) :
    UniformZ (d.s 20) (fun x => (s.metric x)⁻¹) := by
  simp only [h.metric_inv]
  have hi := snap ((h.suit (ρ := Unit)).inv) 0
  exact .matrix fun i j => (hi.entry i j).ofK

variable [HullTheory]
theorem Proper.p (h : Proper d s) (j) : UniformZ (d.s 20) (s.p j) :=
  snap ((h.suit (ρ := Unit)).p j) 0

theorem Proper.k (h : Proper d s) (j) : UniformZ (d.s 20) (s.k j) := by
  unfold Scene.k
  by_cases hj : back j = 0
  · simp only [ite_eq_left hj]
    exact .const _
  have e := h.p j
  unfold Scene.p at e
  simp only [ite_eq_right hj] at *
  exact e.add' (.const _)

theorem Proper.wide (h : Proper d s) (hj : InRange d j) :
    (window d s j).Wide (window d s j).S := by
  intro x hx y hy
  change High (d.s 160000) (y - x) at hy
  refine (h.suit (ρ := Unit)).face hj.carrier (z := (0, x)) (z' := (0, y)) ?_ hx
  exact High.pair (by rw [sub_self]; exact .zero) (hy.mono (by widthprice []))

omit [HullTheory] in
theorem Proper.d_e [ElemTheory] (h : Proper d s) (j z i) :
    Cal.D i (s.wave j) z = KC.I * (s.omega j : KC) * vec (s.k j z) i * s.wave j z := by
  change difZ (s.wave j) z (Pi.single i 1) = _
  rw [h.dwave, dotProduct_single, mul_one]
  rfl

omit [ArcTheory] [HullTheory] in
theorem Proper.wave_lifts (h : Proper d s) (j) : Lifts (s.wave j) := by
  rw [Scene.wave_phase]
  exact (h.phase j).lifts.wave

/-! ## Window hypotheses -/

theorem Proper.good [ElemTheory] (h : Proper d s) (hh : (plan d s).Has j) :
    (window d s j).Good := by
  have r : InRange d j := hh.2
  have fast := r.fast hh.1 h.scale
  have n : ExactPrice (-s.speed j) (window d s j).n := fast.omega.ofK
  have rate : d.s 20 ≤ (window d s j).rate := by
    change _ ≤ d.s 160000; widthprice []
  have pos : 0 < (window d s j).fee := by change _ < d.s 50000; widthprice []
  have fee := neg_nonpos.mpr pos.le
  have jac : (window d s j).jac = fun _ => 1 := funext (jac_id d s j)
  have qi : ∀ z, OnFace d s j z → Low (window d s j).fee ((window d s j).q z) := by
    intro z hz
    rw [h.q]
    change Low (d.s 50000) _
    widthprice [hz.low]
  refine {
    fee := pos
    rate := le_trans (by widthprice []) rate
    speed := ?_
    wide := h.wide r
    chart := ⟨fun _ _ => .id, .id⟩
    jac_good := by rw [jac]; simp
    jac := by rw [jac]; exact ⟨fun _ _ => .const _, .const _⟩
    jac_inv := by rw [jac]; exact ⟨fun _ _ => .const _, .const _⟩
    scale := one_ne_zero
    n := n.ne_zero
    price_n := n.1
    price_inv_n := n.inv.price.mono (neg_neg (s.speed j)).ge
    e := fun z _ => (s.wave_exact j z).ne_zero
    lifts_inv_e := ((h.wave_lifts j).mono (Set.subset_univ _)).inv
      (fun z _ => (s.wave_exact j z).ne_zero)
    hol_e := fun z _ => h.wave_hol j z
    d_e := fun z _ => h.d_e j z
    k := fun z _ => hol_pi_iff.mpr fun i => (((h.k j).mono' rate).apply i).ofK.hol z
    close_k := ?_
    setup := fun _ hz => OnFace.setup h hz
    m := fun z _ => (h.metric.mono' rate).hol z
    u := fun z _ => (h.inverse.mono' rate).hol z
    p := fun z _ => hol_pi_iff.mpr fun i => (((h.p j).mono' rate).apply i).ofK.hol z
    light_m := fun z _ => (h.background z pos.le).price
    light_u := fun z _ => (h.inv_price z).mono fee
    light_p := fun _ hz => price_vec ((OnFace.exact hz).1.mono fee)
    light_v := fun _ hz => price_vec ((OnFace.v_price h hz).mono (by
      change -d.s 50000 ≤ _; widthprice []))
    vol := fun z _ => (h.vol z).ne_zero
    light_vol := fun z _ => (h.vol z).1.mono fee
    light_inv_vol := fun z _ => (h.vol z).inv.price.mono (neg_le_neg pos.le)
    fine := fun _ _ => by change Price _ (1 - 1 : KC); rw [sub_self]; exact .zero
    light_taper := fun _ _ => Price.one.mono fee
    virtual := fun _ z hz => (qi z hz).ne_zero
    light_inv_q := fun _ z hz => (qi z hz).inv
    null := nofun
    frame := nofun
    h := nofun
    amp := nofun
    inv_amp := nofun
    amp_ne := nofun
    b_ne := nofun
    lifts_u := nofun
    lifts_inv_vol := nofun
    lifts_b := nofun
    light_amp := nofun
    light_inv_amp := nofun
    light_b := nofun
    light_h := nofun
    fineTT := nofun
    lifts_fineTT := nofun
    socket := nofun
    rail := nofun }
  · change d.s 160000 + 10 ^ 9 * d.s 50000 ≤ s.speed j
    widthprice [fast.ge]
  · intro z _ i
    change Price (10 ^ 9 * d.s 50000) ((s.k j z i : KC) - (s.p j z i : KC))
    rw [← KC.ofK_sub]
    exact ((r.close hh.1 h.scale z) i).ofK.mono (by widthprice [])

end

theorem Proper.bounds (h : Proper d s) (hh : (plan d s).Has j) :
    (window d s j).Bounds d.cost := by
  have r : InRange d j := hh.2
  have pos : 0 ≤ d.cost := by unfold Page.cost; widthprice []
  have neg := neg_nonpos.mpr pos
  have m : Price (-d.cost) (1 : KM) := by
    intro i j
    rw [Matrix.one_apply]; split
    · exact Price.one.mono neg
    · exact .zero
  exact {
    speed := (r.fast hh.1 h.scale).le.trans (by unfold Page.cost; widthprice [])
    scale := Price.one.mono neg
    scale_inv := by change Price _ (1 : KC)⁻¹; rw [inv_one]; exact Price.one.mono neg
    e := fun z _ => (s.wave_exact j z).price.mono neg
    e_inv := fun z _ => (s.wave_exact j z).inv.price.mono (neg_le_neg pos)
    jac := fun _ _ => by rw [jac_id]; exact m
    jac_inv := fun _ _ => by simp only [jac_id, inv_one]; exact m }

/-! ## Inversion symbols solve the virtual formulas -/

theorem window_Y (d : Page) (s : Scene) (j y z) :
    (window d s j).Y y z = (s.wave j z)⁻¹ • y z := by
  rw [Axis.Window.Y, metric_id]
  rfl

theorem window_F (d : Page) (s : Scene) (j y z) :
    (window d s j).F y z = (s.wave j z)⁻¹ • y z := by
  rw [Axis.Window.F, jac_id, Matrix.det_one, inv_one, Matrix.transpose_one,
    mul_one, one_mul, mul_one]
  rfl

theorem Proper.answer (h : Proper d s) (j y f) :
    (window d s j).Answers y f ((horn d s).C j y - (horn d s).T j f) where
  plugged := nofun
  along := nofun
  virtual _ z hz := by
    rw [window_Y, Pi.sub_apply, smul_sub, show (window d s j).taper z = 1 from rfl, one_smul,
      Axis.Window.algebraic, Axis.Window.slice, window_Y, Axis.Window.principal, ite_eq_right nofun,
      window_F, (SW.lin_cut _ _).map_smul,
      (SW.lin_virtual _ _ _ _).map_smul,
      show (window d s j).fine z = 1 from rfl, one_mul, h.q]
    change _ - (s.wave j z)⁻¹ • virtual d s j z (f z) = _
    rw [virtual, smul_comm (s.wave j z)⁻¹, OnFace.iq_eq hz, KC.ofK_inv]
    rfl

theorem lin_cut (d : Page) (s : Scene) (j x) : IsLinearMap KC (cut d s j x) :=
  SW.lin_cut ..

theorem lin_virtual (d : Page) (s : Scene) (j x) : IsLinearMap KC (virtual d s j x) := by
  unfold virtual
  constructor
  · intro a b; rw [(SW.lin_virtual _ _ _ _).map_add, smul_add]
  · intro a b; rw [(SW.lin_virtual _ _ _ _).map_smul, smul_comm]

/-! ## Symbols as functions -/

omit [Request] [Design] [Forecast] in section
variable {X T : Type} [Sub X] [Prices X] [Arcs X] [Reps X T] {w : ℝ}
  {p v : X → SW.Vec KC} {y g : X → KM}

private theorem trans_u (hy : UniformZ w y) : UniformZ w (fun x => (y x)ᵀ) :=
  .matrix fun i j => hy.entry j i

private theorem symm_u (hy : UniformZ w y) : UniformZ w (fun x => SW.symm (y x)) :=
  (UniformZ.const _).smul (hy.add' (trans_u hy))

private theorem proj_u (hp : UniformZ w p) (hv : UniformZ w v) :
    UniformZ w (fun x => SW.proj (p x) (v x)) :=
  (UniformZ.const _).sub' (.matrix fun i j => (hv.apply i).mul' (hp.apply j))

theorem cut_u (hp : UniformZ w p) (hv : UniformZ w v) (hy : UniformZ w y) :
    UniformZ w (fun x => SW.cut (p x) (v x) (y x)) :=
  let h := proj_u hp hv
  ((trans_u h).mul' (symm_u hy)).mul' h

private theorem pair_u (hg : UniformZ w g) (hy : UniformZ w y) :
    UniformZ w (fun x => EE.pair (g x) (y x)) :=
  .sum' fun i _ => .sum' fun j _ => (hg.entry i j).mul' (hy.entry i j)

theorem virtual_u (hp : UniformZ w p) (hv : UniformZ w v) (hg : UniformZ w g)
    {q : X → KC} (hq : UniformZ w q) (hy : UniformZ w y) :
    UniformZ w (fun x => SW.virtual (g x) (p x) (v x) (q x) (y x)) :=
  let h := proj_u hp hv
  let z := (h.mul' (symm_u hy)).mul' (trans_u h)
  hq.smul (cut_u hp hv (((hg.mul' z).mul' hg).sub'
    (((UniformZ.const _).mul' (pair_u hg z)).smul hg)))

theorem cut_l : Lifts (fun x : SW.Vec KC × SW.Vec KC × KM => SW.cut x.1 x.2.1 x.2.2) :=
  (cut_u (w := 0) (.fst .id) (.fst (.snd .id)) (.snd (.snd .id))).lifts

theorem virtual_l : Lifts (fun x : (SW.Vec KC × SW.Vec KC × KM) × KC × KM =>
    SW.virtual x.2.2 x.1.1 x.1.2.1 x.2.1 x.1.2.2) :=
  (virtual_u (w := 0) (.fst (.fst .id)) (.fst (.snd (.fst .id)))
    (.snd (.snd .id)) (.fst (.snd .id)) (.snd (.snd (.fst .id)))).lifts

end

section
variable [ArcTheory] [ElemTheory] [HullTheory]

section
variable {ρ : Type} [Finite ρ] {m : (ρ → K) → Scene}

/-- Fixed label: joint width for both symbols applied to a constant. -/
theorem Suit.symbols (h : Suit d m) (hj : Price (-d.s 120000) (back j)) (y : KM) :
    UniformZ (d.s 130000) (fun z : Stage ρ => cut d (m z.1) j z.2 y) ∧
    UniformZ (d.s 130000) (fun z : Stage ρ => virtual d (m z.1) j z.2 y) := by
  have w : d.s 20 ≤ d.s 130000 := by widthprice []
  have hp := (h.p j).mono' w
  have i : UniformZ (d.s 130000) (fun z : Stage ρ => iq d (m z.1) j z.2) :=
    (uniform_tame _).comp ((h.sq j).mono' w)
      (fun _ _ e => (h.sq_move hj w e).mono (by widthprice []))
  have hv := i.smul ((h.inv.mono' w).mulVec hp)
  have v' := UniformZ.pi (fun k => (hv.apply k).ofK)
  have p' := UniformZ.pi (fun k => (hp.apply k).ofK)
  refine ⟨cut_u p' v' (.const y), ?_⟩
  unfold virtual
  refine UniformZ.smul ?_ (virtual_u p' v' (h.metric.mono' w) i.ofK (.const y))
  simp_rw [mul_inv_rev]
  refine ((h.volume.inv (fun z => (h.proper z.1).vol z.2)).mono' w).mul' ?_
  simp_rw [show ∀ u, (m u).omega j = _ from fun u => h.omega u 0 j]
  exact .const _

theorem Suit.lift_symbols (h : Suit d m) {A R : Type} [Reps A R] {U : Set A}
    {j : A → Label} (hj : LiftsOn j U) (hi : ∀ x ∈ U, CartInt (j x))
    {z : A → Stage ρ} (hz : LiftsOn z U) {y : A → KM} (hy : LiftsOn y U) :
    LiftsOn (fun x => cut d (m (z x).1) (j x) (z x).2 (y x)) U ∧
    LiftsOn (fun x => virtual d (m (z x).1) (j x) (z x).2 (y x)) U := by
  have hp := h.lift_p hj hi hz
  have g := (hz.post h.inv.lifts).mulVec hp
  have i := (lift_dot hp g).post (uniform_tame (d.s 12000)).lifts
  have v' := LiftsOn.pi (fun k => ((i.smul g).apply k).ofK)
  have p' := LiftsOn.pi (fun k => (hp.apply k).ofK)
  have r := p'.pair (v'.pair hy)
  refine ⟨r.post cut_l, ?_⟩
  have vu := (r.pair (i.ofK.pair (hz.post h.metric.lifts))).post virtual_l
  unfold virtual
  simp_rw [mul_inv_rev, ← inv_pow, show ∀ u j, (m u).omega j = _ from fun u j => h.omega u 0 j]
  exact ((hz.post (h.volume.inv (fun z => (h.proper z.1).vol z.2)).lifts).mul
    ((lift_omega _ hj hi).pow 2)).smul vu

end

theorem Proper.cal [Axis.Theory] (h : Proper d s) :
    (plan d s).Calibrated (horn d s) := by
  have lifts := (h.suit (ρ := Unit)).lift_symbols
    (U := (Prod.fst ⁻¹' Clock.lattice Key : Set (Label × K4 × KM)))
    (.fst .id) (fun _ e => e) (.pair (.const 0) (.fst (.snd .id))) (.snd (.snd .id))
  refine {
    nonempty := ⟨0, (Price.zero : Price 0 (0 : KC))⟩
    bounded := ⟨_, fun _ hj _ => InRange.price hj⟩
    good := by rintro j hj _ rfl; exact h.good hj
    cover := fun j _ x hx => ⟨_, rfl, x, hx, rfl⟩
    C_safe := Axis.Theory.good_safe (Axis.Theory.kernel_localOp lifts.1 (fun _ _ _ => lin_cut ..))
    T_safe := Axis.Theory.good_safe (Axis.Theory.kernel_localOp lifts.2 (fun _ _ _ => lin_virtual ..))
    respects := ?_
    answers := by rintro j _ y f _ _ _ _ _ rfl; exact h.answer ..
    extra_zero := trivial
    extra_sub := fun _ _ => trivial }
  intro j _ y hy _
  constructor
  · refine fun x hx => (hy x hx).mono fun z hz => ?_
    change cut _ _ _ z (y z) = _
    rw [show y z = 0 from hz]
    exact (lin_cut ..).map_zero
  · refine fun x hx => (hy x hx).mono fun z hz => ?_
    change virtual _ _ _ z (y z) = _
    rw [show y z = 0 from hz]
    exact (lin_virtual ..).map_zero

end

/-! ## Regional stability and check -/

theorem entropy [ClockTheory] (d : Page) (s : Scene) (x) :
    Clock.Weight ((plan d s).here x) d.cost :=
  ((weight d).mono (by unfold Page.cost; widthprice [])).of_subset (fun _ h => h.1.2)

section
variable [ArcTheory] [HullTheory] {U : Set K4}

theorem Proper.patch (h : Proper d s) (hu : Avg.Wide (d.s 160000) U)
    (hj : (plan d s).Has j) : (window d s j).Wide ((window d s j).S ∩ U) :=
  fun z hz _ e => ⟨h.wide hj.2 z hz.1 e, hu z hz.2 e⟩

theorem Proper.stable [ElemTheory] [ClockTheory] [Axis.Theory]
    (h : Proper d s) (hu : Avg.Wide (d.s 160000) U) :
    (plan d s).Stable U ((plan d s).above U) d.cost (d.s 50000) := by
  refine h.cal.stable_above (by unfold Page.cost; widthprice []) (by widthprice [])
    (fun x _ => entropy d s x) ?_ ?_
  · rintro j hj _ rfl
    exact ⟨h.bounds hj, le_rfl, h.patch hu hj, nofun⟩
  · rintro _ _ _ _ _ _ rfl _ _
    exact ⟨nofun, nofun⟩

theorem Proper.clear [ClockTheory] (h : Proper d s) (hu : Avg.Wide (d.s 160000) U) (f) :
    (plan d s).Clear U d.cost 0 f where
  cost := by unfold Page.cost; widthprice []
  entropy := fun x _ => entropy d s x
  cover x hx j hj _ := by
    refine ⟨window d s j, rfl, h.bounds hj.1, _ ∩ U,
      Set.inter_subset_left, fun _ e => e.2, h.patch hu hj.1, ⟨x, ⟨hj.2, hx⟩, rfl⟩, ?_⟩
    rw [Clock.mode_zero, Pi.zero_apply]
    exact fun _ _ _ => ⟨rfl, by rw [(window d s j).lin_rest.map_zero]; rfl, nofun, nofun⟩

end

/-! ## Admitted backgrounds

The leading metric is close to nominal and has controlled derivatives.
The same holds after a very expensive perturbation, even with worse
derivative rate, since we need only two derivatives in calibration.
-/

omit [Request] [Design] [Forecast] in section

private structure PairWidth (r w p q : ℝ) (f g : K4 → KC) : Prop where
  left : ∀ x, Hol f (disc r x)
  right : ∀ x, Hol g (disc w x)
  cheap : Price p f
  error : ∀ x, Price q (g x - f x)

variable {r w p q : ℝ} {f g : K4 → KC}

private theorem PairWidth.next [ArcTheory] (h : PairWidth r w p q f g) (hw : r ≤ w) (i) :
    PairWidth r w (p - r) (q - w) (Cal.D i f) (Cal.D i g) := by
  have pv : Price 0 (Pi.single i 1 : K4) := by
    intro
    rw [Pi.single_apply]
    split
    · exact .one
    · exact .zero
  refine ⟨fun x => (h.left x).hol_difZ_const (.disc ..) _,
    fun x => (h.right x).hol_difZ_const (.disc ..) _, fun x => ?_, fun x => ?_⟩
  · simpa only [add_zero] using!
      (h.left x).price_difZ_disc (fun _ _ => h.cheap _) mem_disc_self pv
  · have a := ((h.right x).sub ((h.left x).mono (disc_anti hw))).price_difZ_disc
      (fun _ _ => h.error _) mem_disc_self pv
    rw [HolAt.difZ_sub ⟨_, h.right x⟩ ⟨_, h.left x⟩, add_zero] at a
    exact a

private theorem PairWidth.read (h : PairWidth r w p q f g) {t}
    (hp : t ≤ p) (hq : t ≤ q) (x) : Price t (g x) := by
  rw [← sub_add_cancel (g x) (f x)]
  exact ((h.error x).mono hq).add ((h.cheap x).mono hp)

end

variable [ArcTheory] [ElemTheory]

omit [ArcTheory] [Request] [Design] [Forecast] in
private theorem fair_vol_root {z : KC} (e : ExactPrice 0 z) (l : Low 0 z.re) (p : 0 < z.re) :
    FairZ 0 z KC.sqrt := by
  have pos {w : KC} (h : High 0 (w - z)) : 0 < w.re := by
    have hh := h.re
    rw [KC.sub_re] at hh
    widthprice +sign [hh, p, l]
  refine ⟨le_rfl, (hol_csqrt e.low).mono (fun _ h => ⟨h, pos h⟩), ?_⟩
  intro w hw
  change High 0 (w - z) at hw
  exact ((by widthprice [hw, e] : Price 0 w).csqrt (pos hw)).mono (by norm_num)

theorem Proper.vol_close (h : Proper d s) {g : MF} {x r} (hr : 0 < r)
    (hg : Price r (g x - s.metric x)) :
    Price r (Raw.vol g x - Raw.vol s.metric x) := by
  have b := h.background x le_rfl
  have a := (FairZ.id le_rfl b.price).det.neg
  rw [mul_zero] at a
  have z := (fair_vol_root (h.det x).neg
    (by rw [KC.neg_re]; exact b.lower.neg)
    (by rw [KC.neg_re]; exact neg_pos.mpr b.negative)).comp (f := fun y : KM => -y.det) a
  rw [mul_zero, add_zero] at z
  exact (z.price_sub (hg.high hr) hg).mono (by simp)

theorem Proper.safe (h : Proper d s) {f : MF} {w : ℝ} (hw : d.s 800000 ≤ w)
    (hf : UniformZ (d.s 160000) f)
    (bf : ∀ x, Logic.Background w (f x))
    (close : ∀ x, Price (d.s 100000) (f x - s.metric x)) :
    (pilot d s).Safe w f := by
  have lo : d.s 160000 ≤ w := by widthprice [hw]
  suffices robust : ∀ g : MF, UniformZ w g → (∀ x, Logic.Background w (g x)) →
      Price (10 ^ 12 * w) (g - f) → (plan d s).Background g by
    exact ⟨robust _ (hf.mono' lo) bf (by rw [sub_self]; exact .zero), robust _⟩
  intro g hg bg err
  have cheap (x) : Price 0 (f x) := by
    rw [← sub_add_cancel (f x) (s.metric x)]
    exact ((close x).mono (by widthprice [])).add
      ((h.background x le_rfl).price.mono (by simp))
  have pair (i j) : PairWidth (d.s 160000) w 0 (10 ^ 12 * w)
      (fun x => f x i j) (fun x => g x i j) :=
    ⟨(hf.entry i j).hol, (hg.entry i j).hol, fun x => cheap x i j, fun x => err x i j⟩
  refine ⟨⟨_, hg⟩, fun x => (bg x).symmetric, fun x => (bg x).negative, ?_⟩
  rintro j _ _ rfl Λ hΛ
  have c (x) : Price (10 ^ 9 * d.s 50000) (g x - s.metric x) := by
    rw [← sub_add_sub_cancel (g x) (f x) _]
    exact ((err x).mono (by widthprice [hw])).add ((close x).mono (by widthprice []))
  constructor
  · rw [metric_id]; exact fun x _ => c x
  · rw [volume_id]; exact fun x _ => h.vol_close (r := 10 ^ 9 * d.s 50000) (by widthprice []) (c x)
  · rw [metric_id]
    exact fun x _ i a b => ((pair a b).next lo i).read (t := -d.s 160000 - d.s 50000)
      (by widthprice []) (by widthprice [hw]) x
  · rw [metric_id]
    exact fun x _ i k a b =>
      (((pair a b).next lo k).next lo i).read (t := -2 * d.s 160000 - d.s 50000)
        (by widthprice []) (by widthprice [hw]) x
  · change Price (-2 * d.s 160000 - d.s 50000) (Λ / 1)
    rw [div_one]; exact Price.mono (show Price 0 _ from hΛ) (by widthprice [])
  · exact nofun

end

/-!
# Tone score certificate

Preservation by vacuum inversion. We do not need a pen or any
secular operators here, but we can reuse single-axis infrastructure:
take an auxiliary `Hornet` with these vacuum operators and zero
optical multipliers. By the single-entry argument ("spores"), it
suffices to prove grammar preservation for certain scalar multipliers.

These as in the optical argument are ray multipliers, so that after
passing through the hull only a pointwise product remains. Here the
grammar closure then follows from admission of suitably slow factors
in the ground grammar.

This completes the checks at one packet (for insertion in a stack,
one must also check preservation under movement by faster packets).
We include also the raw vacuum and optical claims.
-/

section

open ZoomCalc DSL

variable [Zoom] [Request] [Design] [Forecast]
variable {t : Tune} {σ β ρ ι : Type} [Finite ρ]
variable {c : Film t σ β ρ ι} {D : Set (MI σ)} {G : GroundGrammar σ β ρ}
  {H : Score.Hall σ β ρ} {n : MI σ} {f : Sheet β t.key ρ}

/-! ## Fine waves -/

section
variable [ArcTheory] [HullTheory] [FourierTheory] [IntegrationTheory]

theorem Film.Licensed.fine (h : c.Licensed D) (g : Foundation c.page D G)
    (hn : n ∈ D) (hf : c.Mood n (G n) f) (ho : ∀ b, Clocks.Only c.note (f b))
    (b : Score.Cases β ρ) (θ : Clocks t.key) :
    (plan c.page (c.scene b.2)).Fine (Clocks.focus c.note (f.slice b) θ) := by
  have u := (h.uniform g hn hf b.1).focus_slice (b := b) c.note θ
  refine ⟨⟨u.lifts, hf.periodic b θ, ?_⟩, ?_, ⟨_, u⟩, ?_, trivial⟩
  · intro j hj hn
    by_cases e : j = 0
    · rw [e, Clock.mode_DC]
      exact (Clocks.only_iff.mp (only_slice_iff.mpr ho b)).2 θ
    exact funext fun _ => by_contra fun ne =>
      hn (hf.clear_mode h h.lifts e hj ne).range
  · intro j hj x hx
    have r : InRange c.page j := hj.2
    refine ⟨c.page.s 160000, fun y e => by_contra fun ne => hx ?_⟩
    have fy := (hf.clear_mode h h.lifts r.ne hj.1 ne).face
    exact (h.suit.proper b.2).wide r y fy (by rw [mem_disc, ← neg_sub y x]; exact High.neg e)
  · rintro j hj _ rfl x _
    have u' := g.uniform hn (hf.coeff_ground h.lifts (g.alg.stable hn) j) b.1
    convert! (snap u' b.2).hol x using 1
    funext y
    change ((c.scene b.2).wave j y)⁻¹ * Clock.mode _ j y = _
    rw [hf.mode h.lifts b θ hj.1, inv_mul_cancel_left₀ ((c.scene b.2).wave_exact j y).ne_zero]

variable [Lucid.ScopeTheory] [Hull.SepTheory]

open Lucid in
theorem Film.Licensed.paint (h : c.Licensed D) (g : Foundation c.page D G)
    (hn : n ∈ D) (hf : c.Mood n (G n) f)
    (U : Label → Stage ρ → KC)
    (lift : Clock.LiftsSeq U)
    (width : ∀ j, Price (-c.page.s 120000) (back j) → UniformZ (c.page.s 130000) (U j))
    (ray_eq : ∀ j, U (ray j) = U j) :
    c.hum G n (Scope.paintSheet c.note (fun b _ j x => U j (b.2, x)) f) := by
  have s := h.sound g
  apply Hull.elim _ (s.stable hn) (fun _ hy _ => hy)
  refine Scope.hull_paintSheet (stripe_hull h.badge.disjoint h.lifts (g.alg.stable hn) hf)
    (fun _ hy => h.uniform g hn hy.1) (fun _ hy => hy.1.periodic) ?_ ?_
  · intro b
    exact LiftsOn.comp (p := Function.uncurry U) lift
       (.pair (.fst .id) (.snd (.snd .id))) fun _ a => a
  rintro y ⟨hy, j, hs⟩
  let r : Ground β ρ := fun _ => U j
  have e : Scope.paintSheet c.note (fun b _ j x => U j (b.2, x)) y = r.inert * y := by
    funext b ⟨θ, u, x⟩
    exact hs.paint hy h.lifts (b, u) θ x (fun k => U k (u, x)) (fun k => congrFun (ray_eq k) _)
  rw [e]
  by_cases ne : ∃ b z, y b z ≠ 0
  · have p : Price (-c.page.s 120000) (back j) := by
      by_cases hj : j = 0
      · rw [hj]
        exact (Price.zero : Price _ (0 : K4))
      obtain ⟨_, _, ne⟩ := ne
      exact (hs.clear hy h h.lifts hj ne).2.2.range.carrier
    have hr : G 0 r := g.admit _ (width _ p)
    have hg : c.hum G 0 r.inert :=
      mood_inert (h.zero s.down) ((g.alg.stable s.down.zero).good hr) hr
    simpa only [zero_add] using
      (s.mul (d := 0) (d' := n) (by simpa only [zero_add]) hg hy)
  · push Not at ne
    rw [show y = 0 from funext fun b => funext (ne b), mul_zero]
    exact (s.stable hn).zero

end

/-! ## Auxiliary hornet, scalar multipliers -/

private def auxHorn (d : Page) (s : Scene) : Pen.Hornet Key where
  plan := plan d s
  μ := fun _ _ _ => 0
  horn := horn d s

private def Film.aux (c : Film t σ β ρ ι) : Pen.Hornet.Family c.note β ρ :=
  fun b _ => auxHorn c.page (c.scene b.2)

private def atom (d : Page) (s : Scene) (S : Pen.Spore) (j : Label) (x : K4) : KC :=
  match S with
  | .op .C a b i k => cut d s j x (Matrix.single i k 1) a b
  | .op .T a b i k => virtual d s j x (Matrix.single i k 1) a b
  | .μ _ => 0

omit [Request] [Design] [Forecast] in
private theorem entry {L : KM → KM} (h : IsLinearMap KC L) (a b i k) (z : KC) :
    L (Matrix.single i k z) a b = L (Matrix.single i k 1) a b * z := by
  rw [mul_comm _ z]
  change _ = (z • L _) _ _
  rw [← h.map_smul, Matrix.smul_single, smul_eq_mul, mul_one]

private theorem atom_eq (d s) (S : Pen.Spore) (j f x) :
    S.kernel (auxHorn d s) j f x = atom d s S j x * f x := by
  cases S with
  | op o a b i k =>
    cases o
    · exact entry (lin_cut ..) a b i k _
    · exact entry (lin_virtual ..) a b i k _
  | μ => rfl

omit [Finite ρ] in
private theorem cast_eq (S : Pen.Spore) (y : Sheet β t.key ρ) :
    S.cast c.note c.aux y = Lucid.Scope.paintSheet c.note
      (fun b _ j x => atom c.page (c.scene b.2) S j x) y := by
  funext b ⟨θ, u, x⟩
  unfold Pen.Spore.cast Lucid.Scope.paintSheet
  change synthZ (fun j => S.kernel (auxHorn _ (c.scene u)) j _ x) _ =
    synthZ (fun j => atom _ (c.scene u) S j x * _) _
  simp_rw [atom_eq]

variable [ArcTheory] [HullTheory] [ElemTheory]

section
variable [FourierTheory] [IntegrationTheory] [Lucid.ScopeTheory] [Hull.SepTheory]

private theorem Film.Licensed.openness (h : c.Licensed D) (g : Foundation c.page D G) :
    Pen.Hornet.Open c.note c.aux D (c.hum G) where
  μ_lifts _ _ := LiftsOn.const 0
  fine := h.fine g
  spore hn hf _ S := by
    rw [cast_eq]
    refine h.paint g hn hf (fun j z => atom c.page (c.scene z.1) S j z.2) ?_ ?_ ?_
    · have l (y : KM) := h.suit.lift_symbols (A := Label × Stage ρ)
        (U := Prod.fst ⁻¹' Clock.lattice Key)
        (.fst .id) (fun _ e => e) (.snd .id) (.const y)
      cases S with
      | op o a b i k =>
        cases o
        · exact (l (Matrix.single i k 1)).1.entry a b
        · exact (l (Matrix.single i k 1)).2.entry a b
      | μ => exact LiftsOn.const 0
    · intro j hj
      cases S with
      | op o a b i k =>
        have u := h.suit.symbols hj (Matrix.single i k 1)
        cases o
        · exact u.1.entry a b
        · exact u.2.entry a b
      | μ => exact UniformZ.const 0
    · intro j; funext z
      cases S with
      | op o => cases o <;> simp [atom]
      | μ => rfl

theorem Film.Hall.closure [ClockTheory] [Axis.Theory]
    (h : c.Hall H) (g : Foundation c.page H.D G) :
    c.line.Closure H (c.hum G) := by
  have awake : Pen.Hornet.Awake c.note c.aux :=
    ⟨fun b _ => ⟨(h.licensed.suit.proper _).cal, fun _ => LiftsOn.const 0,
      fun hz => InRange.ne hz rfl⟩, fun _ _ _ _ => rfl⟩
  have stable := fun n (hn : n ∈ H.D) => (h.licensed.sound g).stable hn
  refine (h.licensed.openness g).closure awake stable ⟨fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl⟩ ?_
  intro m hm
  rw [show m = fun _ => 0 from funext fun b => (by ext n : 1; exact hm b n)]
  exact Pen.Hornet.stock_zero stable

end

/-! ## Score verifications -/

omit [HullTheory] in
theorem Film.Hall.safe (h : c.Hall H) (g : Foundation c.page H.D G) {m}
    (hm : H.Head (t := t) (c.silent G).raise m)
    (ha : c.line.accepts m) (b) :
    (pilot c.page (c.scene b.2)).Safe H.w (m b) := by
  refine (h.licensed.suit.proper b.2).safe h.w (.matrix fun i j => ?_) (hm.vac b) (ha b)
  obtain ⟨y, ⟨hy, _⟩, e⟩ := hm.ok i j
  have a : (fun x => y b.1 (b.2, x)) = fun x => m b x i j :=
    funext fun x => congrFun (congrFun e b.1) (0, b.2, x)
  exact a ▸ snap (g.uniform h.ok.down.zero hy b.1) b.2

variable {d : Page} {s : Scene}

omit [ArcTheory] [HullTheory] [ElemTheory] [Zoom] in
theorem cost (d : Page) : 300 * d.cost ≤ d.s 800000 := by
  unfold Page.cost
  widthprice []

variable [ClockTheory] [Axis.Theory]

theorem Proper.ok (h : Proper d s) {Λ : KC} (hΛ : Price 0 Λ) {w e : ℝ} (hw : d.s 800000 ≤ w)
    (he : 0 < e) (le : e ≤ d.s 50000) :
    (pilot d s).OK Λ w e where
  contracts := by
    have hs := h.stable (U := Set.univ) (fun _ _ => Set.subset_univ _)
    rw [Axis.Plan.above_univ] at hs
    exact (h.cal.contracts hs Λ hΛ).weaken ((cost d).trans hw) le he
  scaled := h.cal.scaled (fun _ _ _ => trivial)
  strict_zero := h.cal.fineM_zero
  strict_add := h.cal.fineM_coadd
  symm := h.cal.sane_symm
  shrinks := shrinks d s

theorem Film.Hall.single [FourierTheory] [IntegrationTheory] [Hull.SepTheory]
    [Lucid.LucidTheory] [Lucid.ScopeTheory]
    (h : c.Hall H) (g : Foundation c.page H.D G) : Compiles c H G where
  stage := h.stage g
  after := h.after g
  link := h.licensed.bridge g
  uniform := h.licensed.uniform g
  nominal := h.header g
  fit := by
    suffices line : c.line.Fit H (c.hum G) (c.silent G).raise by
      intro i
      have : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      subst i
      exact line
    have p := h.licensed.suit.proper
    exact {
      stable := fun _ _ _ _ => rfl
      ok := fun b _ => (p _).ok (h.lambda b) h.w h.ok.pos (by widthprice [h.gain])
      linear := fun _ _ => Tuning.linear _ _ _
      closure := h.closure g
      safe := fun hm ha b _ => h.safe g hm ha b
      optical := fun hm ha => h.optical_of g _ fun b =>
        ready (p _) (h.safe g hm ha b).gw (h.see _)
          (by widthprice [h.ow]) (by widthprice [h.gain]) }

/-! ## Raw guarantees -/

variable {W : Score.World} {U : Set K4}

theorem Proper.firm (h : Proper d s) (hΛ : Price 0 W.Λ)
    (hw : d.s 800000 ≤ W.w) (hu : Avg.Wide (d.s 160000) U) :
    (pilot d s).Firm W U :=
  ⟨_, _, (h.cal.contractsOn (h.stable hu) W.Λ hΛ).weaken ((cost d).trans hw) le_rfl
    (by widthprice [])⟩

omit [Axis.Theory] in
theorem Proper.lit [Lucid.ScopeTheory] (h : Proper d s) (ho : See d W.Ω)
    (hw : d.s 800000 ≤ W.w) :
    (pilot d s).Lit W :=
  fun _ hg _ _ => ⟨_, by widthprice [], Lucid.Scope.secures (ready h hg ho
    (by widthprice [hw]) le_rfl)⟩

theorem Proper.recovery (h : Proper d s)
    (hw : d.s 800000 ≤ W.w) (hu : Avg.Wide (d.s 160000) U) (q : ℝ) :
    ((receipt d s).step W).RecInv U q W.w := by
  intro g y B _ hv _ hd
  change (receipt d s).Vac W g y B at hv
  obtain ⟨a, ha, e⟩ := hv.fp
  have : a = 0 := ha.allow
  subst a
  obtain ⟨_, hb⟩ := hv.bound
  exact (h.cal.recover hv.gw (Axis.Plan.basic_of_sane hv.saneY) hv.strict hv.saneY.2
    hv.symm_B ⟨_, fun _ _ => hb _⟩ e (h.clear hu _) hd).mono (sub_le_sub_left ((cost d).trans hw) _)

end

/-!
# Transmission for the tone packet

Compare ADS bchirp. For inserting tones we need movement preservation
when earlier packets are added. We split tones into ray stripes. The
input along a ruling is fast and nonstationary on any nonzero ray in
use, so the pulse criterion applies (we won't even need to charge a
switch). The zero ray uses movement in the ground theory.
-/

section

open ZoomCalc DSL
open scoped Matrix

variable [Zoom] [Request] [Design] [Forecast]
variable {ρ β : Type} {d : Page}
variable {e : Palette β ρ}

/-! ## Common palette data -/

omit [Request] [Design] [Forecast] in
/-- For common palettes, installation in arbitrary ground rings
that admit uniforms (independent of `β`). -/
theorem setup_install
    {P : Ground β ρ → Prop} {r W}
    (admit : ∀ f, UniformZ r f → P (fun _ => f))
    (h : e.Installed W (fun f => ∀ b, UniformZ r (f b)))
    (same : ∀ b c, e.rule b = e.rule c)
    (c : β) : e.Installed W P := by
  let e' : Palette β ρ := ⟨e.band, fun _ => e.rule c⟩
  have eq : e = e' := by
    unfold e'
    conv_lhs => rw [show e = Palette.mk e.band e.rule from rfl]
    exact congrArg _ (funext (fun b => same b c))
  rw [eq] at h ⊢
  let H f := ∀ b, UniformZ r ((f : Ground β ρ) b)
  have feed {Y} (a : e'.Allows H Y) : e'.Allows P (fun _ => Y c) := by
    intro n
    obtain ⟨f, g, k⟩ := a n
    exact ⟨_, admit _ (g c), fun _ => k c⟩
  have band {Y} (a : Band W (e'.Allows H) Y) :
      Band W (e'.Allows P) (fun _ => Y c) :=
    ⟨feed a.val, fun h => feed (a.phase h)⟩
  exact {
    pad := fun n => admit _ (h.pad n c)
    jac := fun v i => feed (h.jac v i)
    inv_fst := fun v i => feed (h.inv_fst v i)
    inv_snd := fun v => feed (h.inv_snd v)
    stretch := feed h.stretch
    limit := fun side n => feed (h.limit side n)
    slope := band h.slope
    g := feed h.g
    gSlope := band h.gSlope }

/-! ## Nonstationarity -/

omit [Request] [Design] [Forecast] in
theorem unit_price {x : K} (hx : x ∈ Set.Icc 0 1) : Price 0 x := by
  zprice +sign [hx.1, hx.2]

omit [Request] [Design] [Forecast] in
theorem low_aff [ArcTheory] {w η} {c : Chart K} (h : Chart.Rich w η c)
    {a} (ha : 0 < c.light a) : Low η (difZ c.pos a (0, 1)) := by
  let x := c.pos a
  let v := difZ c.pos a (0, 1)
  have pad : 0 < c.pad x := (h.pad_at ha).symm ▸ ha
  rintro ⟨r, hr, (hv : Price r v)⟩
  have sm : High 0 (c.inverse x v) := by
    refine High.sum fun j _ => ?_
    rcases (h.share j x).1.eq_or_lt with eq|hj
    · rw [← eq, zero_smul]; exact .zero
    have e := h.dif_back pad hj (h := mon (-r) • v) (by zprice [hv])
    rw [((h.back _).holAt _).difZ_dir_smul] at e
    zprice [unit_price (h.share j x), e, hr]
  rw [show c.inverse x v = (0, 1) from h.inv_pos ha _] at sm
  have : High 0 (1 : K) := sm.snd
  zprice [this]

theorem nonstationary {s : Scene} (hs : Proper d s) {x j}
    (hf : OnFace d s j x) (v : K4) (low : Low (d.s 100) v)
    (q : Price (d.s 18000) (v ⬝ᵥ (s.nom x *ᵥ v))) :
    Low (d.s 12000) (s.p j x ⬝ᵥ v) := by
  have g := hs.healthy x
  let u := s.nom x *ᵥ v
  have e : (s.nom x)⁻¹ *ᵥ u = v := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul,
      Matrix.one_mulVec]
    exact isUnit_iff_ne_zero.mpr g.det_low.ne_zero
  have ul : Low (d.s 100) u := by
    intro h; apply low; rw [← e]; zprice [h, g.inv_price]
  obtain ⟨b, hb⟩ := exists_exact ul.ne_zero
  have le : b ≤ d.s 100 := by zprice [hb, ul]
  have uq : High (d.s 17000) (quadForm (s.nom x) u) := by
    rw [quadForm, e, dotProduct_comm]
    exact q.high (by widthprice [])
  have l := (Cone.clear g hb uq hf.exact.price hf.timelike.le hf.low
    (by widthprice [le])).1
  rw [Cone.D, e] at l
  exact l.mono (by widthprice [le])

/-- Data for transmission through one edge geometry, on a nonzero ray. -/
structure Run (d : Page) (m : (ρ → K) → Scene) (e : Palette β ρ) (j : Label)
    (w η cost : ℝ) : Prop where
  suit : Suit d m
  smooth : Smooth d m e
  quality : e.Quality w η cost
  le : w ≤ d.s 100 ∧ η ≤ d.s 100
  range : InRange d j
  int : CartInt j
  ray_eq : ray j = j

namespace Run

variable {m : (ρ → K) → Scene} {j : Label} {w η cost : ℝ}
variable (r : Run d m e j w η cost)
variable {u : ρ → K} {b : β}

-- Using the run proof as argument to keep parameters implicit.

def pitch (_ : Run d m e j w η cost) (b : β) (z : Stage ρ) :=
  (m z.1).p j z.2 ⬝ᵥ e.velocity b z.1 z.2

abbrev F (_ : Run d m e j w η cost) := (m 0).freq j
abbrev N (_ : Run d m e j w η cost) := (m 0).speed j

def swift (b : β) (z : Stage ρ) := r.F * r.pitch b z

include r

theorem fast : Fast d (m 0) j := r.range.fast r.int (r.suit.scale 0)
theorem freq : ExactPrice (-r.N) r.F := r.fast.freq
theorem lower : d.s 200000 ≤ r.N := r.fast.ge

variable [Finite ρ] [ChartTheory] [ArcTheory]

theorem pitch_low {x} (vis : Visible ((e.chart b u).pad x))
    (face : OnFace d (m u) j x) :
    Low (d.s 13000) (r.pitch b (u, x)) := by
  have v := r.quality.vision
  have g := (v.chart b).rich u
  obtain ⟨a, ha, hx⟩ : ∃ a, Visible ((e.chart b u).light a) ∧ (e.chart b u).pos a = x := by
    have h := g.sum_share vis.pos
    obtain ⟨l, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h.symm ▸ one_ne_zero)
    have hs := lt_of_le_of_ne (g.share l x).1 hne.symm
    exact ⟨_, by rw [g.light_back vis.pos hs]; exact vis, g.pos_back vis.pos hs⟩
  subst x
  have l := nonstationary (r.suit.proper _) face _
    ((low_aff g ha.pos).mono r.le.2) (r.smooth.glide _ _ _ ha)
  let c := e.chart b u
  let warp := e.warp b u
  have eq : e.velocity b u (c.pos a) =
      warp.stretch (warp.bend a) • difZ (e.chart b u).pos a (0, 1) :=
    v.velocity_pos ha.pos
  simp only [pitch]
  rw [eq, dotProduct_smul]
  exact (((v.warp b).rich u).low_stretch _ |>.mul l).mono (by widthprice [r.le])

/-! ## Probing speed -/

omit [ArcTheory] in
theorem pad (b n) :
    UniformZ (d.s 200) (fun z : Stage ρ => flare n ((e.chart b z.1).pad z.2)) :=
  (r.quality.vision.installed_uniform (W := 0) (r := d.s 200) le_rfl
    (by widthprice [r.le])).pad n b

theorem visible {z z' : Stage ρ} (hv : Visible ((e.chart b z.1).pad z.2))
    (hz : z' ∈ disc (d.s 200) z) : Visible ((e.chart b z'.1).pad z'.2) := by
  obtain ⟨n, hn⟩ := hv
  have h := ((r.pad b (n + 1)).hol z).high_sub_disc (fun _ _ => flare_price ..)
    hz mem_disc_self hz
  simp only [flare_next hn, zero_add, sub_self] at h
  exact ⟨n + 1, fun he => by zprice [h, he]⟩

section
variable [HullTheory]

theorem pitch_lifts (b) : Lifts (r.pitch b) := by
  unfold pitch dotProduct
  exact LiftsOn.sum fun i _ => ((r.suit.p j).lifts.apply i).mul
    ((r.quality.vision.velocity_lifts b).apply i)

def probe (n : ℕ) (μ : K) (ζ : K → KC) (b) (z : Stage ρ) :=
  flare n ((e.chart b z.1).pad z.2) * ζ (r.swift b z / μ)

theorem probe_width (n : ℕ) {ζ : K → KC} (h : UniformZ e.band ζ) {μ : K}
    (large : Low (-r.N + d.s 20000) μ) (b) :
    UniformZ (d.s 130000) (r.probe n μ ζ b) := by
  have hr : d.s 200 ≤ d.s 130000 := by widthprice []
  unfold probe swift
  simp only [div_eq_mul_inv]
  refine ⟨(r.pad b n).lifts.mul
    ((((LiftsOn.const _).mul (r.pitch_lifts b)).mul (.const _)).post h.lifts), ?_⟩
  intro z
  by_cases hv : Visible ((e.chart b z.1).pad z.2)
  case neg =>
    apply (Hol.const 0).congr
    intro y hy
    have he : flare n ((e.chart b y.1).pad y.2) = 0 := by
      by_contra he
      apply hv
      refine r.visible (z := y) ⟨n, he⟩ ?_
      change High _ (z - y)
      rw [← neg_sub]
      exact High.neg (disc_anti hr hy)
    simp only [he, zero_mul]
  have hp : Hol (r.pitch b) (disc (d.s 200) z) := by
    unfold pitch dotProduct
    refine Hol.sum fun i _ => Hol.mul (Hol.apply ?_ i) (Hol.apply ?_ i)
    · exact ((r.suit.p j).mono' (by widthprice [])).hol z
    · exact (r.quality.vision.velocity_hol hv).mono (disc_anti (by widthprice [r.le]))
  let f y := r.F * r.pitch b y * μ⁻¹
  have hol : Hol f (disc (d.s 200) z) := ((Hol.const _).mul hp).mul (.const _)
  have price : ∀ y ∈ disc (d.s 200) z, Price (-d.s 122000) (f y) := by
    intro y hy
    unfold f pitch
    have p := r.suit.p_price r.range.carrier y.1 y.2
    have v := r.quality.vision.velocity_price (r.visible hv hy).pos
    widthprice [r.le, p, v, r.freq, large]
  refine (((r.pad b n).mono' hr).hol z).mul
    ((h.hol (f z)).comp (hol.mono (disc_anti hr)) (fun y hy => ?_))
  exact (hol.high_sub_disc price (disc_anti hr hy) mem_disc_self hy).mono
    (by widthprice [r.smooth.band])

omit [HullTheory] in
theorem probe_zero (n : ℕ) {ζ : K → KC}
    (h : ∀ x, ζ x ≠ 0 → x ∈ Set.Icc (1 / 2) 2) {μ : K} (hne : μ ≠ 0)
    (small : High (-r.N + d.s 20000) μ) (b) {z : Stage ρ}
    (face : OnFace d (m z.1) j z.2) :
    r.probe n μ ζ b z = 0 := by
  rw [probe, swift]
  by_contra ne
  have low := r.pitch_low (b := b) ⟨n, left_ne_zero_of_mul ne⟩ face
  obtain ⟨ha, hb⟩ := h _ (right_ne_zero_of_mul ne)
  have he : Price 0 (r.F * r.pitch b z / μ) := by widthprice +sign [ha, hb]
  change Low (d.s 13000) (r.pitch b z) at low
  widthprice [he, hne, r.freq, low, small]

end

/-! ## Along a ruling -/

def path (e : Palette β ρ) (b : β) (u : ρ → K) (l : Launch K) (t : K) :=
  (e.chart b u).pos ((e.warp b u).unbend (l, t))

variable {l : Launch K} {t : K} (vis : Visible (Pulse.light e b u l t))

local notation "X" => path e b u l

include vis

omit [ArcTheory] in
theorem roads {q} (hq : w ≤ q) :
    Hol X (disc (q + η + w) t) ∧
    Set.MapsTo X (disc (q + η + w) t) (disc q (X t)) := by
  have g := r.quality.vision.chart b
  have f := r.quality.vision.warp b
  have h := f.maps_unbend (r := q + η)
    (add_nonneg (r.quality.nonneg.trans hq) r.quality.fee) (u, l, t)
  have k := (g.maps_embark hq vis).comp h
  have a : Set.MapsTo (fun y => (u, l, y)) (disc (q + η + w) t)
      (disc (q + η + w) (u, l, t)) :=
    fun _ hy => High.pair (by rw [sub_self]; exact .zero)
      (High.pair (by rw [sub_self]; exact .zero) hy)
  refine ⟨?_, fun _ hy => High.snd (k (a hy))⟩
  have hq₁ := hq.trans (le_add_of_nonneg_right r.quality.fee)
  have hq₂ := hq₁.trans (le_add_of_nonneg_right r.quality.nonneg)
  exact ((((g.embark.mono' hq₁).hol _).comp ((f.unbend.mono' hq₂).hol _) h).comp
    ((Hol.const u).pair ((Hol.const l).pair Hol.id)) a).snd

omit [ArcTheory] in
theorem roads' {q p} (hq : w ≤ q) (hle : q + η + w ≤ p) :
    Hol X (disc p t) ∧ Set.MapsTo X (disc p t) (disc q (X t)) :=
  ⟨(r.roads vis hq).1.mono (disc_anti hle),
    fun _ hy => (r.roads vis hq).2 (disc_anti hle hy)⟩

theorem d_path : HasDifZ X t 1 (e.velocity b u (X t)) := by
  have v := r.quality.vision
  have g := v.velocity_dif vis.pos
  simp only [Warp.unbend, ((v.warp b).rich u).slope_aff] at g
  have hol : HolAt X t := ⟨_, (r.roads vis le_rfl).1⟩
  rw [← show difZ X t 1 = e.velocity b u (X t) from g]
  exact hol.hasDifZ 1

omit vis [Finite ρ] [ChartTheory] [ArcTheory] in
theorem same_freq (u) : (m u).freq j = r.F := by
  rw [Scene.freq, r.suit.fixed u 0]
  rfl

omit vis [Finite ρ] [ChartTheory] [ArcTheory] in
theorem covector (u x) : (m u).k j x = (m u).p j x := by
  rw [Scene.k, Scene.p]
  split
  · rfl
  · rename_i h
    have hj : j 0 = 0 := by rw [← r.ray_eq, ray, ite_eq_right h, roll_head]
    rw [hj, mul_zero, zero_div, zero_smul, add_zero]

theorem d_phase :
    HasDifZ (fun y => (m u).phase j (X y)) t 1 (r.swift b (u, X t)) := by
  have c := r.suit.proper u
  have h := (r.d_path vis).comp ((c.phase j).holAt _)
  rw [(c.dphase _ _ _).difZ, r.same_freq, r.covector] at h
  exact h

omit vis [ChartTheory] in
theorem phase_sub {x y : K4}
    (h : High (d.s 125000) (y - x)) :
    Price (-r.N) ((m u).phase j y - (m u).phase j x) := by
  have g := (r.suit.proper u).phase j
  refine ((g.hol x).high_sub_of_difZ (p := -r.N - d.s 121000) ?_
    (disc_anti (by widthprice []) h) mem_disc_self h).price.mono (by widthprice [])
  intro z _ v hv
  rw [((r.suit.proper u).dphase _ _ _).difZ, r.same_freq, r.covector]
  widthprice [r.suit.p_price r.range.carrier u z, hv, r.freq]

abbrev width := 3 * r.N / 4
abbrev gain := 7 * r.N / 8

theorem residual [ElemTheory] :
    Hol (fun y => KC.wave ((m u).phase j (X y) - r.swift b (u, X t) * (y - t)))
      (disc r.width t) := by
  have hi : d.s 126000 ≤ r.width := by unfold width; widthprice [r.lower]
  obtain ⟨h, k⟩ := r.roads' vis (q := d.s 125000) (p := d.s 126000)
    (by widthprice [r.le]) (by widthprice [r.le])
  let f y := (m u).phase j (X y)
  let g y := f y - f t
  have hf : Hol f (disc (d.s 126000) t) :=
    (((r.suit.proper u).phase j).hol _).comp h
      (fun _ hy => disc_anti (by widthprice []) (k hy))
  have hg : Hol g (disc (d.s 126000) t) := hf.sub (.const _)
  have ha : HolAt g t := ⟨_, hg⟩
  have dif : difZ g t 1 = r.swift b (u, X t) :=
    ((r.d_phase vis).sub (.const _)).difZ.trans (sub_zero _)
  have price : ∀ y ∈ disc (d.s 126000) t, Price (-r.N) (g y) :=
    fun _ hy => r.phase_sub (k hy)
  refine (UniformZ.wave.hol (f t)).comp
    ((hf.mono (disc_anti hi)).sub ((Hol.const _).mul (Hol.id.sub (.const _)))) ?_
  intro y hy
  change High 0 ((f y - _ * (y - t)) - _)
  have hd := ha.difZ_dir_smul (y - t) 1
  rw [dif, smul_eq_mul, mul_one, smul_eq_mul, mul_comm] at hd
  have est := hg.price_sub_difZ_disc price (disc_anti hi hy) (High.price hy)
  rw [hd, show g t = 0 from sub_self _, sub_zero] at est
  rw [sub_right_comm]
  exact est.high (by unfold width; widthprice [r.lower])

variable [HullTheory]
variable [ElemTheory]
variable {α : Type} {κ : α → Type} {Y : Sheet β κ ρ}

structure Tuned (r : Run d m e j w η cost) (Y : Sheet β κ ρ) : Prop where
  face {b θ u x} : Y b (θ, u, x) ≠ 0 → OnFace d (m u) j x
  hol (b θ u x) :
    Hol (fun y => waveZ (-j) ((m u).shift y) * Y b (θ, u, y))
      (disc (r.N / 2) x)

/-- The beat condition: analytic after stripping linear phase,
and high speed where there is a signal. -/
theorem beat (s : Tuned r Y) (θ) :
    Pulse.Beat r.width r.gain (r.swift b (u, X t))
      (fun δ => KC.wave (-(r.swift b (u, X t) * δ)) * Y b (θ, u, X (t + δ))) := by
  obtain ⟨h, k⟩ := r.roads' vis (q := r.N / 2) (p := r.width)
    (by widthprice [r.le, r.lower]) (by unfold width; widthprice [r.le, r.lower])
  have add : Set.MapsTo (t + ·) (disc r.width 0) (disc r.width t) := by
    intro δ hδ
    simpa [disc] using hδ
  by_cases f : OnFace d (m u) j (X t)
  case neg =>
    right
    intro δ hδ
    refine mul_eq_zero_of_right _ ?_
    by_contra hn
    apply f
    refine r.suit.face r.range.carrier (z := (u, X (t + δ))) (z' := (u, X t))
      (High.pair (by rw [sub_self]; exact .zero) ?_) (s.face hn)
    rw [← neg_sub]
    exact High.neg (disc_anti (by widthprice [r.lower]) (k (add hδ)))
  left
  constructor
  · have eq : (e.chart b u).pad (X t) = Pulse.light e b u l t :=
      ((r.quality.chart b).legal u).pad_at vis.pos
    exact (r.freq.low.mul (r.pitch_low (eq.symm ▸ vis) f)).mono
      (by unfold gain; widthprice [r.lower])
  have a := (r.residual vis).mul ((s.hol b θ u _).comp h k)
  refine (a.comp ((Hol.const _).add Hol.id) add).congr ?_
  intro δ _
  dsimp only
  rw [add_sub_cancel_left, ← mul_assoc, waveZ_neg_left, waveZ,
      Scene.phase_eq, ← KC.wave_neg, ← KC.wave_add, ← sub_eq_add_neg, sub_right_comm, sub_self, zero_sub]

omit vis
variable [PulseTheory]

theorem transmit [Finite α] [∀ i, Finite (κ i)]
    (b₀ : β) {P : Ground β ρ → Prop} {V : Sheet β κ ρ → Prop}
    (basis : BasisSet P) (crew : Crew P V)
    (admit : ∀ f, UniformZ (d.s 130000) f → P (fun _ => f))
    (tune : ∀ f, V f → Tuned r f)
    (v : V Y) {op} (edge : op ∈ e.edges) : V (op Y) := by
  have inst : e.Installed e.band P :=
    setup_install admit (r.quality.vision.installed_uniform
      r.quality.band (by widthprice [r.smooth.band, r.le])) r.smooth.common b₀
  have gap : r.width + e.band < r.gain := by
    unfold width gain
    widthprice [r.lower, r.smooth.band]
  refine Pulse.transmit r.quality basis inst le_rfl crew v
    (Pulse.rotate_carrier crew.toStable) (Pulse.signal_carrier Y) ?_ gap edge
  intro n
  refine ⟨fun b z => r.swift b z.2, ?_, ?_, ?_, ?_⟩
  · intro b
    exact LiftsOn.id.snd.post ((LiftsOn.const r.F).mul (r.pitch_lifts b))
  · intro a b z; rw [Pulse.Action.shift_carrier]
  · intro ζ μ u h hn F vf
    change V (Ground.inert (r.probe (n + 1) μ ζ) * F)
    by_cases large : Low (-r.N + d.s 20000) μ
    · refine crew.mul ?_ vf
      have eq : r.probe (n + 1) μ ζ = fun _ => r.probe (n + 1) μ ζ b₀ := by
        funext b z
        unfold probe swift pitch Palette.chart Palette.velocity
        rw [r.smooth.common b b₀]
      rw [eq]
      exact admit _ (r.probe_width (n + 1) u large b₀)
    · suffices Ground.inert (r.probe (n + 1) μ ζ) * F = 0 by
        rw [this]; exact crew.toStable.zero
      funext b z
      change _ * F b z = 0
      by_cases hz : F b z = 0
      · exact mul_eq_zero_of_right _ hz
      exact mul_eq_zero_of_left
        (r.probe_zero _ h hn (not_not.mp large) b ((tune F vf).face hz)) _
  · intro b u l
    have cheap : Pulse.Cheap r.width e b u l := by
      unfold width
      exact Pulse.cheap r.quality (by widthprice [r.le, r.lower])
        (by widthprice [r.le, r.lower, r.smooth.band]) _ _ _
    right
    refine ⟨cheap, fun t ht θ => ?_⟩
    simp only [Pulse.Action.act_carrier]
    exact r.beat ⟨_, ht⟩ (tune Y v) θ

end Run

/-! ## Putting it through the grammar -/

namespace Film

open Hull

variable {t : Tune} {σ ι : Type} [Finite ρ] [ArcTheory] [HullTheory]
variable {c : Film t σ β ρ ι} {n : MI σ} {G : GroundGrammar σ β ρ}
variable {D} (h : c.Licensed D) (g : Foundation c.page D G) (hn : n ∈ D)
variable {j : Label}

include h g

omit [Finite ρ] [ArcTheory] [HullTheory] in
theorem base_admit (f) (hw : UniformZ (c.page.s 130000) f) :
    (c.hum G).base (fun _ => f) := by
  have hf := g.admit f hw
  exact mood_inert (charge_zero g.alg.down (fun _ _ => h.add))
    ((g.alg.stable g.alg.down.zero).good hf) hf

include hn

theorem crew (j : Label) :
    Crew (c.hum G).base (fun f => c.hum G n f ∧ c.Stripe n j f) := by
  have b := (h.sound g).crew hn (fun _ => h.uniform g hn)
  exact {
    toStable := c.stable_stripe n b.toStable j
    mul := fun u f => ⟨b.mul u f.1, f.2.inert_mul _⟩
    dx := fun f i => ⟨b.dx f.1 i, f.2.dx (b.hol f.1) i⟩
    hol := fun f => b.hol f.1 }

variable [IntegrationTheory] [FourierTheory]

omit [Finite ρ] [HullTheory] in
theorem tuned {w η cost} (r : Run c.page c.scene e j w η cost)
    (mask : back j = 0 ↔ c.charge n = 0) {f}
    (m : c.hum G n f) (s : c.Stripe n j f) :
    r.Tuned f where
  face ne := (s.clear m h h.lifts r.range.ne ne).2.2.face
  hol b θ u x := by
    let a : Stage ρ := (u, x)
    suffices t : Hol (fun z => waveZ (-j) (c.shift z) * f b (θ, z)) (disc (r.N / 2) a) from
      t.comp (f := fun x => (u, x)) ((Hol.const u).pair Hol.id)
        (fun _ hy => High.pair (by change High _ (u - u); rw [sub_self]; exact .zero) hy)
    have basic {q} (hq : c.page.s 160000 ≤ q) : ∀ y, G n y → Hol (y b) (disc q a) :=
      fun _ hy => ((g.uniform hn hy b).mono' hq).hol a
    by_cases eq : c.charge n = 0
    · exact s.soft m θ b (basic (by widthprice [r.lower])) eq
    · have hard : c.page.s 400000 ≤ r.N := r.fast.hard (mt mask.mp eq)
      exact (s.weak m h θ b a (basic (by widthprice [])) eq).mono
        (disc_anti (by widthprice [hard]))

variable [ChartTheory] [ElemTheory] [PulseTheory]

/-- Transmission on a nonzero stripe costs no ticket. -/
theorem stripe_fast {f} (m : c.hum G n f) (s : c.Stripe n j f)
    (nz : j ≠ 0) {b z} (ne : f b z ≠ 0)
    (he : Smooth c.page c.scene e) {op} (ed : op ∈ e.edges) :
    c.hum G n (op f) := by
  obtain ⟨int, ray, k⟩ := s.clear m h h.lifts nz ne
  obtain ⟨w, η, cost, hw, hη, -, quality⟩ := he.quality
  have r : Run c.page c.scene e j w η cost :=
    ⟨h.suit, he, quality, ⟨hw, hη⟩, k.range, int, ray⟩
  have basis := (h.sound g).basisSet (fun _ => h.uniform g g.alg.down.zero)
  exact (r.transmit b basis (crew h g hn j) (base_admit h g)
    (fun _ v => tuned h g hn r k.mask v.1 v.2) ⟨m, s⟩ ed).1

omit h g hn

variable {B : Score.Board t σ β ρ} {p : t.Color → Palette β ρ}
    {Gs : Ticket t.Color B.cap → GroundGrammar σ β ρ}

theorem Machine.edge [SepTheory] (M : c.Machine B p Gs)
    {i a m f} (en : Ticket.Enabled i a) (l : Move.Legal (p a).band m)
    (hn : n ∈ B.D) (fmem : c.hum (Gs (Ticket.step i a)) n f) :
    c.hum (Gs i) n ((p a).apply m f) := by
  have R := M.hall.licensed
  have st := (R.sound (M.foundation i)).stable hn
  have sm := M.smooth a
  have hull := stripe_hull R.badge.disjoint R.lifts ((M.theory.alg _).stable hn) fmem
  obtain ⟨_, _, _, _, _, _, q⟩ := sm.quality
  have norm := q.vision.normal_edge (κ := t.key) l.mem_edges
  refine hull.mapElim st norm ?_
  rintro Y ⟨hm, j, s⟩ _
  by_cases zero : Y = 0
  · subst Y
    exact (st.comap st (norm.on st)).zero.2
  obtain ⟨b, z, ne⟩ : ∃ b z, Y b z ≠ 0 := by
    by_contra! h
    exact zero (funext fun b => funext fun z => h b z)
  by_cases nz : j = 0
  case neg =>
    have fast := stripe_fast R (M.foundation _) hn hm s nz ne sm l.mem_edges
    exact Mood.mono fast fun _ => M.theory.mono (Ticket.step_le _ _) hn
  subst j
  -- Zero stripe: genuinely ground; charge the move on that theory.
  have neutral : c.charge n = 0 := by
    obtain ⟨k, hk, mode⟩ := hm.exists_mode R.lifts ne
    have zk := (ray_eq_zero k).mp (s.eq_ray hm R.lifts hk mode).symm
    obtain ⟨_, hp⟩ := hm.paid R.lifts hk mode
    exact hp.eq_zero_iff.mp (by rw [zk]; rfl)
  rw [show Y = (c.demod Y 0).inert from funext fun _ => funext fun _ => s.ground_zero hm _ _,
     Palette.apply_inert]
  have moved := M.theory.edge en l hn (hm.ground 0)
  exact mood_inert neutral (((M.theory.alg i).stable hn).good moved) moved

end Film
end

/-!
# Tone pilot symmetry

Orthogonal motion and conjugation of pilot fields. Compare the Fourier
symbols everywhere on matched points. Includes homogeneity of the
optical multiplier along the dilation (both momenta in range).
-/

section

open ZoomCalc Rotate
open scoped Matrix ComplexConjugate

namespace Symmetry

variable [Zoom] {s s' : Scene} {φ : Map} {U : Set K4} (h : Symmetry s s' φ U)
    {x} (hx : x ∈ U)

local notation "X" => φ.iso.pos x
local notation "R" => φ.iso.m

theorem dot (p v) : (R *ᵥ p) ⬝ᵥ (R *ᵥ v) = p ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.mulVec_mulVec, Iso.orth, Matrix.one_mulVec]

include h hx

theorem inv (p) : (s'.nom X)⁻¹ *ᵥ (R *ᵥ p) = R *ᵥ ((s.nom x)⁻¹ *ᵥ p) := by
  rw [Matrix.mulVec_mulVec, h.nom x hx, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
      Matrix.inv_eq_left_inv φ.iso.orth, Matrix.inv_eq_left_inv φ.iso.orth',
      mul_assoc, mul_assoc, Iso.orth, mul_one, Matrix.mulVec_mulVec]

theorem quad (r p) : s'.quad X (r • (R *ᵥ p)) = r ^ 2 * s.quad x p := by
  rw [Scene.quad, Matrix.mulVec_smul, h.inv hx, smul_dotProduct, dotProduct_smul,
      dot, smul_smul, smul_eq_mul, sq, Scene.quad]

theorem carrier (p) : s'.carrier X p = R *ᵥ s.carrier x p := by
  rw [Scene.carrier, Scene.carrier, h.scale, ← h.map x hx, Matrix.mulVec_smul,
      Matrix.transpose_mul, Matrix.mulVec_mulVec, ← mul_assoc, Iso.orth', one_mul]

theorem model (j) : ∃ ε : K, ε ^ 2 = 1 ∧
    s'.p (φ.freq false j) X = ε • (R *ᵥ s.p j x) ∧
    s'.omega (φ.freq false j) ^ 2 = s.omega j ^ 2 ∧
    KC.I * (s'.omega (φ.freq false j) : KC) = ε * (φ.scalar KC.I * (s.omega j : KC)) := by
  have bp : back (-j) = -back j := rfl
  have cn (p) : s.carrier x (-p) = -s.carrier x p := by
    rw [Scene.carrier, Scene.carrier, Matrix.mulVec_neg, smul_neg]
  rw [φ.scalar_apply, Map.freq]
  cases φ.star
  · refine ⟨1, by simp, ?_, ?_⟩
    · by_cases b : back j = 0 <;> simp [Scene.p, b, h.time_eq, h.carrier hx]
    · simp [Scene.omega, Scene.freq, h.scale]
  by_cases b : back j = 0
  · refine ⟨1, ?_⟩
    simp [Scene.p, Scene.omega, Scene.freq, h.scale, bp, b, h.time_eq]
  · refine ⟨-1, ?_⟩
    simp [Scene.p, Scene.omega, Scene.freq, h.scale, bp, b, h.carrier hx, cn, Matrix.mulVec_neg]

theorem metric : s'.metric X = φ.mat (s.metric x) := by
  have eq : (s.metric x).map φ.scalar = matrix (s.nom x) :=
    Matrix.ext fun _ _ => φ.scalar_ofK _
  rw [φ.mat_apply, eq]
  change matrix (s'.nom X) = _
  rw [h.nom x hx, map_mul, map_mul]
  rfl

variable [Request] [Design] [Forecast] {d : Page}

theorem vol (g : Proper d s) : Raw.vol s'.metric X = φ.scalar (Raw.vol s.metric x) := by
  rw [Raw.vol, Raw.vol, s'.metric_det, s.metric_det, h.nom x hx,
      Matrix.det_mul_comm, ← mul_assoc, Iso.orth, one_mul, ← KC.ofK_neg,
      KC.sqrt_ofK (neg_pos.mpr (g.healthy x).det_neg), φ.scalar_ofK]

theorem kernel (g : Proper d s) (j y) :
    cut d s' (φ.freq false j) X (φ.mat y) = φ.mat (cut d s j x y) ∧
    virtual d s' (φ.freq false j) X (φ.mat y) = φ.mat (virtual d s j x y) := by
  obtain ⟨ε, he, hp, hw, -⟩ := h.model hx j
  have iq' : iq d s' (φ.freq false j) X = iq d s j x := by
    rw [iq, iq, Scene.sq, hp, h.quad hx, he, one_mul, Scene.sq]
  have hv : v d s' (φ.freq false j) X = ε • (R *ᵥ v d s j x) := by
    rw [v, v, hp, Matrix.mulVec_smul, h.inv hx, iq', smul_comm, Matrix.mulVec_smul]
  have e : (ε : KC) * ε = 1 := by rw [← KC.ofK_mul, ← sq, he, KC.ofK_one]
  have b (p) : vec (ε • (R *ᵥ p)) = (ε : KC) • φ.vec (vec p) := by
    unfold vec
    rw [φ.vec_ofK]
    exact funext fun i => KC.ofK_mul ε ((R *ᵥ p) i)
  rw [cut, cut, virtual, virtual, hp, hv, b, b]
  refine ⟨Heater.map_cut φ e _ _ _, ?_⟩
  rw [φ.mat_smul, ← Heater.map_virtual φ e, φ.scalar_ofK, iq', h.metric hx, h.vol hx g,
      map_inv₀, map_mul, map_pow, φ.scalar_ofK, ← KC.ofK_pow, hw, KC.ofK_pow]

variable (d) {r : K} (hr : r ≠ 0) {P : K4}
    (a : ExactPrice 0 P) (b : ExactPrice 0 (r • (φ.iso.m *ᵥ P)))

include hr a b
local notation "P'" => (r • (R *ᵥ P))

omit h hx in
theorem radial : r ^ 2 * rad d P' = rad d P := by
  rw [rad_exact d a, rad_exact d b, smul_dotProduct, dotProduct_smul, dot,
      smul_smul, smul_eq_mul, ← sq, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hr), one_mul]

theorem cutoff : χ d s' (X, P') = φ.scalar (χ d s (x, P)) := by
  simp only [χ, φ.scalar_ofK, cap_exact d a, cap_exact d b, h.quad hx]
  rw [← mul_assoc, mul_comm _ (r ^ 2), radial d hr a b]

omit h hx in
theorem focusing {ε : K} (he : ε ^ 2 = 1) (D) :
    r * focus d P' (ε * (r * D)) = ε * focus d P D := by
  rw [focus, focus, cap_exact d a, cap_exact d b, ← radial d hr a b,
      mul_pow, he, one_mul (_ ^2), mul_pow, ← mul_assoc (rad _ _) (_ ^ 2),
      mul_comm _ (r ^ 2)]
  ring

theorem multiplier (j) : (r : KC) * response d s' (φ.freq false j) (X, P') =
    φ.scalar (response d s j (x, P)) := by
  obtain ⟨ε, he, hp, -, hw⟩ := h.model hx j
  have l : divisor s' (φ.freq false j) X P' = ε * (r * divisor s j x P) := by
    rw [divisor, hp, smul_dotProduct, Matrix.mulVec_smul, h.inv hx,
        dotProduct_smul, dot]
    rfl
  have en : (ε : KC) ≠ 0 := by
    have : (ε : KC) ^ 2 = 1 := by rw [← KC.ofK_pow, he, KC.ofK_one]
    intro e
    simp [e] at this
  simp only [response, l, hw, map_mul, φ.scalar_ofK, map_inv₀, map_ofNat]
  rw [mul_left_comm, ← KC.ofK_mul, focusing d hr a b he, KC.ofK_mul,
      mul_assoc _ _ 2, mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ en]
end Symmetry

open Lucid

variable [Zoom] [Request] [Design] [Forecast] {d : Page} {s s' : Scene} {Y Ω Ω' : Avg.Port}

theorem lifts_input {f} (g : (microscope d s).Good Ω f) {z} (hz : z ∈ Ω) :
    Lifts (fun t => f (t, z)) := by
  obtain ⟨_, hl, -⟩ := g.regular z hz
  exact hl.comp (.pair .id (.const z)) (fun _ _ => mem_disc_self (x := z))

variable [FourierTheory]

theorem lifts_J {f w}
    (fee : (microscope d s).Sees Ω (response d s) w)
    (g : (microscope d s).Good Ω f) {z} (hz : z ∈ Ω) :
    Lifts (fun t => Scope.paint (response d s) f (t, z)) := by
  simp only [Scope.paint_apply]
  refine lifts_synthZ ((fee.lifts z hz).mul
    ((lifts_fourierCoeffZ (lifts_input g hz)).mono (Set.subset_univ _)))
    ⟨-d.s 135000, fun j hj hn => ?_⟩
  by_cases e : j = 0
  · subst j; exact Price.zero
  suffices hf : InRange d j from hf.price
  by_contra h
  exact hn (mul_eq_zero_of_right _ (g.pass.vanish hz hj e (.inl h)))

variable [ArcTheory] [ElemTheory] [HullTheory] [IntegrationTheory] [ClockTheory]
variable [ScopeTheory] [Axis.Theory]

theorem rotation {φ : Map} {U r}
    (hs : Proper d s) (hs' : Proper d s') (o : See d Ω) (o' : See d Ω')
    (a : Y ⊆ Ω) (b : Set.MapsTo (φ.lift r) Y Ω') (m : Set.MapsTo Prod.fst Y U)
    (sym : Symmetry s s' φ U) (hr : r ≠ 0) :
    PilotMatch φ U Y r false Ω Ω' (pilot d s) (pilot d s') := by
  constructor
  · apply OpsMatch.of_horn hs.cal hs'.cal
    · intro j _ f f' _ _ h x hx _
      change cut _ _ _ _ (f' _) = _
      rw [h hx]
      exact (sym.kernel hx hs _ _).1
    · intro j _ f f' _ _ h x hx _
      change virtual _ _ _ _ (f' _) = _
      rw [h hx]
      exact (sym.kernel hx hs _ _).2
  have p {z} (hz : z ∈ Y) := o.momentum z (a hz)
  have p' {z} (hz : z ∈ Y) := o'.momentum _ (b hz)
  constructor
  · exact fun _ hz => sym.cutoff (m hz) d hr (p hz) (p' hz)
  · exact fun _ _ => (map_zero φ.mat).symm
  intro f f' hf hf' h
  have g : (microscope d s).Good Ω f := hf.admit.good
  have g' : (microscope d s').Good Ω' f' := hf'.admit.good
  have l := (fees hs o le_rfl).toSees
  have l' := (fees hs' o' le_rfl).toSees
  change WaveMatch _ _ _ _ _ (Scope.paint _ f) (Scope.paint _ f')
  refine WaveMatch.of_mode ?_ (fun _ hz => lifts_J l g (a hz)) ?_
    (fun _ hz => lifts_J l' g' (b hz)) ?_
  · intro z _
    simp only [Scope.paint_apply]
    exact periodicZ_synthZ _
  · intro z _
    simp only [Scope.paint_apply]
    exact periodicZ_synthZ _
  intro j hj z hz
  have mul : algebraMap K KC r * response d s' (φ.freq false j) (φ.lift r z) =
      φ.scalar (response d s j z) :=
    sym.multiplier (m hz) d hr (p hz) (p' hz) j
  rw [Scope.mode_paint l g (a hz) hj,
      Scope.mode_paint l' g' (b hz) (φ.cartInt_freq_of _ hj),
      h.mode (fun _ hv => lifts_input g (a hv)) hj hz, map_mul, ← mul,
      Algebra.smul_def, Algebra.smul_def, pow_one, map_pow]
  ring

end

/-!
# Tone packet compiler: proof
-/

open ZoomCalc

public theorem compiler
    [ArcTheory] [ElemTheory] [FourierTheory] [IntegrationTheory]
    [ClockTheory] [HullTheory] [Hull.SepTheory] [Lucid.LucidTheory]
    [Lucid.ScopeTheory] [DSL.ChartTheory] [PulseTheory] [Axis.Theory] :
    Theory where
  single := Film.Hall.single
  silence h := Film.silent_ground (fun _ _ => h.add)
  inserts h := h.insert_of (fun _ g => (h.hall.single g).fit) h.edge
  unwind h m slot u := h.strip m slot _ u
  unwind_tint h := h.strip_tint
  active a b := χ_one a b
  snapshot := Suit.proper
  shift := Suit.shift
  shift_move := Suit.shift_move
  inv := Suit.inv
  motion := Proper.motion
  rotate := rotation
  firm := Proper.firm
  lit := Proper.lit
  recovery := Proper.recovery

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Tuning.compiler

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tuning
