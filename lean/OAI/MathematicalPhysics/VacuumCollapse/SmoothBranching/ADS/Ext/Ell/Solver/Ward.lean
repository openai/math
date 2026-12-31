module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Solver.Glide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.SolverTools
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.LightTools

/-!
# Light-response estimates, the slide, and editing

We package nondegeneracy, analyticity, lifting and symmetry conditions
for working with perturbed stationary metrics on the belt. The estimates
come from two-jet prices and grading.

* Control the change of the wave-map gauge `DeT.w` as a compact vector
  source under compact edits of the metric.
* Verify the hypotheses of the local sliding theorem and obtain the
  global sliding theorem for compact responses.
* Construct the source after any compact edit. For this we run a short
  priced arc through the original and edited jets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Solver

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc AxK Cal EE.Spot Filter
open scoped Matrix

section

/-! ## Sequential closure of the compact-source condition -/

section

variable [Zoom] {w : ℝ} {s : ℕ → KFieldM} {x : KFieldM}

omit [Zoom] in
private theorem lim_eq {A : Type} [Prices A] [AddCommGroup A] [PriceGroup A]
    {f g : ℕ → A} {x y} (h : LimZ atTop f x) (g' : LimZ atTop g y)
    (e : ∀ n, f n = g n) : x = y :=
  h.uniq ((funext e).symm ▸ g')

theorem lim_support {W} (h : Convs s x)
    (hs : ∀ n, Function.support (s n) ⊆ W) :
    Function.support x ⊆ W :=
  Function.support_subset_iff'.mpr fun y hy =>
    lim_eq (h.limZ.apply y) (.const 0) fun n => Function.support_subset_iff'.mp (hs n) y hy

theorem lim_source [ArcTheory] (h : Convs s x) (hs : ∀ n, KSourceM w (s n)) :
    KSourceM w x where
  symm y :=
    lim_eq (f := fun n => (s n y)ᵀ)
      (fun p => (h p).mono (fun _ a i j => a y j i))
      (h.limZ.apply y) (fun n => (hs n).symm y)
  toric y := ⟨
    fun t => lim_eq (h.limZ.apply _) (h.limZ.apply _) fun n => ((hs n).toric y).time t,
    fun z => lim_eq (h.limZ.apply (rot z y))
      (((LimZ.const (rotM z)).mul (h.limZ.apply y)).mul (.const (rotM z)ᵀ))
      fun n => ((hs n).toric y).axial z⟩
  rev y :=
    lim_eq (h.limZ.apply (rev y)) (((LimZ.const revM).mul (h.limZ.apply y)).mul (.const revM))
      (fun n => (hs n).rev y)
  lifts := LiftsOn.limit fun p =>
    let ⟨n, hn⟩ := (h p).exists
    ⟨s n, (hs n).lifts, fun y _ => hn.apply y⟩
  hol y _ ha hm := arc_of_convs (fun n => (hs n).hol y ha hm)
    (fun _ _ => h.limZ.apply _)
  support := lim_support h (fun n => (hs n).support)

end

/-! ## Ward -/

variable [Zoom] {p q r w : ℝ} {h a Λ : K} {S k g b : KFieldM} {H : KFieldV}
  {x : KV 4}

/-- Fleet of well-behaved metrics on the belt (a conserved width). -/
structure Ward (w : ℝ) (g : KFieldM) : Prop where
  width : 0 ≤ w
  hol : ∀ {x}, x ∈ kBelt → Hol g (disc w x)
  lift : LiftsOn g kBelt
  nd : ∀ {x}, x ∈ kBelt → ND (g x)
  symm : ∀ {x}, x ∈ kBelt → (g x).IsSymm
  toric : ∀ {x}, x ∈ kBelt → ToricAt g x
  rev : ∀ {x}, x ∈ kBelt → ReversibleAt g x

theorem discB [AxK.Theory] (hw : 0 ≤ w) (hx : x ∈ kBelt) : disc w x ⊆ kBelt :=
  (disc_anti hw).trans (kBelt_disc hx)

theorem evB [AxK.Theory] (hx : x ∈ kBelt) : ∀ᶠ y in nhdsZ x, y ∈ kBelt :=
  (eventually_high_nhdsZ 0).mono (fun _ h => kBelt_disc hx h)

theorem Ward.holAt (d : Ward w g) (hx : x ∈ kBelt) : HolAt g x :=
  (d.hol hx).atZ (.disc ..)

theorem Ward.metric [AxK.Theory] (d : Ward w g) (hx : x ∈ kBelt) : IsMetricAt g x :=
  ⟨niceM_zoom.mpr (d.holAt hx), (evB hx).mono (fun _ => d.symm), (d.nd hx).ne⟩

theorem Ward.mono (d : Ward w g) (h : w ≤ r) : Ward r g :=
  { d with width := d.width.trans h, hol := fun hx => (d.hol hx).mono (disc_anti h) }

theorem Ward.bl [KerrK.Theory] [Cal.ZoomTheory] (ha : High 0 a) : Ward 0 (KerrK.bl a) where
  width := le_rfl
  hol hx := bl_hol ha hx
  lift := bl_lift ha
  nd hx := bl_nd ha hx
  symm hx := (bl_metric ha hx).isSymm
  toric hx := KerrK.toric_bl (bl_outer ha hx)
  rev hx := KerrK.rev_bl (bl_outer ha hx)

theorem Ward.add [ArcTheory] (d : Ward w g) (s : KSourceM w k)
    (sm : ∀ x ∈ kBelt, High 0 (k x)) : Ward w (g + k) where
  width := d.width
  hol hx := (d.hol hx).add (s.hol _)
  lift := d.lift.add (s.lifts.mono (Set.subset_univ _))
  nd hx := (d.nd hx).move (by rw [Pi.add_apply, add_sub_cancel_left]; exact sm _ hx)
  symm hx := (d.symm hx).add (s.symm _)
  toric hx := {
    time t := congrArg₂ (· + ·) ((d.toric hx).time t) ((s.toric _).time t)
    axial z := by
      simp only [Pi.add_apply, (d.toric hx).axial z, (s.toric _).axial z, mul_add, add_mul]
  }
  rev hx := by
    unfold ReversibleAt
    simp only [Pi.add_apply, mul_add, add_mul]
    exact congrArg₂ _ (d.rev hx) (s.rev _)

/-! ## Nondegeneracy for light responses -/

section

private theorem empty_light (h0 : LightCore w h a) : Light w h a 0 0 0 := by
  refine ⟨h0, ⟨⟨fun _ => rfl, fun _ => ⟨fun _ => rfl, ?_⟩, ?_⟩, .const _, fun _ => .const _, ?_⟩,
    ⟨⟨fun _ _ => rfl, ?_, ?_⟩, .const _, fun _ => .const _, ?_⟩,
    .zero, ⟨1, zero_lt_one, fun _ _ _ _ => .zero⟩, ⟨1, zero_lt_one, fun _ _ => .zero,
      fun _ _ _ _ _ => ?_⟩⟩
  · simp
  · simp [ReversibleAt]
  · simp
  · simp
  · simp
  · simp
  · rw [D_zoom, Pi.zero_def, difZ_const]
    exact .zero

variable [KRespond] [LightTheory] (l : Light w h a Λ S H)
include l

theorem lamp : ∃ p > 0, KX h p (kcr h a Λ S H - kcr h a 0 0 0) := by
  obtain ⟨p,hp,cp⟩ := l.cosmo
  obtain ⟨q,hq,s⟩ := l.highS
  obtain ⟨r,hr,t⟩ := l.highH
  let m := min p (min q r)
  have sq : m ≤ q := (min_le_right ..).trans (min_le_left ..)
  have tr : m ≤ r := (min_le_right ..).trans (min_le_right ..)
  refine ⟨m, lt_min hp (lt_min hq hr), LightTheory.lip l (empty_light l.toLightCore) ?_ ?_ ?_⟩
  all_goals rw [sub_zero]
  · exact cp.mono (min_le_left ..)
  · exact fun _ hx _ e => (s _ hx _ e).mono (by gcongr)
  · exact ⟨fun _ hx => (t.bound _ hx).mono tr,
      fun i _ hx _ e => (t.der i _ hx _ e).mono (by gcongr)⟩

theorem lantern (hx : x ∈ kBelt) : High 0 (kcr h a Λ S H x - KerrK.bl a x) :=
  let ⟨_,hp,d⟩ := lamp l
  LightTheory.zero l.toLightCore hx ▸ (d.bound _ hx).high hp

theorem Ward.response [ArcTheory] [KerrK.Theory] [Cal.ZoomTheory] :
    Ward w (kcr h a Λ S H) where
  width := (l.high.lt l.width).le
  hol hx := (LightTheory.sol l).hol _ hx
  lift := (LightTheory.sol l).lifts
  nd hx := (bl_nd l.spin hx).move (lantern l hx)
  symm hx := ((LightTheory.sol l).metric _ hx).isSymm
  toric := (LightTheory.sol l).toric _
  rev := (LightTheory.sol l).rev _

end

/-! ## Grades for Christoffels and w, and an interpolation trick -/

section

variable {c f : K → K}

theorem Bill.mul (h : Bill p c) (k : Bill q f) : Bill (p+q) (fun t => c t * f t) :=
  h.smul k

theorem Bill.mul₀ (h : Bill 0 c) (k : Bill q f) : Bill q (fun t => c t * f t) :=
  zero_add q ▸ h.mul k

theorem Bill.sum {f : K → Fin 4 → K} (h : ∀ i, Bill p (fun t => f t i)) :
    Bill p (fun t => ∑ i, f t i) :=
  ⟨.sum (fun i _ => (h i).arc), fun _ ht => .sum (fun i _ => (h i).price _ ht)⟩

private theorem half_pay : Bill 0 (fun _ => (EE.half : K)) := by
  simpa only [EE.half, map_inv₀, map_ofNat] using Bill.const (Price.real EE.half)

end

section
variable {E : Type} [Prices E] [Arcs E]

theorem Bill.pi {f : K → Fin 4 → E} (h : ∀ i, Bill p (fun t => f t i)) : Bill p f :=
  ⟨fun i => (h i).arc, fun _ ht i => (h i).price _ ht⟩

variable [AddCommGroup E] [Module K E] [Cart E] {f u : K → E} {x y : E}

theorem Bill.sub (h : Bill p f) (k : Bill p u) : Bill p (fun t => f t - u t) :=
  ⟨h.arc.sub k.arc, fun _ ht => (h.price _ ht).sub (k.price _ ht)⟩

theorem Bill.jump [ArcTheory] (h : Bill q f) (hp : 0 < p) :
    Price (p + q) (f (mon p) - f 0) := by
  rw [add_comm]
  exact h.arc.price_sub h.price ((Price.mon _).high hp) zero_mem_delta
    (by rw [sub_zero]; exact .mon _)

/-- Through x at 0 and y at the monomial. -/
def hinge (p : ℝ) (x y : E) (t : K) : E :=
  x + t • (mon (-p) • (y - x))

omit [Prices E] [Arcs E] [Cart E] in
theorem hinge_zero : hinge p x y 0 = x := by simp [hinge]

omit [Prices E] [Arcs E] [Cart E] in
theorem hinge_one : hinge p x y (mon p) = y := by
  rw [hinge, mon_neg, smul_inv_smul₀ (mon_pos p).ne', add_sub_cancel]

theorem hinge_high (g : Price (p+q) (y-x)) {t} (ht : t ∈ delta) :
    High q (hinge p x y t - x) := by
  rw [hinge, add_sub_cancel_left]
  obtain ⟨r,hr,a⟩ := (show High 0 t from ht)
  exact (a.smul ((Price.mon _).smul g)).high
    (by rw [neg_add_cancel_left]; exact lt_add_of_pos_left _ hr)

theorem hinge_bill (h : Price q x) (g : Price (p+q) (y-x)) :
    Bill q (hinge p x y) :=
  ⟨.add (.const _) (.smul .id (.const _)), fun _ ht => by
    simpa only [sub_add_cancel] using (hinge_high g ht).price.add h⟩

end

section
variable [ArcTheory] {m n : KM} {m₀ : K → KM} {d : K → Fin 4 → KM}

omit [ArcTheory] in
theorem Solid.const (h : ND m) : Solid (fun _ => m) := ⟨.const _, fun _ _ => h⟩

theorem hinge_solid (h : ND m) (g : Price p (n-m)) : Solid (hinge p m n) :=
  let g' := g.mono (add_zero p).le
  ⟨(hinge_bill h.price g').arc, fun _ ht => h.move (hinge_high g' ht)⟩

theorem christ_bill (h : Solid m₀) (g : Bill q d) :
    Bill q (fun t => EE.christ (m₀ t)⁻¹ (d t)) := by
  refine .pi (fun i => .pi (fun j => .pi (fun k => ?_)))
  unfold EE.christ
  exact half_pay.mul₀ (.sum (fun l => (h.inv.entry i l).mul₀
    ((((g.apply j).entry k l).add ((g.apply k).entry j l)).sub ((g.apply l).entry j k))))

theorem christ_jump {d d' : Fin 4 → KM} (hp : 0 < p)
    (h : ND m) (k : Price q d) (g : Price p (n-m)) (l : Price (p+q) (d'-d)) :
    Price (p+q) (EE.christ n⁻¹ d' - EE.christ m⁻¹ d) := by
  simpa only [hinge_zero, hinge_one] using
    (christ_bill (hinge_solid h g) (hinge_bill k l)).jump hp

abbrev KM3 := Fin 4 → Fin 4 → Fin 4 → K

theorem w_bill {C B : K → KM3} (h : Solid m₀) (g : Bill q C) (b : Bill q B) :
    Bill q (fun t => m₀ t *ᵥ DeT.trace (m₀ t)⁻¹ (C t - B t)) := by
  refine .pi (fun i => ?_)
  simp only [Matrix.mulVec, dotProduct, DeT.trace]
  apply Bill.sum
  intro j
  apply (h.bill.entry i j).mul₀
  exact .sum (fun k => .sum (fun l => (h.inv.entry k l).mul₀
    ((((g.sub b).apply j).apply k).apply l)))

theorem w_jump {e d d' : Fin 4 → KM} {b} (hp : 0 < p) (h : ND m) (hb : ND b)
    (k : Price q d) (bk : Price q e) (g : Price p (n-m)) (l : Price (p+q) (d'-d)) :
    let B := EE.christ b⁻¹ e
    Price (p+q) (n *ᵥ DeT.trace n⁻¹ (EE.christ n⁻¹ d' - B)
      - m *ᵥ DeT.trace m⁻¹ (EE.christ m⁻¹ d - B)) := by
  have hm := hinge_solid h g
  simpa only [hinge_zero, hinge_one] using (w_bill hm
    (christ_bill hm (hinge_bill k l)) (christ_bill (.const hb) (.const bk))).jump hp

end

/-! ## Derivatives on a width disc -/

section

variable [ArcTheory]

theorem payD {E : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]
    {f : KV 4 → E} (hf : Hol f (disc w x))
    (hp : ∀ y ∈ disc w x, Price p (f y)) {y} (hy : y ∈ disc w x) (i : Fin 4) :
    Price (p-w) (D i f y) := by
  rw [← add_zero p]
  refine hf.price_difZ_disc hp hy (fun j => ?_)
  rw [Pi.single_apply]
  split
  · exact .one
  · exact .zero

variable [Cal.ZoomTheory]

theorem dm_pay (hg : Hol g (disc w x)) (hp : ∀ y ∈ disc w x, Price p (g y)) :
    Price (p-w) (dm g x) := by
  intro i
  rw [dm_eq (hg.atZ (.disc ..))]
  exact payD hg hp mem_disc_self _

variable [AxK.Theory]

theorem Ward.dm_pay (d : Ward w g) (hx : x ∈ kBelt) : Price (-w) (dm g x) := by
  rw [← zero_sub]
  exact Solver.dm_pay (d.hol hx) (fun _ hy => (d.nd (discB d.width hx hy)).price)

theorem Ward.pay (d : Ward w g) (e : Ward w b)
    (hp : 0 < p) (pk : Price p k) (hx : x ∈ kBelt) (hk : Hol k (disc w x)) :
    Price (p-w) (DeT.w (g+k) b x - DeT.w g b x) := by
  rw [sub_eq_add_neg p w]
  refine w_jump hp (d.nd hx) (e.nd hx) (d.dm_pay hx) (e.dm_pay hx)
    (by rw [Pi.add_apply, add_sub_cancel_left]; exact pk _) ?_
  have h : dm (g+k) x = dm g x + dm k x :=
    dm_add (d.metric hx).nice (niceM_zoom.mpr (hk.atZ (.disc ..)))
  rw [h, add_sub_cancel_left, ← sub_eq_add_neg]
  exact Solver.dm_pay hk (fun _ _ => pk _)

variable {y : K → KV 4}

omit [AxK.Theory] [ArcTheory] [Cal.ZoomTheory] in
theorem Ward.solid (d : Ward w g) (hx : x ∈ kBelt) (a : Arc y)
    (m : Set.MapsTo y delta (disc w x)) (b : disc w x ⊆ kBelt) :
    Solid (fun t => g (y t)) :=
  ⟨d.hol hx a m, fun _ ht => d.nd (b (m ht))⟩

theorem Ward.pay_conn (d : Ward w g) (hx : x ∈ kBelt) (a : Arc y)
    (m : Set.MapsTo y delta (disc w x)) :
    Bill (-w) (fun t => christ g (y t)) := by
  have b := discB d.width hx
  refine christ_bill (d.solid hx a m b) ⟨?_, fun _ ht => d.dm_pay (b (m ht))⟩
  intro i
  exact ((d.hol hx).hol_difZ_const (.disc ..) _ a m).congr
    (fun _ ht => (dm_eq (d.holAt (b (m ht))) i).symm)

theorem Ward.hol_conn (d : Ward w g) (hx : x ∈ kBelt) : Hol (christ g) (disc w x) :=
  fun _ a m => (d.pay_conn hx a m).arc

theorem Ward.hol_w (d : Ward w g) (e : Ward w b) (hx : x ∈ kBelt) :
    Hol (DeT.w g b) (disc w x) :=
  fun _ a m => (w_bill (d.solid hx a m (discB d.width hx))
    (d.pay_conn hx a m) (e.pay_conn hx a m)).arc

end

/-! ## Lift and covariance -/

open Ultra

theorem Ward.lift_inv (d : Ward w g) : LiftsOn (fun x => (g x)⁻¹) kBelt :=
  let ⟨f, h⟩ := d.lift
  ⟨fun y => (f y)⁻¹, fun _ hx _ hy => (h hx hy).inv_mat (d.nd hx).ne⟩

section

variable [TransferTheory] [FilterTheory] [AxK.Theory] [Cal.ZoomTheory]

theorem Ward.lift_dm (d : Ward w g) : LiftsOn (dm g) kBelt := by
  have m := d.lift.difZ_local (fun _ hx => ⟨discB d.width hx, d.hol hx⟩)
  exact .pi (fun i => (m.comp (.pair .id (.const (Pi.single i 1))) (fun _ hx => ⟨hx,trivial⟩)).congr
    (fun _ hx => (dm_eq (d.holAt hx) i).symm))

theorem Ward.lift_conn (d : Ward w g) : LiftsOn (christ g) kBelt := by
  have m := d.lift_dm
  refine .pi (fun i => .pi (fun j => .pi (fun k => ?_)))
  unfold christ EE.christ
  exact .mul (.const _) (.sum (fun l _ => (d.lift_inv.entry i l).mul
    ((((m.apply j).entry k l).add ((m.apply k).entry j l)).sub ((m.apply l).entry j k))))

theorem Ward.lift_w (d : Ward w g) (e : Ward w b) : LiftsOn (DeT.w g b) kBelt := by
  have m := d.lift_conn.sub e.lift_conn
  refine .pi (fun i => ?_)
  simp only [DeT.w, Matrix.mulVec, dotProduct, DeT.trace]
  exact .sum (fun j _ => (d.lift.entry i j).mul (.sum (fun k _ => .sum (fun l _ =>
    (d.lift_inv.entry k l).mul (((m.apply j).apply k).apply l)))))

end

/-- Extension by zero for supported fields. -/
theorem extend_lifts [AxK.Theory] {E R : Type} [Reps E R] [AddCommGroup E] [AddCommGroup R]
    [RepsGroup E R] {v : KV 4 → E}
    (h : LiftsOn v kBelt) (z : ∀ x ∉ kSourceAnn, v x = 0) : Lifts v := by
  classical
  obtain ⟨f,h⟩ := h
  refine ⟨fun y => if y ∈ sourceAnn then f y else 0, ?_⟩
  intro x _ y hx
  by_cases m : Ev (y ∈ sourceAnn)
  · exact (h (kBelt_sourceAnn hx m) hx).congr (m.mono fun g => (ite_eq_left g).symm)
  · rw [z _ (fun g => m (kSourceAnn_raw hx g))]
    exact Reads.zero.congr ((ev_not.mpr m).mono fun g => (ite_eq_right g).symm)

/-- Rigid axis symmetry. -/
private structure Axis (f : KV 4 → KV 4) (M : KM) : Prop where
  iso : M * Mᵀ = 1
  jac : ∀ x, Jac f x = M
  hol : Hol f Set.univ
  belt : ∀ x, f x ∈ kBelt ↔ x ∈ kBelt
  cov : ∀ {g : KFieldM} {x}, ToricAt g x → ReversibleAt g x → g (f x) = M * g x * Mᵀ

variable [AxK.Theory]

private theorem ax_t (t : K) : Axis (shiftT t) 1 where
  iso := by simp
  jac := jac_shiftT _
  hol := by
    suffices h : ∀ u : K → KFieldV, Hol (Function.uncurry u) Set.univ → Hol (u t) Set.univ from
      h _ hol_shiftT
    exact fun _ hu _ a _ => hu (.pair (.const t) a) (fun _ _ => trivial)
  belt _ := kBelt_shiftT _
  cov i _ := by rw [i.time, one_mul, Matrix.transpose_one, mul_one]

private theorem ax_rot (z : K) : Axis (rot z) (rotM z) where
  iso := by rw [transpose_rotM, ← rotM_add, add_neg_cancel, rotM_zero]
  jac := jac_rot _
  hol := hol_rot_const _
  belt _ := kBelt_rot _
  cov i _ := i.axial z

private theorem ax_r : Axis rev revM where
  iso := by rw [transpose_revM, revM_mul_self]
  jac := jac_rev
  hol := hol_rev
  belt _ := kBelt_rev
  cov _ h := by rw [transpose_revM]; exact h

private theorem Axis.act [Cal.ZoomTheory] [GaugeTheory] {f M} (a : Axis f M)
    (d : Ward w g) (e : Ward w b) (hx : x ∈ kBelt) :
    DeT.w g b (f x) = M *ᵥ DeT.w g b x := by
  have c : IsChartAt f x := by
    refine ⟨niceV_zoom.mpr (a.hol.atZ .univ), ?_⟩
    rw [a.jac]
    intro h
    have r := congrArg Matrix.det a.iso
    rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at r
    exact zero_ne_one r
  have i := mul_eq_one_comm.mp a.iso
  have fix {g} (d : Ward w g) : g =ᶠ[hood x] EE.Spot.pull f g := by
    rw [hood_zoom]
    filter_upwards [evB hx] with y hy
    rw [EE.Spot.pull, EE.pull, jac_self, a.jac, a.cov (d.toric hy) (d.rev hy),
      mul_assoc Mᵀ, mul_assoc _ Mᵀ M, i, mul_one, ← mul_assoc, i, one_mul]
  have m := (a.belt _).mpr hx
  rw [(c.reduced (d.metric m) (fix d)).w_pull (e.metric m) (fix e),
    Reduced.pullOne, jac_self, a.jac, Matrix.mulVec_mulVec, a.iso, Matrix.one_mulVec]

/-! ## Assembling the supported difference -/

omit [AxK.Theory] in
private theorem dm_local {g'} (e : g =ᶠ[nhdsZ x] g') : dm g x = dm g' x := by
  ext i j k
  exact difZ_congr (f := fun y => g y j k) (g := fun y => g' y j k)
    (e.mono fun _ h => congrArg (fun m => m j k) h) _

theorem extend_hol {E : Type} [Arcs E] [Zero E] {v : KV 4 → E}
    (hw : 0 ≤ w) (h : ∀ x ∈ kBelt, Hol v (disc w x)) (z : ∀ x ∉ kSourceAnn, v x = 0)
    (x) : Hol v (disc w x) := by
  by_cases hx : x ∈ kBelt
  · exact h _ hx
  · exact (Hol.const 0).congr (fun _ hy => (z _ (fun a =>
      kBelt_disc_compl hx (disc_anti hw hy) (kSourceAnn_subset a))).symm)

variable [Cal.ZoomTheory]

private theorem w_off (s : KSourceM w k) (hx : x ∉ kSourceAnn) :
    DeT.w (g+k) b x = DeT.w g b x := by
  have e : g + k =ᶠ[nhdsZ x] g := by
    filter_upwards [ev_kSourceAnn_compl hx] with y hy
    have h : k y = 0 := not_ne_iff.mp fun h => hy (s.support h)
    rw [Pi.add_apply, h, add_zero]
  have m : (g+k) x = g x := by
    rw [← hood_zoom] at e
    exact without_expected_type hood_self e
  unfold DeT.w christ
  rw [m, dm_local e]

variable [ArcTheory] [GaugeTheory] [TransferTheory] [FilterTheory]

theorem Ward.gap (d : Ward w g) (e : Ward w b)
    (hp : 0 < p) (s : KSourceM w k) (pk : Price p k) :
    let v := DeT.w (g+k) b - DeT.w g b
    KSourceV w v ∧ Price (p-w) v := by
  intro v
  have f := d.add s (fun x _ => (pk x).high hp)
  have z x (hx : x ∉ kSourceAnn) : v x = 0 :=
    sub_eq_zero.mpr (w_off s hx)
  have n x (hx : x ∉ kBelt) := z x (fun h => hx (kSourceAnn_subset h))
  have A {u M} (a : Axis u M) x : v (u x) = M *ᵥ v x := by
    by_cases hx : x ∈ kBelt
    · dsimp only [v]
      rw [Pi.sub_apply, Pi.sub_apply,
        a.act f e hx, a.act d e hx, Matrix.mulVec_sub]
    · rw [n x hx, n _ ((a.belt _).not.mpr hx), Matrix.mulVec_zero]
  have symm : KSymV v :=
    ⟨fun x t => (A (ax_t t) x).trans (Matrix.one_mulVec _), fun t => A (ax_rot t), A ax_r⟩
  refine ⟨⟨symm, extend_lifts ((f.lift_w e).sub (d.lift_w e)) z,
    extend_hol d.width (fun _ hx => (f.hol_w e hx).sub (d.hol_w e hx)) z,
    fun _ h => of_not_not fun hx => h (z _ hx)⟩, ?_⟩

  intro x
  by_cases hx : x ∈ kBelt
  · exact d.pay e hp pk hx (s.hol x)
  · rw [n x hx]
    exact .zero

/-- Wave-map gauge change under a compact edit. -/
theorem wGap [KRespond] [LightTheory] [KerrK.Theory]
    (l : Light w h a Λ S H) (hp : 0 < p)
    (s : KSourceM w k) (pk : Price p k) :
    let g := kcr h a Λ S H
    let v := DeT.w (g+k) (KerrK.bl a) - DeT.w g (KerrK.bl a)
    KSourceV w v ∧ Price (p-w) v :=
  let d := Ward.response l
  d.gap ((Ward.bl l.spin).mono d.width) hp s pk

end

/-! ## Two-jet prices -/

variable [Zoom] {p q r w : ℝ} {h a Λ : K} {S k f g b : KFieldM} {H H' : KFieldV}
  {x y : KV 4}

/-- The last grade of a priced X jet is cheaper by `q/2`. -/
structure Toll (p q : ℝ) (j : Jet KM) : Prop where
  val : Price p j.1
  first : Price p j.2.1
  second : Price (p - q/2) j.2.2

theorem atX (t : KX h p g) (hx : x ∈ kBelt) (R : Radius h x q) :
    Toll p q (jet g x) :=
  ⟨t.bound _ hx, fun i => (t.der i).bound _ hx, fun i j => (t.der j).der i _ hx q R⟩

theorem ofX (hp : 0 < h)
    (t : ∀ x ∈ kBelt, ∀ q, Radius h x q → Toll p q (jet g x)) :
    KX h p g :=
  ⟨fun x hx => let ⟨_,R⟩ := Radius.total hp x; (t x hx _ R).val, fun i =>
    ⟨fun x hx => let ⟨_,R⟩ := Radius.total hp x; (t x hx _ R).first i,
      fun j _ hx _ R => (t _ hx _ R).second j i⟩⟩

abbrev Stake := KV 4 × (Fin 4 → KV 4)

structure Ticket (p q : ℝ) (s : Stake) : Prop where
  val : Price p s.1
  first : Price (p - q/2) s.2

def stub (H : KFieldV) (x : KV 4) : Stake := (H x, fun i => D i H x)

theorem atY1 (t : KY1 h p H) (hx : x ∈ kBelt) (R : Radius h x q) :
    Ticket p q (stub H x) :=
  ⟨t.bound _ hx, fun i => t.der i _ hx _ R⟩

theorem ofY1 (hp : 0 < h)
    (t : ∀ x ∈ kBelt, ∀ q, Radius h x q → Ticket p q (stub H x)) :
    KY1 h p H :=
  ⟨fun x hx => let ⟨_,R⟩ := Radius.total hp x; (t x hx _ R).val,
    fun i _ hx _ R => (t _ hx _ R).first i⟩

variable {s t : Stake} {j k' : Jet KM}

theorem Toll.mono (u : Toll p q j) (h : r ≤ p) : Toll r q j :=
  ⟨u.val.mono h, u.first.mono h, u.second.mono (by gcongr)⟩

theorem Toll.add (u : Toll p q j) (v : Toll p q k') : Toll p q (j+k') :=
  ⟨u.val.add v.val, u.first.add v.first, u.second.add v.second⟩

theorem Ticket.mono (u : Ticket p q s) (h : r ≤ p) : Ticket r q s :=
  ⟨u.val.mono h, u.first.mono (by gcongr)⟩

theorem Ticket.add (u : Ticket p q s) (v : Ticket p q t) : Ticket p q (s+t) :=
  ⟨u.val.add v.val, u.first.add v.first⟩

theorem Ticket.sub (u : Ticket p q s) (v : Ticket p q t) : Ticket p q (s-t) :=
  ⟨u.val.sub v.val, u.first.sub v.first⟩

section
variable {E : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]
  {u v : KV 4 → E}

theorem D_event (e : u =ᶠ[nhdsZ x] v) (i) : D i u x = D i v x :=
  difZ_congr e _

theorem jet_event (e : u =ᶠ[nhdsZ x] v) : jet u x = jet v x :=
  Prod.ext (eq_of_eventuallyEq_nhdsZ e) (Prod.ext (funext (D_event e)) (funext fun i => funext fun j =>
    D_event ((eventually_eventually_nhdsZ e).mono fun _ h => D_event h j) i))

theorem stub_event (e : H =ᶠ[nhdsZ x] H') : stub H x = stub H' x :=
  Prod.ext (eq_of_eventuallyEq_nhdsZ e) (funext (D_event e))

end

theorem stub_sub [ArcTheory] (u : HolAt H x) (v : HolAt H' x) :
    stub (H-H') x = stub H x - stub H' x :=
  congrArg (fun j => (j.1, j.2.1)) (jet_sub u v)

theorem hol_H (s : KSourceV w H) : HolAt H x := (s.hol x).atZ (.disc ..)

/-! ## Prices for light responses -/

theorem H_ticket (l : Light w h a Λ S H) (hx : x ∈ kBelt) (R : Radius h x q) :
    Ticket 0 q (stub H x) :=
  let ⟨_, hp, t⟩ := l.highH
  (atY1 t hx R).mono hp.le

section
variable [ArcTheory] [AxK.Theory] [KerrK.Theory] [Cal.ZoomTheory]

theorem bl_toll (ha : High 0 a) (hx : x ∈ kBelt) (hq : 0 ≤ q) :
    Toll 0 q (jet (KerrK.bl a) x) := by
  have d := Ward.bl ha
  have F {y} (hy : y ∈ disc 0 x) i : Price 0 (D i (KerrK.bl a) y) := by
    simpa using payD (d.hol hx) (fun _ hm => (d.nd (kBelt_disc hx hm)).price) hy i
  exact ⟨(d.nd hx).price, F mem_disc_self, fun i j =>
    (payD ((d.hol hx).hol_difZ_const (.disc ..) _) (fun _ hy => F hy j)
      mem_disc_self i).mono
      (sub_le_sub_left (by positivity) _)⟩

variable [KRespond] [LightTheory]

theorem light_toll (l : Light w h a Λ S H) (hx : x ∈ kBelt) (R : Radius h x q) :
    Toll 0 q (jet (kcr h a Λ S H) x) := by
  have bw := Ward.bl l.spin
  have pw := Ward.response l
  obtain ⟨_, hp, t⟩ := lamp l
  have j := (atX t hx R).mono hp.le
  have e : kcr h a Λ S H - kcr h a 0 0 0 =ᶠ[nhdsZ x]
      fun y => kcr h a Λ S H y - KerrK.bl a y := by
    filter_upwards [evB hx] with y hy
    rw [Pi.sub_apply, LightTheory.zero l.toLightCore hy]
  rw [jet_event e, jet_sub (pw.holAt hx) (bw.holAt hx)] at j
  simpa only [sub_add_cancel] using
    j.add (bl_toll l.spin hx (R.nonneg l.pos.le hx l.high.price))

end

/-! ## Verification for slides -/

section
variable {V : K → KV 4 → KV 4}

theorem hub_moves [ArcTheory] {E : Type} [Arcs E] {f : KV 4 → E}
    (s : Slide p x V) (h : Hol f (disc p x)) : Moves p x V f :=
  fun _ hy => h (.add (.const _) (slide_arc s hy)) (fun _ ht => slide_mem s ht hy)

private theorem to_hol [ArcTheory] {E : Type} [AddCommGroup E] [Module K E]
    [Prices E] [Arcs E] [Cart E] {f : KV 4 → E}
    (h : ∀ {V}, Slide p x V → Moves p x V f) : Hol f (disc p x) := by
  intro z a m
  have y := m zero_mem_delta
  have s : Slide p x (fun t _ => z t - z 0) :=
    ⟨fun _ b g => (a.comp b.fst (fun _ ht => (g ht).1)).sub (.const _),
      fun _ _ => sub_self _, fun _ ht _ _ =>
        ((mem_disc.mp (m ht)).sub_trans (mem_disc.mp y).sub_symm).price⟩
  simpa only [add_sub_cancel] using h s _ y

variable [AxK.Theory]

theorem Ward.stat (d : Ward w g) (hx : x ∈ kBelt) : D 0 g x = 0 := by
  rw [D_zoom, ← dt_eq]
  refine Eq.trans (difZ_congr_line (g := fun _ => g x) (y := x) (w := dt)
    (.of_forall (fun t => ?_))) (difZ_const _ _ _)
  exact shiftT_eq_add_smul t x ▸ (d.toric hx).time t

variable (l : Light w h a Λ S H) (hp : 0 ≤ p) (hx : x ∈ kBelt) (u : Patch h p x)
include l hp hx u

private theorem site (hy : y ∈ disc p x) :
    ∃ q, y ∈ kBelt ∧ Radius h y q ∧ 0 ≤ q ∧ -2*p ≤ 0 - q/2 :=
  let hy' := discB hp hx hy
  let ⟨q, R⟩ := Radius.total l.pos y
  ⟨q, hy', R, R.nonneg l.pos.le hy' l.high.price, by
    linarith only [R.patch l.pos.le hp (u.disc hy)]⟩

private theorem site_metric (d : Ward r g)
    (c : ∀ y ∈ kBelt, High 0 (g y - KerrK.bl 0 y))
    (t : ∀ y ∈ kBelt, ∀ q, Radius h y q → 0 ≤ q → Toll 0 q (jet g y)) :
    SlideMetric p r x g where
  lift := d.lift.mono (discB hp hx)
  hol _ hy := d.hol (discB hp hx hy)
  metric _ hy := d.metric (discB hp hx hy)
  close _ hy := c _ (discB hp hx hy)
  first _ hy i :=
    let ⟨_,hy,R,k,_⟩ := site l hp hx u hy
    ((t _ hy _ R k).first i).mono (neg_nonpos.mpr hp)
  second _ hy i j :=
    let ⟨_,hy,R,k,b⟩ := site l hp hx u hy
    ((t _ hy _ R k).second i j).mono b

variable [ArcTheory] [KerrK.Theory] [Cal.ZoomTheory] [KRespond] [LightTheory]

private theorem hearth :
    SlideEq p (max p w) x (kcr h a Λ S H) (KerrK.bl a) Λ S H where
  pos := hp
  belt := hx
  width := le_max_left ..
  stationary _ hy := (Ward.response l).stat (discB hp hx hy)

  metric := site_metric l hp hx u ((Ward.response l).mono (le_max_right ..))
    (fun _ hy => (lantern l hy).sub_trans (bl_high l.spin hy mem_disc_self))
    (fun _ hy _ R _ => light_toll l hy R)
  refMetric := site_metric l hp hx u ((Ward.bl l.spin).mono (hp.trans (le_max_left ..)))
    (fun _ hy => bl_high l.spin hy mem_disc_self) (fun _ hy _ _ => bl_toll l.spin hy)
  holS y _ := (l.sourceS.hol y).mono (disc_anti (le_max_right ..))
  holH y _ := (l.sourceH.hol y).mono (disc_anti (le_max_right ..))
  cosmo := l.cosmo.price
  priceS _ hy :=
    let ⟨_,hy,R,_,b⟩ := site l hp hx u hy
    let ⟨_,k,t⟩ := l.highS
    (t _ hy _ R).mono (b.trans (sub_le_sub_right k.le _))
  priceH _ hy :=
    let ⟨_,hy,R,_⟩ := site l hp hx u hy
    (H_ticket l hy R).val.mono (neg_nonpos.mpr hp)
  firstH _ hy i :=
    let ⟨_,hy,R,_,b⟩ := site l hp hx u hy
    ((H_ticket l hy R).first i).mono b
  solved := fun _ hy => (LightTheory.sol l).solves (discB hp hx hy)

private theorem hearth_moves [LocalSlideTheory]
    (s : Slide p x V) (ms : Moves p x V S) (mh : Moves p x V H) :
    Glides p x V (kcr h a Λ S H) :=
  LocalSlideTheory.glides (hearth l hp hx u) s
    (hub_moves s ((bl_hol l.spin hx).mono (disc_anti hp))) ms mh

end

omit [Zoom] in
theorem makeSlide [ArcTheory] [AxK.Theory] [KerrK.Theory] [Cal.ZoomTheory]
    [KRespond] [LightTheory] [LocalSlideTheory] : SlideTheory where
  glides l _ _ hp hx u := hearth_moves l hp hx u
  hol l _ _ hp hx u s h := to_hol fun m =>
    (hearth_moves l hp hx u m (hub_moves m s) (hub_moves m h)).moves

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Ell.Solver.makeSlide

/-! ## Density slots -/

private def wire (Λ : K) (b : Jet KM) (s : Stake) (j : Jet KM) : KM :=
  denSlot (rt j.1.det) Λ b s.1 s.2 j

section

private theorem Toll.sheet [ArcTheory] (u : Toll 0 q j) (d : ND j.1)
    (hq : 0 ≤ q) (v : Toll p q (k' - j)) :
    Sheet (-q/4) (hinge p j k') := by
  have eq : -q/4 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) (by norm_num)
  refine ⟨hinge_solid d v.val, hinge_bill (u.first.mono eq)
    (v.first.mono (add_le_of_nonpos_right eq)), hinge_bill (u.second.mono ?_)
      (v.second.mono ?_)⟩
  all_goals exact le_of_eq (by ring)

private theorem wire_jump [ArcTheory] [ElemTheory] {b}
    (hl : Price 0 Λ) (hp : 0 < p) (hq : 0 ≤ q)
    (u : Toll 0 q j) (d : ND j.1) (v : Toll p q (k' - j))
    (e : Ticket 0 q s) (c : Ticket p q (t - s)) (a : Toll 0 q b) (z : ND b.1) :
    Price (p-q/2) (wire Λ b t k' - wire Λ b s j) := by
  have eq : -q/4 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) (by norm_num)
  have eq₂ : 2*(-q/4) ≤ 0 - q/2 := le_of_eq (by ring)
  have pay : Bill (2*(-q/4)) (fun a => wire Λ b (hinge p s t a) (hinge p j k' a)) := by
    refine den_bill (.const (hl.mono (mul_nonpos_of_nonneg_of_nonpos (by norm_num) eq)))
      ⟨.const z, .const (a.first.mono eq), .const (a.second.mono eq₂)⟩ ?_ ?_
      (u.sheet d hq v)
    · exact hinge_bill (e.val.mono eq) (c.val.mono (add_le_of_nonpos_right eq))
    · exact hinge_bill (e.first.mono eq₂) (c.first.mono (le_of_eq (by ring)))
  rw [show p-q/2 = p+2*(-q/4) by ring]
  simpa only [hinge_zero, hinge_one] using pay.jump hp

end

section
variable [ArcTheory]

private theorem billD {E : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]
    {f : KV 4 → E} (hf : Hol f (disc w x))
    (hp : ∀ y ∈ disc w x, Price p (f y)) {y} (a : Arc y) (m : Set.MapsTo y delta (disc w x)) (i) :
    Bill (p - w) (fun t => D i f (y t)) :=
  ⟨hf.hol_difZ_const (.disc ..) _ a m, fun _ ht => payD hf hp (m ht) i⟩

variable [AxK.Theory]

theorem Ward.sheet (d : Ward w g) (hx : x ∈ kBelt)
    {y} (a : Arc y) (m : Set.MapsTo y delta (disc w x)) :
    Sheet (-w) (fun t => jet g (y t)) := by
  have b := discB d.width hx
  have h := d.hol hx
  have c : ∀ y ∈ disc w x, Price 0 (g y) := fun _ hy => (d.nd (b hy)).price
  refine ⟨d.solid hx a m b, .pi (fun i => (billD h c a m i).mono (by simp)),
    .pi (fun i => .pi (fun j => ?_))⟩
  exact (billD (h.hol_difZ_const (.disc ..) _) (fun _ hy => payD h c hy j) a m i).mono
    (le_of_eq (by ring))

variable [ElemTheory]

private theorem wire_hol (hl : Price 0 Λ) (d : Ward w g) (e : Ward w b)
    (s : KSourceV w H) (c : ∀ x ∈ kBelt, Price 0 (H x)) (hx : x ∈ kBelt) :
    Hol (fun y => wire Λ (jet b y) (stub H y) (jet g y)) (disc w x) := by
  intro y a m

  have nw := neg_nonpos.mpr d.width
  have p : ∀ y ∈ disc w x, Price (-w) (H y) := fun _ hy =>
    (c _ (discB d.width hx hy)).mono nw
  have h := s.hol x
  exact (den_bill (.const (hl.mono (mul_nonpos_of_nonneg_of_nonpos (by norm_num) nw)))
    (e.sheet hx a m) ⟨h a m, fun _ ht => p _ (m ht)⟩
    (.pi (fun i => (billD h p a m i).mono (le_of_eq (by ring))))
    (d.sheet hx a m)).arc

end

/-! ## Edit -/

private theorem bright [ArcTheory] (l : Light w h a Λ S H)
    (s : KSourceV w H') (hp : 0 < p) (c : KY1 h p (H'-H)) :
    ∃ r > 0, KY1 h r H' := by
  obtain ⟨q,hq,t⟩ := l.highH
  refine ⟨_, lt_min hp hq, ofY1 l.pos (fun _ hx _ R => ?_)⟩
  have h := atY1 c hx R
  rw [stub_sub (hol_H s) (hol_H l.sourceH)] at h
  simpa only [sub_add_cancel] using
    (h.mono (min_le_left ..)).add ((atY1 t hx R).mono (min_le_right ..))

theorem offAnn {E : Type} [Zero E] {f : KV 4 → E}
    (s : Function.support f ⊆ kSourceAnn) (hx : x ∉ kSourceAnn) : f x = 0 :=
  not_ne_iff.mp (fun h => hx (s h))

variable [ArcTheory] [AxK.Theory] [ElemTheory] [KerrK.Theory] [Cal.ZoomTheory]
  [KRespond] [LightTheory] [FeedEdit] [GaugeTheory]

private theorem edit (l : Light w h a Λ S H)
    (hp : 0 < p) (s : KSourceM w k) (c : KX h p k)
    (s' : KSourceV w H') (c' : KY1 h p (H'-H)) :
    let g := kcr h a Λ S H + k
    ∃ S', Light w h a Λ S' H' ∧ KY h p (S' - S) ∧
      kSolves a Λ S' H' g ∧ Set.EqOn (kcr h a Λ S' H') g kBelt := by
  classical
  intro g
  let f := kcr h a Λ S H
  let b := KerrK.bl a
  have d : Ward w f := .response l
  have e : Ward w b := (Ward.bl l.spin).mono d.width
  have o : Ward w g := d.add s (fun _ hx => (c.bound _ hx).high hp)
  let J x := wire Λ (jet b x)

  let S' x := if x ∈ kBelt then J x (stub H' x) (jet g x) else 0
  have nw x (hx : x ∈ kBelt) : S' x = J x (stub H' x) (jet g x) := ite_eq_left hx
  have old x (hx : x ∈ kBelt) : S x = J x (stub H x) (jet f x) :=
    ((LightTheory.sol l).solves hx).symm.trans
      (den_eq (d.metric hx) (e.metric hx) (hol_H l.sourceH))
  have sol : kSolves a Λ S' H' g := fun _ hx =>
    (den_eq (o.metric hx) (e.metric hx) (hol_H s')).trans (nw _ hx).symm
  have off x (hx : x ∉ kSourceAnn) : S' x = 0 := by
    by_cases hy : x ∈ kBelt
    · have r : H' =ᶠ[nhdsZ x] H := (ev_kSourceAnn_compl hx).mono fun _ h =>
        (offAnn s'.support h).trans
          (offAnn l.sourceH.support h).symm
      have t : g =ᶠ[nhdsZ x] f := (ev_kSourceAnn_compl hx).mono fun y h => by
        have m : k y = 0 := offAnn s.support h
        show f y + k y = _
        rw [m, add_zero]
      rw [nw x hy, stub_event r, jet_event t, ← old x hy]
      exact offAnn l.sourceS.support hx
    · exact ite_eq_right hy
  have supp : Function.support S' ⊆ kSourceAnn :=
    fun _ h => of_not_not fun hx => h (off _ hx)
  obtain ⟨lift,sy⟩ := FeedEdit.certify l hp s c s' c' S' supp sol
  have br := bright l s' hp c'

  have hol : ∀ x, Hol S' (disc w x) := by
    obtain ⟨_,hr,c⟩ := br
    apply extend_hol d.width _ off
    intro x hx
    exact (wire_hol l.cosmo.price o e s' (fun _ hx => (c.bound _ hx).mono hr.le) hx).congr
      (fun _ hy => (nw _ (discB d.width hx hy)).symm)
  have est : KY h p (S'-S) := by
    intro x hx q R
    have hq := Radius.nonneg R l.pos.le hx l.high.price
    have a' := atY1 c' hx R
    rw [stub_sub (hol_H s') (hol_H l.sourceH)] at a'
    rw [Pi.sub_apply, nw x hx, old x hx]
    refine wire_jump l.cosmo.price hp hq (light_toll l hx R) (d.nd hx) ?_
      (H_ticket l hx R) a' (bl_toll l.spin hx hq) (e.nd hx)
    change Toll p q (jet g x - jet f x)
    rw [← jet_sub (o.holAt hx) (d.holAt hx), show (fun y => g y - f y) = k from add_sub_cancel_left f k]
    exact atX c hx R
  have l' : Light w h a Λ S' H' := by
    obtain ⟨r,hr,t⟩ := l.highS
    refine ⟨l.toLightCore, ⟨sy,lift,hol,supp⟩, s', l.cosmo, ⟨_, lt_min hp hr, ?_⟩, br⟩
    intro x hx q R
    simpa only [Pi.sub_apply, sub_add_cancel] using
      ((est x hx q R).mono (sub_le_sub_right (min_le_left ..) _)).add
        ((t x hx q R).mono (sub_le_sub_right (min_le_right ..) _))
  exact ⟨S', l', est, sol, LightTheory.edit l l' s ⟨p,hp,c⟩ sol⟩

private theorem compareEdit {S' : KFieldM} (l : Light w h a Λ S H)
    (l' : Light w h a Λ S' H') (s : KSourceM w k) (c : ∃ p > 0, KX h p k) :
    let g := kcr h a Λ S H + k
    KY h q (DeT.redDen Λ (vol g) g (KerrK.bl a) H' - S') →
    KX h q (kcr h a Λ S' H' - g) := by
  intro g err
  obtain ⟨p,hp,b⟩ := c
  obtain ⟨r,hr,t⟩ := l.highH
  obtain ⟨u,hu,v⟩ := l'.highH
  have ck : KX h (min p (min r u)) k :=
    ofX l.pos (fun _ hx _ R => (atX b hx R).mono (min_le_left ..))
  have ch : KY1 h (min p (min r u)) (H'-H) := by
    refine ofY1 l.pos (fun _ hx _ R => ?_)
    rw [stub_sub (hol_H l'.sourceH) (hol_H l.sourceH)]
    exact (((atY1 v hx R).mono (min_le_right ..)).sub
      ((atY1 t hx R).mono (min_le_left ..))).mono (min_le_right ..)
  obtain ⟨s',m,-,sol,e⟩ := edit l (lt_min hp (lt_min hr hu)) s ck l'.sourceH ch
  have est : KY h q (S'-s') := by
    intro x hx r R
    rw [Pi.sub_apply, ← sol hx]
    exact (err x hx r R).sub_symm
  have z : KY1 h q (H'-H') := by
    rw [sub_self]
    refine ⟨fun _ _ => .zero, fun _ _ _ _ _ => ?_⟩
    rw [D_zoom, Pi.zero_def, difZ_const]
    exact .zero

  have lip := LightTheory.lip l' m (by rw [sub_self]; exact .zero) est z
  refine ofX l.pos (fun x hx r R => ?_)
  have m := atX lip hx R
  have t : kcr h a Λ S' H' - kcr h a Λ s' H' =ᶠ[nhdsZ x] kcr h a Λ S' H' - g := by
    filter_upwards [evB hx] with y hy
    rw [Pi.sub_apply, Pi.sub_apply, e hy]
  rwa [jet_event t] at m

omit [Zoom] in
theorem makeLightTools : LightToolsTheory where
  update := edit
  compare := compareEdit

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Ell.Solver.makeLightTools

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Solver
