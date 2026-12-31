module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Spy.Interpolate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyKmanBridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.ExteriorEllSSTools
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.CollarGaussTheory

/-!
# Calculus of small deformations

We use Taylor reasoning on the space of deformations (`Page`). Our
analytic operators here are characterised just by preservation of the
finite-dimensional disc tests with uniform price bounds (`Windowed`).
This file draws some basic consequences in the form useful for
gauge invariance and readout.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Spy

set_option autoImplicit false

@[expose] public section

noncomputable section
section
open ZoomCalc hiding wide
open AxK Ext SS Kiosk
open scoped Matrix FastAdd

section
variable [Zoom]

variable {E : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]
  {w q r : ℝ} {F : Page → E}

variable {ι : Type} [Fintype ι] {d d' : Page} {r' : ℝ}

def combo (u : ι → Page) : (ι → K) →ₗ[K] Page where
  toFun x := ∑ i, x i • u i
  map_add' x y := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]; rfl

@[simp] lemma combo_single [DecidableEq ι] (u : ι → Page) (i : ι) (a : K) :
    combo u (Pi.single i a) = a • u i := by
  simp [combo, Pi.single_apply, ite_smul]

theorem combo_paid {u : ι → Page} (hu : ∀ i, Paid w 0 (u i)) {x : ι → K} (hx : Price r x) :
    Paid w r (combo u x) :=
  .sum fun i _ => ((hu i).smul (hx.apply i)).mono (by simp)

private theorem Paid.combo_two (h : Paid w r d) (h' : Paid w r' d') :
    ∃ (u : Bool → Page) (x y : Bool → K),
      (∀ i, Paid w 0 (u i)) ∧ Price r x ∧ Price r' y ∧ combo u x = d ∧ combo u y = d' := by
  refine ⟨fun b => cond b ((mon r')⁻¹ • d') ((mon r)⁻¹ • d),
    Pi.single false (mon r), Pi.single true (mon r'), ?_, ?_, ?_, ?_, ?_⟩
  · rintro (_|_)
    · simpa using h.smul (ExactPrice.mon r).inv.price
    · simpa using h'.smul (ExactPrice.mon r').inv.price
  · intro i; rw [Pi.single_apply]; split
    · exact .mon _
    exact .zero
  · intro i; rw [Pi.single_apply]; split
    · exact .mon _
    exact .zero
  · simp [smul_smul, (mon_pos r).ne']
  · simp [smul_smul, (mon_pos r').ne']

private theorem difZ_combo (u : ι → Page) (x : ι → K) :
    difZ F 0 (combo u x) = difZ (fun y => F (combo u y)) 0 x := by
  apply difZ_congr_line
  simp

namespace Windowed

omit [AddCommGroup E] [Module K E] [Cart E] in
theorem test (h : Windowed w q F) {u : ι → Page} (hu : ∀ i, Paid w 0 (u i)) :
    Hol (fun x => F (combo u x)) (disc 0 0) ∧ ∀ x ∈ disc 0 0, Price q (F (combo u x)) :=
  h _ u hu

variable [ArcTheory]

theorem price (h : Windowed w q F) (hd : Paid w r d) : Price (q+r) (difZ F 0 d) := by
  obtain ⟨u, x, -, hu, hx, -, hx', -⟩ := hd.combo_two hd
  rw [← hx', difZ_combo]
  simpa using (h.test hu).1.price_difZ_disc (h.test hu).2 mem_disc_self hx

theorem add (h : Windowed w q F) (hd : Paid w r d) (hd' : Paid w r' d') :
    difZ F 0 (d+d') = difZ F 0 d + difZ F 0 d' := by
  obtain ⟨u, x, y, hu, -, -, rfl, rfl⟩ := hd.combo_two hd'
  rw [← map_add, difZ_combo, difZ_combo, difZ_combo]
  let h0 : HolAt (fun z => F (combo u z)) 0 := ⟨0, (h.test hu).1⟩
  exact map_add h0.difZLinear x y

theorem sub (h : Windowed w q F) (hd : Paid w r d) (hd' : Paid w r' d') :
    difZ F 0 (d-d') = difZ F 0 d - difZ F 0 d' := by
  obtain ⟨u, x, y, hu, -, -, rfl, rfl⟩ := hd.combo_two hd'
  rw [← map_sub, difZ_combo, difZ_combo, difZ_combo]
  let h0 : HolAt (fun z => F (combo u z)) 0 := ⟨0, (h.test hu).1⟩
  exact map_sub h0.difZLinear x y

theorem smul (h : Windowed w q F) (hd : Paid w r d) (c : K) :
    difZ F 0 (c • d) = c • difZ F 0 d := by
  obtain ⟨u, x, -, hu, -, -, hx, -⟩ := hd.combo_two hd
  rw [← hx, ← map_smul, difZ_combo, difZ_combo]
  let h0 : HolAt (fun z => F (combo u z)) 0 := ⟨0, (h.test hu).1⟩
  exact map_smul h0.difZLinear c x

theorem first (h : Windowed w q F) (hd : Paid w r d) (hr : 0 < r) :
    Price (q+2*r) (F d - F 0 - difZ F 0 d) := by
  obtain ⟨u, x, -, hu, hx, -, hx', -⟩ := hd.combo_two hd
  rw [← hx', difZ_combo, sub_sub]
  obtain ⟨h1, h2⟩ := h.test hu
  rw [← sub_zero x] at hx
  have := h1.price_taylor_disc h2 (hx.high hr) hx 2
  norm_num [Finset.sum_range_succ, iterZ_one] at this
  exact this

/-- Identify a differential using a nonlinear comparison arc. -/
theorem slope (h : Windowed w q F) (hd : Paid w r d) (v : E)
    (hv : ∀ s : ℝ, ∃ (t : ℝ) (b : Page),
        s ≤ t ∧ Paid w (t+s) (b - mon t • d) ∧ Price (t+s) (F b - F 0 - mon t • v)) :
    difZ F 0 d = v := by
  apply eq_of_price
  intro p
  obtain ⟨s, h1, h2, h3, h4⟩ : ∃ s, 0 < s+r ∧ r ≤ s ∧ p ≤ s ∧ p ≤ q+s - 2*|r| := by
    refine ⟨|p|+|q|+2*|r|+1, ?_, ?_, ?_, ?_⟩ <;>
      linarith [abs_nonneg p, le_abs_self p, neg_abs_le q, abs_nonneg q,
        le_abs_self r, neg_abs_le r]
  obtain ⟨t, b, ht, hb, hv'⟩ := hv s
  have hd' := hd.smul (Price.mon t)
  have hb' : Paid w (t+r) b := by
    simpa using (hb.mono (by linarith : t+r ≤ t+s)).add hd'
  have he := h.first hb' (by linarith)
  have hf := h.price hb
  rw [h.sub hb' hd', h.smul hd] at hf
  have hp : Price (t+p) (mon t • (difZ F 0 d - v)) := by
    rw [smul_sub]
    exact (hf.sub_symm.mono (by linarith [abs_nonneg r])).sub_trans <|
      (he.sub_symm.mono (by linarith [neg_abs_le r])).sub_trans (hv'.mono (by linarith))
  zprice [hp]

end Windowed

omit [AddCommGroup E] [Module K E] [Cart E] in
theorem Windowed.line (h : Windowed w q F) (hd : Paid w r d) :
    Hol (fun a : K => F (a • d)) (disc (-r) 0) ∧
      ∀ a : K, a ∈ disc (-r) 0 → Price q (F (a • d)) := by
  obtain ⟨u, x, -, hu, hx, -, hx', -⟩ := hd.combo_two hd
  rw [← hx']
  simp only [← map_smul]
  have he (a : K) (ha : a ∈ disc (-r) 0) : a • x ∈ disc 0 0 := by
    rw [mem_disc, sub_zero] at *
    zprice [ha, hx]
  exact ⟨fun _ ha he' => (h.test hu).1 (ha.smul (.const x)) (fun _ ht => he _ (he' ht)),
    fun a ha => (h.test hu).2 _ (he a ha)⟩

/-! ### Combining operators -/

omit [AddCommGroup E] [Module K E] [Cart E] in
theorem Windowed.at_zero (h : Windowed w q F) (hd : Paid w r d) :
    HolAt (fun t : K => F (t • d)) 0 :=
  ⟨-r, (h.line hd).1⟩

omit [AddCommGroup E] [Module K E] [Cart E] in
theorem Windowed.initial (h : Windowed w q F) : Price q (F 0) := by
  simpa using (h.line (Paid.zero (p := 0))).2 _ mem_disc_self

omit [AddCommGroup E] [Module K E] [Cart E] in
theorem Windowed.mono (h : Windowed w q F) (hq : r ≤ q) : Windowed w r F := by
  intro _ _ u hu
  exact ⟨(h.test hu).1, fun x hx => ((h.test hu).2 x hx).mono hq⟩

theorem difZ_page (F : Page → E) (d : Page) :
    difZ F 0 d = difZ (fun t : K => F (t • d)) 0 1 := by
  apply difZ_congr_line
  simp

/-- A windowed test, with linearization identified (for zero
curvature-parameter change). -/
structure Sensor (w q : ℝ) (F G : Page → E) : Prop where
  win : Windowed w q F
  linear : ∀ {r d}, Paid w r d → d.2.2 = 0 → difZ (fun t : K => F (t • d)) 0 1 = G d

namespace Sensor

variable {G : Page → E}

omit [Cart E] in
theorem mono (h : Sensor w q F G) (hq : r ≤ q) : Sensor w r F G :=
  ⟨h.win.mono hq, h.linear⟩

theorem dif (h : Sensor w q F G) (hd : Paid w r d) (hz : d.2.2 = 0) :
    difZ F 0 d = G d := (difZ_page ..).trans (h.linear hd hz)

variable {E' : Type} [AddCommGroup E'] [Module K E'] [Prices E'] [Arcs E'] [Cart E']
  {F' G' : Page → E'} [ArcTheory]

theorem pair (h : Sensor w q F G) (h' : Sensor w q F' G') :
    Sensor w q (fun d => (F d, F' d)) (fun d => (G d, G' d)) := by
  have hw : Windowed w q (fun d => (F d, F' d)) := by
    intro _ _ u hu
    obtain ⟨h1, h2⟩ := h.win.test hu
    obtain ⟨h3, h4⟩ := h'.win.test hu
    exact ⟨fun _ hx hm => ⟨h1 hx hm, h3 hx hm⟩, fun _ hx => ⟨h2 _ hx, h4 _ hx⟩⟩
  refine ⟨hw, fun hd hz => Prod.ext ?_ ?_⟩
  · rw [← (hw.at_zero hd).difZ_fst]
    exact h.linear hd hz
  · rw [← (hw.at_zero hd).difZ_snd]
    exact h'.linear hd hz

theorem pi {F G : ι → Page → E} (h : ∀ i, Sensor w q (F i) (G i)) :
    Sensor w q (fun d i => F i d) (fun d i => G i d) := by
  have hw : Windowed w q (fun d i => F i d) := by
    intro _ _ u hu
    exact ⟨fun _ hx hm i => ((h i).win.test hu).1 hx hm,
      fun _ hx i => ((h i).win.test hu).2 _ hx⟩
  refine ⟨hw, fun hd hz => funext (fun i => ?_)⟩
  rw [← (hw.at_zero hd).difZ_apply]
  exact (h i).linear hd hz

theorem map (h : Sensor w q F G) (L : E →ₗ[K] E') (hl : ∀ x, Price q x → Price q (L x)) :
    Sensor w q (fun d => L (F d)) (fun d => L (G d)) where
  win := by
    intro _ _ u hu
    obtain ⟨h1, h2⟩ := h.win.test hu
    exact ⟨h1.linear L, fun _ hx => hl _ (h2 _ hx)⟩
  linear hd hz := ((h.win.at_zero hd).difZ_linear L 1).trans (congrArg L (h.linear hd hz))

theorem offset (h : Sensor w q F G) {x : E} (hx : Price q x) :
    Sensor w q (fun d => F d - x) G where
  win := by
    intro _ _ u hu
    obtain ⟨h1, h2⟩ := h.win.test hu
    exact ⟨h1.sub (.const x), fun _ hm => (h2 _ hm).sub hx⟩
  linear hd hz := by
    rw [(h.win.at_zero hd).difZ_sub (.const x), difZ_const, sub_zero]
    exact h.linear hd hz

end Sensor

/-- Positive-price deformation. -/
def Slight (w : ℝ) (d : Page) : Prop :=
  ∃ r > 0, Paid w r d

theorem Slight.combo {u : ι → Page} (hu : ∀ i, Paid w 0 (u i)) {x : ι → K}
    (hx : x ∈ disc 0 0) : Slight w (Spy.combo u x) := by
  rw [mem_disc, sub_zero] at hx
  obtain ⟨r, hr, hx⟩ := hx
  exact ⟨r, hr, combo_paid hu hx⟩

theorem Paid.slight_line (hd : Paid w r d) {t : K} (ht : t ∈ disc (-r) 0) :
    Slight w (t • d) := by
  rw [mem_disc, sub_zero] at ht
  obtain ⟨r', hr, ht⟩ := ht
  exact ⟨_, by linarith, hd.smul ht⟩

section Area

variable [KAreaRender] {n : ℕ} {R : Type} [Reps E R] [AddCommGroup R] [Module ℝ R] [RepsCart E R]

omit [Module K E] [Prices E] [Arcs E] [Cart E] [AddCommGroup R] [Module ℝ R] [RepsCart E R] in
theorem integ_area {f : KSph n → E} (h : Lifts f) : IntegrableZ f (kArea n) :=
  (h.mono (Set.subset_univ _)).integrableZ

theorem price_area [GenericTheory] {f : KSph n → E} (h : Lifts f) (hp : ∀ x, Price q (f x)) :
    Price q (integralZ (kArea n) f) := by
  simpa only [zero_add] using price_integralZ_finite (exactPrice_mass_kArea n).price
    (h.mono (Set.subset_univ _)) (fun x _ => hp x)

variable [IntegrationTheory]

/-- Differentiate under a sphere integral. Only slices need to lift. -/
theorem dif_area {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {f : A → KSph n → E} {x : A}
    (h : ∀ m, Hol (fun z => f z m) (disc q x)) (hl : ∀ z ∈ disc q x, Lifts (f z)) (v : A) :
    Lifts (fun m => difZ (fun z => f z m) x v) ∧
      difZ (fun z => integralZ (kArea n) (f z)) x v =
        ∫ᶻ m, difZ (fun z => f z m) x v ∂(kArea n) := by
  obtain ⟨p, hp⟩ := exists_price v
  let s := mon (q-p)
  let z := fun t : K => x + (t*s) • v
  have hm : Set.MapsTo z delta (disc q x) := by
    intro t ht
    change High 0 t at ht
    rw [mem_disc]
    dsimp only [z, s]
    rw [add_sub_cancel_left]
    zprice [ht, hp]
  have ha (m) (_ : m ∈ (kArea n).set) : Arc (fun t => f (z t) m) :=
    h m (Arc.add (.const _) ((Arc.id.mul (.const s)).smul (.const _))) hm
  have hi (t) (ht : t ∈ delta) := integ_area (hl _ (hm ht))
  have hz (t : K) : x + t • v = z (0 + t • s⁻¹) := by
    simp [z, s, (mon_pos _).ne']
  have he (m) : difZ (fun z => f z m) x v = difZ (fun t => f (z t) m) 0 s⁻¹ :=
    difZ_congr_line (Filter.Eventually.of_forall fun t => by rw [hz])
  simp only [he]
  constructor
  · simpa only [kArea_set] using (integrableZ_difZ_arc s⁻¹ ha hi zero_mem_delta).lifts
  · rw [← (hasDifZ_integralZ_arc s⁻¹ ha hi zero_mem_delta).difZ]
    exact difZ_congr_line (Filter.Eventually.of_forall fun t => by rw [hz])

theorem Sensor.area [GenericTheory] {F G : KSph n → Page → E}
    (h : ∀ m, Sensor w q (F m) (G m)) (hl : ∀ d, Slight w d → Lifts (fun m => F m d)) :
    Sensor w q (fun d => ∫ᶻ m, F m d ∂(kArea n)) (fun d => ∫ᶻ m, G m d ∂(kArea n)) where
  win := by
    intro _ _ u hu
    exact ⟨hol_integralZ (fun m _ => ((h m).win.test hu).1)
        (fun _ hx => integ_area (hl _ (.combo hu hx))),
      fun _ hx => price_area (hl _ (.combo hu hx)) (fun m => ((h m).win.test hu).2 _ hx)⟩
  linear hd hz := by
    rw [(dif_area (fun m => ((h m).win.line hd).1)
      (fun _ ht => hl _ (hd.slight_line ht)) 1).2]
    simp only [fun m => (h m).linear hd hz]

end Area

/-! ### The combined quiet test

We will differentiate this report at the pilot. This gives a
linear quiet condition (`Soft`) on small disturbances, measuring
simultaneously the disturbance of the bulk equation, kinematics
and Gaussian readings.
-/

def field (p : Pilot) (d : Page) : Inn := p.g + d.1

def key (d : Page) (T : K) : Knob := (d.2.1 T, 0)

def dial (d : Page) (T : K) : Knob := Kin.stand + key d T

abbrev Heard (J : Tests) := Fin 2 → KV J.n

def hear (J : Tests) (w : ℝ) (g : Inn) (T : K) : Heard J :=
  fun i j => ∫ᶻ n, EE.pair (J.test j n) (os w g T i n) ∂kArea2

abbrev Report (J : Tests) :=
  KMat 4 4 × KMat 4 4 × (K × K × K) × Heard J

def report (J : Tests) (p : Pilot) (x : KV 4) (n : KS2) (d : Page) : Report J :=
  let T := x 0
  (EE.Spot.einstein (-3*d.2.2) (field p d) x,
   Kin.gap p (field p d) (dial d T) T n,
   (Kin.msg p (field p d) (dial d T) T).point n,
   hear J p.width (field p d) T)

def reply (J : Tests) (p : Pilot) (x : KV 4) (n : KS2) (d : Page) : Report J :=
  let T := x 0
  (A p d.1 x,
   Kin.clin p d.1 (key d T) T n,
   (Kin.reply p d.1 (key d T) T).point n,
   J.listen p d.1 T)

def Audible (J : Tests) (p : Pilot) : Prop :=
  ∀ x ∈ nook p.width, ∀ n,
    Sensor p.width (-100*p.width) (report J p x n) (reply J p x n)

/-- Quiet after linearization in all rows on the inner domain. -/
structure Soft (J : Tests) (p : Pilot) (q : ℝ) (d : Page) : Prop where
  paid : ∃ r, Paid p.width r d
  tested : ∀ x ∈ nook p.width, ∀ n, Price q (difZ (report J p x n) 0 d)

namespace Soft

variable {J : Tests} {p : Pilot}

theorem quietAt (h : Soft J p q d) (a : Audible J p) (h0 : d.2.2 = 0)
    {x : KV 4} (hx : x ∈ nook p.width) (u : KS2) :
    QuietAt J p d.1 (key d (x 0)) (x 0) q := by
  obtain ⟨r, hr⟩ := h.paid
  have ht (y) (hy : y ∈ nook p.width) (n) := (a y hy n).dif hr h0 ▸ h.tested y hy n
  exact ⟨fun y hy _ => (ht y hy u).fst,
         fun n => (ht x hx n).snd.fst,
         fun n => (ht x hx n).snd.snd.fst,
         fun i j => (((ht x hx u).snd.snd.snd).apply i).apply j⟩

theorem mono (h : Soft J p q d) (hr : r ≤ q) : Soft J p r d :=
  ⟨h.paid, fun x hx n => (h.tested x hx n).mono hr⟩

variable [ArcTheory]

theorem small (a : Audible J p) (hd : Paid p.width r d) (hq : q ≤ r - 100*p.width) :
    Soft J p q d :=
  ⟨⟨_, hd⟩, fun x hx n => ((a x hx n).win.price hd).mono (by linarith)⟩

theorem smul (h : Soft J p q d) (a : Audible J p) {c : K} (hc : Price 0 c) :
    Soft J p q (c • d) := by
  obtain ⟨r, hr⟩ := h.paid
  refine ⟨⟨_, hr.smul hc⟩, fun x hx n => ?_⟩
  rw [(a x hx n).win.smul hr]
  exact (hc.smul (h.tested x hx n)).mono (by simp)

theorem add (h : Soft J p q d) (h' : Soft J p q d') (a : Audible J p) :
    Soft J p q (d+d') := by
  obtain ⟨r, hr⟩ := h.paid
  obtain ⟨s, hs⟩ := h'.paid
  refine ⟨⟨min r s, (hr.mono (min_le_left ..)).add (hs.mono (min_le_right ..))⟩,
    fun x hx n => ?_⟩
  rw [(a x hx n).win.add hr hs]
  exact (h.tested x hx n).add (h'.tested x hx n)

theorem sub (h : Soft J p q d) (h' : Soft J p q d') (a : Audible J p) :
    Soft J p q (d-d') := by
  simpa [sub_eq_add_neg] using h.add (h'.smul a Price.one.neg) a

theorem approx (h : Soft J p q d) (a : Audible J p) (hd : Paid p.width r (d - d'))
    (hle : r' ≤ q) (hr : r' ≤ r - 100*p.width) :
    Soft J p r' d' := by
  simpa using (h.mono hle).sub (small a hd hr) a

end Soft

/-! ### Interpolation through time degree two -/

def second (f : K → E) : E :=
  (2:K)⁻¹ • (f 1 + f (-1)) - f 0

def first (f : K → E) : E :=
  (2:K)⁻¹ • (f 1 - f (-1))

section
variable [ArcTheory] {f : K → E} {T : K}

theorem taylor (h : Hol f (disc r 0)) (hp : ∀ t ∈ disc r 0, Price q (f t))
    (hr : r < w) (ht : Price w T) :
    Price (q+3*(w-r))
      (f T - (f 0 + T • iterZ 1 f 0 (fun _ => 1) +
        T^2 • (2:K)⁻¹ • iterZ 2 f 0 (fun _ => 1))) := by
  let h0 : HolAt f 0 := ⟨r, h⟩
  have he (i) : iterZ i f 0 (fun _ => T) = T^i • iterZ i f 0 (fun _ => 1) := by
    simpa [HolAt.iterZMultilinear_apply] using
      (h0.iterZMultilinear i).map_smul_univ (fun _ => T) (fun _ => 1)
  rw [← sub_zero T] at ht
  have := h.price_taylor_disc hp (ht.high hr) ht 3
  rw [smul_comm (T^2) (2:K)⁻¹]
  simpa [Finset.sum_range_succ, Nat.factorial, he] using this

theorem jet_price (h : Hol f (disc r 0)) (hp : ∀ t ∈ disc r 0, Price q (f t)) (i : ℕ) :
    Price (q+i*(-r)) (iterZ i f 0 (fun _ => 1)) := by
  simpa using h.price_iterZ_disc hp mem_disc_self i (fun _ => Price.one)

theorem time_nodes (h : Hol f (disc r 0)) (hp : ∀ t ∈ disc r 0, Price q (f t))
    (hr : r < 0) :
    Price (q-r) (first f) ∧ Price (q-2*r) (second f) ∧
      ∀ {w}, r < w → w ≤ 0 → ∀ {t : K}, Price w t →
      Price (q+3*(w-r)) (f t - (f 0 + t • first f + t^2 • second f)) := by
  have h1 := taylor h hp hr Price.one
  have h2 := taylor h hp hr Price.one.neg
  let b := iterZ 1 f 0 (fun _ => 1)
  let c := (2:K)⁻¹ • iterZ 2 f 0 (fun _ => 1)
  have he : Price 0 (2:K)⁻¹ := by zprice []
  have hf : Price (0+(q+3*(0-r))) (first f - b) := by
    convert he.smul (h1.sub h2) using 1
    unfold first b
    module
  have hs : Price (0+(q+3*(0-r))) (second f - c) := by
    convert he.smul (h1.add h2) using 1
    unfold second c
    module
  refine ⟨?_, ?_, fun {w} hl hw {t} ht => ?_⟩
  · have hb : Price (q-r) b := (jet_price h hp 1).mono (by push_cast; linarith)
    simpa using (hf.mono (by linarith : q-r ≤ _)).add hb
  · have hc : Price (q-2*r) c := (he.smul (jet_price h hp 2)).mono (by push_cast; linarith)
    simpa using (hs.mono (by linarith : q-2*r ≤ _)).add hc
  · convert ((taylor h hp hl ht).sub ((ht.smul hf).mono (by linarith))).sub
      (((ht.pow 2).smul hs).mono (by push_cast; linarith)) using 1
    simp only [b, c, smul_sub]
    abel

end

end

/-! ### Stage testing -/

open Tests Scroll

variable [Request] [Design] [Block]
variable {p : Pilot} {J : Tests} {k : ℤ}

theorem width_pos (hp : p.Worthy) : 0 < p.width := by
  zprice [hp.width_lo]

/-- Variation of measurements on the whole circuit. -/
structure Long (J : Tests) {p : Pilot} (s : Shelf p) : Prop where
  hol : Hol (hear J p.width s.val.g) (disc wide 0)
  price : ∀ T ∈ disc wide 0, Price (-lumen) (hear J p.width s.val.g T)
  change : ∀ T ∈ disc wide 0, Price (2*life - 100*lumen)
    (hear J p.width s.val.g T - hear J p.width s.val.g 0)

variable [ArcTheory]

theorem Long.column {s : Shelf p} (h : Long J s) : Price (-lumen) (J.column s) := by
  apply price_dots (by zprice [])
  intro j i k
  exact (jet_price (fun _ ha hm => ((h.hol ha hm).apply i).apply k)
    (fun _ ht => ((h.price _ ht).apply i).apply k) j).mono (by zprice [])

variable {σ : Type} [Fintype σ] {s : σ → Shelf p} {X : σ → Vec} {a : σ → K}

def record {p : Pilot} (s : σ → Shelf p) (X : σ → Vec) (a : σ → K) : Page :=
  ∑ i, a i • settled s X i

namespace Stage

omit [ArcTheory] in
theorem sum_pay (h : Stage J k s X a) : Price (quota k) (∑ i, a i) := by
  have := h.relation.apply none
  simpa [Finset.sum_apply, column, dots] using this

theorem relation_time (h : Stage J k s X a) (hp : p.Worthy) (hl : ∀ i, Long J (s i))
    {T : K} (ht : Price (-p.width) T) :
    Price (quota k - 2*p.width)
      (∑ i, a i • hear J p.width (s i).val.g T) := by
  intro m n
  simp only [Finset.sum_apply, Pi.smul_apply]
  let f := fun i t => hear J p.width (s i).val.g t m n
  let g := fun t => ∑ i, a i • f i t
  have hf (i) : Hol (f i) (disc wide 0) :=
    fun _ ha hm => (((hl i).hol ha hm).apply m).apply n
  have ha (i) : HolAt (f i) 0 := ⟨_, hf i⟩
  have hg : Hol g (disc wide 0) := .sum fun i _ => .smul (.const _) (hf i)
  have hj (j : Fin 3) : Price (quota k) (iterZ j.val g 0 (fun _ => 1)) := by
    unfold g
    rw [HolAt.iterZ_sum (fun i _ => (HolAt.const (a i)).smul (ha i))]
    have := h.relation.apply (some (j, m, n))
    rw [Finset.sum_apply] at this
    convert this using 1
    exact Finset.sum_congr rfl fun i _ => (ha i).iterZ_linear (a i • LinearMap.id) _ _
  have h0 : Price (quota k) (g 0) := hj 0
  have he (t) (ht : t ∈ disc wide 0) : Price (-1 + (2*life - 100*lumen)) (g t) := by
    rw [← sub_add_cancel (g t) (g 0)]
    refine .add ?_ (h0.mono ?_)
    · unfold g
      simp only [← Finset.sum_sub_distrib, ← smul_sub]
      exact .sum fun i _ => (h.pay.apply i).smul ((((hl i).change _ ht).apply m).apply n)
    · rcases h.order with rfl|rfl
      · rw [quota_two]; zprice []
      rw [quota_four]; zprice []
  have hw : wide < -p.width := by zprice [hp.width_hi]
  have hb : quota k - 2*p.width ≤ -1 + (2*life - 100*lumen) + 3*(-p.width-wide) := by
    rcases h.order with rfl|rfl
    · rw [quota_two]; zprice [hp.width_hi]
    rw [quota_four]; zprice [hp.width_hi]
  change Price _ (g T)
  have hr := width_pos hp
  have hh := (taylor hg he hw ht).mono hb
  rw [← sub_add_cancel (g T) _]
  exact hh.add <| ((h0.mono (by linarith)).add ((ht.smul (hj 1)).mono (by linarith))).add
    (((ht.pow 2).smul ((show Price 0 (2:K)⁻¹ by zprice []).smul (hj 2))).mono
      (by push_cast; linarith))

theorem test {E : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]
    (h : Stage J k s X a) {q : ℝ} {F : Page → E} (hf : Windowed p.width q F) :
    Price (quota k + q)
      ((∑ i, a i • F (settled s X i)) - difZ F 0 (record s X a)) := by
  refine h.chart.test h.pay h.sum_pay (by zprice []) ?_ hf
  rcases h.order with rfl|rfl
  · rw [quota_two]; zprice []
  rw [quota_four]; zprice []

omit [ArcTheory] in
theorem record_scalar (h : Stage J k s X a) :
    Price (quota k) (record s X a).2.2 := by
  simp only [record, Prod.snd_sum, Prod.smul_snd, settled, writeOn, ← Finset.sum_mul,
    smul_eq_mul]
  zprice [h.sum_pay]

omit [ArcTheory] in
theorem record_paid (h : Stage J k s X a) :
    Paid p.width (-1 + (2*life - 10^3*lumen)) (record s X a) := by
  obtain ⟨ι, _, u, z, hu, hz, -, he⟩ := h.chart
  exact .sum fun i _ => Paid.smul ((he i) ▸ combo_paid hu (hz.apply i)) (h.pay.apply _)

theorem soft (h : Stage J k s X a) (hp : p.Worthy) (ha : Audible J p)
    (hl : ∀ i, Long J (s i))
    (exact_row : ∀ i, ∀ x ∈ nook p.width, ∀ n,
      report J p x n (settled s X i) = (0, 0, 0, hear J p.width (s i).val.g (x 0))) :
    Soft J p (quota k + -100*p.width) (record s X a) := by
  refine ⟨⟨_, h.record_paid⟩, fun x hx n => ?_⟩
  have he := h.test (ha x hx n).win
  simp only [fun i => exact_row i x hx n] at he
  rw [← sub_sub_cancel _ (difZ _ 0 _)]
  refine Price.sub ?_ he
  rw [price_prod_iff, price_prod_iff, price_prod_iff]
  simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_zero, Finset.sum_const_zero]
  exact ⟨.zero, .zero, .zero, (h.relation_time hp hl (hx.2.price.apply 0)).mono
    (by linarith [width_pos hp])⟩

end Stage
end

/-!
## Prices in a bounded window and changes of gauge

Here we work on a slightly enlarged inner region `nook`. We
test the effect of coordinate changes on priced data. In
particular we need to implement stationary gauge corrections of
the leading data, and also to recognize (not necessarily stationary)
pure gauge in all linearized tests.

This section takes care of the local domain and pullback estimates for
these arguments.
-/

open ZoomCalc hiding wide
open AxK Ext SS Kiosk
open scoped Matrix FastAdd

variable [Zoom] {w q r : ℝ} {x y : KV 4} {T : K} {p : Pilot}

section Domain
variable [AxK.Theory]

theorem srad_price (hx : Price q x) : Price q (srad x) :=
  price_srad_iff.mpr fun _ => hx.apply _

theorem srad_high (hx : High q x) : High q (srad x) :=
  let ⟨_, h, hx⟩ := hx
  ⟨_, h, srad_price hx⟩

theorem of_srad_high (hr : High q (srad x)) (ht : High q (x 0)) : High q x := by
  obtain ⟨_, h, hp⟩ := hr
  apply high_pi_iff.mpr
  intro i
  exact Fin.cases ht (fun i => ((price_srad_iff.mp hp).apply i).high h) i

theorem shift_mem (ht : High (-w) T) (hx : x ∈ nook w) : shiftT T x ∈ nook w := by
  constructor
  · unfold extAF; rw [Set.mem_ofPred, srad_shiftT]; exact hx.1
  rw [shiftT_eq_add_smul]
  zprice [ht, hx.2, price_dt]

theorem srad_ray (t R : K) (n : KS2) (hR : 0 ≤ R) : srad (ktx t (R • n.val)) = R := by
  have H := srad_sq (ktx t (R • n.val))
  suffices srad (ktx t (R • n.val)) ^ 2 = R ^ 2 from
    (sq_eq_sq₀ (srad_nonneg _) hR).mp this
  rw [H]
  change (R*n.val 0)^2 + (R*n.val 1)^2 + (R*n.val 2)^2 = R^2
  have hn := n.property
  rw [dotProduct, Fin.sum_univ_three] at hn
  linear_combination R^2 * hn

theorem face_srad (t : K) (n : KS2) : srad (Kin.face t n) = 3 := srad_ray _ _ _ (by norm_num)

theorem face_tray (t : K) (n : KS2) : Kin.face t n ∈ tray t := by
  refine ⟨?_, ?_⟩
  · change srad (Kin.face t n) ∈ Set.Icc 3 4
    rw [face_srad]
    exact ⟨le_rfl, by norm_num⟩
  change Price _ (t-t)
  rw [sub_self]; exact .zero

theorem tray_sub (hw : 0 < w) (ht : High (-w) T) : tray T ⊆ nook w := by
  intro x hx
  have hh : Price 0 (srad x) :=
    Price.of_le (by zprice []) (srad_nonneg x) hx.1.2
  refine ⟨Or.inl hx.1.1, of_srad_high (hh.high (by linarith)) ?_⟩
  rw [← sub_add_cancel (x 0) T]
  exact (hx.2.high (by linarith)).add ht

theorem face_mem (hw : 0 < w) (ht : High (-w) T) (n : KS2) : Kin.face T n ∈ nook w :=
  tray_sub hw ht (face_tray T n)

variable [AFTheory]

theorem cost (hw : 0 ≤ w) (hx : x ∈ nook w) :
    ∃ s : ℝ, 0 ≤ s ∧ s < w ∧ ExactPrice (-s) (srad x) := by
  obtain ⟨s, hs, hp⟩ := exists_cost hw hx.1
  exact ⟨s, hs, by zprice [hp, srad_high hx.2], hp⟩

end Domain

section
variable [AFTheory]

theorem disc_sub (hw : 0 ≤ w) (hx : x ∈ extAF w) :
    disc w x ⊆ discAF w x := by
  obtain ⟨s, hs, hp⟩ := exists_cost hw hx
  rw [discAF_eq hp]
  exact fun _ hy => High.mono hy (by linarith)

theorem disc_nook (hw : 0 ≤ w) (hx : x ∈ nook w) : disc w x ⊆ nook w := by
  intro y hy
  refine ⟨discAF_subset hw hx.1 (disc_sub hw hx.1 hy), ?_⟩
  rw [← sub_add_cancel y x]
  exact (High.mono hy (by linarith)).add hx.2

theorem thick_sub (hw : 0 ≤ w) : kThick w (nook w) ⊆ nook w :=
  fun _ ⟨_, hx, hy⟩ => disc_nook hw hx hy

theorem nhds_nook (hw : 0 ≤ w) (hx : x ∈ nook w) : nook w ∈ nhdsZ x :=
  Filter.mem_of_superset (disc_mem_nhdsZ ..) (disc_nook hw hx)

theorem regularAF {E R : Type} [Reps E R] [Arcs E] {f : KV 4 → E}
    (hw : 0 ≤ w) (hf : RegAF w f) :
    RegularZ w f (nook w) :=
  ⟨hf.lifts.mono (fun _ hx => (thick_sub hw hx).1),
    fun _ hx => (hf.hol _ hx.1).mono (disc_sub hw hx.1)⟩

theorem Paid.reg {d : Page} (h : Paid w q d) (hw : 0 ≤ w) :
    RegularZ w d.1 (nook w) :=
  ⟨h.lift.mono (thick_sub hw), h.hol⟩

end

/-! ### Unit matrices -/

theorem price_basis {ι : Type} [DecidableEq ι] (i : ι) :
    Price 0 (Pi.single i 1 : ι → K) := by
  intro j; rw [Pi.single_apply]
  split
  · exact .one
  exact .zero

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {M N : Matrix ι ι K} {F : K → Matrix ι ι K}

theorem price_det (h : Price 0 M) : Price 0 M.det := by
  rw [Matrix.det_apply']
  refine .sum fun σ _ => ?_
  simpa using (Price.intCast _).mul (.prod fun i _ => h.entry (σ i) i)

omit [Fintype ι] in
private theorem prod_arc {s : Finset ι} {f : ι → K → K} (h : ∀ i, Arc (f i)) :
    Arc (fun t => ∏ i ∈ s, f i t) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact .const _
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i).mul ih

theorem arc_det (h : Arc F) : Arc (fun t => (F t).det) := by
  simp only [Matrix.det_apply']
  exact .sum fun _ _ => .mul (.const _) (prod_arc (fun _ => h.entry _ _))

structure Crisp (M : Matrix ι ι K) : Prop where
  price : Price 0 M
  det : ExactPrice 0 M.det

theorem Crisp.one : Crisp (1 : Matrix ι ι K) := by
  refine ⟨.one, ?_⟩
  rw [Matrix.det_one]
  zprice []

theorem Crisp.price_inv (h : Crisp M) : Price 0 M⁻¹ := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv]
  have hp : Price 0 M.adjugate := by
    intro i j; rw [Matrix.adjugate_apply]
    refine price_det fun k l => ?_
    rw [Matrix.updateRow_apply]
    split
    · exact (price_basis i).apply l
    exact h.price.entry _ _
  simpa using h.det.inv.price.smul hp

variable [ArcTheory]

theorem arc_minv (h : Arc F) (hc : ∀ t ∈ delta, Crisp (F t)) :
    Arc (fun t => (F t)⁻¹) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  refine ((arc_det h).inv (fun _ ht => (hc _ ht).det.price)
    (hc _ zero_mem_delta).det.low).smul (fun i j => ?_)
  simp only [Matrix.adjugate_apply]
  exact arc_det fun k l => by
    by_cases hk : k = j
    · simp only [Matrix.updateRow_apply, hk, ite_true]; exact .const _
    simp only [Matrix.updateRow_apply, hk, ite_false]
    exact h.entry _ _

theorem high_det (h : Price 0 M) (he : High 0 (N-M)) : High 0 (N.det - M.det) := by
  have hp (X : Matrix ι ι K) (hx : X ∈ disc 0 M) : Price 0 X.det := by
    rw [← sub_add_cancel X M]
    exact price_det ((mem_disc.mp hx).price.add h)
  let hd : Hol Matrix.det (disc 0 M) := fun _ ha _ => arc_det ha
  obtain ⟨r, hr, hp'⟩ := he
  exact (hd.price_sub_disc hp (hp'.high hr) mem_disc_self hp').high (by linarith)

theorem Crisp.of_high (h : Crisp M) (he : High 0 (N-M)) : Crisp N := by
  have hp : Price 0 N := by simpa using he.price.add h.price
  exact ⟨hp, ⟨price_det hp, fun hn => h.det.low (by
    rw [← sub_add_cancel M.det N.det]
    exact (high_det h.price he).sub_symm.add hn)⟩⟩

omit [ArcTheory] in
theorem pos_near {a b : K} (ha : 0 < a) (hu : Low 0 a) (he : High 0 (b-a)) : 0 < b :=
  by
    have hb := (abs_lt.mp (he.abs_lt hu)).1
    rw [abs_of_pos ha] at hb
    linarith

theorem high_minv (h : Crisp M) (he : High 0 (N-M)) : High 0 (N⁻¹ - M⁻¹) := by
  let hi : Hol (fun X => X⁻¹) (disc 0 M) :=
    fun _ ha hm => arc_minv ha (fun _ ht => h.of_high (hm ht))
  obtain ⟨r, hr, hp⟩ := he
  exact (hi.price_sub_disc (fun _ hx => (h.of_high hx).price_inv)
    (hp.high hr) mem_disc_self hp).high (by linarith)

end

/-! ### Near-Schwarzschild metrics -/

/-- The through-price assumptions used for local analysis. -/
structure Sound (w : ℝ) (g : Inn) : Prop where
  width : 0 < w
  reg : RegularZ w g (nook w)
  symm : ∀ x ∈ nook w, (g x).IsSymm
  close : ∃ q > 0, ∀ x ∈ nook w, Price q (g x - schwarz 1 x)

variable {g : Inn}

namespace Sound

theorem high (h : Sound w g) (hx : x ∈ nook w) : High 0 (g x - schwarz 1 x) :=
  let ⟨_, hq, hp⟩ := h.close
  ⟨_, hq, hp x hx⟩

theorem change (h : Sound w g) {f : Inn}
    (hf : RegularZ w f (nook w)) (hs : ∀ x ∈ nook w, (f x).IsSymm)
    (he : ∀ x ∈ nook w, Price q (f x - g x)) (hq : 0 < q) :
    Sound w f :=
  let ⟨r, hr, hp⟩ := h.close
  ⟨h.width, hf, hs, min q r, lt_min hq hr,
    fun x hx => ((he x hx).mono (min_le_left ..)).sub_trans
      ((hp x hx).mono (min_le_right ..))⟩

theorem hol (h : Sound w g) (hx : x ∈ nook w) : Hol g (disc w x) :=
  h.reg.hol x hx

theorem nice (h : Sound w g) (hx : x ∈ nook w) : Cal.niceM g x :=
  Cal.niceM_zoom.mpr ⟨_, h.hol hx⟩

theorem booth [AxK.Theory] (h : Sound w g) (ht : High (-w) T) : Booth w g T :=
  let sub := tray_sub h.width ht
  let ⟨_, hr, hp⟩ := h.close
  ⟨h.reg.mono sub, fun x hx => h.symm x (sub hx), _, hr, fun x hx => hp x (sub hx)⟩

variable [AFTheory]

theorem pilot (hw : 0 < w) (hp : Okay p w) : Sound w p.g where
  width := hw
  reg := regularAF hw.le (hp.good.reg.mono hp.width)
  symm _ hx := hp.good.symm _ (extAF_mono hp.width hx.1)
  close := by
    obtain ⟨q, hq, h⟩ := hp.good.close
    refine ⟨q, hq, fun x hx => ?_⟩
    obtain ⟨s, hs, hr⟩ := exists_cost hw.le hx.1
    exact (h.val (extAF_mono hp.width hx.1) hr).mono (by linarith)

theorem add (h : Sound w g) {d : Page} (hd : Slight w d) : Sound w (g+d.1) :=
  let ⟨_, hr, hp⟩ := hd
  h.change (h.reg.add (hp.reg h.width.le))
    (fun x hx => (h.symm x hx).add (hp.symm x hx))
    (fun x hx => by simpa using hp.price x hx) hr

theorem field (hw : 0 < w) (hp : Okay p w) {d : Page} (hd : Slight w d) :
    Sound w (field p d) :=
  (pilot hw hp).add hd

variable [ToolsTheory]

theorem pilot_crisp (hp : Okay p w) (hx : x ∈ extAF w) : Crisp (p.g x) := by
  obtain ⟨s, _, hr⟩ := exists_cost hp.facts.width hx
  exact ⟨(hp.facts.g.val hx hr).mono (by simp), (hp.facts.det hx).2⟩

variable [ArcTheory]

theorem crisp (h : Sound w g) (hx : x ∈ nook w) : Crisp (g x) :=
  (pilot_crisp (schwarz_okay h.width.le) hx.1).of_high (h.high hx)

theorem price (h : Sound w g) (hx : x ∈ nook w) : Price 0 (g x) := (h.crisp hx).price

theorem metric (h : Sound w g) (hx : x ∈ nook w) : EE.Spot.IsMetricAt g x where
  nice := h.nice hx
  eventually_isSymm := Filter.mem_of_superset (nhds_nook h.width.le hx) (fun _ => h.symm _)
  det_ne := (h.crisp hx).det.ne_zero

end Sound

/-! ### Local pullbacks -/

open Cal (Jac niceM niceV)
open Ext.EE.Spot

variable {X φ : Vec}

/-- Coordinate displacement map. -/
def via (X : Vec) : Vec := fun x => x + X x

theorem jac_reg [KCartDiff] {U : Set (KV 4)} (h : RegularZ w φ U) :
    RegularZ w (Jac φ) U :=
  .matrix fun i j => (h.apply i).difZ_self (.const (Pi.single j 1))

theorem gpull_symm (h : (g (φ x)).IsSymm) : (gpull φ g x).IsSymm := by
  simp only [gpull, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose, h.eq,
    Matrix.mul_assoc]

theorem gpull_reg [KCartDiff] {U : Set (KV 4)} (h : RegularZ w φ U)
    (hg : RegularZ w (fun x => g (φ x)) U) : RegularZ w (gpull φ g) U :=
  ((show RegularZ w (fun x => (Jac φ x)ᵀ) U from
    .matrix fun _ _ => (jac_reg h).entry _ _).mul hg).mul (jac_reg h)

section
variable [Cal.ZoomTheory]

theorem dm_eq (h : niceM g x) (i) : dm g x i = difZ g x (Pi.single i 1) := by
  ext j k; exact (h.difZ_D i j k).symm

theorem jac_col (h : niceV X x) (i j) :
    Jac X x i j = difZ X x (Pi.single j 1) i :=
  (h.difZ_D j i).symm

theorem jac_id (x : KV 4) : Jac (fun x => x) x = 1 := by
  ext i j
  simp [Cal.Jac, Cal.D_proj, Matrix.one_apply, eq_comm]

theorem jac_via (h : niceV X x) : Jac (via X) x = 1 + Jac X x := by
  rw [← jac_id x]
  ext i j; exact Cal.D_add (Cal.nice_proj i) (h i) j

theorem jac_smul (h : niceV X x) (t : K) : Jac (t • X) x = t • Jac X x := by
  ext i j; exact Cal.D_const_mul t (h i) j

theorem dif_dm (h : niceM g x) (v : KV 4) : difZ g x v = ∑ i, v i • dm g x i := by
  simp only [dm_eq h]
  exact Cal.difZ_eq_sum_D (Cal.nice_zoom.mpr (Cal.niceM_zoom.mp h)) v

theorem lie_eval (hg : niceM g x) :
    lieCov X g x = difZ g x (X x) + (Jac X x)ᵀ * g x + g x * Jac X x := by
  ext i j
  simp only [lieCov, EE.lieCov, dif_dm hg, Matrix.of_apply, Matrix.add_apply,
    Matrix.sum_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => congrArg (Add.add _) (mul_comm _ _)

theorem lie_symm (hg : IsMetricAt g x) : (lieCov X g x).IsSymm := by
  rw [lie_eval hg.nice, dif_dm hg.nice, add_assoc]
  refine Matrix.IsSymm.add ?_ ?_
  · simp only [Matrix.IsSymm, Matrix.transpose_sum, Matrix.transpose_smul,
      fun i => (dm_isSymm hg.nice hg.eventually_isSymm i).eq]
  simp only [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
    hg.isSymm.eq]
  exact add_comm _ _

theorem lie_smul (hg : niceM g x) (h : niceV X x) (t : K) :
    lieCov (t • X) g x = t • lieCov X g x := by
  rw [lie_eval hg, lie_eval hg, jac_smul h]
  simp only [dif_dm hg, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum,
    Matrix.transpose_smul, smul_mul_assoc, mul_smul_comm, smul_add]

theorem lie_reg [KCartDiff] {U : Set (KV 4)}
    (hg : RegularZ w g U) (h : RegularZ w X U) : RegularZ w (lieCov X g) U :=
  let hj := jac_reg h
  let hj' : RegularZ w (fun x => (Jac X x)ᵀ) U := .matrix fun _ _ => hj.entry _ _
  (((hg.difZ_self h).add (hj'.mul hg)).add (hg.mul hj)).congr fun _ hx =>
    (lie_eval (Cal.niceM_zoom.mpr ⟨_, hg.thick.hol _ hx⟩)).symm

variable [ArcTheory]

theorem jac_price (hx : Hol X (disc w x)) (hp : ∀ y ∈ disc w x, Price q (X y)) :
    Price (q-w) (Jac X x) := by
  intro i j
  rw [jac_col (Cal.niceV_zoom.mpr ⟨_, hx⟩)]
  simpa using (hx.price_difZ_disc hp mem_disc_self (price_basis j)).apply i

theorem lie_price (hg : Hol g (disc w x)) (hr : ∀ y ∈ disc w x, Price r (g y))
    (hx : Hol X (disc w x)) (hp : ∀ y ∈ disc w x, Price q (X y)) :
    Price (r + q-w) (lieCov X g x) := by
  rw [lie_eval (Cal.niceM_zoom.mpr ⟨_, hg⟩)]
  have hd := hg.price_difZ_disc hr mem_disc_self (hp _ mem_disc_self)
  zprice [hd, jac_price hx hp, hr _ mem_disc_self]

theorem gpull_first (hg : Hol g (disc w x)) (hr : ∀ y ∈ disc w x, Price r (g y))
    (hx : Hol X (disc w x)) (hp : ∀ y ∈ disc w x, Price q (X y)) (hq : w < q) :
    Price (r + 2*(q-w)) (gpull (via X) g x - g x - lieCov X g x) := by
  rw [gpull, jac_via (Cal.niceV_zoom.mpr ⟨_, hx⟩),
      lie_eval (Cal.niceM_zoom.mpr ⟨_, hg⟩)]
  let y := via X x
  let J := Jac X x
  have ey : y - x = X x := add_sub_cancel_left ..
  have py : Price q (y-x) := ey.symm ▸ hp _ mem_disc_self
  have hy : y ∈ disc w x := py.high hq

  have hj : Price (q-w) J := jac_price hx hp
  have hm := hg.price_sub_disc hr hy mem_disc_self py
  have hd := hg.price_taylor_disc hr hy py 2
  norm_num [ey, Finset.sum_range_succ, iterZ_one] at hd
  have he : Price (r+2*(q-w)) ((g y - (g x + difZ g x (X x))) +
      (Jᵀ * (g y - g x) + (g y - g x) * J + Jᵀ * g y * J)) := by
    refine hd.add ?_
    zprice [hj, hm, hr _ hy]
  change Price _ ((1+J)ᵀ * g y * (1+J) - g x - (_ + Jᵀ * g x + g x * J))
  convert he using 1
  simp only [Matrix.transpose_add, Matrix.transpose_one, mul_add, add_mul, one_mul, mul_one,
    sub_mul, mul_sub]
  abel

theorem gpull_diff (hg : Hol g (disc w x)) (hr : ∀ y ∈ disc w x, Price r (g y))
    (hx : Hol X (disc w x)) (hp : ∀ y ∈ disc w x, Price q (X y)) (hq : w < q) :
    Price (r + q-w) (gpull (via X) g x - g x) := by
  simpa using ((gpull_first hg hr hx hp hq).mono (by linarith : r+q-w ≤ _)).add
    (lie_price hg hr hx hp)

end

theorem gpull_sub (φ : Vec) (g h : Inn) :
    gpull φ (g - h) = gpull φ g - gpull φ h := by
  funext x; simp only [gpull, Pi.sub_apply, mul_sub, sub_mul]

/-! ### Implementing the gauge -/

def lie (p : Pilot) (X : Vec) : Page := (L p X, 0)

structure Staff (w q : ℝ) (X : Vec) : Prop where
  reg : RegularZ w X (nook w)
  price : ∀ x ∈ nook w, Price q (X x)
  fixed : ∀ t n, X (Kin.face t n) = 0

namespace Staff

theorem smul (h : Staff w q X) {t : K} (ht : Price r t) : Staff w (r+q) (t • X) where
  reg := .smul (.const t) h.reg
  price _ hx := ht.smul (h.price _ hx)
  fixed _ _ := by rw [Pi.smul_apply, h.fixed, smul_zero]

theorem via_fixed (h : Staff w q X) (t n) : via X (Kin.face t n) = Kin.face t n := by
  simp [via, h.fixed]

theorem via_price (h : Staff w q X) (hx : x ∈ nook w) : Price q (via X x - x) := by
  simpa only [via, add_sub_cancel_left] using h.price _ hx

theorem via_reg (h : Staff w q X) : RegularZ w (via X) (nook w) := .add .id' h.reg

theorem nice (h : Staff w q X) (hx : x ∈ nook w) : niceV X x :=
  Cal.niceV_zoom.mpr ⟨_, h.reg.hol _ hx⟩

variable [AFTheory]

theorem maps (h : Staff w q X) (hw : 0 < w) (hq : w < q) :
    Set.MapsTo (via X) (nook w) (nook w) :=
  fun _ hx => disc_nook hw.le hx ((h.via_price hx).high hq)

variable [Cal.ZoomTheory] [ArcTheory]

theorem pos (h : Staff w q X) (hw : 0 < w) (hq : w < q) (hx : x ∈ nook w) :
    0 < (Jac (via X) x).det := by
  have hp : Price (q-w) (Jac (via X) x - 1) := by
    rw [jac_via (h.nice hx), add_sub_cancel_left]
    exact jac_price (h.reg.hol _ hx) (fun _ hy => h.price _ (disc_nook hw.le hx hy))
  exact pos_near (by rw [Matrix.det_one]; exact zero_lt_one) Crisp.one.det.low
    (high_det Crisp.one.price (hp.high (by linarith)))

variable [ToolsTheory] [KCartDiff]

theorem pull (h : Staff w q X) (hg : Sound w g) (hq : w < q) :
    Sound w (gpull (via X) g) := by
  have m := h.maps hg.width hq
  refine hg.change (gpull_reg h.via_reg (hg.reg.comp h.via_reg m ?_))
    (fun _ hx => gpull_symm (hg.symm _ (m hx))) (q := 0+q-w) ?_ (by linarith)
  · intro x hx y hy
    exact kBall_trans ((h.via_price (disc_nook hg.width.le hx hy)).high hq)
      (kBall_trans hy (kBall_symm ((h.via_price hx).high hq)))
  · intro x hx
    exact gpull_diff (hg.hol hx) (fun _ hy => hg.price (disc_nook hg.width.le hx hy))
      (h.reg.hol _ hx) (fun _ hy => h.price _ (disc_nook hg.width.le hx hy)) hq

end Staff

theorem paid_metric (hr : RegularZ w g (nook w)) (hs : ∀ x ∈ nook w, (g x).IsSymm)
    (hp : ∀ x ∈ nook w, Price q (g x)) : Paid w q (g, 0) :=
  ⟨hr.liftsOn, hr.hol, hs, fun _ _ => .const _, hp, fun _ _ _ => .zero, .zero⟩

theorem Paid.improve {d : Page} (h : Paid w q d)
    (hp : ∀ x ∈ nook w, Price r (d.1 x))
    (hk : ∀ T : K, High (-w) T → ∀ n, Price r (d.2.1 T n)) (hs : Price r d.2.2) :
    Paid w r d where
  price := hp
  price_knob := hk
  scalar := hs
  __ := h

/-- Bending the pilot itself. -/
def veer (p : Pilot) (X : Vec) : Page :=
  (gpull (via X) p.g - p.g, 0)

@[simp] theorem veer_field (p : Pilot) (X : Vec) : field p (veer p X) = gpull (via X) p.g :=
  add_sub_cancel ..

section

variable [AFTheory] [Cal.ZoomTheory] [ArcTheory] [ToolsTheory] [KCartDiff]

theorem Staff.lie_paid (h : Staff w q X) (hw : 0 < w) (hp : Okay p w) :
    Paid w (q-w) (lie p X) := by
  let hg := Sound.pilot hw hp
  refine paid_metric (lie_reg hg.reg h.reg) (fun _ hx => lie_symm (hg.metric hx))
    (fun x hx => ?_)
  simpa [L] using lie_price (hg.hol hx) (fun _ hy => hg.price (disc_nook hw.le hx hy))
    (h.reg.hol _ hx) (fun _ hy => h.price _ (disc_nook hw.le hx hy))

/-- Nonlinear chart bends at a rate given by Lie derivative. -/
theorem Staff.veer_paid (h : Staff w q X) (hw : 0 < w) (hp : Okay p w)
    {t : K} (ht : Price r t) (hq : w < r+q) :
    Paid w (2*(r+q-w)) (veer p (t • X) - t • lie p X) := by
  let hg := Sound.pilot hw hp
  let hx := h.smul ht
  let hc := hx.pull hg hq
  change Paid _ _ ((_, 0) - t • ((lieCov X p.g, 0) : Page))
  rw [Prod.smul_mk, smul_zero, Prod.mk_sub_mk, sub_self]

  refine paid_metric ((hc.reg.sub hg.reg).sub (.smul (.const t) (lie_reg hg.reg h.reg)))
    (fun _ hy => ((hc.symm _ hy).sub (hg.symm _ hy)).sub ((lie_symm (hg.metric hy)).smul t))
    (fun y hy => ?_)
  simp only [Pi.sub_apply, Pi.smul_apply]
  rw [← lie_smul (hg.nice hy) (h.nice hy)]
  simpa using gpull_first (hg.hol hy) (fun _ hz => hg.price (disc_nook hw.le hy hz))
    (hx.reg.hol _ hy) (fun _ hz => hx.price _ (disc_nook hw.le hy hz)) hq

variable {E : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]
  {F : Page → E}

/-- Differentiating a naturality identity along a gauge path. -/
theorem Windowed.on_lie (hf : Windowed w r F)
    (hw : 0 < w) (hp : Okay p w) (hx : Staff w q X) {G : K → E}
    (hg : HolAt G 0) (h0 : F 0 = G 0)
    (he : ∀ {t : K} {b}, Price b t → w < b + q → F (veer p (t • X)) = G t) :
    difZ F 0 (lie p X) = difZ G 0 1 := by
  refine hf.slope (hx.lie_paid hw hp) _ (fun s => ?_)
  obtain ⟨b, hb⟩ := hg.hasDifZ 1 s
  obtain ⟨u, hu, hu', hq, hs⟩ : ∃ u, s ≤ u ∧ b ≤ u ∧ w < u+q ∧ u+s ≤ 2*(u+q-w) := by
    let m := max s b
    have hs : s ≤ m := le_max_left ..
    have hb : b ≤ m := le_max_right ..
    exact ⟨|m|+2*|w-q|+1, by
      have := abs_nonneg m
      have := le_abs_self m
      have := abs_nonneg (w-q)
      have := le_abs_self (w-q)
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩

  refine ⟨u, _, hu, (hx.veer_paid hw hp (Price.mon u) hq).mono hs, ?_⟩
  rw [he (Price.mon u) hq, h0]
  have := (Price.mon u).smul (hb _ ((Price.mon u).mono hu') (mon_pos _).ne')
  rw [smul_sub, smul_smul, mul_inv_cancel₀ (mon_pos _).ne'] at this
  simpa using this

theorem Windowed.invariant (hf : Windowed w r F)
    (hw : 0 < w) (hp : Okay p w) (hx : Staff w q X)
    (he : ∀ {Y : Vec} {b}, Staff w b Y → w < b → F (veer p Y) = F 0) :
    difZ F 0 (lie p X) = 0 :=
  (hf.on_lie hw hp hx (.const (F 0)) rfl (fun ht hb => he (hx.smul ht) hb)).trans
    (difZ_const ..)

end

/-! ### Gaussian measurements on the inner region -/

def stroke (w : ℝ) (p : Pilot) (T : K) (i : Fin 2) (n : KS2) (d : Page) : KMat 4 4 :=
  os w (field p d) T i n

theorem field_zero (p : Pilot) : field p 0 = p.g := add_zero _

section Combo

variable {ι : Type} [Fintype ι]

/-- Arc test for a fixed-point evaluation. -/
theorem combo_arc (u : ι → Page) {z : K → ι → K} (hz : Arc z) :
    Arc (fun t => field p (combo u (z t)) x) := by
  change Arc (fun t => p.g x + (∑ i, z t i • u i).1 x)
  simp only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply]
  exact .add (.const _) (.sum fun i _ => (hz.apply i).smul (.const _))

theorem combo_func_arc (u : ι → Page) {z : K → ι → K} (hz : Arc z) (n : KS2) :
    Arc (fun t => (combo u (z t)).2.1 T n) := by
  change Arc (fun t => (∑ i, z t i • u i).2.1 T n)
  simp only [Prod.snd_sum, Prod.smul_snd, Prod.fst_sum, Prod.smul_fst, Finset.sum_apply,
    Pi.smul_apply]
  exact .sum fun i _ => (hz.apply i).smul (.const _)

theorem combo_scalar_arc (u : ι → Page) {z : K → ι → K} (hz : Arc z) :
    Arc (fun t => (combo u (z t)).2.2) := by
  change Arc (fun t => (∑ i, z t i • u i).2.2)
  simp only [Prod.snd_sum, Prod.smul_snd]
  exact .sum fun i _ => (hz.apply i).smul (.const _)

end Combo

def pairMap (b : KMat 4 4) : KMat 4 4 →ₗ[K] K where
  toFun := EE.pair b
  map_add' _ _ := by simp [EE.pair, mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [EE.pair, Finset.mul_sum, mul_left_comm]

theorem pair_price {a b : KMat 4 4} (ha : Price q a) (hb : Price r b) :
    Price (q+r) (EE.pair a b) :=
  .sum fun _ _ => .sum fun _ _ => (ha.entry _ _).mul (hb.entry _ _)

theorem pair_lifts {U R : Type} [Reps U R] {a b : U → KMat 4 4} {S : Set U}
    (ha : LiftsOn a S) (hb : LiftsOn b S) :
    LiftsOn (fun n => EE.pair (a n) (b n)) S :=
  .sum fun _ _ => .sum fun _ _ => (ha.entry _ _).mul (hb.entry _ _)

variable [GaussTheory]

theorem lifts_os (hw : 0 < w) (hg : Booth w g T) (i) : Lifts (os w g T i) :=
  let h : T ∈ spanTime T := by change Price 0 (T-T); rw [sub_self]; exact .zero
  (((gaussLocal hw).regular_os hg i).right (a := T) (fun _ hn => ⟨h, hn⟩)).liftsOn

variable [AFTheory] [AxK.Theory]

theorem sensor_stroke (hw : 0 < w) (hp : Okay p w) (ht : High (-w) T) (i n) :
    Sensor w (-2*w) (stroke w p T i n) (fun d => changeOs w p d.1 T i n) where
  win := by
    intro ι _ u hu
    have hb (z : ι → K) (hz : z ∈ disc 0 0) :=
      (Sound.field hw hp (.combo hu hz)).booth ht
    exact ⟨fun _ ha hm => (gaussLocal hw).arc_os (fun _ hs => hb _ (hm hs))
        (fun _ _ => combo_arc _ ha) i n,
      fun z hz => (gaussLocal hw).price_os (hb z hz) i n⟩
  linear _ _ := rfl

section
variable [IntegrationTheory] [KAreaRender]

theorem lifts_changeOs (hw : 0 < w) (hp : Okay p w) (ht : High (-w) T)
    {d : Page} (hd : Paid w q d) (i) :
    Lifts (changeOs w p d.1 T i) :=
  (dif_area (fun n => ((sensor_stroke hw hp ht i n).win.line hd).1)
    (fun _ hs => lifts_os hw ((Sound.field hw hp (hd.slight_line hs)).booth ht) i) 1).1

theorem sensor_hear [GenericTheory] [ArcTheory] (J : Tests)
    (hp : p.Good) (hw : 0 < p.width) (ht : High (-p.width) T) :
    Sensor p.width (-2*p.width)
      (fun d => hear J p.width (field p d) T) (fun d => J.listen p d.1 T) := by
  refine Sensor.pi (fun i => Sensor.pi fun j => ?_)
  apply Sensor.area

  · intro n
    exact (sensor_stroke hw ⟨hp, le_rfl⟩ ht i n).map (pairMap (J.test j n))
      (fun _ hx => (pair_price ((J.ok j).price n) hx).mono (by simp))
  · intro d hd
    exact pair_lifts (J.ok j).reg.liftsOn
      (lifts_os hw ((Sound.field hw ⟨hp, le_rfl⟩ hd).booth ht) i)

end

variable [ArcTheory] [Cal.ZoomTheory] [ToolsTheory] [KCartDiff]

theorem Staff.os_invariant (h : Staff w q X) (hg : Sound w g)
    (ht : High (-w) T) (hq : w < q) :
    os w (gpull (via X) g) T = os w g T :=
  (gaussLocal hg.width).chart_os (hg.booth ht) ((h.pull hg hq).booth ht)
    (h.via_reg.mono (tray_sub hg.width ht))
    ⟨q, hq, fun _ hx => h.via_price (tray_sub hg.width ht hx)⟩
    (fun t _ => h.via_fixed t) (fun _ _ => rfl)

theorem Staff.hear_invariant (h : Staff w q X) (hg : Sound w g)
    (ht : High (-w) T) (hq : w < q) (J : Tests) :
    hear J w (gpull (via X) g) T = hear J w g T := by
  unfold hear
  rw [h.os_invariant hg ht hq]

/-- Exact gauge kernel, pointwise before applying any angular test. -/
theorem Staff.change_zero (h : Staff w q X) (hw : 0 < w) (hp : Okay p w)
    (ht : High (-w) T) (i n) :
    changeOs w p (L p X) T i n = 0 := by
  let hs := sensor_stroke hw hp ht i n
  refine (hs.dif (h.lie_paid hw hp) rfl).symm.trans (hs.win.invariant hw hp h ?_)
  intro Y b hb hq
  rw [stroke, stroke, veer_field, field_zero, hb.os_invariant (Sound.pilot hw hp) ht hq]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Spy
