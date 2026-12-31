module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Det.Match
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Round.Frame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDisc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# First integral for the scale in Weyl gauges

ADS. In a Weyl gauge, matching shape jets
doesn't determine the conformal scale on the base. We are free to
rescale, but its effect on the axial frequency must be much smaller
than our fiber rescaling.

We estimate variation of (gradient square of the area) divided
by square root of area. Its transport in vacuum is *quadratic*
in shape derivatives. Move up a vertical ray from the equator,
in an intermediate vacuum collar over the sources. The excess decay
pays for a steep gradient of the variation in the near zone. At an
outer radius we already have a strong estimate due to zero leading
mass of the trial variation.

Here: local laws as analytic functions of metric data;
quantitative comparison along the vertical; in (t, z) units
adjusted as for `Frame.tickMetric`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Det.Flat

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped KArith

open ZoomCalc Ell Ell.Orbit Stage Matrix Cal
open Round.Frame (slope)
variable [Request] [Design] [Block]

abbrev Meter := Ten K × (Fin 2 → Ten K)
abbrev η : Ten K := keta 4
def origin : Meter := (η, vec2 (slope • η) 0)

def flux (m : Meter) : KV 2 :=
  fun i => difZ area m.1 (m.2 i)

def star (m : Meter) : KV 2 := rotate m.1 (flux m)

def wind (m : Meter) : KV 2 :=
  (base m.1)⁻¹ *ᵥ flux m

def sq (m : Meter) : K :=
  flux m ⬝ᵥ wind m

def ratio (m : Meter) := sq m / K.sqrt (area m.1)

def flow (m : Meter) (i : Fin 2) : BlockMat K :=
  (shape m.1)⁻¹ * difZ shape m.1 (m.2 i)

def stress (m : Meter) : BlockMat K :=
  Matrix.of fun i j => (flow m i * flow m j).trace

def force (m : Meter) (i : Fin 2) : K :=
  K.sqrt (area m.1) / 4 *
    (flux m i * ((base m.1)⁻¹ * stress m).trace -
      2 * (stress m *ᵥ wind m) i)

/-! ## Algebraic laws as analytic functions on first data -/

lemma gram_det : (gram η).det = -1 := by
  rw [Matrix.det_fin_two]
  change (-1 : K) * 1 - 0 * 0 = -1
  ring

lemma mixed_eq : mixed η = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma slide_eq : slide η = 0 := by rw [slide, mixed_eq, mul_zero]

lemma base_eq : base η = 1 := by
  rw [base, slide_eq, mul_zero, sub_zero]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma area_eq : area η = 1 := by
  rw [area, gram_det]
  change K.sqrt |-1| = 1
  rw [abs_neg, abs_one, K.sqrt_one]

lemma measureB_eq : measureB η = 1 := by
  rw [measureB, base_eq, det_one]
  change K.sqrt |1| = 1
  rw [abs_one, K.sqrt_one]

lemma priceη : Price 0 η := by
  intro i j
  simp only [η, keta, diagonal_apply]
  split_ifs <;> zprice []

private lemma idη : FairZ 0 η (fun G => G) := by
  refine FairZ.id le_rfl ?_
  simpa only [neg_zero] using priceη

private lemma idm : FairZ 0 origin (fun m => m) := by
  refine FairZ.id le_rfl ?_
  rw [neg_zero]
  refine priceη.pair (price_pi_iff.mpr (Fin.forall_fin_two.mpr ⟨?_, Price.zero⟩))
  exact ((Price.real _).smul priceη).mono (by norm_num)

lemma gram_fair : FairZ 0 η gram :=
  FairZ.matrix le_rfl fun _ _ => idη.entry _ _

private lemma mixed_fair : FairZ 0 η mixed :=
  FairZ.matrix le_rfl fun _ _ => idη.entry _ _

variable [ArcTheory] {G : Ten K}

lemma slide_fair : FairZ 0 η slide :=
  ((gram_fair.matrix_inv (show Low 0 _ by rw [gram_det]; zprice [])).mul mixed_fair).mono
    (by norm_num)

lemma base_fair : FairZ 0 η base :=
  FairZ.sub (.matrix le_rfl fun _ _ => idη.entry _ _)
    ((mixed_fair.transpose.mul slide_fair).mono (by norm_num))

private lemma invBase_fair : FairZ 0 η (fun G => (base G)⁻¹) :=
  (base_fair.matrix_inv (show Low 0 _ by rw [base_eq, det_one]; zprice [])).mono (by norm_num)

lemma gram_neg (h : G ∈ disc 0 η) : (gram G).det < 0 := by
  refine neg_pos.mp (gram_fair.det.neg.pos (by rw [gram_det]; norm_num)
    (show Low 0 _ by rw [gram_det]; zprice []) ?_)
  simpa using h

lemma base_pos (h : G ∈ disc 0 η) : 0 < (base G).det :=
  base_fair.det.pos (by rw [base_eq, det_one]; norm_num)
    (show Low 0 _ by rw [base_eq, det_one]; zprice []) (by simpa)

lemma base_one_pos (h : G ∈ disc 0 η) : 0 < base G 1 1 :=
  (base_fair.entry _ _).pos (by rw [base_eq, Matrix.one_apply_eq]; norm_num)
    (show Low 0 _ by rw [base_eq, Matrix.one_apply_eq]; zprice []) (by simpa)

lemma area_formula (h : G ∈ disc 0 η) : area G = K.sqrt (-(gram G).det) :=
  congrArg K.sqrt (abs_of_neg (gram_neg h))

variable [ElemTheory]

lemma area_fair : FairZ 0 η area :=
  ((gram_fair.det.neg.sqrt (show Low 0 _ by rw [gram_det]; zprice [])).mono (by norm_num)).congr
    fun _ h => (area_formula h).symm

lemma area_pos (h : G ∈ disc 0 η) : 0 < area G :=
  area_fair.pos (by rw [area_eq]; norm_num)
    (show Low 0 _ by rw [area_eq]; zprice []) (by simpa)

lemma measureB_fair : FairZ 0 η measureB :=
  ((base_fair.det.sqrt (show Low 0 _ by rw [base_eq, det_one]; zprice [])).mono
    (by norm_num)).congr fun _ h => congrArg K.sqrt (abs_of_pos (base_pos h)).symm

lemma shape_fair : FairZ 0 η shape :=
  ((area_fair.inv (show Low 0 _ by rw [area_eq]; zprice [])).smul gram_fair).mono (by norm_num)

private lemma sqrt_fair : FairZ 0 η (fun G => K.sqrt (area G)) :=
  (area_fair.sqrt (show Low 0 _ by rw [area_eq]; zprice [])).mono (by norm_num)

omit [ElemTheory] [ArcTheory] in
private lemma first {A : Type} [Prices A] [Arcs A] {f : Ten K → A}
    (hf : FairZ 0 η f) : FairZ 0 origin (fun m => f m.1) :=
  hf.pull idm.fst.hol fun _ h => (mem_disc.mp h).fst

omit [ElemTheory] in
private lemma data {A : Type} [Prices A] [Arcs A] [AddCommGroup A] [Module K A] [Cart A]
    {f : Ten K → A} (hf : FairZ 0 η f) (i) :
    FairZ 0 origin (fun m => difZ f m.1 (m.2 i)) := by
  refine ⟨le_rfl, ?_, fun m h => ?_⟩
  · intro c hc hm
    exact hf.hol.arc_difZ (.disc ..) hc.fst (hc.snd.apply i)
      fun _ ht => (mem_disc.mp (hm ht)).fst
  · exact ((hf.center (mem_disc.mp h).fst).price_difZ ((idm.bound _ h).snd.apply i)).mono
      (by norm_num)

lemma flux_fair : FairZ 0 origin flux := .pi le_rfl (data area_fair)

private lemma wind_fair : FairZ 0 origin wind :=
  ((first invBase_fair).mulVec flux_fair).mono (by norm_num)

lemma star_fair : FairZ 0 origin star := by
  refine FairZ.pi le_rfl (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · exact ((first measureB_fair).mul (wind_fair.apply 1).neg).mono (by norm_num)
  · exact ((first measureB_fair).mul (wind_fair.apply 0)).mono (by norm_num)

lemma sq_fair : FairZ 0 origin sq := (flux_fair.dot wind_fair).mono (by norm_num)

lemma ratio_fair : FairZ 0 origin ratio :=
  (sq_fair.div (first sqrt_fair) (show Low 0 (K.sqrt (area η)) by
    rw [area_eq, K.sqrt_one]; zprice [])).mono (by norm_num)

private lemma flow_fair (i) : FairZ 0 origin (fun m => flow m i) := by
  have a : FairZ 0 η (fun G => (shape G)⁻¹) :=
    (shape_fair.matrix_inv (show Low 0 _ by
      rw [shape, area_eq, inv_one, one_smul, gram_det]; zprice [])).mono (by norm_num)
  exact ((first a).mul (data shape_fair i)).mono (by norm_num)

/-- Differential of area at the center; also used for equator probes. -/
lemma area_dif (v : Ten K) : difZ area η v = (v 1 1 - v 0 0) / 2 := by
  have d : HasDifZ gram η v (gram v) :=
    hasDifZ_matrix_iffZ.mpr fun i j => (HasDifZ.id (x := η)).entryZ (fib i) (fib j)
  have p := d.detZ.neg.sqrt (by rw [gram_det]; norm_num)
  rw [(p.congr (g := area) ⟨0, fun _ h => (area_formula h).symm⟩).difZ,
    gram_det, neg_neg, K.sqrt_one, adjugate_fin_two]
  simp only [trace, diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
  change -(1 * v 0 0 + -0 * v 1 0 + (-0 * v 0 1 + -1 * v 1 1)) / (2*1) = _
  ring

private lemma area_ray (r : K) : difZ area η (r • η) = r := by
  rw [area_dif]; change (r*1-r* -1)/2 = r; ring

private lemma shape_ray (r : K) : difZ shape η (r • η) = 0 := by
  have d : HasDifZ gram η (r • η) (r • gram η) :=
    hasDifZ_matrix_iffZ.mpr fun i j => (HasDifZ.id (x := η)).entryZ (fib i) (fib j)
  exact (((area_fair.holAt.hasDifZ _).inv (by rw [area_eq]; exact one_ne_zero)).smul' d
    |>.congr_value (by simp [area_ray, area_eq])).difZ

lemma flux_eq : flux origin = vec2 slope 0 := by
  refine ext2 (area_ray _) ?_
  change difZ area η 0 = 0
  simpa only [zero_smul] using area_ray 0

lemma star_eq : star origin = vec2 0 slope := by
  rw [star, flux_eq, rotate, show origin.1 = η from rfl, base_eq, measureB_eq, inv_one, one_mulVec]
  exact ext2 (show (1:K)* -0 = 0 by norm_num) (one_mul _)

lemma sq_eq : sq origin = slope ^ 2 := by
  rw [sq, wind, show origin.1 = η from rfl, base_eq, flux_eq, inv_one, one_mulVec]
  simp [dotProduct, Fin.sum_univ_two, pow_two]

private lemma flow_eq (i) : flow origin i = 0 := by
  have e : difZ shape η (origin.2 i) = 0 := by
    fin_cases i
    · exact shape_ray slope
    · change difZ shape η 0 = 0
      simpa only [zero_smul] using shape_ray 0
  rw [flow, show origin.1 = η from rfl, e, mul_zero]

variable {m n : Meter} {e p : ℝ}

lemma price_force (he : 0 < e) (hm : Price e (m-origin)) (i) : Price (2*e) (force m i) := by
  have h := mem_disc.mpr (hm.high he)
  have k (i) : Price e (flow m i) := by
    simpa [flow_eq] using (flow_fair i).price_sub h hm
  have b : Price (e+e) (stress m) := price_matrix_iff.mpr fun i j =>
    by
      simp only [stress, of_apply, trace, diag_apply]
      exact Price.sum fun _ _ => ((k i).mul (k j)).entry _ _
  have t : Price (2*e) ((base m.1)⁻¹ * stress m).trace := by
    simp only [trace, diag_apply]
    exact Price.sum fun _ _ => (((first invBase_fair).bound m h).mul b |>.entry _ _).mono (by karith)
  have v := b.mulVec (wind_fair.bound m h) |>.apply i
  have u := (flux_fair.bound m h).apply i
  have w := (first sqrt_fair).bound m h
  unfold force
  zprice [t, v, u, w]

private lemma force_hol (i) : Hol (fun m => force m i) (disc 0 origin) := by
  have s : Hol stress (disc 0 origin) :=
    hol_matrix_iffZ.mpr fun j k =>
      by
        simp only [stress, of_apply, trace, diag_apply]
        exact Hol.sum fun _ _ => ((flow_fair j).hol.mul (flow_fair k).hol).entryZ _ _
  simp only [force, div_eq_mul_inv, trace, diag_apply]
  exact ((first sqrt_fair).hol.mul (.const _)).mul
    (((flux_fair.hol.apply i).mul (.sum fun _ _ =>
      ((first invBase_fair).hol.mul s).entryZ _ _)).sub
      (.mul (.const _) ((s.mulVecZ wind_fair.hol).apply i)))

lemma price_force_sub (he : 0 < e) (hm : Price e (m-origin))
    (hp : e < p) (d : Price p (n-m)) (i) :
    Price (p+e) (force n i - force m i) := by
  have h : Hol (fun z => force z i) (disc e m) :=
    ((force_hol i).center (mem_disc.mpr (hm.high he))).mono (disc_anti he.le)
  refine (h.price_sub_disc (p := 2*e) ?_ (d.high hp) mem_disc_self d).mono (by karith)
  intro z hz
  apply price_force he
  rw [← sub_add_sub_cancel z m]
  exact (mem_disc.mp hz).price.add hm

/-! ## Stationary fields -/

abbrev Profile := KV 2 → Ten K

def station (E : Profile) : MetricField K := fun y => E (bot2 y)

def dataAt (E : Profile) (x : KV 2) : Meter := (E x, fun i => difZ E x (Pi.single i 1))

def weight (E : Profile) (x : KV 2) : K := area (E x)

def scale (E : Profile) (x : KV 2) : K := ratio (dataAt E x)

variable {E : Profile} {x : KV 2} {y : KV 4} {U : Set (KV 2)}

structure Near (E : Profile) (x : KV 2) : Prop where
  close : dataAt E x ∈ disc 0 origin
  hol : HolAt E x

structure Pure (E : Profile) (x : KV 2) : Prop extends Near E x where
  metr : ∀ y, bot2 y = x → Placed (station E) y
  vacuum : ∀ y, bot2 y = x → EE.Spot.ricci (station E) y = 0
  circular : ∀ y, bot2 y = x → ∀ᶠ z in hood y, Circular (station E) z

open Filter
section
omit [ElemTheory]

lemma hol_data (h : Hol E U) (hu : WideZ U) : Hol (dataAt E) U := by
  refine h.pair (hol_pi_iff.mpr fun i => ?_)
  intro c hc hm
  exact h.arc_difZ hu hc (.const _) hm

lemma Near.hol_data (h : Near E x) : HolAt (dataAt E) x :=
  let ⟨r, hr⟩ := h.hol; ⟨r, Flat.hol_data hr (.disc ..)⟩

omit [ArcTheory] in
lemma hol_bot : HolAt bot2 y := ⟨0, hol_bot2 Hol.id⟩

omit [ArcTheory] in
lemma data_bot (i) : HasDifZ bot2 y (Pi.single (bas i) 1) (Pi.single i 1) := by
  let h : HasDifZ (fun t => t) y (Pi.single (bas i) 1) _ := HasDifZ.id
  fin_cases i
  · exact hasDifZ_pi_iff.mpr (Fin.forall_fin_two.mpr ⟨h.apply 2, h.apply 3⟩)
  · exact hasDifZ_pi_iff.mpr (Fin.forall_fin_two.mpr ⟨h.apply 2, h.apply 3⟩)

lemma Near.eventually (h : Near E (bot2 y)) :
    ∀ᶠ z in nhdsZ y, Near E (bot2 z) := by
  refine hol_bot.contAtZ.tendsto.eventually ?_
  refine (h.hol.eventually.and (h.hol_data.contAtZ.tendsto.eventually
    (show ∀ᶠ m in nhdsZ _, m ∈ disc 0 origin from ⟨0, disc_subset h.close⟩))).mono ?_
  exact fun _ g => ⟨g.2, g.1⟩

omit [ArcTheory] in
lemma Near.fst (h : Near E x) : E x ∈ disc 0 η := (mem_disc.mp h.close).fst

end

lemma Near.weight (h : Near E x) : HolAt (weight E) x :=
  (area_fair.center h.fst).holAt.comp h.hol

lemma Near.flux (h : Near E x) (i) :
    D i (Flat.weight E) x = Flat.flux (dataAt E x) i :=
  (area_fair.center h.fst).holAt.difZ_comp h.hol _

lemma Near.dArea (h : Near E (bot2 y)) :
    dArea (station E) y = Flat.flux (dataAt E (bot2 y)) :=
  funext fun i => ((data_bot i).comp h.weight).difZ.trans (h.flux i)

lemma Near.square (h : Near E (bot2 y)) :
    square (station E) y = sq (dataAt E (bot2 y)) := by
  rw [Orbit.square, gradArea, h.dArea]; rfl

private lemma shapeStress_eq (h : Near E (bot2 y)) :
    shapeStress (station E) y = stress (dataAt E (bot2 y)) := by
  have c : shapeCurrent (station E) y = flow (dataAt E (bot2 y)) := by
    funext i
    refine congrArg ((shape (E (bot2 y)))⁻¹ * ·) ?_
    have d := (((data_bot i).comp h.hol).comp (shape_fair.center h.fst).holAt)
    ext a b
    exact (d.entryZ a b).difZ
  simp only [shapeStress, c]; rfl

lemma Near.scale (h : Near E x) : HolAt (scale E) x :=
  (ratio_fair.center h.close).holAt.comp h.hol_data

variable [ZoomTheory] [OrbitTheory]

omit [ArcTheory] [ElemTheory] in
lemma Pure.facts (h : Pure E (bot2 y)) : VacuumFacts (station E) y :=
  (h.metr _ rfl).facts.vacuum (h.circular _ rfl) (h.vacuum _ rfl)

omit [ArcTheory] [ElemTheory] [ZoomTheory] [OrbitTheory] in
private lemma cancel (a z f b c : K) (h : 0 < a) :
    ((a⁻¹ * f * z / 2 - a / 2 * b + a / 4 * f * c) * K.sqrt a -
      z * (f / (2 * K.sqrt a))) / K.sqrt a ^ 2 =
    K.sqrt a / 4 * (f * c - 2*b) := by
  generalize ht : K.sqrt a = t
  have k : t ≠ 0 := ht ▸ (K.sqrt_pos.mpr h).ne'
  rw [← show t^2 = a by rw [←ht, K.sq_sqrt h.le]]
  field_simp
  ring

lemma Pure.force (h : Pure E x) (i) : D i (scale E) x = force (dataAt E x) i := by
  obtain ⟨y, rfl⟩ : ∃ y, x = bot2 y := ⟨_, (bot2_stack2 0 x).symm⟩
  have k := (sq_fair.center h.close).holAt.comp h.hol_data
  have d : difZ (fun z => sq (dataAt E z)) (bot2 y) (Pi.single i 1) =
      db (square (station E)) y i :=
    ((data_bot i).comp k).difZ.symm.trans
      (difZ_congr (h.eventually.mono fun _ g => g.square.symm) _)
  have f : difZ (weight E) (bot2 y) (Pi.single i 1) = flux (dataAt E (bot2 y)) i :=
    h.flux i
  have hp : 0 < weight E (bot2 y) := area_pos h.fst
  refine ((k.hasDifZ _).div ((h.weight.hasDifZ _).sqrt hp)
    (K.sqrt_pos.mpr hp).ne').difZ.trans ?_
  rw [d, f, h.facts.dSquare, rate, gradArea, h.dArea, h.square, shapeStress_eq h.toNear,
    Pi.smul_apply, smul_eq_mul]
  exact cancel _ _ _ _ _ hp

/-! ## Comparison from the upper path -/

variable [IntegrationTheory] {p0 A : K} {E' : Profile}

lemma vertical {v k : ℝ}
    (ha : 0 < A) (hv : Price v A)
    (h : ∀ t ∈ Set.Icc 0 A, Pure E (vec2 p0 t))
    (h' : ∀ t ∈ Set.Icc 0 A, Pure E' (vec2 p0 t))
    (hl : LiftsOn (fun t => dataAt E (vec2 p0 t)) (Set.Icc 0 A))
    (hl' : LiftsOn (fun t => dataAt E' (vec2 p0 t)) (Set.Icc 0 A))
    (d : ∀ t ∈ Set.Icc 0 A, ∃ e, 0 < e ∧ e < k-e ∧
      Price e (dataAt E (vec2 p0 t) - origin) ∧
      Price (k-e) (dataAt E' (vec2 p0 t) - dataAt E (vec2 p0 t)))
    (u : Price (k+v) (dataAt E' (vec2 p0 A) - dataAt E (vec2 p0 A))) :
    Price (k+v) (scale E' (vec2 p0 0) - scale E (vec2 p0 0)) := by
  let f (t) := scale E' (vec2 p0 t) - scale E (vec2 p0 t)
  let g (t) := force (dataAt E' (vec2 p0 t)) 1 - force (dataAt E (vec2 p0 t)) 1
  have lift := ratio_fair.hol.lifts_disc
  have lf : LiftsOn f (Set.Icc 0 A) :=
    (lift.comp hl' (fun _ ht => (h' _ ht).close)).sub
      (lift.comp hl fun _ ht => (h _ ht).close)
  have df (t) (ht : t ∈ Set.Ioo 0 A) : HasDifZ f t 1 (g t) := by
    have ht := Set.Ioo_subset_Icc_self ht
    have dt : HasDifZ (vec2 p0) t 1 (Pi.single 1 1) :=
      hasDifZ_pi_iff.mpr (Fin.forall_fin_two.mpr ⟨HasDifZ.const p0, HasDifZ.id⟩)
    exact ((dt.comp (h' _ ht).scale).congr_value ((h' _ ht).force 1)).sub
      ((dt.comp (h _ ht).scale).congr_value ((h _ ht).force 1))
  obtain ⟨t, ht, r⟩ := mean_valueZ ha lf df
  obtain ⟨e, he, hk, hd, hd'⟩ := d _ (Set.Ioo_subset_Icc_self ht)
  have w : Price k (g t) := (price_force_sub he hd hk hd' 1).mono (by karith)
  have a := Set.right_mem_Icc.mpr ha.le
  change Price _ (f 0)
  rw [← sub_sub_cancel (f A) (f 0), r, sub_zero]
  exact Price.sub (ratio_fair.hol.price_sub_disc ratio_fair.bound
    (h' _ a).close (h _ a).close u |>.mono (by karith)) (w.mul hv)

/-! ## Regular boxes -/

/-- A vacuum collar of uniform disc quality. -/
structure Box (E : Profile) (x : KV 2) (w e : ℝ) : Prop where
  pos : 0 < e
  hol : Hol E (disc w x)
  pure : ∀ y ∈ disc w x, Pure E y
  near : ∀ y ∈ disc w x, Price e (dataAt E y - origin)

variable {w : ℝ}

omit [IntegrationTheory] in
lemma Box.price_scale (h : Box E x w e) {z z' : KV 2} (hz : z ∈ disc w x)
    (hz' : z' ∈ disc w x) (d : Price p (z-z')) :
    Price (2*e+p) (scale E z - scale E z') := by
  have a : Hol (scale E) (disc w x) :=
    ratio_fair.hol.comp (hol_data h.hol (.disc ..)) fun _ hy => (h.pure _ hy).close
  refine a.price_sub_of_difZ (fun y hy v hv => ?_) hz hz' d
  rw [difZ_eq_sum_D (a.at_disc hy)]
  refine Price.sum fun i _ => ?_
  rw [(h.pure _ hy).force]
  exact ((hv.apply i).smul (price_force h.pos (h.near _ hy) i)).mono (by karith)

/-! ## Weyl coordinate potentials -/

def potential (v : KV 2 → KV 2) (x y : KV 2) : K :=
  ∫ᶻ t in (0:K)..1, v (x + t • (y-x)) ⬝ᵥ (y-x)

omit [ArcTheory] [ElemTheory] [ZoomTheory] [OrbitTheory] [IntegrationTheory] in
lemma potential_self (v : KV 2 → KV 2) (x) : potential v x x = 0 := by
  simp [potential]

omit [ElemTheory] [OrbitTheory] in
private lemma potential_spec {v : KV 2 → KV 2} (h : Hol v (disc w x))
    (hh : ∀ y ∈ disc w x, D 0 (fun z => v z 1) y = D 1 (fun z => v z 0) y) :
    Hol (potential v x) (disc w x) ∧
      ∀ y ∈ disc w x, ∀ i, D i (potential v x) y = v y i := by
  let I := (boxZ (0 : K) 1).set
  have mem {t y} (ht : t ∈ I) (hy : y ∈ disc w x) : x+t • (y-x) ∈ disc w x := by
    rw [mem_disc, add_sub_cancel_left]
    rw [show I = _ from boxZ_set_k .., Set.uIcc_of_le zero_le_one] at ht
    have : Price 0 t := by zprice +sign [ht.1, ht.2]
    zprice [this, mem_disc.mp hy]
  let f y (t : K) := v (x+t • (y-x)) ⬝ᵥ (y-x)
  have hv y (hy : y ∈ disc w x) : LiftsOn (fun t => v (x+t • (y-x))) I :=
    h.lifts_disc.comp (.add (.const _) (.smul .id (.const _))) fun _ ht => mem ht hy
  have hf y (hy : y ∈ disc w x) : IntegrableZ (f y) (boxZ 0 1) := by
    apply LiftsOn.integrableZ
    simp only [f, dotProduct, Fin.sum_univ_two]
    exact LiftsOn.add (.mul ((hv y hy).apply _) (.const _))
      (.mul ((hv y hy).apply _) (.const _))
  have ha t (ht : t ∈ I) : Hol (fun y => f y t) (disc w x) :=
    (h.comp (.add (.const _) (.smul (.const _) (.sub .id (.const _)))) (fun _ => mem ht)).dotZ
      (.sub .id (.const _))
  refine ⟨hol_integralZ ha hf, fun y hy i => ?_⟩
  have n : NearZ y (disc w x) := ⟨w, disc_subset hy⟩
  refine (hasDifZ_integralZ_hol ha hf n _).difZ.trans ?_
  have li := (integrableZ_difZ_hol ha hf n (Pi.single i 1)).lifts
  have lp : LiftsOn (fun t => t * v (x+t • (y-x)) i) (boxZ 0 1).set :=
    LiftsOn.id.mul ((hv y hy).apply i)
  rw [boxZ_set_k] at lp li
  refine (integralZ_eq_sub lp li ?_).trans (by rw [one_smul, add_sub_cancel, zero_mul, one_mul, sub_zero])
  intro t ht
  have ht : t ∈ I := by rw [show I = _ from boxZ_set_k ..]; exact Set.uIoo_subset_uIcc_self ht
  let z := x+t • (y-x)
  have vz := h.at_disc (mem ht hy)
  have dy : HasDifZ (fun u => u-x) y (Pi.single i 1) (Pi.single i 1) :=
    (HasDifZ.id.sub (.const _)).congr_value (sub_zero _)
  have dr : HasDifZ (fun u => x+t • (u-x)) y (Pi.single i 1) (t • Pi.single i 1) :=
    ((HasDifZ.const _).add ((HasDifZ.const t).smul' dy)).congr_value (by simp)
  have idt : HasDifZ (fun t => t) t 1 1 := .id
  have dt : HasDifZ (fun t => x+t • (y-x)) t 1 (y-x) :=
    ((HasDifZ.const _).add (idt.smul' (.const (y-x)))).congr_value (by simp)
  refine (idt.mul (dt.comp (vz.apply i))).congr_value ?_
  unfold f
  rw [((dr.comp vz).dotZ dy).difZ, vz.difZ_dir_smul, smul_dotProduct,
    dotProduct_single, one_mul, mul_one, add_comm]
  change t * _ + v z i = _ + v z i
  congr 1
  rw [smul_eq_mul, difZ_eq_sum_D (vz.apply i)]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_eq_mul, mul_comm, (niceV_zoom.mpr vz).difZ_D]
  congr 1
  have c := hh _ (mem ht hy)
  fin_cases i <;> fin_cases j
  · rfl
  · exact c.symm
  · exact c
  · rfl

def height (E : Profile) (x) := potential (fun y => star (dataAt E y)) x

def shift (E : Profile) (x y : KV 2) : KV 2 := fun i => potential (fun z => slide (E z) i) x y

namespace Box

omit [IntegrationTheory] in
private lemma closed (h : Pure E x) :
    D 0 (fun z => star (dataAt E z) 1) x = D 1 (fun z => star (dataAt E z) 0) x := by
  obtain ⟨y, rfl⟩ : ∃ y, x = bot2 y := ⟨_, (bot2_stack2 0 x).symm⟩
  have t := (star_fair.center h.close).holAt.comp h.hol_data
  have d (i j) : D i (fun z => star (dataAt E z) j) (bot2 y) =
      D (bas i) (fun z => rotate (station E z) (dArea (station E) z) j) y := by
    refine ((data_bot i).comp (t.apply j)).difZ.symm.trans (difZ_congr ?_ _)
    filter_upwards [h.eventually] with z hz
    rw [hz.dArea]; rfl
  rw [d, d]
  exact sub_eq_zero.mp h.facts.harmonic

lemma height_spec (h : Box E x w e) :
    Hol (height E x) (disc w x) ∧
      ∀ y ∈ disc w x, ∀ i, D i (height E x) y = star (dataAt E y) i :=
  potential_spec (star_fair.hol.comp (hol_data h.hol (.disc ..))
    fun _ hy => (h.pure _ hy).close) fun _ hy => closed (h.pure _ hy)

omit [ElemTheory] [ZoomTheory] [OrbitTheory] [IntegrationTheory] in
private lemma closed_slide (h : Pure E x) (a) :
    D 0 (fun z => slide (E z) a 1) x = D 1 (fun z => slide (E z) a 0) x := by
  obtain ⟨y, rfl⟩ : ∃ y, x = bot2 y := ⟨_, (bot2_stack2 0 x).symm⟩
  have t := (slide_fair.center h.fst).holAt.comp h.hol
  obtain ⟨_, c⟩ := h.circular y rfl
  exact ((data_bot 0).comp (t.entryZ _ _)).difZ.symm.trans
    ((c mem_disc_self a).trans ((data_bot 1).comp (t.entryZ _ _)).difZ)

omit [ElemTheory] [OrbitTheory] in
lemma shift_spec (h : Box E x w e) :
    Hol (shift E x) (disc w x) ∧
      ∀ y ∈ disc w x, ∀ i a, D i (fun z => shift E x z a) y = slide (E y) a i := by
  have g (a) : Hol (fun y => slide (E y) a) (disc w x) :=
    hol_pi_iff.mpr fun _ =>
      (slide_fair.hol.comp h.hol (fun _ hy => (h.pure _ hy).fst)).entryZ _ _
  have p (a) := potential_spec (g a) (fun _ hy => closed_slide (h.pure _ hy) a)
  exact ⟨hol_pi_iff.mpr (fun a => (p a).1), fun y hy i a => (p a).2 y hy i⟩

end Box

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Det.Flat
