module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Killing.Algebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Pocket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Zoom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.RateTools
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Iso.Axial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDisc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseCompactness

/-!
# Differential projection on axial tones

F.D5b (axial projection; prescribing clock mean) and D8; ADS.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Killing

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc
open scoped Matrix

/-!
## The axial test in computational coordinates

The prolongation algebra is natural; thus our adapted-coordinate test
controls a determinant in the fixed computational chart.
-/

section

open Filter Cal T.Glide
variable [Zoom] {b : Ann K} {w : ℝ}

/-- Prolongation matrix in Cartesian coordinates. -/
def engine (b : Ann K) (x : Vec K) : Square K :=
  symbol b.gCart AxK.axis x

section

variable {b : Spine K} [ArcTheory]

theorem tube_near (h : b.Charted w) {x} (hx : x ∈ b.tube) :
    b.tube ∈ nhdsZ x := by
  have e : HolAt b.pitch x := ⟨_, h.pitch_reg.hol _ hx⟩
  apply e.contAtZ.tendsto (U := b.pitches)
  apply mem_nhdsZ.mpr
  have d : 0 < b.wide - |b.pitch x - b.p₀| := sub_pos.mpr hx
  obtain ⟨p, hp⟩ := exists_low d.ne'
  refine ⟨p, fun y hy => ?_⟩
  exact (abs_sub_le y (b.pitch x) b.p₀).trans_lt (lt_sub_iff_add_lt.mp
    (((mem_disc.mp hy).abs_lt hp).trans_eq (abs_of_pos d)))

theorem metric_cart (h : b.Regular w) {x} (hx : x ∈ b.tube) :
    EE.Spot.IsMetricAt b.gCart x where
  nice := niceM_zoom.mpr ⟨_, h.cart_reg.hol _ hx⟩
  eventually_isSymm :=
    Filter.eventually_of_mem (tube_near h.toCharted hx) fun _ hy => h.cart_symm hy
  det_ne := (h.cart_det hx).ne

end

theorem nice_axis (x) : niceV AxK.axis x := by
  intro i
  fin_cases i <;> simp [AxK.axis, vec4, nice_zoom]
  · exact .const _
  · exact .neg (HolAt.id.apply _)
  · exact HolAt.id.apply _
  · exact .const _

private def az : Vec K → Vec K := fun _ => Pi.single 1 1

private theorem keta_self (n) : keta n * keta n = 1 := by
  rw [keta, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr
  ext
  split <;> simp

variable {c : Touch.Chart} {u : Vec K}

open EE.Spot in
private theorem adapted_symbol [ZoomTheory] (hc : Touch.Fair b w u c) (lam : K) :
    Recipe.build (c.germ b lam) = symbol (c.metric b) az 0 := by
  have j : Recipe.jet (c.germ b lam) ![] = (c.metric b 0)⁻¹ := by
    refine Eq.trans (b := c.metric b 0) ?_ ?_
    · ext i j; simp [Recipe.jet, Touch.Chart.germ, iterZ_zero]
    rw [hc.ortho, Matrix.inv_eq_left_inv (keta_self 4)]
  rw [Recipe.build, j, symbol, axis, riemannUp]

  have k : (fun i => Recipe.jet (c.germ b lam) ![i]) = dm (c.metric b) 0 := by
    ext i a b'
    simp [Recipe.jet, Touch.Chart.germ, iterZ_succ, iterZ_zero, dm, D_zoom]
  have l : (fun i j => Recipe.jet (c.germ b lam) ![i, j]) = ddm (c.metric b) 0 := by
    ext i j a b'
    simp [Recipe.jet, Touch.Chart.germ, iterZ_succ, iterZ_zero, ddm, dm, D_zoom]
  rw [k, l]
  congr 1
  ext i j
  simp [nablaVec, EE.nablaVec, christ, dv, az, Pi.single_apply, D_const]

private def translate (c : Touch.Chart) (t z : K) (y : Vec K) :=
  slide t z (c.coord y)

private theorem jac_translate [ArcTheory] {y} (hy : HolAt c.coord y) (t z) :
    T.Glide.jac (translate c t z) y = T.Glide.jac c.coord y := by
  ext i j
  have h := ((hy.apply i).hasDifZ (Pi.single j 1)).add
    (.const (![t, z, (0 : K), 0] i))
  rw [add_zero] at h
  exact h.difZ

private theorem slide_col (hc : Touch.Fair b w u c) {y} (hy : y ∈ disc w 0) :
    difZ c.coord y (az y) = c.frame 1 1 • az y := by
  apply HasDifZ.difZ
  intro p
  refine ⟨w+1, fun t ht hn => ?_⟩
  have e : ∀ a, slide 0 a = fun z => z + a • az y := by
    intro a
    ext z i
    fin_cases i <;> simp [slide, az]
  have hs : slide 0 t y ∈ disc w 0 := by
    rw [e]
    rw [mem_disc, sub_zero] at *
    apply hy.add
    have ha : Price 0 (az y) := by
      intro i
      simp only [az, Pi.single_apply]
      split
      · exact .one
      · exact .zero
    exact (ht.smul ha).high (by linarith)
  have h := hc.slide_eq hy hs
  rw [e, zero_mul, zero_mul, zero_add, e] at h
  rw [h, add_sub_cancel_left, smul_smul, inv_mul_cancel_left₀ hn, sub_self]
  exact .zero

private theorem ee_pull (g : Vec K → Mat K) (f) :
    EE.Spot.pull f g = T.Glide.pull g f := by
  funext y
  rw [EE.Spot.pull, EE.Spot.jac_self]
  rfl

private theorem chart_det_ne {g : Vec K → Mat K} {f} {a : K}
    (h : a • EE.Spot.pull f g 0 = keta 4) : (Jac f 0).det ≠ 0 := by
  intro e
  have s := keta_self 4
  rw [← h, EE.Spot.pull, EE.Spot.jac_self, EE.pull] at s
  have d := congrArg Matrix.det s
  simp only [Matrix.det_mul, Matrix.det_smul, e, mul_zero, Matrix.det_one] at d
  exact zero_ne_one d

variable [ArcTheory] [PocketTheory] [ZoomTheory] [EE.Theory]

private theorem latch_change (h : b.Regular w) (hu : u ∈ b.pocketBand)
    (hc : Touch.Fair b w u c) (lam t z η : K) :
    test.value (c.germ b lam) (c.frequency b η) =
      (b.pocketUnit / 3 * c.frame 1 1)^40 *
        latch (engine b (b.pocketChart (slide t z u))) η := by
  let m := b.pocketUnit / 3 * c.frame 1 1
  let g := translate c t z
  let f := b.pocketChart ∘ g
  have e : slide t z u = g 0 := (congrArg (slide t z) hc.origin).symm
  have col : ∀ y, c.coord y ∈ b.pocketBand → g y ∈ b.pocketBand := by
    intro y
    simp [g, translate, slide, Ann.pocketBand]
    exact id
  have h0 : HolAt c.coord 0 := ⟨w, hc.hol⟩
  have u0 : c.coord 0 ∈ b.pocketBand := by rw [hc.origin]; exact hu
  have hg : HolAt g 0 := h0.add (.const _)
  have hf : HolAt f 0 := (Pocket.chart_hol h (col _ u0)).comp hg
  have hx : f 0 ∈ b.tube := h.toCharted.into (q := b.pocket (g 0)) (col _ u0)
  have ev : ∀ᶠ y in nhdsZ 0, c.coord y ∈ b.pocketBand :=
    h0.contAtZ.tendsto (mem_nhdsZ.mpr (Pocket.pocketBand_near u0))
  let a := (c.ratio^2)⁻¹ * (b.pocketUnit^2)⁻¹
  have eq : (fun y => a • EE.Spot.pull f b.gCart y) =ᶠ[nhdsZ 0] c.metric b := by
    filter_upwards [ev, h0.eventually, hg.eventually] with y vy hy hy'
    have gy : b.gPocket (g y) = b.gPocket (c.coord y) := h.pocket_slide vy t z
    have jy : T.Glide.jac g y = _ := jac_translate hy t z
    rw [ee_pull, pull_comp _ (Pocket.chart_hol h (col _ vy)) hy',
        Touch.Chart.metric, T.Glide.pull, jy]
    conv_rhs =>
      rw [T.Glide.pull, ← gy, h.pocket_pull (col _ vy),
          Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  have ha : a ≠ 0 := by
    have hr : 0 < c.ratio := by linarith [(abs_le.mp hc.ratio).1]
    have hu' := h.toSizes.pocketUnit_pos
    unfold a
    positivity
  have ch : EE.Spot.IsChartAt f 0 :=
    ⟨niceV_zoom.mpr hf, chart_det_ne ((mem_of_mem_nhdsZ eq).trans hc.ortho)⟩
  have hm := metric_cart h.toRegular hx
  have hp := (hm.pull ch).nice
  have sm : niceM (fun y => a • EE.Spot.pull f b.gCart y) 0 :=
    niceM_zoom.mpr (.smul (.const _) (niceM_zoom.mp hp))
  rw [test_value, adapted_symbol hc,
    ← symbol_congr sm eq, symbol_smul hp ha, e,
    show c.frequency b η = m * η by unfold Touch.Chart.frequency m; ring]
  refine (symbol_pull ch hm (Z := az) (fun _ => nice_const _) (nice_axis _) (u := m)
    ?_).latch ch.det_ne η
  rw [hood_zoom]
  filter_upwards [ev, h0.eventually, hg.eventually, disc_mem_nhdsZ w] with y vy hy hy' dy
  have jy : T.Glide.jac g y = _ := jac_translate hy t z
  change T.Glide.jac f y *ᵥ az y = _
  rw [jac_comp (Pocket.chart_hol h (col _ vy)) hy', ← Matrix.mulVec_mulVec, jy,
    jac_mulVec hy, slide_col hc dy, Matrix.mulVec_smul]
  unfold az
  rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul]
  ext i
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.col_apply, h.pocket_axis (col _ vy)]
  dsimp only [m, f, Function.comp_apply]; ring

variable [Request] [Design] [Touch.Battery] [Power]

/-- Transfer the adapted-coordinate test back to a computational point. -/
theorem latch_low {lam mz n : K} (h : b.Regular w)
    (ready : Touch.Ready Touch.Battery.tests b lam mz w)
    (hu : u ∈ Touch.centers b w) (hb : u ∈ b.pocketBand)
    (t z : K) (hn : n ≠ 0) (int : IntK n) :
    Low (81*w) (latch (engine b (b.pocketChart (slide t z u))) (mz*n)) := by
  obtain ⟨charts, good⟩ := ready
  have hc := good.fair _ hu
  have lo := (good.pass _ hu).low test Power.test_mem _ hn int
  rw [latch_change h hb hc lam t z] at lo
  have col : Price 0 ((charts u).frame 1 1) := by
    have r := abs_le.mp (hc.frame 1 1)
    simp only [Matrix.sub_apply, Matrix.one_apply_eq] at r
    apply (Price.ofNat 2).of_abs_le
    rw [abs_le]
    constructor <;> linarith [le_abs_self (2 : K)]
  have pu : Price (-w + -w) b.pocketUnit := by
    rw [Spine.pocketUnit, div_eq_mul_inv]
    exact h.len.val.mul h.a.inv
  have q := pu.of_abs_le (a := b.pocketUnit / 3) (by rw [abs_div]; norm_num; linarith [abs_nonneg b.pocketUnit])
  intro hi
  exact lo (((q.mul col).pow 40).mul_high hi |>.mono (by push_cast; linarith))

end

/-!
## Fees and regularity of Killing prolongation
-/

section

open Filter Cal T.Glide
variable [Zoom] {b : Ann K} {w : ℝ}

section

variable {U : Set (Vec K)}

theorem axis_rate (h : b.Regular w) :
    Rate 0 b.tube AxK.axis := by
  have sh : ShiftRate 0 b.tube AxK.axis := by
    have hx := ShiftRate.id (A := Vec K) (U := b.tube) (le_refl 0)
    apply ShiftRate.pi
    intro i
    fin_cases i
    · exact .const _
    · exact (hx.apply 2).neg
    · exact hx.apply 1
    · exact .const _
  apply sh.rate le_rfl
  intro x hx
  have hm := (abs_lt.mp (h.locus hx).1)
  have hs : AxK.cylrad x ^ 2 = _ := K.sq_sqrt (show 0 ≤ x 1 ^ 2 + x 2 ^ 2 by positivity)
  rw [neg_zero]
  intro i
  apply (Price.ofNat 5).of_abs_le
  rw [abs_of_pos (show (0:K) < 5 by norm_num)]
  fin_cases i <;> simp [AxK.axis, vec4] <;> try norm_num
  all_goals rw [abs_le]; constructor <;> nlinarith

private theorem unit_price (i : Index) : Price 0 (Pi.single i 1 : Vec K) := by
  intro j
  rw [Pi.single_apply]
  split
  · exact .one
  · exact .zero

private theorem christ_rate {u : Vec K → Mat K} {d : Vec K → Index → Mat K} {p q : ℝ}
    (hu : Rate p U u) (hd : ∀ i, Rate q U (fun x => d x i)) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (i j k : Index) : Rate (p+q) U (fun x => EE.christ (u x) (d x) i j k) := by
  unfold EE.christ
  rw [← zero_add (p+q)]
  apply Rate.mul _ _ le_rfl (by positivity)
  · apply Rate.const
    rw [neg_zero]
    exact Price.one.of_abs_le (by norm_num [EE.half])
  · apply Rate.sum
    intro a _
    exact (hu.entry i a).mul ((((hd j).entry k a).add ((hd k).entry j a)).sub
      ((hd a).entry j k)) hp hq

open EE.Spot

variable [ArcTheory] [TransferTheory] [FilterTheory]

variable (h : b.Regular w) (hu : U ⊆ b.tube) (wide : WideZ U)
include h hu wide

private theorem jet_rate (a) : Rate (2*w) U (fun x => dm b.gCart x a) := by
  apply Rate.matrix
  intro i j
  exact ((h.cart_reg.restrict hu).entry i j).difZ_const (unit_price a) wide h.width

theorem Γ_rate (i j k) :
    Rate (3*w) U (fun x => christ b.gCart x i j k) :=
  (christ_rate (h.cart_inv_reg.restrict hu) (jet_rate h hu wide) h.width
    (by linarith [h.width]) i j k).mono (by linarith)

private theorem dΓ_rate (i a j k) :
    Rate (6*w) U (fun x => dChrist b.gCart x i a j k) := by
  have hw := h.width
  have hinv := h.cart_inv_reg.restrict hu
  have d2 (c) : Rate (2*(2*w)) U (fun x => ddm b.gCart x i c) := by
    apply Rate.matrix
    intro m n
    exact ((jet_rate h hu wide c).entry m n).difZ_const (unit_price i) wide (by positivity)
  have f : Rate (w + 2*w + w) U (fun x => EE.linInv (b.gCart x)⁻¹ (dm b.gCart x i)) :=
    ((hinv.matMul (jet_rate h hu wide i) hw (by positivity)).matMul hinv (by positivity) hw).neg
  exact ((christ_rate hinv d2 hw (by positivity) a j k).mono (by linarith)).add
    ((christ_rate f (jet_rate h hu wide) (by positivity) (by positivity) a j k).mono (by linarith))

private theorem curv_rate (i j k l) :
    Rate (6*w) U (fun x => riemannUp b.gCart x i j k l) := by
  have Γ := Γ_rate h hu wide
  simp only [riemannUp, EE.riemannUp, EE.wedge, EE.curl, Pi.add_apply]
  apply Rate.add
  · exact (dΓ_rate h hu wide _ _ _ _).sub (dΓ_rate h hu wide _ _ _ _)
  rw [show 6*w = 3*w + 3*w by ring]
  have hw : 0 ≤ 3*w := by linarith [h.width]
  exact .sum fun _ _ => .sub (.mul (Γ ..) (Γ ..) hw hw) (.mul (Γ ..) (Γ ..) hw hw)

private theorem torsion_rate (i j) :
    Rate (6*w) U (fun x => axis b.gCart AxK.axis x i j) := by
  have z := (axis_rate h).restrict hu
  have hw := h.width
  simp only [axis, Matrix.of_apply, nablaVec, EE.nablaVec]
  apply Rate.add
  · exact ((z.apply i).difZ_const (unit_price j) wide le_rfl).mono (by linarith)
  apply Rate.sum
  exact fun _ _ => ((Γ_rate h hu wide ..).mul (z.apply _) (by positivity) le_rfl).mono
    (by linarith)

theorem engine_rate : Rate (6*w) U (engine b) := by
  have z := (axis_rate h).restrict hu
  have hw : 0 ≤ 6*w := by linarith [h.width]
  have zero : Rate (6*w) U (fun _ => (0:K)) := .const .zero
  apply Rate.matrix
  rintro (j|⟨i, c⟩) (k|⟨l, d⟩) <;> simp only [engine, symbol, matrix, Matrix.of_apply]
  · exact torsion_rate h hu wide j k
  · rw [← add_zero (6*w)]
    exact .sum fun _ _ => .mul (curv_rate h hu wide ..) (z.apply _) hw le_rfl
  · apply Rate.neg
    split_ifs
    · simp only [one_mul]; exact (z.apply _).mono hw
    · simpa only [zero_mul]
  · apply Rate.add <;> split_ifs
    all_goals simp only [one_mul, zero_mul]
    all_goals first | exact zero | exact torsion_rate h hu wide _ _

end

def coil (b : Ann K) (x : Vec K) : Square KC :=
  (engine b x).map (algebraMap K KC)

def slope (η : K) : KC := KC.I * η

private theorem factor (c : Square K) (η : K) :
    let C := c.map (algebraMap K KC)
    KC.ofK (latch c η) =
      (pencil C (slope η)).det * (pencil C (-slope η)).det := by
  let m := algebraMap K KC
  intro C
  change m _ = _
  rw [latch, RingHom.map_det, map_add, map_mul, ← Matrix.det_mul]
  have sm : m.mapMatrix (η^2 • (1 : Square K)) = m η ^ 2 • (1 : Square KC) := by
    ext i j : 1
    by_cases h : i = j <;> simp [h]
  change (_ + C*C).det = _
  rw [sm]
  have sq : m η ^ 2 = slope η * -slope η := by
    rw [mul_neg, ← pow_two, slope, mul_pow, KC.I_sq, neg_one_mul, neg_neg]
    rfl
  rw [pencil, pencil, add_mul, mul_add, mul_add]
  rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_one, Matrix.one_mul, sq, neg_smul]
  congr 1
  abel

omit [Zoom] in
private theorem slot_card : (Fintype.card Slot : ℝ) = 20 := by
  simp [Slot, Index]

def arm (b : Ann K) (x) (η) := pencil (coil b x) (slope η)

theorem inverse_fair [ArcTheory] {x} {η} (hw : 0 ≤ w)
    (fc : FairZ (6*w) x (coil b))
    (hl : Low (81*w) (latch (engine b x) η)) :
    (arm b x η).det ≠ 0 ∧ FairZ (500*w) x (fun y => (arm b y η)⁻¹) := by
  have lo : Low (81*w)
      ((arm b x η).det * (pencil (coil b x) (-slope η)).det) := by
    exact (factor (engine b x) η) ▸ hl.ofK
  refine ⟨(mul_ne_zero_iff.mp lo.ne_zero).1, ?_⟩
  let k := slope η
  by_cases small : Price (-(6*w)) k
  · have pv : Price (-(6*w)) (pencil (coil b x) (-k)) :=
      ((small.neg.smul Price.one).mono (by linarith)).add fc.price
    have d : Low (201*w) (arm b x η).det := fun h =>
      lo ((h.mul_price pv.detZ).mono (by rw [slot_card]; linarith))
    have v : FairZ (6*w) x (fun y => arm b y η) :=
      .add (.const fc.nonneg ((small.smul Price.one).mono (by linarith))) fc
    exact (v.matrix_inv d).mono (by rw [slot_card]; linarith)
  obtain ⟨q, hq, big⟩ := not_price_iff.mp small
  let A : Square KC := k • 1
  let B : Square KC := k⁻¹ • 1
  have ab : A * B = 1 := by
    rw [show A * B = _ from Matrix.smul_mul _ _ _, Matrix.one_mul]
    exact smul_inv_smul₀ big.ne_zero _
  have pb : Price (-q+0) B := big.inv.smul Price.one
  have fb : FairZ 0 x (fun _ => B) := .const₀ (pb.mono (by linarith))
  let f (y) := 1 + B * coil b y
  have ff : FairZ (6*w) x f := (FairZ.one.plus (fb.mul fc)).mono (by linarith)
  have dl : Low 0 (f x).det := by
    have df := (FairZ.id (x := (1 : Square KC)) (le_refl 0) (by rw [neg_zero]; exact .one)).det
    apply df.low
    · rw [Matrix.det_one]; exact ExactPrice.one.low
    · rw [mem_disc]
      dsimp only [f]
      rw [add_sub_cancel_left]
      exact (pb.mul fc.price).high (by linarith)
  refine (((ff.matrix_inv dl).mul fb).mono (by rw [slot_card]; linarith)).congr ?_
  intro y _
  have e : arm b y η = A * f y := by
    rw [show A * f y = _ from mul_add _ _ _, mul_one, ← mul_assoc, ab, one_mul]
    rfl
  dsimp only
  rw [e, Matrix.mul_inv_rev, Matrix.inv_eq_right_inv ab]

section
variable {X R : Type} [Reps X R] {U : Set X} {f : X → Square KC}

private theorem lift_det (h : LiftsOn f U) :
    LiftsOn (fun x => (f x).det) U := by
  simp only [Matrix.det_apply']
  apply LiftsOn.sum
  intro σ _
  apply (LiftsOn.const _).mul
  generalize (Finset.univ : Finset Slot) = s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact .const _
  | insert i s hi ih => simp only [Finset.prod_insert hi]; exact (h.entry _ _).mul ih

private theorem lift_inv (h : LiftsOn f U) (hne : ∀ x ∈ U, (f x).det ≠ 0) :
    LiftsOn (fun x => (f x)⁻¹) U := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  apply ((lift_det h).inv hne).smul
  apply LiftsOn.matrix
  intro i j
  simp only [Matrix.adjugate_apply]
  apply lift_det
  apply LiftsOn.matrix
  intro k l
  simp only [Matrix.updateRow_apply]
  split
  · exact .const _
  · exact h.entry k l

theorem arm_lifts {pos : X → Vec K} {freq : X → K}
    (h : LiftsOn (coil b ∘ pos) U) (hf : LiftsOn freq U)
    (hne : ∀ x ∈ U, (arm b (pos x) (freq x)).det ≠ 0) :
    LiftsOn (fun x => (arm b (pos x) (freq x))⁻¹) U :=
  lift_inv (.add (((LiftsOn.const _).mul hf.ofK).smul (.const _)) h) hne

end

theorem complex_rate {U : Set (Vec K)} {f : Vec K → K} (h : Rate w U f) :
    Rate w U (fun y => KC.ofK (f y)) where
  lifts := h.lifts.ofK
  hol _ hx _ hc hm := (h.hol _ hx hc hm).ofK
  val _ hx _ hy := (h.val _ hx _ hy).ofK

theorem coil_rate [ArcTheory] [TransferTheory] [FilterTheory] {U : Set (Vec K)}
    (h : b.Regular w) (hu : U ⊆ b.tube) (wide : WideZ U) :
    Rate (6*w) U (coil b) :=
  .matrix (fun i j => complex_rate ((engine_rate h hu wide).entry i j))

end

/-!
## Rigid-motion lemma for the Killing correction
-/

section

open Filter Cal T.Glide EE.Spot Rotate
variable [Zoom]

def Z (x : Vec K) : Vec KC := fun i => AxK.axis x i

def cart (b : Ann K) (x : Vec K) : Mat KC :=
  (b.gCart x).map (algebraMap K KC)

def Γ (b : Ann K) (x : Vec K) : Triple KC :=
  fun i j k => KC.ofK (christ b.gCart x i j k)

variable {b : Ann K} {w : ℝ}

def Turned (i : Iso) : Prop :=
  ∃ t z, i = Iso.az t z

theorem jac_iso (i : Iso) (x) : Jac i.pos x = i.m := by
  have e : i.pos = fun y => i.a + i.m *ᵥ y := funext fun _ => add_comm ..
  rw [e]
  exact jac_affine ..

theorem chart_iso (i : Iso) (x) : IsChartAt i.pos x where
  nice := niceV_zoom.mpr ((HolAt.id.linear (Matrix.toLin' _)).add (.const _))
  det_ne := by
    rw [jac_iso]
    intro e
    have h := congrArg Matrix.det i.orth
    rw [Matrix.det_mul, e, mul_zero, Matrix.det_one] at h
    exact zero_ne_one h

theorem rigid (i : Iso) (x) : Rigid i.mc i.pos x where
  orth := i.orth_mc
  nice := (chart_iso i x).nice
  jac := by rw [EE.Spot.jac, jac_iso]; rfl

variable {i : Iso} {x : Vec K}

theorem Turned.ident : Turned .ident := ⟨0, 0, Iso.az_zero.symm⟩

theorem Turned.pitch (hi : Turned i) (h : b.Regular w) (x) :
    b.pitch (i.pos x) = b.pitch x := by
  obtain ⟨t, z, rfl⟩ := hi
  rw [Iso.pos_az_eq, h.pitch_time, h.pitch_rot]

theorem Turned.tube (hi : Turned i) (h : b.Regular w) (hx : x ∈ b.tube) :
    i.pos x ∈ b.tube := by
  change b.Wide _
  rw [hi.pitch h]
  exact hx

private theorem Turned.axis (hi : Turned i) (x) :
    AxK.axis (i.pos x) = i.m *ᵥ AxK.axis x := by
  obtain ⟨t, z, rfl⟩ := hi
  rw [Iso.pos_az, Iso.m_az, Iso.azMat_mulVec]
  ext a; fin_cases a <;> simp [AxK.axis, vec4] <;> ring

theorem Turned.turnZ (hi : Turned i) (x) :
    Z (i.pos x) = i.mc *ᵥ Z x := by
  ext j : 1
  simp [Z, hi.axis, Matrix.mulVec, dotProduct]
  simp only [KC.ofK, map_sum, map_mul]

private theorem Turned.metric (hi : Turned i) (h : b.Regular w) (hx : x ∈ b.tube) :
    b.gCart (i.pos x) = i.m * b.gCart x * i.mᵀ := by
  obtain ⟨t, z, rfl⟩ := hi
  have hz : AxK.rot z x ∈ b.tube := by
    change b.Wide _
    rw [h.pitch_rot]; exact hx
  rw [Iso.pos_az_eq, (h.toric hz).time t, (h.toric hx).axial,
      Iso.m_az, Iso.azMat_eq_rotM]

private theorem Turned.pull (hi : Turned i) [ArcTheory] (h : b.Regular w) (hx : x ∈ b.tube) :
    b.gCart =ᶠ[hood x] EE.Spot.pull i.pos b.gCart := by
  rw [hood_zoom]
  filter_upwards [tube_near h.toCharted hx] with y hy
  rw [EE.Spot.pull, jac_self, jac_iso, hi.metric h hy, EE.pull,
      ← mul_assoc i.mᵀ, ← mul_assoc i.mᵀ, i.orth, one_mul, mul_assoc, i.orth, mul_one]

variable [ArcTheory] [ZoomTheory]

theorem Turned.carries [EE.Theory] (hi : Turned i) (h : b.Regular w) (hx : x ∈ b.tube) :
    Carries i.mc (Γ b x) (Γ b (i.pos x)) := by
  intro a j k
  have e := hi.pull h hx
  have he : christ b.gCart x = christ (EE.Spot.pull i.pos b.gCart) x := by
    rw [christ, christ, hood_self e, dm_congr (metric_cart h.toRegular hx).nice e]
  have eq := (chart_iso i x).christ_pull
    (metric_cart h.toRegular (hi.tube h hx)) a j k
  have J : EE.Spot.jac K i.pos = fun _ => i.m := by funext; rw [jac_self, jac_iso]
  rw [J, ← he] at eq
  simp only [dm, Matrix.of_apply, D_const, add_zero] at eq
  have cm := congrArg (algebraMap K KC) eq.symm
  simp only [map_sum, map_mul] at cm
  exact cm

theorem Turned.rel [EE.Theory] (hi : Turned i) (h : b.Regular w) (hx : x ∈ b.tube) :
    Related i.mc 1 (coil b x) (coil b (i.pos x)) := by
  have r : Related i.m 1 (engine b x) (engine b (i.pos x)) := by
    rw [engine, symbol_congr (metric_cart h.toRegular hx).nice (hi.pull h hx)]
    have q := symbol_pull (chart_iso i x)
      (metric_cart h.toRegular (hi.tube h hx))
      (nice_axis _) (nice_axis _) (u := 1)
      (.of_forall fun y => by dsimp only; rw [jac_iso, one_smul, hi.axis])
    rw [jac_iso] at q; exact q
  rw [Related, one_smul] at r ⊢
  let m := (algebraMap K KC).mapMatrix (m := Slot)
  have c : m (change i.m) = change i.mc := by
    ext j k : 1
    rcases j with j|⟨j, k'⟩ <;> rcases k with k|⟨k, l⟩ <;>
      simp [m, change]
  rw [← c]
  change m _ * m _ = m _ * _
  rw [← map_mul, ← map_mul, r]

omit [ArcTheory] in
theorem niceZ (x) : niceV Z x := fun j =>
  nice_map (nice_axis x j)

theorem cart_metric (h : b.Regular w) (hx : x ∈ b.tube) : IsMetricAt (cart b) x := by
  have g := metric_cart h.toRegular hx
  refine ⟨fun j k => nice_map (g.nice j k), g.eventually_isSymm.mono ?_, ?_⟩
  · exact fun _ e => e.map _
  · have d := (algebraMap K KC).map_det (b.gCart x)
    exact d ▸ ((map_ne_zero (algebraMap K KC)).mpr g.det_ne)

theorem chart_Γ (h : b.Regular w) (hx : x ∈ b.tube) :
    christ (cart b) x = Γ b x := by
  funext i j k
  exact (extend KC (metric_cart h.toRegular hx) (nice_axis x)).1 i j k

theorem chart_coil (h : b.Regular w) (hx : x ∈ b.tube) :
    symbol (cart b) Z x = coil b x :=
  (extend KC (metric_cart h.toRegular hx) (nice_axis x)).2

private def rotor (t : Vec K) : Iso := Iso.az 0 (t 0)

private def generator : Mat K :=
  !![0, 0, 0, 0; 0, 0, -1, 0; 0, 1, 0, 0; 0, 0, 0, 0]

omit [ArcTheory] [ZoomTheory] in
private theorem mul_gen (x : Vec K) : generator *ᵥ x = AxK.axis x := by
  ext i
  fin_cases i <;> simp [generator, AxK.axis, vec4, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

omit [ArcTheory] in
private theorem jac_Z (x i j) : dv Z x j i = (generator i j : K) := by
  have e : Jac AxK.axis x = generator := by
    rw [← funext mul_gen]
    exact jac_mulVec_const _ _
  rw [← e]
  exact D_map (nice_axis x i) j

omit [ArcTheory] [ZoomTheory] in
private theorem d_coord :
    HasDifZ (fun t : Vec K => t 0) 0 (Pi.single 0 1) 1 :=
  by simpa using (HasDifZ.id (x := (0 : Vec K)) (v := Pi.single 0 1)).apply 0

variable [ElemTheory]

omit [ArcTheory] [ZoomTheory] in
private theorem rotor_d :
    HasDifZ (fun t => (rotor t).m) 0 (Pi.single 0 1) generator := by
  have s := d_coord.sin
  have c := d_coord.cos
  simp only [Pi.zero_apply, K.cos_zero, K.sin_zero, neg_zero, mul_one] at s c
  rw [hasDifZ_matrix_iffZ]
  intro i j
  fin_cases i <;> fin_cases j
  all_goals first | exact s | exact c | exact .const _ | exact s.neg

omit [ZoomTheory] in
private theorem rotor_m : niceM (fun t => (rotor t).m) 0 := by
  intro i j
  have t := (HolAt.id (x := (0 : Vec K))).apply 0
  have s := HolAt.comp (g := K.sin) ⟨_, hol_sin _⟩ t
  have c := HolAt.comp (g := K.cos) ⟨_, hol_cos _⟩ t
  rw [nice_zoom]
  fin_cases i <;> fin_cases j
  all_goals first | exact s | exact c | exact .const _ | exact s.neg

theorem eigen {Y : Vec K → Pair KC} (hy : niceV Y x) (η : K)
    (e : ∀ z : K, Y ((Iso.az 0 z).pos x) =
      KC.phase (η*z) • (change (Iso.az 0 z).mc *ᵥ Y x)) :
    lie Z Y x = slope η • Y x := by
  let q := fun t : Vec K => KC.phase (η*t 0)
  have sq : D 0 q 0 = slope η := by
    simpa [slope, D_zoom] using (((HasDifZ.const η).mul d_coord).phase).difZ
  rw [← sq]
  refine lie_flow hy ?_ (f := fun t => (rotor t).m *ᵥ x)
    (J := fun t => (rotor t).mc) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [Fin.sum_univ_succ, jac_Z]; simp [generator]
  · exact niceV_zoom.mpr ((niceM_zoom.mp rotor_m).mulVecZ (.const _))
  · exact HolAt.comp (g := KC.phase) ⟨_, hol_phase _⟩ (.mul (.const _) (HolAt.id.apply 0))
  · exact fun i j => nice_map (rotor_m i j)
  · simp [rotor]
  · simp [q]
  · simp [rotor]
  · intro i
    have t := rotor_d.mulVecZ (.const x)
    rw [mul_gen, Matrix.mulVec_zero, add_zero] at t
    exact congrArg KC.ofK (t.apply i).difZ
  · intro i j
    rw [jac_Z]
    exact (D_map (rotor_m i j) 0).trans
      (congrArg KC.ofK (hasDifZ_matrix_iffZ.mp rotor_d i j).difZ)
  · exact .of_forall fun t => by
      simp only [rotor, Iso.m_az, Iso.azMat_mulVec_eq_rot]
      exact Iso.pos_az_rot _ x ▸ e _

end

/-!
## Local projection and scalar closure principle

We work slice-by-slice in Cartesian coordinates. `Q` is the first-order
Killing right inverse; `project` projects to the kernel of divergence.
The scalar closure principle (`ModuleLaw`) will let us handle preservation
of support, price, liftability, and commutation with clock integration
and session sums without repeatedly expanding the differential formulas.
-/

section

open Filter Cal T.Glide EE.Spot
variable [Zoom]

abbrev X := Vec K
abbrev S := X → Mat KC
abbrev V := X → Vec KC
abbrev Y := X → Pair KC

section
variable (b : Ann K)

def δ (f : S) : V := fun x j =>
  (∑ i, dm f x i i j) + ∑ i, ∑ k, Γ b x j i k * f x i k

def pairUp (η : K) (v : V) : Y := fun x =>
  charge (coil b x) (slope η) (v x)

/-- Differential right inverse on nonzero axial tones. See `Bench.Good.right`. -/
def Q (η : K) (v : V) : S :=
  stress (Γ b) Z (pairUp b η v)

/-- Project out divergence. -/
def project (η : K) (f : S) : S :=
  f - Q b η (δ b f)

inductive Key
  | half
  | axis : Index → Key
  | christ : Index → Index → Index → Key
  | inverse : Slot → Slot → Key

def coef (η : K) : Key → X → KC
  | .half, _ => 2⁻¹
  | .axis i, x => Z x i
  | .christ i j k, x => Γ b x i j k
  | .inverse i j, x => (arm b x η)⁻¹ i j

abbrev Fib (α : Type) := α → X → KC
abbrev Law (α : Type) := ℕ → Fib α → Prop

variable {α : Type}

/-- Scalar closure properties to pass through the differential expressions.
`m` counts costly operations. -/
structure ModuleLaw (η : α → K) (P : Law α) : Prop where
  weaken {m n f} : P m f → m ≤ n → P n f
  zero {m} : P m 0
  plus {m f g} : P m f → P m g → P m (f+g)
  minus {m f g} : P m f → P m g → P m (f-g)
  act {m f} (k) : P m f → P (m+1) (fun a x => coef b (η a) k x * f a x)
  dx {m f} (i : Index) : P m f → P (m+1) (fun a => D i (f a))

end

namespace ModuleLaw

variable {b : Ann K} {α : Type} {η : α → K} {P : Law α} {m : ℕ}
variable (h : ModuleLaw b η P)
include h

private theorem sum {ι : Type} {f : α → X → ι → KC} {s : Finset ι}
    (hf : ∀ i, P m (fun a x => f a x i)) :
    P m (fun a x => ∑ i ∈ s, f a x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact h.zero
  | insert i s hi ih => simp only [Finset.sum_insert hi]; exact h.plus (hf _) ih

theorem diverge {f : α → S} (hf : ∀ i j, P m (fun a x => f a x i j)) (j) :
    P (m+1) (fun a x => δ b (f a) x j) := by
  unfold δ
  apply h.plus
  · exact h.sum fun _ => h.dx _ (hf ..)
  · exact h.sum fun i => h.sum fun k => h.act (.christ j i k) (hf ..)

theorem raise {v : α → V} (hv : ∀ i, P m (fun a x => v a x i)) (j) :
    P (m+1) (fun a x => pairUp b (η a) (v a) x j) := by
  simp only [pairUp, charge, Matrix.mulVec, dotProduct]
  apply h.sum
  intro k
  apply h.act (.inverse j k)
  cases k
  · exact hv _
  · exact h.zero

theorem shear {y : α → Y} (hy : ∀ j, P m (fun a x => y a x j)) (i j) :
    P (m+3) (fun a x => stress (Γ b) Z (y a) x i j) := by
  have p (i j k) : P (m+1) (fun a x => product (Z x) (y a x) i j k) :=
    h.act (.axis i) (hy _)
  have t (i j k) : P (m+2) (fun a x => potential (Z x) (y a x) i j k) := by
    simp only [potential, mul_comm _ (2⁻¹ : KC)]
    apply h.act .half
    exact h.plus (h.plus (h.minus (p ..) (p ..)) (h.minus (p ..) (p ..))) (h.minus (p ..) (p ..))
  simp only [stress, Matrix.add_apply, Matrix.of_apply, bare]
  apply h.plus
  · apply h.plus
    · exact h.weaken (h.act (.axis i) (hy _)) (by omega)
    · exact h.sum fun k => h.sum fun l => h.act (.christ j k l) (t ..)
  · exact h.sum fun _ => h.dx _ (t ..)

theorem solve {v : α → V} (hv : ∀ i, P m (fun a x => v a x i)) (i j) :
    P (m+4) (fun a x => Q b (η a) (v a) x i j) :=
  h.shear (h.raise hv) i j

theorem remove {f : α → S} (hf : ∀ i j, P m (fun a x => f a x i j)) (i j) :
    P (m+5) (fun a x => project b (η a) (f a) x i j) :=
  h.minus (h.weaken (hf i j) (by omega)) (h.solve (h.diverge hf) i j)

end ModuleLaw

/-- A region in which we invert on tones. -/
structure Bench where
  b : Ann K
  U : Set X
  w : ℝ
  cost : ℝ
  tones : Set K

namespace Bench

structure Good (t : Bench) : Prop where
  reg : t.b.Regular t.w
  sub : t.U ⊆ t.b.tube
  wide {x} : x ∈ t.U → disc t.cost x ⊆ t.U
  pay : 500*t.w ≤ t.cost
  low {η x} : η ∈ t.tones → x ∈ t.U → Low (81*t.w) (latch (engine t.b x) η)

namespace Good
variable {t : Bench} (h : Good t)
include h

theorem wideZ : WideZ t.U := ⟨_, fun _ => h.wide⟩

theorem nonneg : 0 ≤ t.cost := (by linarith [h.reg.width, h.pay])

theorem outside {x} (hx : x ∉ t.U) : disc t.cost x ⊆ t.Uᶜ := by
  intro y hy ey
  apply hx
  apply h.wide ey
  rw [mem_disc, ← neg_sub]
  exact (mem_disc.mp hy).neg

theorem absence {x} (hx : x ∉ t.U) : ∀ᶠ y in hood x, y ∉ t.U :=
  mem_nhdsZ.mpr ⟨_, h.outside hx⟩

variable [ArcTheory] [TransferTheory] [FilterTheory]

private theorem crate : Rate (6*t.w) t.U (coil t.b) := coil_rate h.reg h.sub h.wideZ

theorem invert {η x} (ht : η ∈ t.tones) (hx : x ∈ t.U) :
    (arm t.b x η).det ≠ 0 ∧ FairZ (500*t.w) x (fun y => (arm t.b y η)⁻¹) :=
  inverse_fair h.reg.width
    ⟨by linarith [h.reg.width], h.crate.hol _ hx, h.crate.val _ hx⟩ (h.low ht hx)

omit [ArcTheory] [TransferTheory] [FilterTheory] in
theorem axis (i) : Rate (500*t.w) t.U (fun x => Z x i) :=
  (complex_rate (((axis_rate h.reg).restrict h.sub).apply i)).mono (by linarith [h.reg.width])

theorem christ (i j k) : Rate (500*t.w) t.U (fun x => Γ t.b x i j k) :=
  (complex_rate (Γ_rate h.reg h.sub h.wideZ i j k)).mono (by linarith [h.reg.width])

theorem micro {η x} (ht : η ∈ t.tones) (hx : x ∈ t.U) (k) :
    FairZ (500*t.w) x (coef t.b η k) := by
  have n : 0 ≤ 500*t.w := by linarith [h.reg.width]
  cases k with
  | half =>
    have p : Price 0 (2⁻¹ : K) := Price.one.of_abs_le (by norm_num)
    apply FairZ.const n
    have q : Price 0 (2⁻¹ : KC) := by simpa using p.ofK
    exact q.mono (neg_nonpos.mpr n)
  | axis i => exact ⟨n, (h.axis i).hol _ hx, (h.axis i).val _ hx⟩
  | christ i j l => exact ⟨n, (h.christ i j l).hol _ hx, (h.christ i j l).val _ hx⟩
  | inverse i j => exact (h.invert ht hx).2.entry i j

theorem coeff {η x} (ht : η ∈ t.tones) (hx : x ∈ t.U) (k) :
    FairZ t.cost x (coef t.b η k) := (h.micro ht hx k).mono h.pay

theorem lift (k) :
    LiftsOn (fun a : K × X => coef t.b a.1 k a.2) (t.tones ×ˢ t.U) := by
  cases k with
  | half => exact .const _
  | axis i => exact (h.axis i).lifts.comp (.snd .id) (fun _ ha => ha.2)
  | christ i j k => exact (h.christ i j k).lifts.comp (.snd .id) (fun _ ha => ha.2)
  | inverse i j =>
    exact (arm_lifts (h.crate.lifts.comp (.snd .id) (fun _ ha => ha.2)) (.fst .id)
      (fun _ ha => (h.invert ha.1 ha.2).1)).entry i j

end Good

/-- Scalar support and arc-regularity; slice conditions for the projection. -/
structure Soft (t : Bench) (f : X → KC) : Prop where
  van {x} : x ∉ t.U → f x = 0
  hol (x) : Hol f (disc t.cost x)

variable {t : Bench}
namespace Soft

variable {f g : X → KC} (hf : t.Soft f)
include hf

theorem nice' (x) : nice f x := ⟨_, hf.hol x⟩

theorem add (hg : t.Soft g) : t.Soft (f+g) where
  van hx := by rw [Pi.add_apply, hf.van hx, hg.van hx, add_zero]
  hol x := (hf.hol x).add (hg.hol x)

theorem sub (hg : t.Soft g) : t.Soft (f-g) where
  van hx := by rw [Pi.sub_apply, hf.van hx, hg.van hx, sub_zero]
  hol x := (hf.hol x).sub (hg.hol x)

omit hf in
theorem zero : t.Soft 0 := ⟨fun _ => rfl, fun _ => .const _⟩

variable [ArcTheory]

theorem dx (h : t.Good) (i : Index) : t.Soft (D i f) where
  van {x} hx := by
    have e : f =ᶠ[hood x] fun _ => 0 := (h.absence hx).mono (fun _ hy => hf.van hy)
    rw [D_zoom, difZ_congr e]
    exact (HasDifZ.const _).difZ
  hol x := fun _ hc hm => (hf.hol x).arc_difZ (.disc ..) hc (.const _) hm

theorem dx_price {p} (hp : Price p f) (i : Index) : Price (p-t.cost) (D i f) := by
  intro x
  have p0 : Price 0 (Pi.single i 1 : X) := by
    intro j
    rw [Pi.single_apply]
    split
    · exact .one
    · exact .zero
  rw [D_zoom]
  exact ((hf.hol x).price_difZ_disc (fun y _ => hp y) mem_disc_self p0).mono (by linarith)

variable [TransferTheory] [FilterTheory]

theorem act (h : t.Good) {η} (ht : η ∈ t.tones) (k) :
    t.Soft (fun x => coef t.b η k x * f x) where
  van hx := by rw [hf.van hx, mul_zero]
  hol x := by
    by_cases hx : x ∈ t.U
    · exact (h.coeff ht hx k).hol.mul (hf.hol x)
    · exact (Hol.const 0).congr (fun y hy => by dsimp only; rw [hf.van (h.outside hx hy), mul_zero])

end Soft

def Calm (t : Bench) (s : S) : Prop := ∀ i j, t.Soft (fun x => s x i j)

def Quiet (t : Bench) (v : V) : Prop := ∀ i, t.Soft (fun x => v x i)

theorem Calm.nice {s} (hs : t.Calm s) (x) : niceM s x := fun i j => (hs i j).nice' x

theorem Calm.van {s} (hs : t.Calm s) {x} (hx : x ∉ t.U) : s x = 0 := by
  ext i j : 1
  exact (hs i j).van hx

theorem Quiet.van {v} (hv : t.Quiet v) {x} (hx : x ∉ t.U) : v x = 0 :=
  funext fun i => (hv i).van hx

namespace Good

variable [ArcTheory] [TransferTheory] [FilterTheory]
variable (h : t.Good) {η : K} (ht : η ∈ t.tones) {s : S} {v : V}
include h ht

private theorem soft : ModuleLaw t.b (fun _ : Unit => η) (fun _ f => t.Soft (f ())) where
  weaken hf _ := hf
  zero := .zero
  plus := Soft.add
  minus := Soft.sub
  act k f := f.act h ht k
  dx i f := f.dx h i

theorem diverge (hs : t.Calm s) : t.Quiet (δ t.b s) :=
  (h.soft ht).diverge (f := fun _ => s) (m := 0) hs

theorem nice_pair (hv : t.Quiet v) (x) : niceV (pairUp t.b η v) x :=
  fun i => ((h.soft ht).raise (v := fun _ => v) (m := 0) hv i).nice' x

theorem solve (hv : t.Quiet v) : t.Calm (Q t.b η v) :=
  (h.soft ht).solve (v := fun _ => v) (m := 0) hv

private theorem fee (p : ℝ) : ModuleLaw t.b (fun _ : Unit => η)
    (fun n f => t.Soft (f ()) ∧ Price (p-n*t.cost) (f ())) where
  weaken {m n _} hf e := ⟨hf.1, hf.2.mono
    (sub_le_sub_left (mul_le_mul_of_nonneg_right (by exact_mod_cast e) h.nonneg) _)⟩
  zero := ⟨.zero, .zero⟩
  plus f g := ⟨f.1.add g.1, f.2.add g.2⟩
  minus f g := ⟨f.1.sub g.1, f.2.sub g.2⟩
  dx i f := ⟨f.1.dx h i, (f.1.dx_price f.2 i).mono (by push_cast; linarith)⟩
  act k f := by
    refine ⟨f.1.act h ht k, fun x => ?_⟩
    by_cases hx : x ∈ t.U
    · exact ((h.coeff ht hx k).price.mul (f.2 x)).mono (by push_cast; linarith)
    · dsimp only
      rw [f.1.van hx, mul_zero]
      exact .zero

theorem cost_Q (hv : t.Quiet v) {p} (hp : Price p v) :
    Price (p-4*t.cost) (Q t.b η v) := by
  intro x i j
  have e := ((h.fee ht p).solve (v := fun _ => v) (m := 0)
    (fun i => ⟨hv i, (by simp; exact fun y => hp y i)⟩) i j).2 x
  simpa only [Nat.zero_add, Nat.cast_ofNat] using e

theorem cost_project (hs : t.Calm s) {p} (hp : Price p s) :
    Price (p-5*t.cost) (project t.b η s) := by
  intro x i j
  have e := ((h.fee ht p).remove (f := fun _ => s) (m := 0)
    (fun i j => ⟨hs i j, (by simp; exact fun y => hp y i j)⟩) i j).2 x
  simpa only [Nat.zero_add, Nat.cast_ofNat] using e

variable [ZoomTheory]

private theorem minus : ModuleLaw t.b (fun _ : Fin 3 => η)
    (fun _ f => (∀ i, t.Soft (f i)) ∧ f 2 = f 0 - f 1) where
  weaken f _ := f
  zero := ⟨fun _ => .zero, (sub_zero _).symm⟩
  plus f g := ⟨fun i => (f.1 i).add (g.1 i), by rw [Pi.add_apply, f.2, g.2]; simp only [Pi.add_apply]; abel⟩
  minus f g := ⟨fun i => (f.1 i).sub (g.1 i), by rw [Pi.sub_apply, f.2, g.2]; simp only [Pi.sub_apply]; abel⟩
  act k f := ⟨fun i => (f.1 i).act h ht k, by dsimp only; rw [f.2]; funext; simp [mul_sub]⟩
  dx j f := ⟨fun i => (f.1 i).dx h j, by
    dsimp only; rw [f.2]
    funext x
    exact D_sub ((f.1 0).nice' _) ((f.1 1).nice' _) j⟩

theorem div_sub {s'} (hs : t.Calm s) (hs' : t.Calm s') :
    δ t.b (s-s') = δ t.b s - δ t.b s' := by
  funext x j
  refine congrFun ((h.minus ht).diverge (m := 0) (f := ![s, s', s-s']) ?_ j).2 x
  intro i j
  refine ⟨fun k => ?_, rfl⟩
  fin_cases k
  · exact hs i j
  · exact hs' i j
  · exact (hs i j).sub (hs' i j)

theorem Q_sub {v'} (hv : t.Quiet v) (hv' : t.Quiet v') :
    Q t.b η (v-v') = Q t.b η v - Q t.b η v' := by
  ext x i j : 2
  refine congrFun ((h.minus ht).solve (m := 0) (v := ![v, v', v-v']) ?_ i j).2 x
  intro l
  refine ⟨fun k => ?_, rfl⟩
  fin_cases k
  · exact hv l
  · exact hv' l
  · exact (hv l).sub (hv' l)

end Good
end Bench

open Rotate

def Match (i : Iso) (q : KC) (s s' : S) : Prop :=
  ∀ x, s' (i.pos x) = q • i.mat (s x)

def VMatch (i : Iso) (q : KC) (v v' : V) : Prop :=
  ∀ x, v' (i.pos x) = q • (i.mc *ᵥ v x)

namespace Bench

/-- In the application, the in-use region is axially invariant. -/
def Spins (t : Bench) : Prop :=
  ∀ (i : Iso), Turned i → ∀ x, i.pos x ∈ t.U ↔ x ∈ t.U

namespace Good

variable [ArcTheory] [ZoomTheory] {t : Bench} (h : t.Good)

include h in
private theorem δ_eq {x} (hx : x ∈ t.U) (f : S) :
    δ t.b f x = divDen (cart t.b) f x := by
  rw [divDen, chart_Γ h.reg (h.sub hx)]
  rfl

variable [TransferTheory] [FilterTheory] [EE.Theory]
variable (spin : t.Spins) {η : K} (ht : η ∈ t.tones)
  {i : Iso} (hi : Turned i) {q : KC} {s s' : S} {v v' : V}
include h spin ht hi

theorem match_div (hs : t.Calm s) (hs' : t.Calm s') (e : Match i q s s') :
    VMatch i q (δ t.b s) (δ t.b s') := by
  intro x
  by_cases hx : x ∈ t.U
  · have hy := (spin _ hi _).mpr hx
    rw [h.δ_eq hx, h.δ_eq hy]
    apply (rigid _ _).div _ (hs.nice _) (hs'.nice _) (.of_forall e)
    rw [chart_Γ h.reg (h.sub hx), chart_Γ h.reg (h.sub hy)]
    exact hi.carries h.reg (h.sub hx)
  · rw [(h.diverge ht hs).van hx, (h.diverge ht hs').van ((spin _ hi _).not.mpr hx),
        Matrix.mulVec_zero, smul_zero]

private theorem match_pair (e : VMatch i q v v') {x} (hx : x ∈ t.U) :
    pairUp t.b η v' (i.pos x) = q • (change i.mc *ᵥ pairUp t.b η v x) := by
  rw [pairUp, e]
  exact (hi.rel h.reg (h.sub hx)).charge_move (h.invert ht hx).1
    (h.invert ht ((spin _ hi _).mpr hx)).1 _ _

theorem match_Q (hv : t.Quiet v) (hv' : t.Quiet v') (e : VMatch i q v v') :
    Match i q (Q t.b η v) (Q t.b η v') := by
  intro x
  by_cases hx : x ∈ t.U
  · apply (rigid _ _).stress_move (hi.carries h.reg (h.sub hx)) (niceZ _) (h.nice_pair ht hv _)
      (niceZ _) (h.nice_pair ht hv' _) (.of_forall hi.turnZ)
    have u : t.U ∈ hood x := mem_nhdsZ.mpr ⟨_, h.wide hx⟩
    filter_upwards [u] with y hy
    exact h.match_pair spin ht hi e hy
  · rw [(h.solve ht hv).van hx, (h.solve ht hv').van ((spin _ hi _).not.mpr hx),
        Iso.mat_zero, smul_zero]

omit hi
variable [ElemTheory]

theorem right (hv : t.Quiet v) (e : ∀ z, VMatch (Iso.az 0 z) (KC.phase (η*z)) v v)
    (x) :
    (Q t.b η v x).IsSymm ∧ δ t.b (Q t.b η v) x = v x := by
  have c := h.solve ht hv
  by_cases hx : x ∈ t.U
  · let s := stress (EE.Spot.christ (cart t.b)) Z (pairUp t.b η v)
    have u : t.U ∈ hood x := mem_nhdsZ.mpr ⟨_, h.wide hx⟩
    have eq : Q t.b η v =ᶠ[hood x] s := by
      filter_upwards [u] with y hy
      rw [Q, stress, ← chart_Γ h.reg (h.sub hy)]
      rfl
    rw [h.δ_eq hx, divDen, dm_congr (c.nice x) eq, hood_self eq]
    change (s x).IsSymm ∧ divDen (cart t.b) s x = v x
    apply stress_solves (k := slope η) (cart_metric h.reg (h.sub hx)) (niceZ _)
      (h.nice_pair ht hv _)
    · exact eigen (h.nice_pair ht hv _) _ fun z =>
        h.match_pair spin ht ⟨0, z, rfl⟩ (e z) hx
    · rw [chart_coil h.reg (h.sub hx)]
      exact pencil_charge (h.invert ht hx).1 _
  · rw [(h.diverge ht c).van hx, c.van hx, hv.van hx]
    exact ⟨Matrix.isSymm_zero, rfl⟩

end Good
end Bench

end

/-!
## Family operations for the Killing projection
-/

section

open Cal T.Glide
variable [Zoom] {A R : Type} [Reps A R]

/-- Restrict a multiplier to where it is used. -/
theorem local_scale {f c : A → KC} (hf : Lifts f)
    (hc : LiftsOn c {a | f a ≠ 0}) {p : ℝ} (bound : ∀ a, f a ≠ 0 → Price p (c a)) :
    Lifts (fun a => c a * f a) := by
  apply LiftsOn.glue_approx Bool
  intro r
  refine ⟨fun b => cond b (fun a => f a ≠ 0) (fun a => High (r-p) (f a)), ?_, ?_, ?_⟩
  · rintro (_|_)
    · exact .high hf _
    · exact .ne hf (.const 0)
  · intro a _
    by_cases e : f a = 0
    · refine ⟨false, ?_⟩
      change High _ (f a); rw [e]; exact .zero
    · exact ⟨true, e⟩
  · rintro (_|_)
    · refine ⟨fun _ => 0, .const _, fun a _ h => ?_⟩
      by_cases e : f a = 0
      · rw [e, mul_zero, sub_zero]; exact .zero
      change High _ (f a) at h
      rw [zero_sub]
      exact ((bound a e).mul h.price).neg.mono (by linarith)
    · exact ⟨_, (hc.mono (fun _ h => h.2)).mul (hf.restrict _),
        fun _ _ _ => by rw [sub_self]; exact .zero⟩

open Function (uncurry)

namespace Bench

def Joint (t : Bench) (f : Fib A) : Prop :=
  (∀ a, t.Soft (f a)) ∧ Lifts (uncurry f)

variable [ArcTheory] [TransferTheory] [FilterTheory]

namespace Good
variable {t : Bench} (h : t.Good)
include h

theorem jointly {η : A → K} (hl : Lifts η) (ht : ∀ a, η a ∈ t.tones) :
    ModuleLaw t.b η (fun _ => t.Joint) where
  weaken f _ := f
  zero := ⟨fun _ => .zero, .const _⟩
  plus f g := ⟨fun _ => (f.1 _).add (g.1 _), f.2.add g.2⟩
  minus f g := ⟨fun _ => (f.1 _).sub (g.1 _), f.2.sub g.2⟩
  dx {m f} i hf := by
    refine ⟨fun a => (hf.1 a).dx h i, ?_⟩
    exact LiftsOn.difZ_family (f := fun a : A × X => f a.1)
      ((LiftsOn.id.fst.fst.pair LiftsOn.id.snd).post hf.2)
      (fun _ _ => (hf.1 _).hol _) LiftsOn.id.snd (.const _)
  act {m f} k hf := by
    refine ⟨fun a => (hf.1 a).act h (ht _) k, ?_⟩
    have r (a : A × X) (e : uncurry f a ≠ 0) : a.2 ∈ t.U :=
      by_contradiction fun hn => e ((hf.1 _).van hn)
    exact local_scale hf.2 ((h.lift k).comp ((LiftsOn.id.fst.post hl).pair LiftsOn.id.snd)
      (fun a ha => ⟨ht _, r a ha⟩)) (fun a ha => (h.coeff (ht _) (r a ha) k).price)

variable [IntegrationTheory]
variable (μ : MeasureZ A) [μ.Finite] {η : K} (ht : η ∈ t.tones)

/-- Link a family to its integral (none). -/
private def Gather (t : Bench) (μ : MeasureZ A) (f : Fib (Option A)) : Prop :=
  t.Joint (fun a => f (some a)) ∧ (∀ x, f none x = ∫ᶻ a, f (some a) x ∂μ)

include ht

private theorem gathered : ModuleLaw t.b (fun _ => η) (fun _ => Gather t μ) where
  weaken f _ := f
  zero := ⟨(h.jointly (.const _) (fun _ => ht)).zero (m := 0), fun _ => (integralZ_zero μ).symm⟩
  plus {m f g} hf hg := by
    refine ⟨(h.jointly (.const _) (fun _ => ht)).plus (m := 0) hf.1 hg.1, ?_⟩
    intro x; simp only [Pi.add_apply, hf.2, hg.2, integralZ_add]
  minus {m f g} hf hg := by
    refine ⟨(h.jointly (.const _) (fun _ => ht)).minus (m := 0) hf.1 hg.1, ?_⟩
    intro x; simp only [Pi.sub_apply, hf.2, hg.2, integralZ_sub]
  act {m f} k hf := by
    refine ⟨(h.jointly (.const _) (fun _ => ht)).act (m := 0) k hf.1, ?_⟩
    intro x; dsimp only
    rw [hf.2]
    exact map_integralZ μ (fun a => f (some a) x) (LinearMap.mulLeft K (coef t.b η k x))

  dx {m f} i hf := by
    refine ⟨(h.jointly (.const _) (fun _ => ht)).dx (m := 0) i hf.1, ?_⟩
    intro x; dsimp only
    rw [funext hf.2]
    exact (hasDifZ_integralZ_finite_hol (f := fun y a => f (some a) y)
      (fun a _ => (hf.1.1 a).hol x) (fun y _ => (LiftsOn.id.pair (.const y)).post hf.1.2)
      ⟨_, fun _ => id⟩ _).difZ

omit h [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory] [μ.Finite] ht [Reps A R] in
theorem entry_int (f : A → Mat KC) (i j) :
    (∫ᶻ a, f a ∂μ) i j = ∫ᶻ a, f a i j ∂μ :=
  map_integralZ μ f ⟨⟨fun x => x i j, fun _ _ => rfl⟩, fun _ _ => rfl⟩

private def avg (f : A → S) : Option A → S
  | some a => f a
  | none => fun x => ∫ᶻ a, f a x ∂μ

omit h [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory] [μ.Finite] ht in
private theorem gathered_avg {f : A → S} (l : Lifts (uncurry f))
    (hf : ∀ a, t.Calm (f a)) (i j) :
    Gather t μ (fun o x => avg μ f o x i j) :=
  ⟨⟨fun a => hf a i j, l.entry i j⟩, fun _ => entry_int μ _ i j⟩

theorem avg_div {f : A → S} (l : Lifts (uncurry f)) (hf : ∀ a, t.Calm (f a)) (x) :
    δ t.b (fun y => ∫ᶻ a, f a y ∂μ) x = ∫ᶻ a, δ t.b (f a) x ∂μ := by
  funext i
  rw [integralZ_apply]
  exact ((h.gathered μ ht).diverge (m := 0) (gathered_avg μ l hf) i).2 x

theorem avg_project {f : A → S} (l : Lifts (uncurry f)) (hf : ∀ a, t.Calm (f a)) (x) :
    project t.b η (fun y => ∫ᶻ a, f a y ∂μ) x = ∫ᶻ a, project t.b η (f a) x ∂μ := by
  ext i j : 1
  rw [entry_int]
  exact ((h.gathered μ ht).remove (m := 0) (gathered_avg μ l hf) i j).2 x

end Good
end Bench

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Killing
