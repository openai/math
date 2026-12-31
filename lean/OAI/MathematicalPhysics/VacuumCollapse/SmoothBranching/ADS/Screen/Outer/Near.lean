module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Outer.Splice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.BridgeFrame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.ZoomDiff
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.OuterKott
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.HearSentinel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Item
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Local estimates and startup for the outer solver

## The local estimates in a pocket

Proof of the EE estimates for the punctured-face Jacobi solver.

Recall this solver cancels out the *whole expansion* (modulo
indices priced beyond the requested accuracy) on a central disc
strictly smaller than a specified variable scale. We talk about
solutions on germs inside this scale. We do indicial solving on the
entire series at once, comparing actual and indicial operators.

Here we work on a disc around any point in that germ. We zoom from
lab to cabin coordinates, using the length scale of the pocket at
our chosen time as *fixed unit*. The actual field in these coordinates
is *not* the field of pocket variables: it differs by a temporal
displacement. This difference gains one degree (price gain increasing
with depth).

Then we compare EE expressions on such discs, so estimating errors
in the indicial approximation in the pocket norms.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Outer

set_option autoImplicit false

noncomputable section

section

open ZoomCalc AxK
open scoped Matrix

open Wave Wave.Lab Echo Hear Tip Kin Matrix

open Ext HearWork Filter

variable [Request] [Design] [Block] [Loom]
variable {X R : Type} [Reps X R]

/-! ### Zoom disc geometry -/

/-- A snapshot in the pocket. -/
structure Lens (S : Scope X) (j : ℝ) (a : X) where
  t : K
  y : KV 4
  d : ℝ
  s : ℝ
  ok : S.Valid j
  room : j < 15
  ha : a ∈ S.F.dom
  time : (row S j a).scale t * y 0 = t
  bud : y ∈ budSet
  depth : ExactPrice d (srad y)
  scale : ExactPrice s ((row S j a).scale t)

variable {S : Scope X} {j : ℝ} {a : X}

namespace Lens

variable (L : Lens S j a)

-- Derived parameters; the snapshot also determines the range.

abbrev D (_ : Lens S j a) := row S j a
abbrev r (_ : Lens S j a) := S.range a
abbrev p := L.r.P.p
abbrev m := L.D.scale L.t
abbrev q := L.D.Q
abbrev x := L.D.event L.t L.y
abbrev w := L.d + L.p

-- The patch in the lab.

abbrev U := patch L.r.P L.x L.p

-- The disc in cabin units, zooming at *constant* scale m.

abbrev V := disc L.w L.y
abbrev out := toLab L.m L.q
abbrev freeze := L.D.event L.t

-- Common prerequisites for pocket geometry.

set_option linter.unusedSectionVars false
variable [ArcTheory] [AxK.Theory] [BridgeTheory] [HearTheory] [AFTheory]

variable [GermTheory] [EarTheory] [ElemTheory] [Neck.NeckTheory]
include L

lemma valid : L.r.Valid j := L.ok.range a L.ha
lemma o : L.D.Open := opened L.valid
lemma T : Transfer L.m L.q := L.o.tv _
lemma pos : 0 < L.d := L.depth.high_iff.mp L.bud.2
lemma twelve : 12 ≤ j := L.ok.heat.1
lemma sj : j ≤ L.s := L.scale.price_iff.mp (b_bill L.valid _)
lemma s_hi : L.s ≤ j + S.F.k := by
  have e : -j - S.F.k ≤ -L.s := L.scale.inv.price_iff.mp (L.valid.inv_b _)
  linarith only [e]

lemma tiers : 0 ≤ L.p ∧ L.p ≤ 1.1 :=
  ⟨p_nonneg L.valid, L.valid.plan.tier.2⟩

lemma spot : L.x ∈ L.r.spot 0 j := event_spot L.valid _ L.bud

lemma focus : Focus L.r 0 L.x L.p := .inr ⟨rfl, zero_y ..⟩

lemma mem : L.x ∈ L.U := ⟨time_self .., ear_self ..⟩

lemma center : L.out L.y = L.x := by
  rw [out, L.T.toLab_eq, L.time]; rfl

lemma venue : L.U ∈ nhdsZ L.x := by
  obtain ⟨d,h,i⟩ := exists_size L.r L.x
  filter_upwards [disc_mem_nhdsZ (x := L.x) d] with _ hy
  have b := (via_thick L.valid L.spot.1 h i hy).2
  exact ⟨b.1, High.mono b.2 (pw L.valid)⟩

variable {z : KV 4}

lemma spot_of (hz : z ∈ L.U) : z ∈ L.r.spot 0 j :=
  (patch_spot L.valid L.spot L.focus hz).1

lemma rho_bill (hz : z ∈ L.U) : ExactPrice (L.s + L.d) (rhoDisk z) := by
  rw [exactPrice_iff_valZ,
    radius_near L.tiers.1 L.spot.1.1 (radius_close hz.2),
    L.o.radius_event, ← exactPrice_iff_valZ]
  exact L.scale.mul L.depth

lemma ratio_bill (hz : z ∈ L.U) : ExactPrice L.d (L.D.ratio z) := by
  have c : ExactPrice L.s (L.D.scale (z 0)) := by
    rw [exactPrice_iff_valZ, Desk.scale, b_same L.valid hz.1, ← exactPrice_iff_valZ]
    exact L.scale
  have q := (L.rho_bill hz).div c
  rw [add_sub_cancel_left] at q
  exact q

lemma inside (hz : z ∈ L.U) : z ∈ L.D.inside :=
  ⟨(L.spot_of hz).1.1, (L.ratio_bill hz).price.high L.pos⟩

lemma z_unit (hz : z ∈ L.U) : ExactPrice 0 (kZ z) :=
  Outer.z_unit L.valid (L.spot_of hz)

lemma af : discAF L.p L.y = L.V := by
  rw [discAF_eq (s := -L.d) (by simpa only [neg_neg] using L.depth),
    sub_neg_eq_add, add_comm]

lemma disk_bud (hz : z ∈ L.V) : z ∈ budSet :=
  budSet.disc_subset L.tiers.1 _ L.bud (by rwa [L.af])

lemma frozen (hz : z ∈ L.V) : L.freeze z ∈ L.U :=
  ⟨time_self .., L.o.event_move _ (by rwa [L.af])⟩

lemma on_depth (hz : z ∈ L.V) : ExactPrice L.d (srad z) := by
  rw [← L.o.ratio L.t z]; exact L.ratio_bill (L.frozen hz)

/-- Both readings differ only by a short temporal displacement.
We can extrapolate their separation by j+d units of price. -/
lemma lapsing (hz : z ∈ L.V) (u : K) (hu : Price (-(j+L.d)) u) :
    L.freeze z + u • (L.out z - L.freeze z) ∈ L.U := by
  have eq : L.out z = ktx (L.m * z 0) (space (L.freeze z)) := by
    rw [freeze, Desk.event, space_eq, ksp_ktx]
    exact L.T.toLab_eq _
  constructor
  · change High L.p ((L.t + u * (L.out z 0 - L.t) - L.t) / L.r.P.s.L L.t)
    have e : L.out z 0 - L.t = L.m * (z-L.y) 0 := by
      rw [eq, Pi.sub_apply, mul_sub, L.time]; rfl
    rw [add_sub_cancel_left, e, mul_div_assoc, mul_div_right_comm]
    have e : L.m / L.r.P.s.L L.t = mon j :=
      mul_div_cancel_right₀ _ (L.valid.plan.strip.pos _).ne'
    rw [e]
    exact (hu.mul_high ((ExactPrice.mon j).price.mul_high (High.apply hz 0))).mono
      (by unfold w; linarith only)
  · change space (L.freeze z) + u • (space (L.out z) - space (L.freeze z)) ∈ _
    rw [eq, spatial, sub_self, smul_zero, add_zero]
    exact (L.frozen hz).2

lemma projects (hz : z ∈ L.V) : L.out z ∈ L.U := by
  simpa only [one_smul, add_sub_cancel] using L.lapsing hz 1
    (Price.one.mono (by linarith only [L.twelve,L.pos]))

variable {v : ℝ} {n : ℕ} {f : X → LabTen}

lemma rho_hol : Hol rhoDisk L.U :=
  patch_hol ((Scope.FieldOK.rho L.ok front).mantle.mantle a L.ha) L.valid L.spot L.focus

lemma z_hol : Hol kZ L.U :=
  patch_hol ((Scope.FieldOK.zCoord L.ok front).mantle.mantle a L.ha) L.valid L.spot L.focus

lemma reach_hol (p : Reaches S j n v f) : Hol (f a 0) L.U := by
  obtain ⟨_,l,u,hx⟩ := spot_witness L.room (L.inside L.mem)
  have b := ((p.halo L.ok) l u.le).mantle a L.ha
  have q : Hol (pitch n f a 0) L.U :=
    patch_hol b ((strong L.ok l.le u.le).range a L.ha) hx L.focus
  have e := (L.rho_hol.pow n).inv (fun _ hz => (L.rho_bill hz).pow n)
  apply (e.smul q).congr
  intro z hz
  exact inv_smul_smul₀ ((L.rho_bill hz).pow n).ne_zero _

lemma calm_x (p : Reaches S j n v f) (ν) : Calm ν L.x (f a) := by
  refine ⟨(L.reach_hol p).atZ L.venue, ?_, fun _ => ?_⟩
  · exact mem_of_superset L.venue fun _ hz =>
      (p.symmetry L.ok L.room L.ha 0 (L.inside hz)).1
  · exact mem_of_superset L.venue fun _ hz => p.neutral L.ok L.room L.ha _ (L.inside hz)

lemma out_hol : Hol L.out L.V :=
  (Hol.const _).smul (Hol.id.linear (mulVecLin _))

/-- Metric components in cabin units, as functions evaluated on the lab side. -/
abbrev tensor (g : LabTen) (z : KV 4) := Truck.up L.q (centerMetric g z)

/-- Density components. -/
abbrev load (g : LabTen) (z : KV 4) :=
  (L.m ^ 2 * kZ z ^ 2) • Truck.carry L.q (g 0 z)

abbrev H := inner L.m L.q
abbrev F := innerF L.m L.q

lemma H_eq (g : LabTen) : L.H g = fun z => L.tensor g (L.out z) := by
  funext z
  rw [tensor, centerMetric, map_smul]; rfl

lemma F_eq (g : LabTen) : L.F g = fun z => L.load g (L.out z) :=
  funext (Truck.innerF_eq L.m L.q g)

lemma fuel_eq (g : LabTen) : L.D.fuel g L.t = fun z => L.load g (L.freeze z) := rfl

lemma board_eq (g : X → LabTen) : board S j g a L.t L.y = L.F (g a) L.y := by
  rw [L.F_eq]
  beta_reduce
  rw [L.center]; rfl

lemma tensor_hol {g : LabTen} (p : Hol (g 0) L.U) : Hol (L.tensor g) L.U :=
  (((L.z_hol.pow 2).inv fun _ hz => (L.z_unit hz).pow 2).smul p).linear _

lemma H_hol {g : LabTen} (p : Hol (g 0) L.U) : Hol (L.H g) L.V := by
  rw [L.H_eq]
  exact (L.tensor_hol p).comp L.out_hol (fun _ h => L.projects h)

lemma load_hol (p : Reaches S j n v f) : Hol (L.load (f a)) L.U :=
  ((Hol.const _).mul (L.z_hol.pow 2)).smul ((L.reach_hol p).linear _)

lemma lapse_compare {g : KV 4 → KMat 4 4} (p : Hol g L.U)
    (bill : ∀ x ∈ L.U, Price v (g x)) (hz : z ∈ L.V) :
    Price (v + (j+L.d)) (g (L.out z) - g (L.freeze z)) := by
  apply p.price_sub_scaled bill (L.projects hz) (L.frozen hz)
  intro t ht
  rw [smul_smul]
  apply L.lapsing hz
  simpa only [zero_add] using (show High 0 t from ht).price.mul (ExactPrice.mon (-(j+L.d))).price

/-! #### Load comparison -/

lemma den_disc {w} (p : Reaches S j 2 v f)
    (bill : ∀ t, BudPrice (-2) w (board S j f a t)) :
    EE.MatchDisc L.w L.y 5 (w - 2*L.d) (L.F (f a)) (board S j f a L.t) := by
  have b := p.fuel L.ok L.room
  have c (z) (hz : z ∈ L.U) : Price (w - 2*L.d) (L.load (f a) z) := by
    have u := p.unload L.ok L.room L.ha bill 0 (L.inside hz)
    have q := ((L.rho_bill hz).pow 2).inv.price.smul u
    rw [pitch, inv_smul_smul₀ ((L.rho_bill hz).pow 2).ne_zero] at q
    exact (((L.scale.pow 2).price.mul ((L.z_unit hz).price.pow 2)).smul
      ((Truck.carry_good L.valid.axes).price q)).mono (by push_cast; linarith only)
  rw [L.F_eq]
  refine ⟨(L.load_hol p).comp L.out_hol (fun _ h => L.projects h), ?_, fun z hz => ?_⟩
  · change Hol _ L.V
    rw [← L.af]
    exact (b.bud L.ha _).hol _ L.bud
  · refine ⟨c _ (L.projects hz), c _ (L.frozen hz), (L.lapse_compare (L.load_hol p) c hz).mono ?_⟩
    linarith only [L.twelve,L.pos]

/-! #### Metric variation comparison -/

variable {h : X → Ch}

lemma tensor_beach (h) (hz : z ∈ L.U) :
    L.tensor (beach S j h a) z = h a (z 0) (L.D.localPt z) := by
  rw [tensor, centerMetric, beach, Desk.land, inv_smul_smul₀ ((L.z_unit hz).pow 2).ne_zero]
  exact Truck.up_down L.o.axes _

variable {g : X → LabTen} [ToneTheory]

lemma var_disc (ph : Pocket S 0 v h) (G : Base S j g) {gain b}
    (gain0 : 0 ≤ gain) (room : b+gain ≤ v+(j+L.d))
    (improved : ∀ z ∈ L.V, Price b (h a L.t z)) :
    EE.MatchDisc L.w L.y gain b (L.H (beach S j h a)) (h a L.t) := by
  have ok := L.reach_hol (ph.beached G)
  have bill z (hz : z ∈ L.U) : Price v (L.tensor (beach S j h a) z) := by
    rw [L.tensor_beach h hz]
    exact ph.bill L.ha _ (L.o.local_mem (L.inside hz))
  refine ⟨L.H_hol ok, ?_, fun z hz => ?_⟩
  · change Hol _ L.V
    rw [← L.af]
    exact (ph.bud L.ha _).hol _ L.bud
  · have d := (L.lapse_compare (L.tensor_hol ok) bill hz).mono room
    rw [L.tensor_beach h (L.frozen hz), freeze, Desk.time, L.o.in_out,
      reset_time ((ph.bud L.ha _).sta z (L.disk_bud hz))] at d
    rw [L.H_eq]
    refine ⟨?_, improved z hz, d⟩
    simpa only [sub_add_cancel] using (d.mono (show b ≤ _ by linarith only [gain0])).add
      (improved z hz)

end Lens

/-! ### The central metric -/

open Collar

set_option linter.unusedSectionVars false

namespace Model

/-- Empty central metric in lab coordinates. -/
def flat : KMat 4 4 := diagonal fun i => if i=0 then -1 else 4

lemma border_cabin (Q) : cabinMat Q = border ((2 : K)⁻¹ • Q) := by
  ext i
  cases i using Fin.cases
  · rw [border, block_zero]
    have e : dt = put 1 0 := by funext j; fin_cases j <;> rfl
    change dt _ = _
    rw [e]
  · simp [cabinMat, border, block_succ]
    rfl

lemma flat_eq : flat = block (-1) 0 0 ((4 : K) • 1) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [flat, diagonal_apply, block_zero, block_succ, put_succ, one_apply]
  exact (Fin.succ_ne_zero _).symm

lemma eta_eq : keta 4 = block (-1) 0 0 1 := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [keta, diagonal_apply, block_zero, block_succ, put_succ, one_apply]
  exact (Fin.succ_ne_zero _).symm

lemma up_flat {Q} (h : Truck.Axes Q) : Truck.up Q flat = keta 4 := by
  change (cabinMat Q)ᵀ * flat * cabinMat Q = _
  rw [border_cabin, border_transpose, flat_eq, eta_eq]
  unfold border
  simp [block_mul, h.1, smul_smul]
  norm_num

lemma priced : Price 0 flat := by
  refine price_matrix_iff.mpr fun i j => ?_
  rw [flat, diagonal_apply]
  split
  · split
    · exact Price.one.neg
    · exact Price.ofNat _
  · exact Price.zero

lemma tilt_bill {d} {t : K} {a x : KV 3}
    (ht : Price d t) (ha : Price 0 a) (hx : Price d x) :
    Price d (ADS.Collar.tilt t a x - 1) := by
  have s : Price d (ADS.Collar.spin a x) := by
    have b := ha.kcross3 hx
    rw [zero_add] at b
    exact b
  rw [ADS.Collar.tilt, ← border_one (F := K), border] -- at final identity only
  refine price_matrix_iff.mpr fun i j => ?_
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [block_zero, block_succ, put_succ]
  · exact ht
  · exact s _

variable [ArcTheory] [AxK.Theory] [BridgeTheory] [HearTheory]
  [GermTheory] [EarTheory] [ElemTheory] [Neck.NeckTheory]

lemma g_bill {d} {x} (d0 : 0 ≤ d) (hx : Price d (rhoDisk x)) :
    Price d (ADS.Collar.g x - flat) := by
  have f : Price d (factor (tail x) ^ 2 - (4 : K)) := by
    have e : factor (tail x) ^ 2 - (4 : K) =
        (kZ x - 1) * (kZ x + 3) := by
      rw [show kZ x = factor (tail x) - 1 by rfl]; ring
    rw [e]
    exact ((z_close hx).mul ((z_price x).add (Price.ofNat _))).mono (by linarith only [d0])
  refine price_matrix_iff.mpr fun i j => ?_
  rw [ADS.Collar.g, flat, Matrix.sub_apply, diagonal_apply, diagonal_apply]
  split
  · split
    · rw [sub_self]; exact Price.zero
    · exact f
  · rw [sub_self]; exact Price.zero

lemma tail_bill {d} {x} (hx : Price d (rhoDisk x)) : Price d (tail x) := by
  apply price_krad_iff.mp
  rw [show krad (tail x) = 2⁻¹ * rhoDisk x by exact (inv_mul_cancel_left₀ (by norm_num) _).symm]
  simpa only [zero_add] using half_price.mul hx

lemma transpose {d} {b : KMat 4 4} (p : Price d b) : Price d bᵀ :=
  price_matrix_iff.mpr fun i j => p.entry j i

lemma shift_bill {d} {x} {t : K} {a : KV 3} (d0 : 0 ≤ d)
    (hx : Price d (rhoDisk x)) (ht : Price d t) (ha : Price 0 a) :
    Price d (ADS.Collar.shift t a x - flat) := by
  let b := ADS.Collar.tilt t a (tail x)
  let g := ADS.Collar.g x
  have db : Price d (b-1) := tilt_bill ht ha (tail_bill hx)
  have dt : Price d (bᵀ - 1) := by
    simpa only [transpose_sub, transpose_one] using transpose db
  have dg : Price d (g-flat) := g_bill d0 hx
  have one : Price 0 (1 : KMat 4 4) := by
    refine price_matrix_iff.mpr fun i j => ?_
    rw [one_apply]
    split
    · exact Price.one
    · exact Price.zero
  have e : Price d (bᵀ * g - flat) := by
    rw [show bᵀ * g - flat = (bᵀ-1) * g + (g-flat) by rw [sub_mul, one_mul, sub_add_sub_cancel]]
    exact Price.add ((dt.matMul (priced.also (dg.mono d0))).mono (by simp)) dg
  rw [ADS.Collar.shift, show bᵀ*g*b-flat = (bᵀ*g-flat)*b + flat*(b-1) by
    rw [sub_mul, mul_sub, mul_one, sub_add_sub_cancel]]
  exact Price.add ((e.matMul (one.also (db.mono d0))).mono (by simp))
    ((priced.matMul db).mono (by simp))

end Model

/-- Comparison filling determined by the central first jet. -/
def mock (g : LabTen) : LabTen := fun _ => ADS.Collar.shift (lapse g - 1) (-centerConn g)

variable [ArcTheory] [AxK.Theory] [BridgeTheory] [HearTheory]
  [GermTheory] [EarTheory] [ElemTheory] [Neck.NeckTheory]
  [FrameTheory] {g : X → LabTen}

lemma Base.near (G : Base S j g) {x : KV 4} {d} (ha : a ∈ S.F.dom)
    (θ) (hx : x ∈ (S.range a).spot 0 j)
    (q : Price d ((row S j a).ratio x)) (d0 : 0 ≤ d) :
    Price (2*d+10) (g a θ x - mock (g a) θ x) := by
  have r := G.range a ha
  let P := S.F.plan a
  let k := krad (ksp x)
  let l := P.s.L (x 0)
  have lp : 0 < l := r.plan.strip.pos _
  have kp : k ≠ 0 := by
    exact (right_ne_zero_of_mul (show (2*k) ≠ 0 from hx.1.1.ne'))
  have e : k / l = 2⁻¹ * mon j * (row S j a).ratio x := by
    change k / l = 2⁻¹ * mon j * ((2*k)/(mon j*l))
    have t := mon_pos j
    field_simp
  have bill : Price (j+d) (k/l) := by
    rw [e]
    simpa only [zero_add] using (half_price.mul (ExactPrice.mon j).price).mul q
  have pt : P.p ≤ 1.1 := r.plan.tier.2
  have j0 := G.heat.1
  have hi : High P.p (k/l) := bill.high (by linarith only [pt,j0,d0])
  have t : Price 0 (((mon P.p * l)/k)^2 • (g a θ x - mock (g a) θ x)) :=
    FrameTheory.near (G.strike.run.eval a ha) r.cold
      ((G.metric.mono (reserve_high G.toValid)).eval a ha)
      (G.centered a ha) θ x hi
  have b := (((ExactPrice.mon P.p).inv.price.mul bill).pow 2).smul t
  have m := mon_pos P.p
  rw [smul_smul, ← mul_pow, show (mon P.p)⁻¹ * (k/l) * ((mon P.p*l)/k) = 1 by
    field_simp, one_pow, one_smul] at b
  exact b.mono (by push_cast; linarith only [pt,j0])

lemma Base.lapse100 (G : Base S j g) (ha : a ∈ S.F.dom) :
    Price 100 (Screen.lapse (g a)-1) := (G.lapse.item.price _ ha).mono (high_big G.toValid).le

variable [ToneTheory] [AFTheory]

lemma Base.reaches (G : Base S j g) : Reaches S j 0 0 g :=
  reachable G.toValid (G.T.song_lyric G.song)

namespace Lens

variable (L : Lens S j a)
include L

lemma tensor_near (G : Base S j g) {z} (hz : z ∈ L.U) :
    Price (2*L.d+10) (L.tensor (g a) z - L.tensor (mock (g a)) z) := by
  have t := G.near L.ha 0 (L.spot_of hz) (L.ratio_bill hz).price L.pos.le
  rw [tensor, tensor, ← map_sub, centerMetric, centerMetric, ← smul_sub]
  apply (Truck.up_good L.o.axes).price
  exact (((L.z_unit hz).pow 2).inv.price.smul t).mono (by linarith only)

lemma mock_near_flat (G : Base S j g) {q} (qp : 0 ≤ q)
    (qb : q ≤ L.d + 5) (lapse : Price q (lapse (g a)-1)) {z} (hz : z ∈ L.U) :
    Price q (L.tensor (mock (g a)) z - keta 4) := by
  have rad : Price q (rhoDisk z) := (L.rho_bill hz).price.mono
    (by linarith only [L.twelve,L.sj,qb])
  have conn := (G.conn.item.price a L.ha).mono G.positive.le
  have m : Price q (mock (g a) 0 z - Model.flat) :=
    Model.shift_bill qp rad lapse conn.neg
  have d := ((zsq_close rad).smul Model.priced).mono (show q ≤ _ by linarith only [qp])
  rw [sub_smul, one_smul] at d
  have k := ((L.z_unit hz).pow 2).inv.price.smul (m.sub d)
  rw [sub_sub_sub_cancel_right, smul_sub, inv_smul_smul₀ ((L.z_unit hz).pow 2).ne_zero] at k
  rw [tensor, ← Model.up_flat L.o.axes, ← map_sub]
  exact (Truck.up_good L.o.axes).price (k.mono (by linarith only))

lemma eta_bill : Price 0 (keta 4) := by
  rw [← Model.up_flat L.o.axes]
  exact (Truck.up_good L.o.axes).price Model.priced

lemma disc (G : Base S j g) {q} (qp : 0 ≤ q)
    (qb : q ≤ L.d + 5) (lapse : Price q (lapse (g a)-1)) :
    EE.MatchDisc L.w L.y q 0 (L.H (g a)) level := by
  refine ⟨L.H_hol (L.reach_hol G.reaches), Hol.const _, fun z hz => ?_⟩
  have hz' := L.projects hz
  have k := L.mock_near_flat G qp qb lapse hz'
  have t : Price q (L.H (g a) z - keta 4) := by
    rw [L.H_eq]
    exact Price.sub_trans ((L.tensor_near G hz').mono (by linarith only [qb,L.pos])) k
  exact ⟨L.eta_bill.also (t.mono qp), L.eta_bill, t.mono (by simp)⟩

lemma five (G : Base S j g) :
    EE.MatchDisc L.w L.y 5 0 (L.H (g a)) level :=
  L.disc G (by norm_num) (by linarith only [L.pos]) ((G.lapse100 L.ha).mono (by norm_num))

lemma eta_low : ExactPrice 0 (level L.y).det := by
  rw [level, Indicial.eta_det]; exact ExactPrice.one.neg

lemma det_low (G : Base S j g) : ExactPrice 0 (L.H (g a) L.y).det :=
  L.eta_low.also ((L.five G).here.det.diff.high (by norm_num))

lemma event : toLab L.m L.q L.y = L.x := L.center

lemma lab_det {b : LabTen} (n : (L.H b L.y).det ≠ 0) :
    (b 0 L.x).det ≠ 0 := by
  intro e
  have t := L.T.det_inner b L.y
  rw [L.event, e, mul_zero, zero_div] at t
  exact n t

lemma z0 : kZ L.x ≠ 0 := (L.z_unit L.mem).ne_zero

abbrev curvature := -3 * L.m ^ 2

lemma lambda_price : Price (2*L.s) L.curvature :=
  ((Price.ofNat 3).neg.mul (L.scale.price.pow 2)).mono (by push_cast; linarith only)

lemma lambda_bill {q} (qb : q ≤ L.d+5) :
    EE.MatchPrice q (-2*L.w) L.curvature 0 := by
  have v : q ≤ 2*L.s + 2*L.w := by
    unfold w
    linarith only [qb,L.twelve,L.pos,L.sj,L.tiers.1]
  refine ⟨L.lambda_price.mono ?_, Price.zero, ?_⟩
  · unfold w; linarith only [L.twelve,L.pos,L.sj,L.tiers.1]
  · rw [sub_zero]
    exact L.lambda_price.mono (by linarith only [v])

lemma jacobi {b h : LabTen} {ν} (cb : Calm ν L.x b) (ch : Calm ν L.x h)
    (n : (L.H b L.y).det ≠ 0) :
    L.F (Lab.linRes ν b h) L.y =
      EE.Spot.linDensity L.curvature (EE.Spot.vol (L.H b)) (L.H b) (L.H h) L.y := by
  apply L.T.linRes_eq
  · rw [L.event]; exact cb
  · rw [L.event]; exact ch
  · rw [L.event]; exact L.z0
  · rw [L.event]; exact L.lab_det n

/-! ### Error estimates -/

variable {v : ℝ} {h : X → Ch}

lemma error (G : Base S j g) (ph : Pocket S 0 v h) {e} (l : e ≤ v+L.d+5)
    (bill : ∀ z ∈ budSet, ExactPrice L.d (srad z) →
      Price e ((lapse (g a)-1) • h a L.t z)) :
    Price (e-3) (srad L.y ^ 2 • deltaA S j g h a L.t L.y) := by
  obtain ⟨q, qp, qb, pq, qa⟩ :
      ∃ q, 0 ≤ q ∧ q ≤ L.d+5 ∧ Price q (lapse (g a)-1) ∧
        (q = L.d+5 ∨ ExactPrice q (lapse (g a)-1)) := by
    have dp : 0 ≤ L.d+5 := by linarith only [L.pos]
    by_cases n : lapse (g a)-1 = 0
    · rw [n]; exact ⟨_,dp,le_rfl,Price.zero,.inl rfl⟩
    obtain ⟨q,h⟩ := exists_exact n
    rcases le_total q (L.d+5) with hi|hi
    · exact ⟨_, le_trans (by norm_num) (h.price_iff.mp (G.lapse100 L.ha)),hi,h.price,.inr h⟩
    · exact ⟨_,dp,le_rfl,h.price.mono hi,.inl rfl⟩
  have room : e-q + q ≤ v + (j+L.d) := by linarith only [l,L.twelve]
  have better : ∀ z ∈ L.V, Price (e-q) (h a L.t z) := by
    intro z hz
    have m := L.disk_bud hz
    rcases qa with rfl | k
    · exact (ph.bill L.ha L.t m).mono (by linarith only [l])
    · have t := k.inv.price.smul (bill z m (L.on_depth hz))
      rw [inv_smul_smul₀ k.ne_zero] at t
      exact t.mono (by linarith only)
  have low := L.det_low G
  have d := ((L.disc G qp qb pq).linDensity_at mem_disc_self low.low L.eta_low.low
    (L.lambda_bill qb) (L.var_disc ph G qp room better)).diff.sub_symm
  have cb := L.calm_x G.reaches (S.σ a).ν
  have ch := L.calm_x (ph.beached G) (S.σ a).ν
  change Price _ (_ • (chopped h a L.t L.y -
    board S j (S.linRes g (beach S j h)) a L.t L.y))
  rw [L.board_eq, Scope.linRes, L.jacobi cb ch low.ne_zero]
  exact ((L.depth.price.pow 2).smul d).mono (by
    unfold w; push_cast; linarith only [L.tiers.2])

open Ext.EE.Spot

lemma divergence (G : Base S j g) {f} (p : Reaches S j 2 v f) {e w}
    (fare : ∀ t, BudPrice (-2) w (board S j f a t))
    (test : Price e (pitch 3 (S.divB g f) a 0 L.x)) :
    Price (min e (w+1)) (srad L.y ^ 3 • divDen level (board S j f a L.t) L.y) := by
  have low := L.det_low G
  have d := ((L.five G).divDen_at mem_disc_self low.low L.eta_low.low
    (L.den_disc p fare)).diff.sub_symm
  let b := (cabinMat L.q)⁻¹
  have c : divDen (L.H (g a)) (L.F (f a)) L.y =
      (L.m ^ 3 / 8 * kZ L.x) • (b *ᵥ S.divB g f a 0 L.x) := by
    rw [← L.event]
    apply L.T.div_eq <;> rw [L.event]
    · exact L.calm_x G.reaches _
    · exact L.calm_x p _
    · exact L.z0
    · exact L.lab_det low.ne_zero
  have h : Price e (srad L.y ^ 3 • divDen (L.H (g a)) (L.F (f a)) L.y) := by
    have rho : rhoDisk L.x = L.m * srad L.y := L.o.radius_event _ _
    have q := L.T.cabin_price.2.mulVec test
    rw [zero_add, pitch, rho, mulVec_smul] at q
    have t := (Truck.eighth.mul (z_price L.x)).smul q
    rw [zero_add, zero_add, smul_smul] at t
    rw [c, smul_smul, show srad L.y ^ 3 * (L.m ^ 3 / 8 * kZ L.x) =
      8⁻¹ * kZ L.x * (L.m * srad L.y)^3 by ring]
    exact t
  apply (h.mono (min_le_left ..)).also
  rw [← smul_sub]
  exact ((L.depth.price.pow 3).smul d).mono ((min_le_right ..).trans (by
    unfold Lens.w; push_cast; linarith only [L.tiers.2]))

end Lens

lemma capture (s : S.Valid j) (l : j < 15) (ha : a ∈ S.F.dom) (t)
    {y} (hy : y ∈ budSet) {d} (dy : ExactPrice d (srad y)) :
    ∃ L : Lens S j a, L.t = t ∧ L.d = d ∧ L.y = ktx (L.y 0) (ksp y) := by
  have b : 0 < (row S j a).scale t := (s.range a ha).b_pos t
  obtain ⟨w,bill⟩ := exists_exact b.ne'
  refine ⟨⟨t, ktx (t / (row S j a).scale t) (ksp y), d, w, s,l,ha, ?_, ?_, ?_, bill⟩,
    rfl,rfl,rfl⟩
  · exact mul_div_cancel₀ t b.ne'
  · change 0 < srad _ ∧ High 0 (srad _)
    rw [replace_time]
    exact hy
  · rwa [replace_time]

lemma focus (s : S.Valid j) (l : j < 15) (ha : a ∈ S.F.dom) {x}
    (hx : x ∈ (row S j a).inside) :
    ∃ L : Lens S j a, L.x = x := by
  have o := opened (s.range a ha)
  obtain ⟨d,dy⟩ := exists_exact (o.local_mem hx).1.ne'
  obtain ⟨L,t,_,y⟩ := capture s l ha (x 0) (o.local_mem hx) dy
  refine ⟨L, ?_⟩
  rw [Lens.x, y, t, Desk.event_replace]
  exact o.out_in x

set_option linter.unusedSectionVars true

lemma Base.tests (G : Base S j g) (l : j < 15) : Tests S j g := by
  constructor
  · intro v h p a ha d e b t bill y hy dy
    obtain ⟨L,rfl,rfl,k⟩ := capture G.toValid l ha t hy dy
    have ca := (p.carved G l).bud ha L.t
    have cc := (p.ten ha L.t).chopped L.tiers.1
    have s : StationaryAt (deltaA S j g h a L.t) y :=
      fun z => congrArg₂ (· - ·) (cc.sta y hy z) (ca.sta y hy z)
    have q := L.error G p b bill
    rwa [k, replace_time, reset_time s] at q
  · intro v f p a ha e w fare b t y hy
    obtain ⟨d,dy⟩ := exists_exact hy.1.ne'
    obtain ⟨L,rfl,rfl,k⟩ := capture G.toValid l ha t hy dy
    have m : Bud (S.F.plan a).p (-2) (board S j f a L.t) :=
      (p.fuel G.toValid l).bud ha _
    have s := (m.div_bud L.tiers.1).sta y hy
    have q := L.divergence G p fare (b L.x (L.inside L.mem))
    rw [k, replace_time, reset_time s] at q
    rw [neg_neg, zpow_ofNat]
    exact q

theorem feeds [Neck.TateTheory] [HearMatchTheory] [LinearTheory]
    [Cal.ZoomTheory] [Neck.FamilyTheory] [EE.Theory]
    [DetuneTheory] [SecNorm] [SolverOps] [SolverTheory] :
    Feeds feed :=
  solver (fun G => G.tests)

end

/-!
## First outer order: the mass solution

For ADS. We want a singular homogeneous Jacobi field, vanishing
linearized momentum, and only a small change to the drive. We start with a
reference spherical mode, in area gauge. We must place this in the correct
frame for the central first jet; then the residual has the requisite gain
at the corner. We estimate its size by comparison to the reference solution
at empty. We can now perform the outer Jacobi correction.

Here we stop just short of correcting the space-constant corner error
in the metric variation.
-/

open ZoomCalc AxK
open scoped Matrix

open Wave Wave.Lab Echo Hear Tip Kin Ext HearWork Filter Matrix

variable [Request] [Design] [Block] [Loom]
variable {X R : Type} [Reps X R]

/-- The singular field before the global correction. -/
def raw (g : LabTen) : LabTen :=
  kott (lapse g) (centerConn g)

def start (s : Strip) (σ : Speed) (g : LabTen) : LabTen :=
  Echo.dsnap s σ g (raw g)

def seed (S : Scope X) (g : X → LabTen) : X → LabTen :=
  S.dsnap g (fun a => raw (g a))

def standard (S : Scope X) : X → LabTen :=
  fun a => kott (1 + (S.σ a).d0) (-(S.σ a).Ω)

abbrev bid (k : ℝ) := high k - 10 ^ 40 * k

variable {S : Scope X} {a : X} {g : X → LabTen} {j : ℝ}

/-! ### Comparing to the empty problem -/

namespace Base

lemma speed_high (G : Base S j g) : S.F.Item (high S.F.k) S.σ :=
  { G.speed with price := G.fast }

variable [KottTheory]

lemma singular (G : Base S j g) :
    Static S j (fun a => Screen.lapse (g a)) (fun a => centerConn (g a))
      (fun a => raw (g a)) :=
  KottTheory.spec.family G.strike
    ⟨G.lapse.item.mono (le_trans (by norm_num) (high_big G.toValid).le), G.lapse.agree⟩
    ⟨G.conn.item.mono (le_trans (by norm_num) (high_big G.toValid).le), G.conn.agree⟩

lemma reference (G : Base S j g) :
    Static S j (fun a => 1 + (S.σ a).d0) (fun a => -(S.σ a).Ω) (standard S) := by
  have f := G.speed_high.mono (show 1 ≤ _ from le_trans (by norm_num) (high_big G.toValid).le)
  apply KottTheory.spec.family G.strike
  · simp only [add_sub_cancel_left]
    exact ⟨f.d0, fun e => (G.sync e).rel.d0⟩
  · exact ⟨f.Ω.neg, fun e => congrArg _ (G.sync e).rel.omega⟩

lemma raw_tilt (G : Base S j g) (ha : a ∈ S.F.dom) (θ x) (hx : x ∈ fieldSet 0) :
    Price (high S.F.k) (rhoDisk x • (raw (g a) θ x - kott 1 0 θ x)) :=
  KottTheory.spec.tilt G.positive (G.lapse.item.price _ ha) (G.conn.item.price _ ha) θ x hx

lemma std_tilt (G : Base S j g) (ha : a ∈ S.F.dom) (θ x) (hx : x ∈ fieldSet 0) :
    Price (high S.F.k) (rhoDisk x • (standard S a θ x - kott 1 0 θ x)) :=
  KottTheory.spec.tilt G.positive
    (by rw [add_sub_cancel_left]; exact G.speed_high.d0.price _ ha)
    (G.speed_high.Ω.neg.price _ ha) θ x hx

variable [ToneTheory]

lemma provisional (G : Base S j g) :
    S.Hold 0 j 1 (0 - S.bend) g (seed S g) ∧
      ∀ a ∈ S.F.dom, S.dDrive (seed S g) a = 0 :=
  let p := G.T.dsnap G.singular.line (by decide) G.song' G.toMaster.onTune
  ⟨p.1, fun a ha => (p.2 _ ha).trans (G.singular.drive _ ha)⟩

variable [HearTheory]

/-- Comparison on an exterior band. -/
lemma exterior (G : Base S j g) :
    S.Margin 0 j 1 (bid S.F.k) (seed S g - standard S) ∧
    S.Margin 0 j 1 (bid S.F.k) (S.linRes g (seed S g)) ∧
    ∀ a ∈ S.F.dom, Price (bid S.F.k) (S.dmom g (seed S g) a) := by
  let v := -j - S.F.k
  have p : S.Margin 0 j (1/2) v (standard S) := by
    intro a ha θ x hx hX
    have r := (G.reference.line.field.eval G.toValid (.inr rfl) a ha).price θ x hx
    rw [pitch] at r
    have q := G.toValid.price_of_pitch ha hX r
    exact q.mono (by unfold v; push_cast; linarith only)
  have q : S.Margin 0 j (1/2) (v + high S.F.k) ((fun a => raw (g a)) - standard S) := by
    intro a ha θ x hx hX
    have p := (G.raw_tilt ha θ x hx).sub (G.std_tilt ha θ x hx)
    rw [← smul_sub, sub_sub_sub_cancel_right] at p
    have q := (G.toValid.price_inv_rho ha hX).smul p
    rwa [inv_smul_smul₀ hx.1.ne'] at q
  have m := G.T.bg_master (high S.F.k)
  have s := (G.T.master_song m G.positive).mono (toll_high G.toValid)
  let k := S.dsnap S.bg (standard S)
  have eq (a) (ha : a ∈ S.F.dom) : k a = standard S a := by
    apply dsnap_clean _ _ (m.onTune a ha)
    simpa only [add_sub_cancel_left, neg_neg] using! G.reference.clean _ ha
  obtain ⟨d, b, c⟩ := G.T.dsnap_compare G.song' s G.toMaster.onTune m.onTune
    G.singular.line (by decide) G.reference.line (by decide) G.song.outer p q
  have le : bid S.F.k ≤ v + high S.F.k - S.bend := by
    unfold v bid Scope.bend
    linarith only [G.heat.2, k_big G.toValid]
  refine ⟨?_, ?_, ?_⟩
  · intro a ha θ x hx hX
    rw [Pi.sub_apply, ← eq a ha]
    exact (d a ha θ x hx hX).mono le
  · intro a ha θ x hx hX
    have z : S.linRes S.bg k a θ x = 0 := by
      rw [Scope.linRes, eq a ha]
      simpa only [add_sub_cancel_left, neg_neg] using! G.reference.eq a ha θ x hx
    rw [← sub_zero (S.linRes g _ a θ x), ← z]
    exact (b a ha θ x hx hX).mono le
  · intro a ha
    have z : S.dmom S.bg k a = 0 := by
      rw [Scope.dmom, eq a ha]
      simpa only [add_sub_cancel_left, neg_neg] using! G.reference.mom a ha
    rw [← sub_zero (S.dmom g _ a), ← z]
    exact (c a ha).mono le

end Base

lemma rad_nonneg_bill {x} (hx : x ∈ fieldSet 0) : Price 0 (rhoDisk x) :=
  (Price.ofNat 2).of_le hx.1.le (HearWork.tube_radius.mp hx.2.2)

variable [HearTheory] {n : ℕ} {v : ℝ}

lemma Base.heatTo {i} (G : Base S j g) (h : Heat i) : Base S i g :=
  { G with toValid := G.toValid.valid_heat h }

omit [HearTheory] in
lemma Base.bid_pos (G : Base S j g) : 0 < bid S.F.k := by
  unfold bid; linarith only [k_big G.toValid, ample G.toValid]

lemma lyric_price {f} (s : S.Valid j) (h : S.Lyric 0 j n v f)
    (ha : a ∈ S.F.dom) (θ) {x} (hx : x ∈ fieldSet 0) :
    Price v (pitch n f a θ x) :=
  (h.field.eval s (.inr rfl) _ ha).price θ x hx

variable [ArcTheory]

section
variable [KmanTheory] [Neck.ExpansionTheory]

lemma band {f} {w} (s : S.Valid 12) (h : S.Lyric 0 12 n v f)
    (p : S.Margin 0 15 1 w f) : S.Lyric 0 12 n w f := by
  have z : Mass 0 := .inr rfl
  refine { h with field := h.field.reprice s z ?_ }
  intro a ha
  refine ((h.field.eval s z a ha).sentinelHeat (s.range a ha) z (lt_add_one _)
    (by simp) (by norm_num : (12:ℝ) < 15) ?_).price
  rintro θ x hx (hX | ⟨k,-⟩)
  · rw [pitch]
    simpa using ((rad_nonneg_bill hx).pow n).smul (p a ha θ x hx hX)
  · exact (k rfl).elim

namespace Base

variable [ToneTheory] [KottTheory] (G : Base S 12 g)
include G

lemma close : S.Lyric 0 12 1 (bid S.F.k) (seed S g - standard S) := by
  apply band (v := 0 - S.bend) G.toValid _ (G.heatTo (i := 15) (by constructor <;> norm_num)).exterior.1
  exact G.T.sub_lyric G.provisional.1.toLyric
    (G.reference.line.toLyric.mono (by unfold Scope.bend; linarith only [k_big G.toValid]))

lemma seed_hold : S.Hold 0 12 1 0 g (seed S g) := by
  have q := G.T.add_lyric (G.close.mono G.bid_pos.le) G.reference.line.toLyric
  rw [sub_add_cancel] at q
  exact { G.provisional.1 with field := q.field }

lemma estimate (ha : a ∈ S.F.dom) (θ x) (hx : x ∈ fieldSet 0) :
    Price (bid S.F.k) (rhoDisk x • (seed S g a θ x - kott 1 0 θ x)) := by
  have p := lyric_price G.toValid G.close ha θ hx
  simp only [pitch, Pi.sub_apply, pow_one] at p
  have q := p.add ((G.std_tilt ha θ x hx).mono (by unfold bid; linarith only [k_big G.toValid]))
  rwa [← smul_add, sub_add_sub_cancel] at q

end Base
end

variable [ToneTheory]

/-! ### Mock metric on a lens

Mock uses different tilt (not the ambient speed), so we can't just
compare on an exterior band. But mock has the same matched profile
regularity: apply the background lemma with a change of speed.
-/

omit [HearTheory] [ArcTheory] in
lemma Base.mock (G : Base S j g) :
    S.Lyric 0 j 0 0 (fun a => Outer.mock (g a)) := by
  let σ : X → Speed := fun a =>
    ⟨Screen.lapse (g a)-1, -centerConn (g a), (S.σ a).ν⟩
  let S' := { S with σ }
  have speed : S.F.Item (high S.F.k) σ :=
    .of_triple (G.lapse.item.pair (G.conn.item.neg.pair G.speed_high.ν))
  have t : S'.Strike j := by
    refine ⟨?_, (speed.mono (reserve_high G.toValid)).price⟩
    refine { G.toValid with speed := speed.mono G.positive.le, sync := ?_ }
    intro a b r h
    refine { G.sync h with rel := ?_ }
    exact { (G.sync h).rel with
      d0 := G.lapse.agree h
      omega := congrArg Neg.neg (G.conn.agree h) }
  let T := t.tones (.inr rfl : Mass 0)
  have u := T.song_lyric (T.master_song (T.bg_master _) G.positive)
  have h := u.field.mantle
  have k := u.field.crop
  exact
    ⟨⟨⟨h.mantle, h.joint, h.arc, h.agree⟩, ⟨k.bulk, k.deck, k.agree⟩⟩, u.symm, u.invt⟩

-- The local comparison uses the full pocket prerequisites throughout.

set_option linter.unusedSectionVars false

variable [AxK.Theory] [BridgeTheory] [GermTheory] [EarTheory] [ElemTheory] [Neck.NeckTheory]

lemma seed_eq (s : S.Valid j) (ha : a ∈ S.F.dom) {x} (hx : x ∈ (S.range a).spot 0 j) (θ) :
    seed S g a θ x = raw (g a) θ x := by
  apply dsnap_out
  have v := s.range a ha
  by_contra h
  exact (not_le.mpr (by price [] : 0 < 1.2 + 3 * Jj)) ((z_unit v hx).price_iff.mp (v.plan.strip.fringe_depth h))

variable [AFTheory] [FrameTheory] [KottTheory]

namespace Lens

variable (L : Lens S j a) (G : Base S j g)
include L G

lemma mock_disc :
    EE.MatchDisc L.w L.y (2*L.d) 0 (L.H (g a)) (L.H (mock (g a))) := by
  refine ⟨(L.five G).left, L.H_hol (L.reach_hol (reachable L.ok G.mock)), ?_⟩
  intro z hz
  have d : Price (2*L.d+10) (L.H (g a) z - L.H (mock (g a)) z) := by
    rw [L.H_eq, L.H_eq]
    exact L.tensor_near G (L.projects hz)
  have p := ((L.five G).bound z hz).left
  refine ⟨p, ?_, d.mono (by linarith only)⟩
  simpa using p.sub (d.mono (by linarith only [L.pos]))

lemma var_raw :
    EE.MatchDisc L.w L.y (2*L.d) (-(L.s+L.d)) (L.H (seed S g a)) (L.H (raw (g a))) := by
  refine ⟨L.H_hol (L.reach_hol (reachable L.ok G.provisional.1.toLyric)),
    L.H_hol (L.reach_hol (reachable L.ok G.singular.line.toLyric)), ?_⟩
  intro z hz
  unfold H
  rw [Truck.inner_eq, Truck.inner_eq]
  have u := L.projects hz
  have e := L.spot_of u
  rw [seed_eq L.ok L.ha e]
  apply EE.MatchPrice.refl
  have p := lyric_price L.ok G.singular.line.toLyric L.ha 0 (spot_field L.valid e)
  simp only [pitch, pow_one] at p
  have q := (L.rho_bill u).inv.price.smul p
  rw [inv_smul_smul₀ (L.rho_bill u).ne_zero, add_zero] at q
  simpa using! ((L.z_unit u).pow 2).inv.price.smul ((Truck.up_good L.o.axes).price q)

lemma source_deep :
    Price (-3*(L.s+L.d)+2*L.d-3) (S.linRes g (seed S g) a 0 L.x) := by
  have cmp := L.mock_disc G
  have ng := L.det_low G
  have nb := ng.also (b := (L.H (mock (g a)) L.y).det) (by
    rw [← neg_sub]
    exact cmp.here.det.diff.neg.high (by linarith only [L.pos]))
  have l : EE.MatchPrice (2*L.d) (-2*L.w) L.curvature L.curvature :=
    .refl (L.lambda_price.mono (by
      unfold w
      linarith only [L.tiers.1, L.sj, L.twelve, L.pos]))
  have p := (cmp.linDensity ng.low nb.low l (L.var_raw G)).here.diff
  let ν := (S.σ a).ν
  rw [← L.jacobi (L.calm_x G.reaches ν)
      (L.calm_x (reachable L.ok G.provisional.1.toLyric) ν) ng.ne_zero,
    ← L.jacobi (L.calm_x (reachable L.ok G.mock) ν)
      (L.calm_x (reachable L.ok G.singular.line.toLyric) ν) nb.ne_zero] at p
  unfold F at p
  have eq : Lab.linRes ν (mock (g a)) (raw (g a)) 0 L.x = 0 :=
    G.singular.eq _ L.ha _ _ (spot_field L.valid L.spot)
  rw [Truck.innerF_eq, Truck.innerF_eq, L.event, eq, map_zero, smul_zero, sub_zero] at p
  have r := (L.scale.pow 2).mul ((L.z_unit L.mem).pow 2)
  have q := r.inv.price.smul p
  rw [inv_smul_smul₀ r.ne_zero] at q
  have t := (Truck.uncarry_good L.o.axes).price q
  rw [Truck.uncarry_carry L.o.axes] at t
  exact t.mono (by unfold w; push_cast; linarith only [L.tiers.2])

end Lens

/-! ### Removing the weight -/

variable [HearMatchTheory]

namespace Base

variable (G : Base S 12 g)
include G

lemma corner_source (n2 : 2 ≤ n) (h : S.Lyric 0 12 n v (S.linRes g (seed S g)))
    (ha : a ∈ S.F.dom) (t y) (hy : y ∈ punctured) :
    corner (S.Q a) (pitch n (S.linRes g (seed S g)) a) t y = 0 := by
  have v := G.range a ha
  have m := h.field.mantle.mantle a ha
  apply eq_of_price
  intro q
  obtain ⟨d, d0, dq⟩ : ∃ d : ℝ, 0 < d ∧ q + 15 + S.F.k ≤ d :=
    ⟨_, lt_of_lt_of_le zero_lt_one (le_max_left 1 _), le_max_right ..⟩
  refine m.test_corner v Note.zero d0 t ?_ y hy
  intro x hx _ depth
  obtain ⟨L,rfl⟩ := focus G.toValid (by norm_num) ha
    (x := x) ⟨(spot_field v hx).1, depth.price.high d0⟩
  have e : L.d = d := (L.ratio_bill L.mem).uniq depth
  rw [sub_zero, pitch]
  refine (((L.rho_bill L.mem).price.pow n).smul (L.source_deep G)).mono ?_
  have r : 2*(L.s+L.d) ≤ n*(L.s+L.d) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast n2) (by linarith only [L.sj, L.pos])
  linarith only [e, L.s_hi, dq, r]

variable [KmanTheory] [Neck.ExpansionTheory]

lemma rhs : S.Lyric 0 12 2 (bid S.F.k) (S.linRes g (seed S g)) := by
  have h : S.Lyric 0 12 3 (0-S.bend) (S.linRes g (seed S g)) := G.A G.seed_hold (by decide)
  have f := h.field.remove_front G.toValid (fun _ => G.corner_source (by decide) h)
  refine band G.toValid ⟨f.congr G.toValid front ?_, h.symm, h.invt⟩
    ((G.heatTo (i := 15) (by constructor <;> norm_num)).exterior.2.1)
  intro a ha θ x hx
  rw [pitch, pitch, pow_succ' _ 2, mul_smul, inv_smul_smul₀ hx.1.1.ne']

lemma input :
    Input S 12 (bid S.F.k) (S.linRes g (seed S g)) (S.dmom g (seed S g)) 0 where
  lyric := G.rhs
  hymn := by
    have h := G.T.dmom G.seed_hold.toLine (by decide) G.song'
    refine { h with face := h.face.reprice ?_ }
    intro a ha θ x
    exact ((G.exterior.2.2 _ ha).apply θ).apply x
  notch := Scope.Notch.zero G.toValid
  symm _ _ _ _ _ := Matrix.isSymm_zero
  even _ _ _ _ _ := by simp [EvenAt]

lemma keys [Cal.ZoomTheory] [DetuneTheory] (ha : a ∈ S.F.dom) (e : ℝ) :
    Keys S e g (S.linRes g (seed S g)) 0 a where
  div θ _ hx := by rw [pitch, G.B_A G.seed_hold ha θ hx, smul_zero]; exact .zero
  lapse _ _ _ := by simp
  corner t y hy := by
    rw [G.corner_source (by decide) G.rhs ha t y hy, map_zero, sub_zero]
    have z : chop level 0 y = 0 := (EE.Spot.linDensity_linear _ _ _).zero _
    rw [Pi.zero_apply, Pi.zero_apply, z, smul_zero]
    exact .zero

end Base

/-! ### The global correction

We can now feed this residual back to the solver for outer corrections.
That solver determines our correction's degree-zero part up to the addition
of space constants. We will finish afterwards by a center gauge adjustment.
-/

abbrev simmer : ℝ := 12.125
abbrev quoteFee (k : ℝ) := bid k - loss k

structure Undo (S : Scope X) (g : X → LabTen) (v : ℝ) (h : X → LabTen)
    (C : X → K → KMat 4 4) : Prop where
  hold : S.Hold 0 simmer 0 v g h
  mom {a : X} : a ∈ S.F.dom → S.dmom g h a = S.dmom g (seed S g) a
  eq {a : X} : a ∈ S.F.dom → ∀ θ x, x ∈ fieldSet 0 →
    S.linRes g h a θ x = S.linRes g (seed S g) a θ x
  center {a : X} : a ∈ S.F.dom → ∀ t y, y ∈ punctured →
    corner (S.Q a) (h a) t y = C a t

def correction (s : Strip) (σ : Speed) (Q : KMat 3 3) (g : LabTen) : LabTen :=
  feed 12 simmer s σ Q g (Lab.linRes σ.ν g (start s σ g)) (dmom σ g (start s σ g)) 0

def mend (S : Scope X) (g : X → LabTen) : X → LabTen :=
  fun a => correction (S.F.strip a) (S.σ a) (S.Q a) (g a)

def north : KV 4 := Reed.emit (KS2.longitude 0 0) 1

lemma north_mem : north ∈ punctured :=
  Reed.emit_pos _ zero_lt_one

def offset (Q : KMat 3 3) (h : LabTen) : K → KMat 4 4 :=
  fun t => corner Q h t north

variable [KmanTheory] [Neck.ExpansionTheory] [Cal.ZoomTheory] [DetuneTheory]

lemma Base.undo (G : Base S 12 g) (solve : Feeds feed) :
    Undo S g (quoteFee S.F.k) (mend S g) (fun a => offset (S.Q a) (mend S g a)) := by
  have f : Fed S simmer _ _ _ _ _ (mend S g) :=
    solve G (by norm_num [simmer]) (by norm_num [simmer]) G.input
  refine ⟨f.hold, fun ha => f.mom _ ha, ?_, ?_⟩
  · intro a ha θ x hx
    apply sub_eq_zero.mp
    apply (smul_eq_zero_iff_right (pow_ne_zero 2 hx.1.ne')).mp
    apply zero_of_price
    intro q
    exact (f.error _ ha (G.keys ha (q + loss S.F.k)) θ x hx).mono (by linarith only)
  · intro a ha t y hy
    obtain ⟨C,p⟩ := f.corner _ ha t
    unfold offset
    have q := Truck.axes G.toValid ha
    rw [← Truck.down_up q (corner _ _ _ y), ← Truck.down_up q (corner _ _ _ north),
      p _ hy, p _ north_mem]
    rfl

lemma simmer_heat : Heat simmer := by constructor <;> norm_num [simmer]

lemma Base.hot (G : Base S 12 g) : Base S simmer g := G.heatTo simmer_heat

namespace Undo

variable {h : X → LabTen} {C : X → K → KMat 4 4} (u : Undo S g v h C)
include u

variable (G : Base S 12 g)

lemma field : S.Front simmer v h := u.hold.toLyric.field_zero

include G

lemma bell : S.Bell v C := by
  have s := G.hot.toValid
  have m := u.field.mantle.notch s
  have n := m.congr s (u' := fun a t _ => C a t) (fun _ ha => u.center ha)
  exact n.bell _ north_mem

lemma gain (ha : a ∈ S.F.dom) (θ) {x} (hx : x ∈ (S.range a).spot 0 simmer)
    {d} (q : Price d (xRat (S.F.strip a) simmer x)) :
    Price (v+d) (h a θ x - C a (x 0)) := by
  have r := G.hot.range a ha
  have t : Transfer ftn (S.Q a) := transfer ⟨ftn_pos, r.axes⟩
  have k : toCabin ftn (S.Q a) x ∈ punctured := by
    change 0 < srad _
    rw [t.cabin_srad]
    have p : 0 < 2 * srad x := by rw [← rho]; exact (spot_field r hx).1
    exact mul_pos (div_pos (by norm_num) ftn_pos) (by linarith only [p])
  rw [← u.center ha _ _ k]
  exact (u.field.mantle.mantle a ha).gain r θ x hx q

lemma sample (ha : a ∈ S.F.dom) (t : K) (w : ℝ) :
    ∃ x ∈ fieldSet 0, Price w (h a 0 x - C a t) ∧ Price w (h a 0 (parity x) - C a t) := by
  obtain ⟨d,d0,q⟩ : ∃ d : ℝ, 0 < d ∧ w ≤ v+d :=
    ⟨max 1 (w-v), by positivity, by linarith only [le_max_right 1 (w-v)]⟩
  have r := G.hot.range a ha
  let n := KS2.longitude 0 0
  let x := rayPt (S.range a).P.s simmer t n (mon d)
  have p : Price d (xRat (S.F.strip a) simmer x) := by
    exact (ray_rat r t n (mon_pos d)) ▸ Price.mon d
  have hx : x ∈ (S.range a).spot 0 simmer := by
    refine (HearWork.ray_mem r n ?_).1
    refine ⟨mon_pos d, (Price.mon d).high d0, ?_⟩
    simp [gapScale]
  have p' : Price d (xRat (S.F.strip a) simmer (parity x)) := by
    rw [xRat, rinv]; exact p
  exact ⟨x, spot_field r hx,
    (u.gain G ha 0 hx p).mono q, (u.gain G ha 0 (parity_spot hx) p').mono q⟩

lemma symm (ha : a ∈ S.F.dom) (t) : (C a t).IsSymm := by
  refine eq_of_price fun w => ?_
  obtain ⟨x,hx,p,_⟩ := u.sample G ha t w
  have q := Model.transpose p.sub_symm
  rw [transpose_sub, (u.hold.symm a ha 0 x hx).eq] at q
  exact q.sub_trans p

lemma mixed (ha : a ∈ S.F.dom) (t) (i : Fin 3) : C a t 0 i.succ = 0 := by
  have eq : C a t 0 i.succ = -(C a t 0 i.succ) := by
    refine eq_of_price fun w => ?_
    obtain ⟨x,hx,p,q⟩ := u.sample G ha t w
    have e := Truck.invtT_iff.mp (u.hold.invt a ha) 0 x hx
    rw [e, ← Truck.mirDisk_eq, mirDisk] at q
    have s := q.entry 0 i.succ
    simp only [Matrix.sub_apply, mul_diagonal, diagonal_mul] at s
    have d : Price w (h a 0 x 0 i.succ - -(C a t 0 i.succ)) := by
      simpa [sub_eq_add_neg, add_comm] using s.neg
    exact (p.entry 0 i.succ).sub_symm.sub_trans d
  linarith only [eq]

end Undo

/-! ### Return to all conditions

Suppose our correction's degree-zero part is finally in temporal gauge.
-/

abbrev mid (k : ℝ) := high k - 10 ^ 60 * k

lemma Base.tiers (G : Base S 12 g) :
    mid S.F.k ≤ bid S.F.k ∧ low S.F.k ≤ mid S.F.k - S.bend ∧
    low S.F.k ≤ mid S.F.k ∧ 0 ≤ low S.F.k := by
  unfold mid bid low Scope.bend
  constructor
  · linarith only [k_big G.toValid]
  refine ⟨?_,?_,?_⟩ <;> linarith only [k_big G.toValid, ample G.toValid]

lemma Base.mid0 (G : Base S 12 g) : 0 ≤ mid S.F.k := G.tiers.2.2.2.trans G.tiers.2.2.1

abbrev clockAdjust (g : LabTen) (C : K → KMat 4 4) (t : K) :=
  ((2:K)⁻¹ * (lapse g)⁻¹) * C t 0 0

abbrev temporal (C : KMat 4 4) : KMat 4 4 :=
  C 0 0 • vecMulVec dt dt

lemma half : Price 0 ((2:K)⁻¹) := by simpa [map_ofNat] using Price.real (2⁻¹)

lemma Base.clock (G : Base S 12 g) :
    S.Item 0 (fun a => (2:K)⁻¹ * (Screen.lapse (g a))⁻¹) := by
  have p {a} (ha : a ∈ S.F.dom) : ExactPrice 0 (Screen.lapse (g a)) :=
    ExactPrice.one.also ((G.lapse.item.price _ ha).high G.positive)
  have k : S.F.Item 0 (fun a => Screen.lapse (g a)) := by
    simpa using (G.lapse.item.mono G.positive.le).add .one
  have q : S.F.Item 0 (fun a => (Screen.lapse (g a))⁻¹) := by
    refine ⟨fun _ ha => by simpa using (p ha).inv.price,
      k.lifts.inv (fun _ ha => (p ha).ne_zero), ?_⟩
    intro μ f h
    have r := G.family.mapsTo h
    exact (k.arc h).inv (fun _ hz => (p (r hz)).price) (p (r zero_mem_delta)).low
  refine ⟨by simpa using (Family.Item.const half).mul q, ?_⟩
  intro a b r h
  rw [sub_left_inj.mp (G.lapse.agree h)]

variable {C : X → K → KMat 4 4}

lemma Base.adjust (G : Base S 12 g) (c : S.Bell 0 C) :
    S.Bell 0 (fun a => clockAdjust (g a) (C a)) := by
  have s := G.toValid
  have a : S.Bell 0 (fun a _ => (2:K)⁻¹ * (Screen.lapse (g a))⁻¹) :=
    ⟨Rings.item G.clock.item, fun h => funext fun _ => G.clock.agree h⟩
  have c₀ : S.Notch 0 (fun a t _ => C a t 0 0) :=
    (Scope.Notch.of_bell s c).linear s (entryLinearMap _ _ 0 0) fun _ p => p.entry _ _
  have q := (Scope.Notch.of_bell s a).smul c₀ s
  rw [zero_add] at q
  exact q.bell _ north_mem

open Collar

lemma rotation_bill {M : KMat 3 3} (o : Mᵀ * M = 1) : Price 0 (border M) := by
  apply price_matrix_iff.mpr
  refine Fin.cases (Fin.cases ?_ (fun _ => ?_)) (fun i => Fin.cases ?_ (fun j => ?_))
  · exact Price.one
  · simp [border, block, put]
  · simp [border, block, put]
  · have p : Price 0 (M *ᵥ Pi.single j 1) := by
      rw [← price_krad_iff, krad_rot o, price_krad_iff]
      apply price_pi_iff.mpr
      intro k
      rw [Pi.single_apply]
      split
      · exact Price.one
      · exact .zero
    simpa [border, block, put] using p.apply i

lemma radial_of_close {h : LabTen} {w}
    (p : ∀ θ x, x ∈ fieldSet 0 → Price w (h θ x - rhoDisk x • kott 1 0 θ x)) :
    RadialDiff w h := by
  intro θ θ' t M o x hx
  let y := ktx t (M *ᵥ space x)
  have e : rhoDisk y = rhoDisk x := by
    unfold y
    rw [radius_rot o (x 0), show ktx (x 0) (space x) = x from ktx_ksp x]
  have hy : y ∈ fieldSet 0 :=
    ⟨by rw [e]; exact hx.1, by rw [e]; exact hx.2.1,
      by rw [tube_radius, e]; exact tube_radius.mp hx.2.2⟩
  apply (p θ x hx).sub_trans
  rw [KottTheory.spec.spherical θ θ' t M o x hx, ← e,
      ← Matrix.smul_mul, ← Matrix.mul_smul, ← sub_mul, ← mul_sub]
  have m := rotation_bill o
  simpa using ((Model.transpose m).matMul (p θ' _ hy).sub_symm).matMul m

lemma temporal_up (Q : KMat 3 3) (C : KMat 4 4) :
    Truck.up Q (temporal C) = temporal C := by
  have e : dt ᵥ* cabinMat Q = dt := by
    funext i
    simp [vecMul, dotProduct, cabinMat, dt, vec4]
  unfold temporal
  rw [map_smul]
  dsimp [Truck.up]
  rw [mul_vecMulVec, mulVec_transpose, e, vecMulVec_mul, e]

lemma Jhead_adjust (f : LabTen) (hf : 0 < lapse f) (p : K → KMat 4 4) (t y) :
    Jhead (lapse f) (clockAdjust f p t) y =
      Jhead (lapse f) 0 y - temporal (p t) := by
  have e : 2 * lapse f * clockAdjust f p t = p t 0 0 := by
    unfold clockAdjust
    field_simp
  simp [Jhead, temporal, e]

namespace Undo

variable {h : X → LabTen} (u : Undo S g (mid S.F.k) h C) (G : Base S 12 g)
include u G

lemma limit (ha : a ∈ S.F.dom) (y)
    (hx : toLab ftn (S.Q a) y ∈ (row S simmer a).inside) :
    let x := toLab ftn (S.Q a) y
    Price (-loss S.F.k) ((rhoDisk x)⁻¹ •
      (Kin.inner ftn (S.Q a) (h a) y - Truck.up (S.Q a) (C a (x 0)))) := by
  obtain ⟨L,e⟩ := focus G.hot.toValid (by norm_num [simmer]) ha hx
  dsimp only
  rw [Truck.inner_eq, ← e, ← map_smul, ← map_sub]
  have q := (L.ratio_bill L.mem).price
  have p := u.gain G ha 0 L.spot q
  have z := (L.z_unit L.mem).pow 2
  have c := (u.bell G).rings.price _ ha (L.x 0)
  have d := (zsq_close_rat L.valid q L.pos.le).sub_symm.smul c
  rw [add_comm _ (mid _), sub_smul, one_smul] at d
  have j := z.inv.price.smul (p.sub_trans d)
  rw [smul_sub, inv_smul_smul₀ z.ne_zero] at j
  have k := (L.rho_bill L.mem).inv.price.smul ((Truck.up_good L.o.axes).price j)
  refine k.mono ?_
  unfold loss
  have hi : _ ≤ 12.125 + S.F.k := L.s_hi
  linarith only [hi, k_big G.toValid, G.mid0]

lemma started [LinearTheory] (pure : ∀ a ∈ S.F.dom, ∀ t, C a t = temporal (C a t)) :
    Started S g (seed S g - h) (fun a => clockAdjust (g a) (C a)) := by
  have G' := G.hot
  have s := G.seed_hold.reheat G.toValid front simmer_heat simmer_heat.1
  have k := u.hold
  have r := G'.T.sub_hold s ((k.mono G.mid0).raise G'.toValid front (by decide))
  refine ⟨r, G.adjust ⟨(u.bell G).rings.mono G.mid0, (u.bell G).agree⟩, ?_, ?_, ?_, ?_, ?_⟩
  · have f := G'.T.dDrive r.toLine (by decide)
    have e := G'.T.dDrive k.toLine (by decide)
    refine { f with face := f.face.reprice ?_ }
    intro a ha θ x
    have eq : S.dDrive (seed S g - h) a = - S.dDrive h a := by
      calc
        _ = S.dDrive (seed S g) a - S.dDrive h a := dDrive_sub ..
        _ = _ := by rw [G.provisional.2 _ ha, zero_sub]
    rw [eq]
    exact (e.face.price _ ha θ x).neg.mono G.tiers.2.1
  · intro a ha
    apply add_right_cancel (b := S.dmom g h a)
    rw [← G'.mom_add r.toLyric k.toLyric ha, sub_add_cancel, zero_add, u.mom ha]
  · intro a ha θ x hx
    rw [G'.A_sub s.toLyric k.toLyric ha θ hx, u.eq ha θ x hx, sub_self]
  · intro a ha
    apply radial_of_close
    intro θ x hx
    rw [pitch, pow_one, ← smul_sub, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply,
      sub_right_comm, smul_sub]
    have p := (u.field.eval G'.toValid front _ ha).price θ _ hx
    exact (((G.estimate ha θ x hx).mono G.tiers.1).sub
      (by simpa using (rad_nonneg_bill hx).smul p)).mono G.tiers.2.2.1
  intro a ha y hy x q
  have r := G'.range _ ha
  have t : Transfer ftn (S.Q a) := transfer ⟨ftn_pos, r.axes⟩
  have pos : 0 < rhoDisk x := by
    rw [rho, t.lab_srad]
    exact mul_pos (by norm_num) (mul_pos (div_pos ftn_pos (by norm_num)) hy)
  have spot : x ∈ (S.range a).spot 0 simmer := spot_iff.mpr ⟨pos, q.price⟩
  have p := G.singular.expansion _ ha _ hy (spot_high r q.price)
  have k := u.limit G ha y ⟨pos,q⟩
  dsimp only at p k
  rw [pure a ha, temporal_up] at k
  have e : Kin.inner ftn (S.Q a) ((seed S g - h) a) y =
      Kin.inner ftn (S.Q a) (raw (g a)) y - Kin.inner ftn (S.Q a) (h a) y := by
    simp only [Truck.inner_eq, Pi.sub_apply]
    rw [seed_eq G'.toValid ha spot, map_sub, smul_sub]
  rw [e, Jhead_adjust _ (G.centered a ha).lapse_pos, sub_sub_sub_comm, smul_sub]
  exact (p.mono (by unfold loss; linarith only [k_big G.toValid])).sub k

end Undo

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Outer
