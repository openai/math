module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Mono.Carrier.Wake
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Mono.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.FringeSpool
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoPorchTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI

/-!
# Solving pencil transport

We build the `Rig` from low geometry.

Use the ruling coordinates of an active pencil. Pull the radial paths
through the coordinate maps. We solve everywhere on the sea. Away from
the active ruling labels we needn't have the right geometric identities:
instead clip the velocity in the ODE to preserve coefficient bounds.

Two distinct costs in the ODE. At small radius, losses like `C/r` result
in growth harmless in price (inner edge has exact price zero). Near the
wall, the cost `C'/z` must have an explicit constant since z can be as
small as a power of the large parameter. We get both from low geometry
and the exact scaling which absorbs divergence.

Provider for `CarrierTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Mono.Carrier

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section

open ZoomCalc Waves AxK Porch Set Cal EE.Spot
open scoped Matrix FastAdd FastOrder

variable [Zoom]

/-! ## Radial bounds -/

def w (x : X) : X := -dr x

section
variable [AxK.Theory] {x : X}

lemma dr_sq (h : 0 < srad x) (i : Fin 4) : dr x i ^ 2 ≤ 1 := by
  rw [← dr_dot_self h, sq]
  exact Finset.single_le_sum (f := fun j => dr x j * dr x j)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)

variable [ArcTheory]

lemma trace_bound (h : 0 < srad x) (hr : HolAt srad x) :
    |(Jac w x).trace| ≤ 100/srad x := by
  have b (i : Fin 4) : |Jac w x i i| ≤ 1/srad x := by
    change |difZ (fun y => -(dr y i)) x (Pi.single i 1)| ≤ _
    by_cases hi : i = 0
    · subst i
      change |difZ (fun _ => -(0:K)) x _| ≤ _
      simpa using (show (0:K) ≤ 1/srad x by positivity)
    have d (y : X) : dr y i = (srad y)⁻¹ * y i := by
      fin_cases i <;> first | rfl | exact (hi rfl).elim
    simp only [d]
    have n := h.ne'
    have hx : HolAt (fun y : X => y i) x := .apply .id i
    rw [((hr.inv n).mul hx).difZ_neg, abs_neg, (hr.inv n).difZ_mul hx, hr.difZ_inv n,
      HolAt.id.difZ_apply, difZ_id, Pi.single_eq_same, difZ_srad h, dotProduct_single]
    rw [le_div_iff₀ h, ← abs_of_pos h, ← abs_mul, abs_of_pos h]
    have e : |1 - dr x i ^ 2| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [dr_sq h i, sq_nonneg (dr x i)]
    convert e using 2
    rw [d]
    field_simp; ring
  change |∑ i, Jac w x i i| ≤ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ => b i).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc]
  gcongr
  norm_num

lemma omega_deriv [ElemTheory] (h : 0 < srad x) (hr : HolAt srad x) (i : Fin 4) :
    |ds omega x i| ≤ 1 := by
  change |difZ (fun y => K.cos (srad y)) x (Pi.single i 1)| ≤ _
  rw [(hr.hasDifZ _).cos.difZ, difZ_srad h, dotProduct_single, mul_one, abs_mul, abs_neg]
  refine (mul_le_of_le_one_left (abs_nonneg _) (K.abs_sin_le_one _)).trans ?_
  exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs, one_pow]; exact dr_sq h i)

end

lemma jac_apply [ArcTheory] {f : X → X} {x : X} (h : HolAt f x) (v : X) :
    Jac f x *ᵥ v = difZ f x v := by
  funext i
  change ∑ j, difZ (fun y => f y i) x (Pi.single j 1) * v j = _
  rw [← h.difZ_apply]
  conv_rhs => rw [← expandKV v]
  simp_rw [(h.apply i).difZ_dir_sum, (h.apply i).difZ_dir_smul, smul_eq_mul]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm ..)

/-! ## Regularity helpers -/

lemma two : ExactPrice 0 (2:K) := by
  simpa only [map_ofNat] using ExactPrice.real (by norm_num : (2:ℝ) ≠ 0)

lemma coin (i : Fin 4) : Price 0 (Pi.single i 1 : X) := by
  refine price_pi_iff.mpr fun j => ?_
  rw [Pi.single_apply]
  split
  · exact .one
  · exact .zero

section

variable {N : Mesh X} {x : X}

lemma hol_map (c : N.Cozy) {f} (h : N.pad.Map N.pad f) (hx : x ∈ N.s) :
    HolAt f x :=
  ⟨_,fun _ a k => (h.path (c.path hx a (k.mono_right (c.disc hx)))).plot.1⟩

lemma fringe_spin [ArcTheory] (c : N.Cozy) {g : X → RM} {p : ℝ}
    (hg : Fringe N.pad p g) (hi : Fringe N.pad 0 (fun x => (g x)⁻¹))
    {v : X → X} (hv : Fringe N.pad 0 v) :
    Fringe N.pad (p-N.cost) (fun x => spin g x (v x)) := by
  have d i j k : Fringe N.pad (p-N.cost) (fun x => dm g x i j k) :=
    (hg.entry j k).diff c (coin i)
  have hp : Price 0 (EE.half : K) := by
    rw [EE.half, map_inv₀, map_ofNat]
    simpa using two.low.inv
  refine .matrix fun j i => ?_
  rw [show p-N.cost = 0 + (0 + (0 + (p-N.cost))) by simp]
  exact .sum (s := Finset.univ) fun k _ => (hv.apply k).mul ((Fringe.const hp).mul (.sum (s := Finset.univ) fun a _ =>
    (hi.entry i a).mul (((d k j a).add (d j k a)).sub (d a k j))))

end

lemma fringe_ballast [ArcTheory] [ElemTheory] {P : Pad X} {q : X → X} {E : X → K} {p : ℝ}
    (he : Fringe P 0 E) (ke : P.Locked p E)
    (hd : Fringe P 0 (fun x => (Jac q x).det))
    (kd : ∀ x ∈ P.s, ExactPrice 0 (Jac q x).det) :
    Fringe P (-p/2) (ballast q E) ∧ P.Locked 0 (ballast q E) := by
  let a x := ((Jac q x).det / E x)^2
  have h := (hd.div_locked he ke).pow 2
  have k : P.Locked 0 a := by
    intro γ hg
    obtain ⟨r,_,hr⟩ := ke hg
    have h0 := (he.price (hg.maps zero_mem_delta)).le (hr _ zero_mem_delta).low
    exact ⟨(2:ℕ)*(0-r),by push_cast; linarith,
      fun _ ht => ((kd _ (hg.maps ht)).div (hr _ ht)).pow _⟩
  have sq {b : X → K} (i : P.Locked 0 b) (hb : ∀ x, 0 ≤ b x) :
      P.Locked 0 (fun x => K.sqrt (b x)) := by
    intro γ hg
    obtain ⟨r,l,hr⟩ := i hg
    exact ⟨_, div_nonpos_of_nonpos_of_nonneg l (by norm_num),
      fun _ ht => (hr _ ht).sqrt (hb _)⟩
  have k' := sq k (fun _ => sq_nonneg _)
  exact ⟨((h.sqrt_locked k).sqrt_locked k').mono (by push_cast; linarith),
    sq k' (fun _ => K.sqrt_nonneg _)⟩

/-! ## Low geometry -/

structure Station extends Exterior where
  t : Tilt
  s : Bool
  ready : toExterior.Ready

def anchor : K := 1/8 * wallUnit

lemma anchor_pos : 0 < anchor := mul_pos (by norm_num) wallUnit_pos

lemma anchor_price : Low wallFee anchor := by
  have e : ExactPrice 0 (1/8:K) := by
    simpa only [map_div₀, map_one, map_ofNat] using ExactPrice.real (by norm_num : (1/8:ℝ) ≠ 0)
  rw [← zero_add wallFee]
  exact (e.mul wallUnit_exact).low

namespace Station

variable (S : Station)

abbrev p := S.f.pen S.t
abbrev P := S.p.P S.s
abbrev Q := S.p.Q S.s
abbrev θ := S.p.dq S.s

lemma wide : S.e ∈ Icc (-1) 1 :=
  ⟨(show (-1:K) ≤ 0 by norm_num).trans (S.ready.ground.mem.1.trans S.ready.mem.1), S.ready.mem.2⟩

lemma rate : S.r ∈ Icc (σG/2) wallFee :=
  ⟨le_trans (by norm_num) S.ready.rate.1, S.ready.rate.2.trans (by unfold wallFee; norm_num)⟩

variable [PorchTheory] {x : X}

lemma day : Daylight S.b S.g S.f S.e₀ PorchTheory.constant :=
  S.ready.ground.report

lemma brine : Brine S.b S.g S.f S.r S.e := S.day.sea S.rate S.ready.mem

lemma tex : Texture S.g S.p S.s S.sea := S.brine.texture _ _

lemma chart : Chart S.b S.p S.s S.e₀ := S.day.chart _ _

variable [SpoolTheory]

omit [PorchTheory] in
lemma belt : G.Belt S.r wallFee S.sea.s :=
  belt_sea S.ready.ground.ticks S.ready.ground.frugal
    ⟨le_trans (by norm_num) S.rate.1,S.rate.2⟩ S.wide

omit [PorchTheory] in
lemma cozy : S.sea.Cozy := S.belt.cozy

omit [PorchTheory] in
lemma dom (hx : x ∈ S.sea.s) : x ∈ S.b.Dom S.e₀ :=
  ice_disc_dom S.ready.ground.ticks S.ready.ground.frugal S.wide
    (sea_subset_ice hx) S.ready.ground.mem.2 (mem_disc.mpr (by rw [sub_self]; exact .zero))

lemma chart_x (hx : x ∈ S.sea.s) :
    S.Q x ∈ S.sea.s ∧ z (S.Q x) = z x ∧ S.P (S.Q x) = x ∧ HolAt S.Q x :=
  ⟨S.tex.Q.maps hx, by unfold z; rw [S.chart.Q_rad _ (S.dom hx)],
    S.chart.PQ _ (S.dom hx), hol_map S.cozy S.tex.Q hx⟩

lemma chart_label (hx : x ∈ S.sea.s) :
    S.P x ∈ S.sea.s ∧ z (S.P x) = z x ∧ S.Q (S.P x) = x ∧ HolAt S.P x :=
  ⟨S.tex.P.maps hx, by unfold z; rw [S.chart.P_rad _ (S.dom hx)],
    S.chart.QP _ (S.dom hx), hol_map S.cozy S.tex.P hx⟩

lemma det (hx : x ∈ S.sea.s) : ExactPrice 0 (Jac S.Q x).det := by
  have h := congrArg Matrix.det (S.chart.jacL _ (S.dom hx))
  rw [Matrix.det_mul, Matrix.det_one] at h
  refine ⟨(S.tex.dQ.det.price hx).mono (by simp), fun hz => (ExactPrice.one (A:=K)).low ?_⟩
  rw [← h]
  exact ((S.tex.dP.det.price (S.chart_x hx).1).mul_high hz).mono (by simp)

/-! ## Paths -/

abbrev U := z '' S.sea.s

omit [PorchTheory] in
lemma base : anchor ∈ S.U := anchor_sea ⟨le_rfl,by norm_num⟩

omit [PorchTheory] in
lemma bigger {u} (hu : u ∈ S.U) : ∃ d ∈ S.U, u < d := by
  obtain ⟨x,hx,rfl⟩ := hu
  exact ⟨_, S.belt.disc_image hx (mem_disc.mpr (by
      rw [add_sub_cancel_left]; exact (Price.mon 1).high (by norm_num [wallFee]))),
    lt_add_of_pos_right _ (mon_pos _)⟩

def path (x : X) (u : K) := S.P (setZ u (S.Q x))

variable {u : K}

lemma at_u (hx : x ∈ S.sea.s) (hu : u ∈ S.U) :
    S.path x u ∈ S.sea.s ∧ z (S.path x u) = u ∧ S.Q (S.path x u) = setZ u (S.Q x) := by
  have h := (S.chart_x hx).1
  obtain ⟨a,b,c,_⟩ := S.chart_label (S.belt.setZ_mem h hu)
  exact ⟨a, b.trans (S.belt.z_set h hu), c⟩

lemma q_at (hx : x ∈ S.sea.s) (hu : u ∈ S.U) :
    S.Q (S.path x u) 0 = S.Q x 0 := by
  rw [(S.at_u hx hu).2.2]
  simp only [setZ, Pi.add_apply, Pi.smul_apply, show dr (S.Q x) 0 = 0 from rfl, smul_zero, add_zero]

lemma path_lift : LiftsOn (Function.uncurry S.path) (S.sea.s ×ˢ S.U) := by
  let q (p : X × K) := S.Q p.1
  have hq : MapsTo q (S.sea.s ×ˢ S.U) S.sea.s := fun _ h => S.tex.Q.maps h.1
  have lq : LiftsOn q (S.sea.s ×ˢ S.U) :=
    S.tex.Q.lift.comp (.fst .id) fun _ h => h.1
  have l : LiftsOn (fun p => setZ p.2 (q p)) (S.sea.s ×ˢ S.U) :=
    lq.add (((S.belt.fringe_z.lift.comp lq hq).sub (.snd .id)).smul
      (S.belt.fringe_dr.lift.comp lq hq))
  exact S.tex.P.lift.comp l fun _ h => S.belt.setZ_mem (hq h) h.2

lemma path_sweep (hu : u ∈ Icc 0 1) :
    S.sea.pad.Map S.sea.pad (fun x => S.path x (anchor + u*(z x-anchor))) :=
  (S.tex.P.comp ((S.belt.map_sweep S.base).comp (S.tex.Q.pair (.const hu)))).congr fun _ hx =>
    by simp only [sweep, mixZ, (S.chart_x hx).2.1, path]

def wind (x : X) : X :=
  Jac S.P (S.Q x) *ᵥ w (S.Q x)

lemma path_deriv [ArcTheory] (hx : x ∈ S.sea.s) (hu : u ∈ S.U) :
    HolAt (S.path x) u ∧ difZ (S.path x) u 1 = S.wind (S.path x u) := by
  have h := (S.chart_x hx).1
  have hr := (S.chart_label (S.belt.setZ_mem h hu)).2.2.2
  have a : HolAt (fun t => z (S.Q x) - t) u := .sub (.const _) .id
  have b : HolAt (fun t => setZ t (S.Q x)) u := .add (.const _) (a.smul (.const _))
  have d : difZ (fun t => setZ t (S.Q x)) u 1 = w (setZ u (S.Q x)) := by
    rw [w, S.belt.dr_set h hu]
    unfold setZ
    rw [(HolAt.const _).difZ_add (a.smul (.const _)), a.difZ_smul (.const _),
        (HolAt.const _).difZ_sub .id]
    simp
  refine ⟨hr.comp (x:=u) (f:=fun t => setZ t (S.Q x)) (g:=S.P) b, ?_⟩
  rw [wind, (S.at_u hx hu).2.2, jac_apply hr]
  exact (hr.difZ_comp (x:=u) b 1).trans (by rw [d])

/-! ## The active ruling window -/

def ok : Set X := {x | ∃ j, IntK j ∧ |S.Q x 0 - S.b.center j| < S.b.pitch}

omit [PorchTheory] [SpoolTheory] in
lemma close (ho : x ∈ S.ok) : S.b.Close S.e₀ (S.Q x 0) := by
  obtain ⟨j,hj,h⟩ := ho
  exact ⟨j,hj,h.le.trans (le_mul_of_one_le_left S.ready.ground.ticks.pitch_pos.le
    (by linarith [S.ready.ground.mem.2]))⟩

lemma path_ok (hx : x ∈ S.sea.s) (hu : u ∈ S.U) (ho : x ∈ S.ok) :
    S.path x u ∈ S.ok :=
  let ⟨j,hj,h⟩ := ho
  ⟨j,hj, by rwa [S.q_at hx hu]⟩

lemma hood (hx : x ∈ S.sea.s) (ho : x ∈ S.ok) :
    ∃ r, disc r x ⊆ S.sea.hood x ∩ S.ok := by
  obtain ⟨j,hj,h⟩ := ho
  obtain ⟨p,hp⟩ := exists_mon_lt (sub_pos.mpr h)
  refine ⟨max S.sea.cost (max (σG/2) p), fun y hy =>
    ⟨S.cozy.disc hx ((mem_disc.mp hy).mono (le_max_left ..)), j,hj,?_⟩⟩
  have k := S.chart.discQ x ((le_max_left ..).trans (le_max_right ..)) hy
  have l : |S.Q y 0 - S.Q x 0| < mon p :=
    ((mem_disc.mp k).mono ((le_max_right ..).trans (le_max_right ..))).apply 0 |>.abs_lt_mon
  exact (abs_sub_le _ (S.Q x 0) _).trans_lt (lt_sub_iff_add_lt.mp (l.trans hp))

open Filter

lemma near (hx : x ∈ S.sea.s) (ho : x ∈ S.ok) :
    ∀ᶠ y in nhdsZ x, y ∈ S.sea.s ∧ y ∈ S.ok := by
  obtain ⟨_,h⟩ := S.hood hx ho
  exact eventually_of_mem (disc_mem_nhdsZ _) fun _ hy => ⟨S.cozy.sub hx (h hy).1,(h hy).2⟩

lemma speed (hx : x ∈ S.sea.s) (ho : x ∈ S.ok) :
    ExactPrice 0 (S.p.speed S.g S.s x) :=
  (S.day.ray (t:=S.t) (i:=S.s) (S.dom hx) (S.close ho)).speed

/-! ## Smoothly clipped velocity -/

def clip (a : K) := K.smoothTransition (1000 - a^2) * a
def v (x : X) : X := fun i => clip (S.wind x i)

omit [PorchTheory] [SpoolTheory] in
lemma v_bound (x : X) (i : Fin 4) : |S.v x i| ≤ 1000 := by
  let a := S.wind x i
  change |clip a| ≤ _
  rw [clip, abs_mul, abs_of_nonneg (K.smoothTransition.nonneg _)]
  rcases le_total 1000 (a^2) with h|h
  · rw [K.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h), zero_mul]
    norm_num
  · refine (mul_le_of_le_one_left (abs_nonneg _) (K.smoothTransition.le_one _)).trans ?_
    exact (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp (by rw [sq_abs]; linarith)

omit [PorchTheory] in
lemma w_fringe : Fringe S.sea.pad 0 w := S.belt.fringe_dr.neg

variable [ArcTheory]

lemma active (hx : x ∈ S.sea.s) (ho : x ∈ S.ok) :
    S.v x = S.wind x ∧ S.v x = -((S.p.speed S.g S.s x)⁻¹ • S.p.ray S.g S.s x) := by
  obtain ⟨h,_,e,_⟩ := S.chart_x hx
  have j := S.day.jacobi S.t S.s (S.dom h) (S.close ho)
  have d : S.wind x = -difZ S.P (S.Q x) (dr (S.Q x)) := by
    rw [wind, w, Matrix.mulVec_neg, jac_apply (S.chart_label h).2.2.2]
  have a : S.v x = S.wind x := by
    funext i
    have b : |S.wind x i| ≤ 10 := by
      rw [d, Pi.neg_apply, abs_neg]; exact j.radial i
    have b' := sq_le_sq.mpr (b.trans (le_abs_self _))
    change clip _ = _
    rw [clip, K.smoothTransition.one_of_one_le (by linarith only [b']), one_mul]
  unfold P p at e
  exact ⟨a,by rw [a,d,j.flow,e]⟩

lemma jac_velocity (hx : x ∈ S.sea.s) (ho : x ∈ S.ok) :
    Jac S.Q x *ᵥ S.v x = w (S.Q x) := by
  rw [(S.active hx ho).1, wind, Matrix.mulVec_mulVec,
    mul_eq_one_comm.mp (S.chart.jacL _ (S.dom hx)), Matrix.one_mulVec]

/-! ## Physical scaling -/

abbrev metric := scale omega S.g
def energy (x : X) := omega x ^ 2 * -(S.p.speed S.g S.s x)

omit [ArcTheory] in
lemma compact (hx : x ∈ S.sea.s) : IsMetricAt S.g x :=
  ⟨niceM_zoom.mpr (S.brine.metric.holAt S.cozy hx), .of_forall S.ready.ground.symm,
    (S.day.metric (S.dom hx)).det.low.ne_zero⟩

lemma prop (hx : x ∈ S.sea.s) (ho : x ∈ S.ok) :
    kappa S.metric S.θ x = S.energy x • S.v x := by
  let := invertibleOfNonzero (pow_ne_zero 2 (inv_ne_zero (omega_pos_sea hx).ne'))
  rw [kappa, metric, scale, Matrix.inv_smul _ _ (isUnit_iff_ne_zero.mpr (S.compact hx).det_ne),
    invOf_eq_inv, inv_pow, inv_inv, Matrix.smul_mulVec,
    (S.active hx ho).2, energy, mul_smul, neg_smul_neg, smul_inv_smul₀ (S.speed hx ho).low.ne_zero]
  rfl

omit [PorchTheory] [SpoolTheory] [ArcTheory] in
lemma metric_eq : S.metric = Porch.physical S.g := by
  funext x
  rw [metric, scale, physical, inv_pow]

variable [ElemTheory]

lemma v_fringe : Fringe S.sea.pad 0 S.v := by
  have a := (((S.tex.dP.mulVec S.w_fringe).mono (by rw [add_zero])).comp S.tex.Q)
  refine .pi fun i => ?_
  have b : Fringe S.sea.pad 0 (fun x => S.wind x i) := a.apply i
  exact ((((Fringe.const (.ofNat _)).sub ((b.pow 2).mono (by rw [mul_zero]))).smoothTransition.mul
    b).mono (by rw [zero_add]))

omit [PorchTheory] in
lemma nice_omega (hx : x ∈ S.sea.s) : nice omega x :=
  nice_zoom.mpr (S.belt.fringe_omega.holAt S.cozy hx)

lemma energy_fringe : Fringe S.sea.pad 0 S.energy :=
  ((S.belt.fringe_omega.pow 2).mul S.tex.speed.neg).mono (by simp)

omit [ElemTheory] [ArcTheory] in
lemma energy_locked : (S.sea.pad.cut S.ok).Locked (2*wallFee) S.energy := by
  have a : S.sea.pad.Locked wallFee omega := locked_omega_sea
  have b : (S.sea.pad.cut S.ok).Locked 0 (fun x => -(S.p.speed S.g S.s x)) :=
    .exactPrice (fun _ hx => (S.speed hx.1 hx.2).neg)
  unfold energy
  simp only [sq]
  exact (((a.mul a).restrict Pad.cut_le).mul b).mono (by linarith)

abbrev factor := ballast S.Q S.energy

lemma factor_fringe :
    Fringe (S.sea.pad.cut S.ok) (-fee) S.factor ∧ (S.sea.pad.cut S.ok).Locked 0 S.factor := by
  have h := fringe_ballast (S.energy_fringe.restrict Pad.cut_le) S.energy_locked
    ((S.tex.dQ.det.mono (by simp)).restrict Pad.cut_le) (fun _ hx => S.det hx.1)
  exact ⟨h.1.mono (by norm_num [wallFee,fee]),h.2⟩

lemma factor_hol (hx : x ∈ S.sea.s) (ho : x ∈ S.ok) : HolAt S.factor x :=
  let ⟨_,h⟩ := S.hood hx ho
  ⟨_, fun _ a k => S.factor_fringe.1.arc
    ((S.cozy.path hx a (fun _ ht => (h (k ht)).1)).cut (fun _ ht => (h (k ht)).2))⟩

def turn (x : X) := spin S.metric x (S.v x)
def bias := dial S.metric S.Q w S.v

lemma turn_fringe : Fringe S.sea.pad (-2*wallFee-S.sea.cost) S.turn := by
  unfold turn
  rw [S.metric_eq]
  exact fringe_spin S.cozy S.brine.physical_fee S.brine.physical_inv S.v_fringe

lemma bias_fringe : Fringe S.sea.pad (-2*wallFee-S.sea.cost) S.bias := by
  have h : Fringe S.sea.pad (-2*wallFee-S.sea.cost) (Jac w) :=
    .matrix fun i j => ((S.w_fringe.apply i).diff S.cozy (coin j)).mono (by linarith [wallFee_pos])
  exact (((h.trace.comp S.tex.Q).add S.turn_fringe.trace).div (.const two.price)
    (fun _ _ => two.low)).mono (by rw [sub_zero])

variable [Cal.ZoomTheory]

lemma phys (hx : x ∈ S.sea.s) : IsMetricAt S.metric x :=
  (S.compact hx).scale (S.nice_omega hx) (omega_pos_sea hx).ne'

lemma frame (hx : x ∈ S.sea.s) (ho : x ∈ S.ok) :
    Frame S.metric S.θ x (S.v x) S.factor (S.energy x) (S.bias x) :=
  .ruling (S.phys hx) (niceV_zoom.mpr (S.v_fringe.holAt S.cozy hx))
    (nice_zoom.mpr (S.energy_fringe.holAt S.cozy hx))
    (S.energy_locked.ne ⟨hx,ho⟩)
    ((S.near hx ho).mono fun _ h => S.prop h.1 h.2)
    (niceV_zoom.mpr (S.chart_x hx).2.2.2) (S.det hx).low.ne_zero
    (niceV_zoom.mpr (S.w_fringe.holAt S.cozy (S.chart_x hx).1))
    ((S.near hx ho).mono fun _ h => S.jac_velocity h.1 h.2)
    (S.factor_hol hx ho)

variable [AxK.Theory] [EE.Theory]

lemma limit (hx : x ∈ S.sea.s) :
    Limit (S.turn x) (S.bias x) (toll/z x + cap PorchTheory.constant/(srad x)) := by
  have d := S.dom hx
  refine .ruling (S.compact hx) (S.nice_omega hx)
    (sea_pos hx) (omega_lower (sea_pos hx).le)
    (omega_deriv (S.belt.pos hx) (S.belt.fringe_srad.holAt S.cozy hx))
    (S.day.metric d).bound (S.day.metric d).inv_bound ?_ (S.v_bound x) ?_
  · intro i j k
    rw [le_div_iff₀ (S.belt.pos hx), mul_comm,
        ← abs_of_pos (S.belt.pos hx), ← abs_mul]
    exact S.day.christ d i j k
  · have h := (S.chart_x hx).1
    have l := trace_bound (S.belt.pos h) (S.belt.fringe_srad.holAt S.cozy h)
    rwa [S.chart.Q_rad _ d] at l

/-! ## Rigging -/

def rig : Rig S.sea S.metric S.θ where
  cozy := S.cozy
  a := Carrier.anchor
  c := K.pi/2
  z := z
  U := S.U
  ray := S.path
  ok := S.ok
  v := S.v
  height := S.belt.fringe_z
  maps := mapsTo_image _ _
  anchor := S.base
  closed h := Icc_subset_uIcc.trans (S.belt.seg S.base h)
  bigger := S.bigger
  self hx := by
    obtain ⟨_,d,e,_⟩ := S.chart_x hx
    rw [path, ← d, setZ_self,e]
  ray_mem hx hu := (S.at_u hx hu).1
  ray_z hx hu := (S.at_u hx hu).2.1
  ray_ok := S.path_ok
  concat hx hu _ := by
    rw [path, (S.at_u hx hu).2.2, S.belt.setZ_set (S.chart_x hx).1 hu]
    rfl
  lift := S.path_lift
  hol hx hu := (S.path_deriv hx hu).1
  ruling hx ho hu :=
    (S.path_deriv hx hu).2.trans (S.active (S.at_u hx hu).1 (S.path_ok hx hu ho)).1.symm
  sweep := S.path_sweep
  apos := anchor_pos
  upper := S.belt.lt
  price_c := (Price.pi_const.div two.low).mono (by simp)
  low hu := by
    obtain ⟨x,hx,rfl⟩ := hu
    rw [z, sub_sub_cancel]
    exact S.belt.exact_srad hx
  uniform h :=
    let ⟨_,_,k⟩ := locked_z_sea h
    ⟨_,k⟩
  m := toll
  n := cap PorchTheory.constant
  loss := ⟨_,anchor_price,by norm_num [wallFee,toll,fee]⟩
  B := S.turn
  β := S.bias
  liftB := S.turn_fringe.lift
  liftβ := S.bias_fringe.lift
  arcB h := S.turn_fringe.arc (Pad.cut_le h)
  arcβ h := S.bias_fringe.arc (Pad.cut_le h)
  limit hx := by
    convert S.limit hx using 3
    rw [z, sub_sub_cancel]
  S := S.factor
  E := S.energy
  push := S.factor_fringe.1
  unpush := (S.factor_fringe.1.inv_locked S.factor_fringe.2).mono (by norm_num [fee])
  pull := by
    have a := S.factor_fringe
    have b := S.energy_fringe.restrict (Pad.cut_le (T:=S.ok))
    exact ((((Fringe.const two.price).mul b).mul a.1).inv_locked
      (((Pad.Locked.exactPrice fun _ _ => two).mul S.energy_locked).mul a.2)).mono
      (by norm_num [wallFee,fee])
  regular hx :=
    ⟨(S.phys hx).nice, (S.phys hx).isSymm,
      niceV_zoom.mpr (S.tex.dq.holAt S.cozy hx)⟩
  frame hx ho := ⟨S.frame hx ho,rfl⟩

variable {I : Type} {D : Desk I X}

lemma fits (mesh : D.M = S.sea) (lined : D.Lined) (curtain : Curtain D S.toExterior S.t S.s) :
    S.rig.Fits D.P D.W := by
  obtain ⟨a,ha,k⟩ := curtain
  rw [mesh] at k
  refine ⟨by rwa [← mesh], ?_, ?_⟩
  · intro i x hi hx hw
    obtain ⟨L,sub,eq⟩ := k i hi
    obtain ⟨l,g⟩ := (eq x hx).mp hw
    obtain ⟨j,hj,h⟩ := sub _ l
    refine ⟨⟨j,hj,h.trans_lt (by linarith [S.ready.ground.ticks.pitch_pos])⟩, ?_⟩
    have e := not_le.mp (mt mem_foam g)
    exact (mul_le_mul_of_nonneg_right (le_trans (by norm_num) ha.1) wallUnit_pos.le).trans_lt e
  · intro i x u hi hx hg hu hw
    obtain ⟨L,_,eq⟩ := k i hi
    have hu' := S.rig.closed (S.rig.maps hx) hu
    obtain ⟨l,g⟩ := (eq _ (S.rig.ray_mem hx hu')).mp hw
    change S.Q (S.path x u) 0 ∈ L at l
    rw [S.q_at hx hu'] at l
    refine hg ((eq x hx).mpr ⟨l,?_⟩)
    rintro ⟨δ,d,h⟩
    exact g ⟨δ,d,(S.rig.ray_z hx hu').le.trans (hu.2.trans h)⟩

variable [IntegrationTheory] [GenericTheory] [SolveTheory] {J : Type} [Reps I J]

lemma carries (mesh : D.M = S.sea) (lined : D.Lined) (curtain : Curtain D S.toExterior S.t S.s)
    {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [Reps A R]
    [AddCommGroup R] [Module ℝ R] [RepsCart A R] (H : Hold A) :
    Carries D (H.tr (Porch.physical S.g) S.θ) := by
  rw [← S.metric_eq]
  have k := S.fits mesh lined curtain
  constructor <;> unfold Desk.Runs <;> rw [mesh]
  · exact fun hf => ⟨_, k.solve H hf⟩
  · exact fun hh eq _ hi _ hx => k.kernel H hh hi (eq _ hi) hx

end Station

omit [Zoom] in
public theorem provider
    [PorchTheory] [SpoolTheory] [AxK.Theory] [EE.Theory] [Cal.ZoomTheory] [ArcTheory]
    [ElemTheory] [IntegrationTheory] [GenericTheory] [SolveTheory] :
    CarrierTheory where
  transports ready mesh lined curtain := by
    rename_i t s
    let S : Station := ⟨_,t,s,ready⟩
    have v := S.carries mesh lined curtain holdV
    have m := S.carries mesh lined curtain holdM
    rw [holdV_tr] at v
    rw [holdM_tr] at m
    have g : Tint.wash (Porch.physical S.g) = S.toExterior.physical :=
      funext fun x => washM (Porch.physical S.g x)
    have w : Tint.wash S.θ = colorV S.θ := funext fun x => washV (S.θ x)
    rw [g, w] at v m
    exact ⟨v,m⟩

end

public section

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Mono.Carrier.provider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Mono.Carrier
