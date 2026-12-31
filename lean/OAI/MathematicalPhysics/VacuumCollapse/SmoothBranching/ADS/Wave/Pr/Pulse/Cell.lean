module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Pulse.Plane

/-!
# The tip regime

Local comparison with the flat packet, through the slightly enlarged
region needed with damping.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Pulse

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Internal lemmas in the provider use a common ambient API context.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

open Mist
open Filter WAction
open ZoomCalc Ext Pack KSpin Screen Cal WCart
open scoped ComplexConjugate Matrix FastAdd ZFast
open Collar (put tail V4 M4 z)
open FG (Disk)

variable [GenericTheory] [IntegrationTheory] [ArcTheory] [ElemTheory]
  [Hyp.API] [Hyp.ZoomAPI]
  [Collar.Theory] [KmanTheory] [KBridgeTheory] [ZoomTheory] [Zoom]

variable [FluxTheory] [TT.KTheory] [Diamond.ZoomAPI] [InstallTheory] [WallMotionTheory]
  [DiracTheory] [WAction.Theory] [Ward.KStripTheory]
variable [EE.Theory] [Ward.CurlbackTheory] [FG.Theory]
variable [TubeTheory] [LinChangeTheory] [KPolarAPI] [PlumeTheory]

namespace Port
variable (P : Port)

def hub := put P.q (0 : KV 3)

theorem hub_z : z P.hub = 1 := by
  rw [z,show tail P.hub = 0 from rfl,Collar.factor]
  norm_num

def cell : Scope P where
  y := P.hub
  l := P.u
  m := (K.sqrt P.u)⁻¹
  δ := 0.2 * P.U
  width := -0.01 * P.U
  Z := 0
  lne := P.u_pos.ne'
  mne := inv_ne_zero (K.sqrt_pos.mpr P.u_pos).ne'
  gain := by linarith [P.ample]
  depth := by linarith [P.ample]
  z_pos := by rw [hub_z]; norm_num
  boundary := by rw [hub_z]; zprice []
  tiny := by zprice [P.scale,P.pos,P.gap]
  small := P.scale.price

theorem cell_z : z P.cell.y = 1 := P.hub_z

theorem cell_frame : P.cell.A = cellFrame := by
  have e : Hyp.coframe (slide P.q) * cellFrame = 1 := by
    simp [coframe_slide,cellFrame,Collar.border_mul,smul_smul,Collar.border_one]
  exact left_inv_eq_right_inv (Hyp.frame_co (slide P.q)) e

theorem cell_point (X) : P.cell.point X = cellPt P.q P.u X := by
  rw [Scope.point,cell_frame]; rfl

theorem cell_pt (T v) :
    P.cell.point (put T v) = put (P.q+P.u*T) ((P.u/2) • v) :=
  (P.cell_point _).trans (Mist.cell_pt ..)

theorem cell_wave (X) : P.cell.wave X = cellMetric P.h P.q P.u X := by
  rw [Scope.wave,Pi.smul_apply,Scope.read,Scope.B,cell_frame,cell_point,
    show P.cell.m = (K.sqrt P.u)⁻¹ from rfl,inv_inv]
  rfl

theorem cell_factor : P.cell.factor = P.u^3 := by
  rw [Scope.factor,cell_z,mul_one]
  change (P.u / (K.sqrt P.u)⁻¹)^2 = _
  rw [div_inv_eq_mul,mul_pow,K.sq_sqrt P.u_pos.le]
  ring

theorem cell_unit (i : Sensor) : P.cell.unit i.order = P.u^2 * i.zoom P.u := by
  rw [Scope.unit,cell_factor,show P.cell.l = P.u from rfl,cell_z,Sensor.zoom]; ring

theorem cell_cast : P.cell.Cast (waveFlat P.x) := by
  have diff {X} (h : X ∈ P.cell.set) :
      Price (0.25*P.U) (P.cell.wave X - waveFlat P.x X) := by
    rw [cell_wave]; exact P.plume.inner h
  obtain ⟨r,b⟩ := PlumeTheory.flat P.good
  refine ⟨P.cell.wave_reg, (r.weaken P.rate).mono (Set.subset_univ _),
    fun {X} h => ?_, fun h => ?_⟩
  · zprice [diff h,b X,P.rate,P.credit,P.ample]
  · rw [show P.cell.δ = 0.2*P.U from rfl]
    zprice [diff h,P.credit,P.ample]

abbrev time (T : K) := P.q + P.u*T

theorem tune {T} (h : Price (-P.p) T) : P.cell.Tuned (P.time T) 1 := by
  have w := P.cell.frozen (P.time T)
  refine ⟨w.actual,.const _,fun hx => w.bound hx, fun {X} hx => ?_⟩
  rw [← sub_add_sub_cancel _ (token (P.time T) P.cell.y) _]
  refine (w.diff hx).add ?_
  rw [token,← KC.phase_zero]
  apply Price.phase_sub
  rw [show P.cell.y 0 = P.q from rfl, time, sub_add_cancel_left,
    show P.cell.δ = 0.2*P.U from rfl]
  zprice [h,P.scale,P.gap,P.pos]

abbrev model := flatLoad (flatSource P.x)

theorem focus_sim (i : Sensor) {T} (h : Price (-P.p) T) :
    P.cell.Sim 8
      (fun X => P.u^2 * i.focus P.u P.color (P.time T) (P.cell.point X))
      (fun X => i.view (P.model X)) := by
  refine (((Scope.grab_read P.cell_cast (P.tune h) i).sim.re).mono
    (show 4+i.order ≤ 8 by have := i.budget; omega)).congr (fun X _ => ?_) (fun X hx => ?_)
  · simp [Scope.scale,P.cell_unit,Sensor.focus,Sensor.body,mul_assoc]
  · exact quiver_view
      (fun _ _ => ((Scope.stamp_sim P.cell_cast).entry _ _).hol' hx) i

theorem load_reg (i : Sensor) : P.cell.Reg (fun X => i.view (P.model X)) :=
  (P.focus_sim i (T := 0) Price.zero).model

theorem source_reg : P.cell.Reg (flatSource P.x) := (Scope.stamp_sim P.cell_cast).model

theorem cell_read (H : Disk K K) (x : V4 K) (i : Fin 3) :
    (cellFrameᵀ * EE.rev (kBg x) (kBg x)⁻¹ (H x) * cellFrame) 0 i.succ =
      H x 0 i.succ / 2 := by
  have g : kBg x 0 i.succ = 0 := by rfl
  rw [Matrix.mul_apply,Fin.sum_univ_succ]
  simp [cellFrame,Collar.border,Collar.block,put,Matrix.one_apply]
  rw [Matrix.mul_apply,Fin.sum_univ_succ]
  simp [EE.rev,g,div_eq_mul_inv]

theorem mixed_sim (i : Fin 3) :
    P.cell.Sim 4
      (fun X =>
        let y := P.cell.point X
        z y ^ 3 * (P.u^3 * (P.H y 0 i.succ / 2)))
      (fun X => flatSource P.x X 0 i.succ) := by
  have zc := P.cell.conf_sim
  have g := Scope.stamp_sim P.cell_cast
  have c := P.cell.comat_sim
  refine (((zc.smul zc).smul zc).smul
    (((c.transpose.mm g).mm c).entry 0 i.succ)).congr (fun X _ => ?_) (fun _ _ => ?_)
  · beta_reduce
    rw [Scope.conf,cell_z,cell_factor,Scope.comat,cell_frame,
      Matrix.transpose_mul,mul_smul_comm,smul_mul_assoc,
      ← mul_assoc, mul_assoc _ _ (stamp _ _), mul_assoc cellFrameᵀ, Scope.unstamp]
    simp only [Matrix.smul_apply,smul_eq_mul,cell_read,inv_one,one_mul]
    ring
  · simp; rfl

end Port

/-! ## Polar geometry -/

variable {r : K} {q : ℝ}

theorem tip_wall (t) (h : r ∈ latitudes) (n) : z (polarTip t r n) = K.cos r := by
  rw [← cos_angle, tip_angle h]

theorem lat_abs (h : r ∈ latitudes) : |r| ≤ K.pi/2 := (abs_of_nonneg h.1).symm ▸ h.2

theorem sin_p (p : Price q r) : Price q (K.sin r) := by
  rw [← sub_zero r] at p
  simpa using p.sin_sub

theorem arc_price (h : r ∈ latitudes) : Price q (radius r) ↔ Price q r := by
  unfold radius
  constructor
  · intro p
    apply Price.of_sin (lat_abs h)
    zprice [den_price h,p]
  · intro p
    zprice [den_price h,sin_p p]

theorem tip_range (t) (h : r ∈ latitudes) (n) : range (polarTip t r n) = radius r := by
  rw [polar_point]
  change krad (radius r • n.val) = _
  rw [krad_smul,krad_eq_one.mpr n.property,mul_one,abs_of_nonneg (region h).1]

theorem short_sin (p : Price q r) (pos : 0 < q) :
    Price (2*q) (K.sin r - r) := by
  have d : Price q (r - 0) := by simpa
  have a := (hol_sin 0).price_sub_difZ_disc (fun _ _ => .sin _) ⟨_,pos,d⟩ d
  rw [(hasDifZ_sin _ _).difZ] at a
  simpa using a

theorem short_arc (p : Price q r) (pos : 0 < q) (h : r ∈ latitudes) :
    Price (2*q) (2 * radius r - r) := by
  have e := (den_price h).low.ne_zero
  have c : Price q (K.cos r - 1) := by rw [← K.cos_zero]; exact Price.cos_sub (by simpa)
  rw [radius, show 2 * (K.sin r / (1 + K.cos r)) - r =
      (1 + K.cos r)⁻¹ * (2 * (K.sin r - r) - (K.cos r - 1) * r) by field_simp; ring]
  zprice [short_sin p pos,p,c,den_price h]

theorem Port.post (P : Port) {y} (m : y ∈ kTube) : ∃ E Z, Post P E Z y := by
  obtain ⟨_,_,r,_⟩ := Depth.exists_add (krad_nonneg (tail y)) P.scale P.u_pos
  obtain ⟨_,_,z,_⟩ := Depth.exists_add ((kTube_iff _).mp m) P.scale P.u_pos
  exact ⟨_,_,m,r,z⟩

variable {P : Port} {E Z : ℝ}

theorem Post.disk_price {y} (h : Post P E Z y) : Price E (range y) :=
  (Post.add_info (krad_nonneg _) h.rad).2

theorem Post.lat_price {t n} (p : Post P E Z (polarTip t r n))
    (h : r ∈ latitudes) : Price E r :=
  (arc_price h).mp (tip_range t h n ▸ p.disk_price)

/-! ## Damping factors -/

namespace Port

variable (P : Port)

def damp (r : K) := K.exp (-little P.U * r)
def thick (r : K) := (1 + little P.U * r) * P.damp r
def cut := P.u * Rmax P.U

theorem tiny : ExactPrice (0.0001*P.U) (little P.U) := .mon _
theorem big : ExactPrice (-0.0002*P.U) (Rmax P.U) := .mon _
theorem long : ExactPrice (-0.0004*P.U) (Tmax P.U) := .mon _
theorem tiny_pos : 0 < little P.U := mon_pos _
theorem big_pos : 0 < Rmax P.U := mon_pos _
theorem long_pos : 0 < Tmax P.U := mon_pos _
theorem cut_pos : 0 < P.cut := mul_pos P.u_pos P.big_pos

theorem expo (n : 0 ≤ r) : -little P.U * r ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr P.tiny_pos.le) n

theorem damp_pos (n : 0 ≤ r) : 0 ≤ P.damp r := K.exp_nonneg (.of_nonpos (P.expo n))

theorem damp_le (n : 0 ≤ r) : P.damp r ≤ 1 := by
  simpa [damp] using K.exp_le_exp ExpOK.zero (P.expo n)

theorem damp_price (n : 0 ≤ r) : Price 0 (P.damp r) :=
  Price.one.of_le (P.damp_pos n) (P.damp_le n)

theorem damp_diff (n : 0 ≤ r) (h : Price q r) : Price (0.0001*P.U + q) (1 - P.damp r) := by
  have e := K.add_one_le_exp (.of_nonpos (P.expo n))
  exact (P.tiny.price.mul h).of_le (sub_nonneg.mpr (P.damp_le n)) (by unfold damp; linarith)

theorem thick_diff (n : 0 ≤ r) (h : Price q r) : Price (0.0001*P.U + q) (1 - P.thick r) := by
  rw [thick,add_mul,one_mul, ← sub_sub]
  zprice [P.damp_price n,P.damp_diff n h,h,P.tiny]

theorem active (n : 0 ≤ r) (a : P.damp r ≠ 0) : Price 0 (little P.U * r) := by
  have e := K.log_exp (.of_nonpos (P.expo n)) ((P.damp_pos n).lt_of_ne a.symm)
  rw [neg_mul] at e
  rw [← neg_neg (little P.U * r), ← e]
  exact (Price.log _).neg

theorem thick_price (n : 0 ≤ r) : Price 0 (P.thick r) := by
  unfold thick
  by_cases a : P.damp r = 0
  · rw [a,mul_zero]; exact Price.zero
  · zprice [P.active n a,P.damp_price n]

theorem damp_tail (h : Rmax P.U ≤ r) : P.damp r = 0 := by
  by_contra a
  have e := (P.active (P.big_pos.le.trans h) a).of_le (mul_nonneg P.tiny_pos.le P.big_pos.le)
    (mul_le_mul_of_nonneg_left h P.tiny_pos.le)
  zprice [e,P.big,P.tiny,P.ample]

theorem thick_tail (h : Rmax P.U ≤ r) : P.thick r = 0 := by rw [thick,P.damp_tail h,mul_zero]

theorem lifts_damp {A R : Type} [Reps A R] {S : Set A} {f : A → K}
    (l : LiftsOn f S) (n : ∀ a ∈ S, 0 ≤ f a) : LiftsOn (fun a => P.damp (f a)) S :=
  ((LiftsOn.const _).mul l).exp fun _ h => .of_nonpos (P.expo (n _ h))

theorem lifts_thick {A R : Type} [Reps A R] {S : Set A} {f : A → K}
    (l : LiftsOn f S) (n : ∀ a ∈ S, 0 ≤ f a) : LiftsOn (fun a => P.thick (f a)) S :=
  ((LiftsOn.const _).add ((LiftsOn.const _).mul l)).mul (P.lifts_damp l n)

abbrev spool := Set.Icc 0 (Rmax P.U)
abbrev hours := Set.Icc (-Tmax P.U) (Tmax P.U)

theorem spool_price (h : r ∈ P.spool) : Price (-0.0002*P.U) r := P.big.price.of_le h.1 h.2

theorem hours_price (h : r ∈ P.hours) : Price (-0.0004*P.U) r :=
  P.long.price.of_abs_le (by rw [abs_of_pos P.long_pos]; exact abs_le.mpr h)

theorem spool_lat (h : r ∈ P.spool) : P.u*r ∈ latitudes := by
  have d : High 0 (P.u*r) := by zprice [P.scale,P.spool_price h,P.ample]
  refine ⟨mul_nonneg P.u_pos.le h.1,?_⟩
  have e := d.abs_lt (show Low 0 (K.pi/2) by zprice [])
  rw [abs_of_pos (by linarith [K.pi_pos]) (a := K.pi/2)] at e
  exact (le_abs_self _).trans e.le

theorem cut_lat : P.cut ∈ latitudes := P.spool_lat ⟨P.big_pos.le,le_rfl⟩

end Port

/-! ## Damped radial reduction

Cut the radial integration at $a R_{\max}$, with $a$ either $u$
or $u/2$, then dilate.
-/

namespace Radial

variable {A V : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A V] [AddCommGroup V] [Module ℝ V] [RepsCart A V]

def sum (b : K) (f : K → KS2 → A) :=
  ∫ᶻ r in 0..b, integralZ kProb2 (f r)

def Good (b : K) (f : K → KS2 → A) :=
  LiftsOn (Function.uncurry f) (stretch 0 b ×ˢ Set.univ)

variable {a b c : K} {f g : K → KS2 → A}

theorem sub (b) (f g : K → KS2 → A) :
    sum b f - sum b g = sum b (fun r n => f r n - g r n) := by
  simp only [sum,integralZ_sub]

theorem trim (l : Good b f) (ca : 0 ≤ a*c) (cb : a*c ≤ b)
    (z : ∀ r ∈ stretch (a*c) b, ∀ n, f r n = 0) :
    sum b f = sum c (fun r n => a • f (a*r) n) := by
  have t := lift_mean l
  unfold sum
  rw [shave_high t ca cb, dilate (mul_zero a).symm rfl ca
    (t.mono (Set.Icc_subset_Icc le_rfl cb))]
  · simp only [integralZ_smul]
  · intro _ r hr
    rw [integralZ_congr (g := fun _ => 0) (fun n _ => z r hr n),integralZ_zero]

theorem near (l : Good b f) (j : Good (Rmax P.U) g) (ca : 0 < a) (cb : a * Rmax P.U ≤ b)
    {m : K → K} (lm : LiftsOn m (stretch 0 b))
    (tail : ∀ r, a * Rmax P.U ≤ r → m r = 0)
    (diff : ∀ r ∈ stretch 0 b, ∀ n, Price (eGain*P.U) (((r+P.u)*(1-m r)) • f r n))
    (small : ∀ r ∈ P.spool, ∀ n, Price (0.001*P.U) ((a * m (a*r)) • f (a*r) n - g r n)) :
    Price (eGain*P.U) (sum b f - sum (Rmax P.U) g) := by
  let F r n := m r • f r n
  have lF : Good b F := (lm.comp LiftsOn.id.fst (fun _ v => v.1)).smul l
  have u := mul_nonneg ca.le P.big_pos.le
  rw [← sub_add_sub_cancel _ (sum b F) _]
  apply Price.add
  · rw [sub]
    refine log_mean (u.trans cb) (LiftsOn.sub l lF) P.u_pos ?_
    intro r h n
    simpa only [mul_smul,sub_smul,one_smul] using diff r h n
  · rw [trim lF u cb (by intro r h n; simp [F,tail r h.1]),sub]
    have lj : Good (Rmax P.U) (fun r n => a • F (a*r) n) :=
      (LiftsOn.const _).smul (LiftsOn.comp lF
        (.pair ((LiftsOn.const _).mul LiftsOn.id.fst) LiftsOn.id.snd)
        (fun _ h => ⟨⟨mul_nonneg ca.le h.1.1,
          (mul_le_mul_of_nonneg_left h.1.2 ca.le).trans cb⟩,trivial⟩))
    apply (band_mean (p := -0.0002*P.U) (q := 0.001*P.U) P.big_pos.le
      (g := fun r n => a • F (a*r) n - g r n)
      (LiftsOn.sub lj j) (by simpa using P.big.price)
      (fun r h n => by simpa only [mul_smul] using small r h n)).mono
    unfold eGain; linarith [P.ample]

end Radial

/-! ## On the two halves of the cone -/

namespace Port

variable (P) (i : Sensor) (t s : K)

/-- Live cone integrand. -/
def ray (r : K) (n) :=
  K.sin r * i.focus P.u P.color t (path t s r n)

theorem ray_good : Radial.Good wall (P.ray i t s) :=
  LiftsOn.id.fst.sin.mul ((P.focus_reg i t).lifts.comp
    (path_lifts (.const t) LiftsOn.id.fst LiftsOn.id.snd (fun _ h => h.1) s)
    (fun _ h => subset_kThick (path_mem h.1 ..)))

theorem ray_price (hr : r ∈ latitudes) (n : KS2) :
    Price (-P.tax) ((r + P.u) * P.ray i t s r n) := by
  obtain ⟨_,_,h⟩ := P.post (path_mem hr t s n)
  have d := h.lat_price hr
  unfold ray
  zprice [d,h.forecast.focus i t,sin_p d,h.Z_nn,h.E_le,P.scale]

theorem ray_diff (hr : r ∈ latitudes) (n : KS2) :
    Price (eGain*P.U)
      (((r+P.u)*(1-P.damp (r/P.u))) • P.ray i t s r n) := by
  obtain ⟨E,Z,h⟩ := P.post (path_mem hr t s n)
  have d := h.lat_price hr
  have f := h.forecast.focus i t
  have a : 0 ≤ r/P.u := div_nonneg hr.1 P.u_pos.le
  have b : Price 0 (1-P.damp (r/P.u)) := Price.one.sub (P.damp_price a)
  unfold ray eGain
  by_cases e : E ≤ 0.99996*P.U
  · by_cases z : Z ≤ 0.001*P.U
    · zprice [b,d,sin_p d,h.tail_focus e z i t,P.scale,P.tax_le,P.ample,h.Z_nn,h.E_le]
    · zprice [b,d,sin_p d,f,P.scale,P.tax_le,P.ample,h.E_le,z]
  · have w := P.damp_diff a (show Price (E-P.U) (r/P.u) by zprice [d,P.scale])
    zprice [d,sin_p d,f,w,e,P.scale,P.tax_le,P.ample,h.E_le,h.Z_nn]

/-- Rays in the tangent space. -/
def dart (T s r : K) (n : KS2) := put (T + s*r) (r • n.val)

def ray₀ (T s r : K) (n : KS2) :=
  (r * P.damp r) * i.view (P.model (dart T s r n))

variable {P s} {T : K}

theorem dart_mem (hT : Price (-P.p) T) (hs : Price 0 s) (hr : r ∈ P.spool) (n : KS2) :
    dart T s r n ∈ P.cell.set := by
  change Price (-0.01*P.U) (ktx _ _)
  apply Price.ktx <;> zprice [hT,hs,P.spool_price hr,p_sph n,P.pos,P.gap]

theorem ray₀_good (hT : Price (-P.p) T) (hs : Price 0 s) :
    Radial.Good (Rmax P.U) (P.ray₀ i T s) :=
  (LiftsOn.id.fst.mul (P.lifts_damp LiftsOn.id.fst (fun _ h => h.1.1))).mul
    ((P.load_reg i).lifts.comp
      (join_lifts ((LiftsOn.const T).add ((LiftsOn.const s).mul LiftsOn.id.fst))
        (LiftsOn.id.fst.smul LiftsOn.id.snd.ksph_val))
      (fun _ h => subset_kThick (dart_mem hT hs h.1 _)))

theorem cell_perturb {n : ℕ} {f g : V4 K → K} (h : P.cell.Sim n f g)
    {X Y} (hx : X ∈ P.cell.set) (d : Price (0.5*P.U) (Y-X)) :
    Price (0.2*P.U - n*P.fee) (f Y - g X) := by
  have b : P.fee < 0.1*P.U := by unfold fee; linarith [P.gap,P.pos]
  have hy : Y ∈ kBall P.fee X := ⟨_,by linarith [P.ample],d⟩
  rw [← sub_add_sub_cancel _ (f X) _]
  refine Price.add ?_ (h.diff hx)
  exact ((h.actual.hol _ hx).price_sub_disc
    (fun _ e => h.bound (P.cell.dampen hx e)) hy mem_kBall d).mono (by linarith [P.ample])

theorem dart_perturb (hr : r ∈ P.spool) (T s) (n : KS2) :
    ∃ Y, P.cell.point Y = path (P.time T) s (P.u*r) n ∧
      Price (0.5*P.U) (Y - dart T s r n) := by
  let c := 2 * radius (P.u*r) / P.u
  refine ⟨put (T+s*r) (c • n.val), ?_, ?_⟩
  · rw [P.cell_pt,path,polar_point,smul_smul,
      show P.u / 2 * c = radius (P.u*r) by unfold c; field_simp [P.u_pos.ne'],
      show P.q + P.u * (T+s*r) = P.time T + s*(P.u*r) by unfold time; ring]
    rfl
  · change Price _ (ktx _ _ - ktx _ _)
    rw [← ktx_sub,sub_self, ← sub_smul,
      show c-r = (2 * radius (P.u*r) - P.u*r)/P.u by unfold c; field_simp [P.u_pos.ne']]
    have q : Price (0.99*P.U) (P.u*r) := by zprice [P.spool_price hr,P.scale,P.ample]
    apply Price.ktx Price.zero
    zprice [short_arc q (by linarith [P.ample]) (P.spool_lat hr),P.scale,p_sph n,P.ample]

theorem ray_small (hT : Price (-P.p) T) (hs : Price 0 s) (hr : r ∈ P.spool) (n : KS2) :
    Price (0.001*P.U) ((P.u * P.damp r) • P.ray i (P.time T) s (P.u*r) n - P.ray₀ i T s r n) := by
  let v := i.focus P.u P.color (P.time T) (path (P.time T) s (P.u*r) n)
  let w := i.view (P.model (dart T s r n))
  have S := P.focus_sim i hT
  have m := dart_mem hT hs hr n
  have b : Price (-((8:ℕ)*P.fee)) w := S.bound' m
  have e : Price (0.2*P.U - (8:ℕ)*P.fee) (P.u^2 * v - w) := by
    obtain ⟨Y,y,d⟩ := dart_perturb hr T s n
    unfold v; rw [← y]; exact cell_perturb S m d
  have q : Price (0.99*P.U) (P.u*r) := by zprice [P.spool_price hr,P.scale,P.ample]
  have id : P.u * P.damp r * (K.sin (P.u*r)*v) - (r*P.damp r)*w =
      P.damp r * (K.sin (P.u*r) * (P.u^2*v - w) + (K.sin (P.u*r) - P.u*r)*w) / P.u := by
    field_simp [P.u_pos.ne']
    ring
  change Price _ (P.u * P.damp r * (K.sin (P.u*r)*v) - (r*P.damp r)*w)
  rw [id]
  unfold fee at b e
  zprice [short_sin q (by linarith [P.ample]),sin_p q,P.scale,P.damp_price hr.1,b,e,P.pos,P.gap]

theorem half_near (hT : Price (-P.p) T) (hs : Price 0 s) :
    Price (eGain*P.U)
      (halfChord (i.focus P.u P.color (P.time T)) (P.time T) s -
        Radial.sum (Rmax P.U) (P.ray₀ i T s)) := by
  have l : LiftsOn (fun r => P.damp (r/P.u)) latitudes := by
    simp only [div_eq_mul_inv]
    exact P.lifts_damp (LiftsOn.id.mul (.const _))
      (fun _ h => mul_nonneg h.1 (inv_nonneg.mpr P.u_pos.le))
  refine Radial.near (P.ray_good i (P.time T) s) (ray₀_good i hT hs)
    P.u_pos P.cut_lat.2 l ?_ (fun _ h => P.ray_diff i _ _ h) ?_
  · intro r hr; apply P.damp_tail; rwa [le_div_iff₀ P.u_pos, mul_comm]
  · intro r hr n; rw [mul_div_cancel_left₀ _ P.u_pos.ne']; exact ray_small i hT hs hr n

variable (P)

/-- Two half-chords on flat load. -/
theorem view_tide (T) :
    i.view (flatTide P.U P.x T) =
      (Radial.sum (Rmax P.U) (P.ray₀ i T 1) + Radial.sum (Rmax P.U) (P.ray₀ i T (-1))) / 2 := by
  unfold flatTide Radial.sum
  rw [map_integralZ, ← integralZ_add, div_eq_inv_mul, ← integralZ_const_mul]
  refine integralZ_congr fun r _ => ?_
  rw [map_smul, map_integralZ, ← integralZ_smul, ← integralZ_add, ← integralZ_const_mul]
  refine integralZ_congr fun n _ => ?_
  simp only [ray₀,dart,one_mul,neg_mul,← sub_eq_add_neg,damp,model,smul_eq_mul,map_add]
  ring

theorem half_price (s) :
    Price (-P.tax) (halfChord (i.focus P.u P.color t) t s) :=
  log_mean (by unfold wall; linarith [K.pi_pos])
    (P.ray_good i t s) P.u_pos (fun _ h => P.ray_price i _ _ h)

theorem rim_cost : Price P.U (mean fun n => i.zoom P.u * i.rim P.color t n) :=
  mean_price ((LiftsOn.const _).mul (i.rim_lifts P.color_reg P.cost_nonneg t))
    (P.rim_scaled i t)

theorem catch_price : Price (-P.tax) (i.zoom P.u * i.catchTone P.color t) := by
  have b : 0 ≤ P.tax := by unfold tax; linarith [P.pos]
  rw [Sensor.zoom_catch]
  zprice [P.half_price i t 1,P.half_price i t (-1),P.rim_cost i t,b,P.ample]

theorem catch_near (h : Price (-P.p) T) :
    Price (eGain*P.U)
      (i.zoom P.u * i.catchTone P.color (P.time T) - i.view (flatTide P.U P.x T)) := by
  have e : eGain*P.U ≤ P.U := by unfold eGain; linarith [P.ample]
  rw [Sensor.zoom_catch,P.view_tide,← sub_div,add_sub_right_comm,add_sub_add_comm]
  zprice [half_near (s := 1) i h Price.one,half_near (s := -1) i h Price.one.neg,
    P.rim_cost i (P.time T),e]

theorem near (h : Price (-P.p) T) :
    Price (eGain*P.U)
      (shrinkSpectrum P.u (tide P.q P.u P.x (P.time T)) - flatTide P.U P.x T) :=
  Sensor.shrunk_error _ _ P.scale (by unfold eGain; linarith [P.tax_le,P.ample])
    (fun i => P.catch_price i _) (fun i => P.catch_near i h)

end Port

/-! ## Central precession -/

theorem wall_pos : 0 < wall := half_pos K.pi_pos

theorem twice {f : K → KV 3} (l : Lifts f) (h : ∀ t, f (t + K.pi) = f t) :
    integralZ (boxZ (-K.pi) K.pi) f = (2:K) • integralZ (boxZ (-wall) wall) f := by
  have e x := integrate_period l (a := -wall) (b := wall) (by
    rw [show wall - -wall = K.pi by unfold wall; ring]; exact h) x
  have g x : integralZ (boxZ (-wall + x) (wall + x)) f =
      integralZ (boxZ (-wall) wall) f := by
    rw [← boxZ_translate (l.mono (Set.subset_univ _)),e]
  have a := g (-wall)
  have b := g wall
  rw [show -wall + -wall = -K.pi by unfold wall; ring,add_neg_cancel] at a
  rw [neg_add_cancel,show wall + wall = K.pi by unfold wall; ring] at b
  rw [fence (l.mono (Set.subset_univ _)) (neg_nonpos.mpr K.pi_pos.le) K.pi_pos.le,
    a,b,two_smul_K]
where
  two_smul_K (x : KV 3) : (2:K) • x = x+x := by module

def wheel (n : KS2) : KV 3 →ₗ[K] KV 3 where
  toFun v := cross3 n.val v
  map_add' a b := by
    ext i
    fin_cases i <;> simp [cross3] <;> ring
  map_smul' _ _ := cross_smul ..

theorem wheel_price (n : KS2) {x : KV 3} (h : Price q x) : Price q (wheel n x) := by
  intro i
  have v (i j) : Price q (n.val i * x j) := by simpa using ((p_sph n) i).mul (h j)
  fin_cases i <;> simp [wheel,cross3] <;> exact (v ..).sub (v ..)

/-- If the plus-front distance is small, so is the minus-front distance
in absolute coordinates when both times are in the same half-interval. -/
theorem half_close {t χ : K} (a : t ∈ latitudes) (b : χ ∈ latitudes)
    (d : Price q (K.sin (t+χ)) ∨ Price q (K.sin (t-χ))) :
    Price q (t-χ) := by
  rcases d with h|h
  · rcases le_total (t+χ) wall with e|e
    · exact (Price.of_sin (lat_abs ⟨add_nonneg a.1 b.1,e⟩) h).of_abs_le
        ((abs_le.mpr (by constructor <;> linarith [a.1,b.1]) : |t-χ| ≤ t+χ).trans (le_abs_self _))
    · have k : K.pi-(t+χ) ∈ latitudes := by
        unfold wall at e
        exact ⟨by linarith [a.2,b.2],by linarith⟩
      have j := Price.of_sin (lat_abs k) (by rwa [K.sin_pi_sub])
      exact j.of_abs_le ((abs_le.mpr (by constructor <;> linarith [a.2,b.2])).trans
        (le_abs_self (K.pi-(t+χ))))
  · exact Price.of_sin (abs_le.mpr (by constructor <;> linarith [a.1,b.1,a.2,b.2])) h

abbrev window := stretch (-wall) wall

theorem window_abs {t} (h : t ∈ window) : |t| ∈ latitudes := ⟨abs_nonneg _,abs_le.mpr h⟩

theorem window_close {t χ : K} (a : t ∈ window) (b : χ ∈ latitudes)
    (d : Price q (K.sin (t+χ)) ∨ Price q (K.sin (t-χ))) : Price q (|t|-χ) := by
  refine half_close (window_abs a) b ?_
  rcases le_total 0 t with e|e
  · rwa [abs_of_nonneg e]
  rw [abs_of_nonpos e,show -t+χ = -(t-χ) by ring,show -t-χ = -(t+χ) by ring, K.sin_neg,K.sin_neg]
  exact d.elim (fun h => .inr h.neg) (fun h => .inl h.neg)

theorem point_range (hr : r ∈ radiusSet) (t n) : range (point t r n) = r := by
  change krad (r • n.val) = r
  rw [krad_smul,krad_eq_one.mpr n.property,mul_one,abs_of_nonneg hr.1]

theorem lat_of (hr : r ∈ radiusSet) (n : KS2) : ∃ χ ∈ latitudes, radius χ = r := by
  let y := point 0 r n
  have a : angle y ∈ latitudes := by
    refine ⟨KS3.chi_nonneg _, (KS3.z_nonneg_iff _).mp ?_⟩
    change 0 ≤ (KESU.unstereo y).z
    rw [KESU.z_unstereo]
    exact (kTube_iff _).mp (point_mem hr _ _)
  have e : polarTip (lens y).1 (angle y) (bearing y) = y := by
    rw [polarTip,polar_eye,eye,lens,Prod.mk.eta,KESU.stereo_unstereo]
  exact ⟨_,a, (tip_range _ a _).symm.trans
    ((congrArg range e).trans (point_range hr ..))⟩

namespace Port
variable (P)

abbrev vane (r : K) (n : KS2) (t : K) := Pointer.turn P.H (r,n,t)

theorem vane_eq (r n t) :
    P.vane r n t = let y := point t r n
      (z y ^ 3 / (2*K.pi)) • wheel n (tail (P.H y 0)) := rfl

def axle (r : K) (n : KS2) :=
  (2*P.u) • ∫ᶻ t in -wall..wall, P.vane r n t

theorem vane_lifts {A R : Type} [Reps A R] {S : Set A}
    {r t : A → K} {n : A → KS2} (l : LiftsOn r S) (w : LiftsOn n S) (j : LiftsOn t S)
    (m : Set.MapsTo r S radiusSet) :
    LiftsOn (fun a => P.vane (r a) (n a) (t a)) S := by
  have i := l.pair (w.pair j)
  have e : Set.MapsTo (fun a => (r a,n a,t a)) S Pointer.safe :=
    fun _ h => (band zero_le_one).symm.subset (m h)
  exact Pointer.lifts i e (P.plume.source_regular.lifts.comp
    (Pointer.point_lifts.comp i (fun _ _ => trivial))
    (fun _ h => subset_kThick (Pointer.tube (e h))))

theorem vane_at (m : r ∈ radiusSet) (n) : Lifts (P.vane r n) :=
  P.vane_lifts (.const _) (.const _) .id fun _ _ => m

theorem axle_good : Radial.Good 1 P.axle :=
  (LiftsOn.const _).smul
    (LiftsOn.integralZ_finite (P.vane_lifts LiftsOn.id.fst.fst LiftsOn.id.fst.snd LiftsOn.id.snd
      (fun _ h => h.1.1)))

theorem vane_period (m : r ∈ radiusSet) (n t) : P.vane r n (t+K.pi) = P.vane r n t := by
  apply Pointer.turn_shift
  simpa only [mul_one] using! P.plume.period _ (point_mem m t n) 1 .one

theorem axle_sum :
    Radial.sum 1 P.axle = P.u • poleH P.H := by
  rw [poleH, ← integralZ_smul]
  refine integralZ_congr fun r m => ?_
  rw [← integralZ_smul]
  refine integralZ_congr fun n _ => ?_
  rw [band zero_le_one] at m
  change P.axle r n = P.u • ∫ᶻ t in -K.pi..K.pi, P.vane r n t
  rw [twice (P.vane_at m n) (P.vane_period m n),smul_smul,mul_comm,axle]

/-- Width in phase. -/
abbrev pulse := P.U - 10^6*P.p

theorem vane_support (zero : P.q = 0) {χ} (b : χ ∈ latitudes) (e : radius χ = r)
    {n : KS2} {t} (a : t ∈ window) (v : P.vane r n t ≠ 0) :
    Price P.pulse (|t| - χ) := by
  apply window_close a b
  by_contra! h
  have o := P.plume.support (t := t) b n
  rw [zero,sub_zero,polar_point,e] at o
  have w := (o h.1 h.2)
  apply v
  rw [vane_eq]
  have k : P.H (point t r n) = 0 := by
    unfold H; rw [zero]
    obtain ⟨_,w⟩ := w
    exact w mem_disc_self
  dsimp only
  rw [k, show tail ((0 : M4 K) 0) = 0 from rfl, map_zero,smul_zero]

theorem vane_price (m : r ∈ radiusSet) (e : ExactPrice E (r + P.u)) (n t) :
    Price (-P.U - 2*E - P.tax) (P.vane r n t) := by
  obtain ⟨_,Z,p⟩ := P.post (point_mem m t n)
  have h : Post P E Z (point t r n) :=
    ⟨p.tube,by rwa [point_range m], p.edge⟩
  have w := wheel_price n (x := tail (P.H (point t r n) 0))
    (fun i => h.forecast.source.entry 0 i.succ)
  rw [vane_eq]; dsimp only
  zprice [w,h.wall,h.Z_nn]

theorem axle_price (zero : P.q = 0) (m : r ∈ radiusSet)
    (e : ExactPrice E (r + P.u)) (n) :
    Price (P.U - 2*E - 2*P.tax) (P.axle r n) := by
  obtain ⟨χ,b,d⟩ := lat_of m n
  have half {x y : K} (a : x ≤ y) (g : stretch x y ⊆ window) (s : y ≤ 0 ∨ 0 ≤ x) :
      Price (P.pulse + (-P.U - 2*E - P.tax))
        (integralZ (boxZ x y) (P.vane r n)) := by
    apply span_price a ((P.vane_at m n).mono (Set.subset_univ _))
      (fun t _ => P.vane_price m e n t)
    intro i u j v h k
    have w := (P.vane_support zero b d (g u) h).sub (P.vane_support zero b d (g v) k)
    rw [sub_sub_sub_cancel_right] at w
    rcases s with s|s
    · rw [abs_of_nonpos (u.2.trans s),abs_of_nonpos (v.2.trans s),← neg_sub'] at w
      simpa using w.neg
    · rwa [abs_of_nonneg (s.trans u.1),abs_of_nonneg (s.trans v.1)] at w
  have j := neg_nonpos.mpr wall_pos.le
  rw [axle,fence ((P.vane_at m n).mono (Set.subset_univ _)) j wall_pos.le]
  unfold pulse tax at half
  unfold tax
  have b := (half j (Set.Icc_subset_Icc le_rfl wall_pos.le) (.inl le_rfl)).add
    (half wall_pos.le (Set.Icc_subset_Icc j le_rfl) (.inr le_rfl))
  exact ((show Price P.U (2*P.u) by zprice [P.scale]).smul b).mono (by linarith [P.pos])

theorem pole_price (zero : P.q = 0) :
    Price (-P.U - 10^20*P.p) (poleH P.H) := by
  have b : Price (-2*P.tax) (P.u • poleH P.H) := by
    rw [← P.axle_sum]
    apply log_mean zero_le_one P.axle_good P.u_pos
    intro r m n
    obtain ⟨_,q,e,_⟩ := Depth.exists_add m.1 P.scale P.u_pos
    zprice [P.axle_price zero m e n,e,q]
  unfold tax at b
  zprice [b,P.scale,P.pos]

def bevel (r : K) := P.thick (2*r/P.u)

theorem axle_diff (zero : P.q = 0) (m : r ∈ radiusSet) (n) :
    Price (eGain*P.U) (((r+P.u)*(1-P.bevel r)) • P.axle r n) := by
  obtain ⟨E,_,e,d,_⟩ := Depth.exists_add m.1 P.scale P.u_pos
  have k := P.thick_diff (r := 2*r/P.u)
    (div_nonneg (mul_nonneg (by norm_num) m.1) P.u_pos.le)
    (q := E-P.U) (by zprice [P.scale,d])
  unfold bevel eGain
  zprice [k,e,P.axle_price zero m e n,P.tax_le,P.ample]

theorem nib_range (m : r ∈ P.spool) : P.u/2*r ∈ radiusSet := by
  have h : High 0 (P.u/2*r) := by zprice [P.scale,P.spool_price m,P.ample]
  exact ⟨mul_nonneg (half_pos P.u_pos).le m.1, (le_abs_self _).trans
    (by simpa using (h.abs_lt (show Low 0 (1:K) by zprice [])).le)⟩

theorem end_time : P.u*Tmax P.U ∈ latitudes := by
  have h : High 0 (P.u*Tmax P.U) := by zprice [P.scale,P.long,P.ample]
  exact ⟨mul_nonneg P.u_pos.le P.long_pos.le, (le_abs_self _).trans
    (by simpa [abs_of_pos wall_pos] using
      (h.abs_lt (show Low 0 wall by unfold wall; zprice [])).le)⟩

theorem vane_cut (zero : P.q = 0) (m : r ∈ P.spool) (n) {t} (h : t ∈ window)
    (e : P.u*Tmax P.U ≤ |t|) : P.vane (P.u/2*r) n t = 0 := by
  obtain ⟨χ,b,x⟩ := lat_of (P.nib_range m) n
  by_contra k
  have a := P.vane_support zero b x h k
  have p : Price (0.9998*P.U) χ := (arc_price b).mp
    (by rw [x]; zprice [P.scale,P.spool_price m])
  unfold pulse at a
  have v : Price (0.9998*P.U) (|t|) := by zprice [p,a,P.gap,P.pos]
  zprice [v.of_le P.end_time.1 e,P.scale,P.long,P.ample]

theorem vane_dilate (zero : P.q = 0) (m : r ∈ P.spool) (n) :
    P.axle (P.u/2*r) n =
      (2 * P.u^2) • ∫ᶻ T in -Tmax P.U..Tmax P.U, P.vane (P.u/2*r) n (P.u*T) := by
  have l := P.vane_at (P.nib_range m) n
  let c := P.u*Tmax P.U
  have b : c ≤ wall := P.end_time.2
  have a : -wall ≤ -c := neg_le_neg b
  have d := neg_le_self P.end_time.1
  rw [axle,shave_high (l.mono (Set.subset_univ _)) (a.trans d) b,
    shave_low (l.mono (Set.subset_univ _)) a d,
    dilate (mul_neg P.u (Tmax P.U)).symm rfl d (l.mono (Set.subset_univ _)),
    integralZ_smul,smul_smul,mul_assoc,sq]
  · exact fun _ x h => P.vane_cut zero m n ⟨h.1,h.2.trans (d.trans b)⟩
      ((le_neg.mpr h.2).trans (neg_le_abs x))
  · exact fun _ x h => P.vane_cut zero m n ⟨(a.trans d).trans h.1,h.2⟩ (h.1.trans (le_abs_self _))

def vane₀ (r : K) (n : KS2) (T : K) :=
  K.pi⁻¹ • wheel n (tail (flatSource P.x (put T (r • n.val)) 0))

def axle₀ (r : K) (n : KS2) :=
  P.thick r • ∫ᶻ T in -Tmax P.U..Tmax P.U, P.vane₀ r n T

theorem axle₀_sum : Radial.sum (Rmax P.U) P.axle₀ = flatSpin P.U P.x := by
  unfold flatSpin Radial.sum
  refine integralZ_congr fun r _ => ?_
  rw [← integralZ_smul]
  refine integralZ_congr fun n _ => ?_
  rw [axle₀, ← integralZ_smul, ← integralZ_smul]
  refine integralZ_congr fun T _ => ?_
  rw [vane₀,smul_smul,div_eq_mul_inv]; rfl

theorem nib_mem (m : r ∈ P.spool) (n : KS2) {T} (h : T ∈ P.hours) :
    put T (r • n.val) ∈ P.cell.set := by
  change Price (-0.01*P.U) (ktx _ _)
  apply Price.ktx <;> zprice [P.ample,P.spool_price m,p_sph n,P.hours_price h]

theorem vane₀_lifts {A R : Type} [Reps A R] {S : Set A}
    {r T : A → K} {n : A → KS2} (l : LiftsOn r S) (w : LiftsOn n S) (j : LiftsOn T S)
    (m : Set.MapsTo r S P.spool) (h : Set.MapsTo T S P.hours) :
    LiftsOn (fun a => P.vane₀ (r a) (n a) (T a)) S :=
  (LiftsOn.const _).smul (Pointer.cross_lifts w.ksph_val (.pi fun i =>
    (P.source_reg.lifts.comp (join_lifts j (l.smul w.ksph_val))
      (fun _ e => subset_kThick (P.nib_mem (m e) _ (h e)))).entry 0 i.succ))

theorem axle₀_good : Radial.Good (Rmax P.U) P.axle₀ :=
  (P.lifts_thick LiftsOn.id.fst (fun _ h => h.1.1)).smul
    (LiftsOn.integralZ_finite (P.vane₀_lifts LiftsOn.id.fst.fst LiftsOn.id.fst.snd LiftsOn.id.snd
      (fun _ h => h.1.1) (fun _ h => (band (neg_le_self P.long_pos.le)).subset h.2)))

theorem vane_near (zero : P.q = 0) (m : r ∈ P.spool) (n : KS2) {T} (h : T ∈ P.hours) :
    Price (0.1*P.U) (P.u^3 • P.vane (P.u/2*r) n (P.u*T) - P.vane₀ r n T) := by
  let X := put T (r • n.val)
  have e : point (P.u*T) (P.u/2*r) n = P.cell.point X := by
    rw [point,P.cell_pt,zero,zero_add,smul_smul]
    rfl
  rw [vane_eq,vane₀,e]
  generalize hY : P.cell.point X = Y
  have b : Price (0.1*P.U)
      (((z Y)^3 * P.u^3 / 2) • tail (P.H Y 0) - tail (flatSource P.x X 0)) := by
    intro i
    change Price _ (_ * P.H Y 0 i.succ - flatSource P.x X 0 i.succ)
    rw [div_mul_eq_mul_div,mul_assoc,mul_div_assoc,mul_div_assoc,← hY]
    apply ((P.mixed_sim i).diff (P.nib_mem m n h)).mono
    change _ ≤ 0.2*P.U - _; unfold fee; push_cast; linarith [P.pos,P.gap]
  dsimp only
  rw [smul_smul, show P.u^3 * (z Y ^ 3 / (2*K.pi)) =
      K.pi⁻¹ * (z Y ^ 3 * P.u^3 / 2) by ring,← smul_smul, ← map_smul, ← smul_sub, ← map_sub]
  exact ((show Price 0 K.pi⁻¹ by zprice []).smul (wheel_price n b)).mono (by linarith)

theorem axle_small (zero : P.q = 0) (m : r ∈ P.spool) (n) :
    Price (0.001*P.U)
      ((P.u/2 * P.bevel (P.u/2*r)) • P.axle (P.u/2*r) n - P.axle₀ r n) := by
  rw [P.vane_dilate zero m n,bevel,
    show 2*(P.u/2*r)/P.u = r by field_simp [P.u_pos.ne'],smul_smul,axle₀,
    show P.u/2 * P.thick r * (2*P.u^2) = P.thick r * P.u^3 by ring,
    ← smul_smul, ← smul_sub, ← integralZ_smul (c := P.u^3), ← integralZ_sub]
  have l := P.vane_at (P.nib_range m) n
  apply ((P.thick_price m.1).smul (band_price (p := -0.0004*P.U)
    (neg_le_self P.long_pos.le) _ (by zprice [P.long])
    (fun _ h => P.vane_near zero m n h))).mono (by linarith [P.ample])
  exact ((LiftsOn.const _).smul (l.comp ((LiftsOn.const _).mul .id)
    (fun _ _ => trivial))).sub (P.vane₀_lifts (.const _) (.const _) .id (fun _ _ => m) (fun _ => id))

theorem spin_near (zero : P.q = 0) :
    Price (eGain*P.U) (P.u • poleH P.H - flatSpin P.U P.x) := by
  rw [← P.axle_sum,← P.axle₀_sum]
  refine Radial.near (m := P.bevel) P.axle_good P.axle₀_good (half_pos P.u_pos)
    (P.nib_range ⟨P.big_pos.le,le_rfl⟩).2 ?_ ?_
    (fun _ h => P.axle_diff zero h) (fun _ h => P.axle_small zero h)
  · unfold bevel
    simp only [div_eq_mul_inv]
    refine P.lifts_thick (((LiftsOn.const _).mul .id).mul (.const _)) (fun _ h => ?_)
    exact mul_nonneg (mul_nonneg (by norm_num) h.1) (inv_nonneg.mpr P.u_pos.le)
  · intro r h
    exact P.thick_tail ((le_div_iff₀ P.u_pos).mpr (by linarith))

end Port

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Pulse
