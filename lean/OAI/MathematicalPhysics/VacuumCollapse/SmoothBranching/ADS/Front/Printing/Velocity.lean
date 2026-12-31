module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Printing.Shade
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIVSpaceComm
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyDistance

/-!
# Sliding against an observable

For the double commute estimates with windows, we need the price of
commuting a small spatial translation through the *windowed*
observable. We use the two-point kernel formula. Simultaneous right
motion preserves displacement in the invariant frame; hence with
`Snap.step` we just need base Lipschitz control of the leading
profile. Left motion reduces to right motion by reflection. And in
place of a pure translation the tile can have a slide, which includes
a change of frame; the matrix error is already small enough.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Printing

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped Extensions.Matrix Ultra.Auction
open Ultra hiding CIdx
open RM Years Micro
open MeasureTheory
open scoped ContDiff Real Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Pullbacks and kinetic kernels -/

def driftS : Bool → S3 → S3 → S3
  | false, g, x => g*x
  | true, g, x => x*g⁻¹

def drift : (d : Page) → Bool → S3 → d.M → d.M
  | .space => driftS
  | .cyl => fun o g x => (x.1, driftS o g x.2)

def reverse : (d : Page) → d.M → d.M
  | .space => turn true
  | .cyl => side true

variable {d : Page}

theorem driftS_lip (o g x y) : dist (driftS o g x) (driftS o g y) ≤ 2 * dist x y := by
  cases o
  · exact left_lip x y g
  · exact right_lip x y g⁻¹

theorem driftS_cont (o g) : Continuous (driftS o g) := by
  cases o
  · exact cont_left g
  · exact cont_right g⁻¹

theorem drift_cont (d : Page) (o g) : Continuous (drift d o g) := by
  cases d
  · exact driftS_cont o g
  · exact continuous_fst.prodMk ((driftS_cont o g).comp continuous_snd)

theorem drift_step (g v) (x : d.M) :
    drift d true g (d.step v x) = d.step v (drift d true g x) := by
  cases d
  · exact mul_assoc ..
  · exact Prod.ext rfl (mul_assoc ..)

theorem reverse_self (x : d.M) : reverse d (reverse d x) = x := by
  cases d
  · exact turn_turn true x
  · exact side_side _ x

theorem reverse_drift (g) (x : d.M) :
    reverse d (drift d true g (reverse d x)) = drift d false g x := by
  have f (z : S3) : driftS true g (turn true z) = turn true (driftS false g z) := by
    change -z⁻¹ * g⁻¹ = -(g*z)⁻¹
    rw [mul_inv_rev]
    exact Subtype.ext (neg_mulQ ..)
  rw [← reverse_self (drift d false ..)]
  congr 1
  cases d
  · exact f x
  · exact Prod.ext rfl (f _)

theorem drift_ret (o g) (x : d.M) : drift d o g⁻¹ (drift d o g x) = x := by
  have f (z) : driftS o g⁻¹ (driftS o g z) = z := by cases o <;> simp [driftS]
  cases d
  · exact f x
  · exact Prod.ext rfl (f _)

section
variable [Period]

theorem d_good (x y : d.M) : 0 ≤ d.cdist x y := by
  cases d
  · exact dist_nonneg
  · exact le_max_of_le_left (arc_nonneg ..)

theorem drift_lip (o g) (x y : d.M) :
    d.cdist (drift d o g x) (drift d o g y) ≤ 2 * d.cdist x y := by
  cases d
  · exact driftS_lip ..
  · refine max_le ((le_max_left _ _).trans (le_mul_of_one_le_left (d_good x y) (by norm_num)))
      ((driftS_lip ..).trans ?_)
    exact mul_le_mul_of_nonneg_left (le_max_right ..) (by norm_num)

theorem drift_zero (o g) {x y : d.M} (e : d.cdist x y = 0) :
    d.cdist (drift d o g x) (drift d o g y) = 0 :=
  le_antisymm (by simpa [e] using drift_lip o g x y) (d_good ..)

theorem drift_move (g) (x : d.M) :
    d.cdist (drift d true g x) x ≤ 2 * dist g 1 := by
  have l (y : S3) : dist (y*g⁻¹) y ≤ 2 * dist g 1 := by
    rw [dist_comm]
    simpa using left_lip g 1 (y*g⁻¹)
  cases d
  · exact l x
  · refine max_le ?_ (l _)
    change arc x.1 x.1 ≤ _
    rw [arc_self]; positivity

theorem reverse_iso (x y : d.M) :
    d.cdist (reverse d x) (reverse d y) = d.cdist x y := by
  cases d
  · exact turn_dist true ..
  · exact side_cdist true ..

end

def wheel : (d : Page) → Bool → S3 → PressOp d
  | .space => motor
  | .cyl => motorC

section
variable [Period] [TimeAPI] [TranslateAPI]

theorem wheel_dag (d : Page) (o g) : (wheel d o g)† = wheel d o g⁻¹ := by
  have h : (motor o g)† = motor o g⁻¹ := by
    cases o
    · exact dag_leftShift g
    · exact dag_rightShift _
  cases d
  · exact h
  · exact ((instant_motor o g).dag.iff_eq (instant_motor o g⁻¹)).mpr (fun _ => h)

theorem wheel_mbd (d : Page) (o g) : MBd 1 1 (wheel d o g) 1 := by
  cases d
  · exact mbd_motor ..
  · exact ((instant_motor o g).mbd_one_iff 1).mpr fun _ => mbd_motor ..

theorem wheel_inv (d : Page) (o g) : wheel d o g⁻¹ ⊚ wheel d o g = 1 := by
  have h : motor o g⁻¹ ⊚ motor o g = 1 := by
    cases o
    · rw [motor,motor, ← leftShift_mul, mul_inv_cancel, leftShift_one]
    · rw [motor,motor, ← rightShift_mul, inv_mul_cancel, rightShift_one]
  cases d
  · exact h
  · exact (((instant_motor ..).mul (instant_motor ..)).iff_eq .one).mpr (fun _ => h)

theorem wheel_col (d : Page) (o g) : (wheel d o g).ColFin := by
  cases d
  · exact col_motor o g
  · exact (instant_motor ..).colFin

variable [BaseAPI]

omit [Period] [TimeAPI] in
theorem motor_pull (o g) {f : S3 → Arr WaveIx} (h : Continuous f) :
    motor o g (scoeff f) = scoeff (f ∘ driftS o g) := by
  cases o
  · exact leftShift_scoeff (memLp_area3 h) g
  · exact rightShift_scoeff (memLp_area3 h) g⁻¹

theorem wheel_pull (o g) {f : d.M → Arr WaveIx} (h : Continuous f) :
    wheel d o g (d.waves.cf f) = d.waves.cf (f ∘ drift d o g) := by
  cases d
  · exact motor_pull o g h
  change motorC o g (coeff f) = coeff _
  have k := h.comp (drift_cont _ o g)
  rw [← byTime_scoeff (memLp_one_iff_integrable.mp (memLp_cylVol h)),
    ← byTime_scoeff (memLp_one_iff_integrable.mp (memLp_cylVol k)),
    (instant_motor ..).ap_byTime (tl2_scoeff (memLp_cylVol h)).each]
  exact congrArg byTime (funext fun t => motor_pull o g (h.comp (continuous_const.prodMk continuous_id)))

variable [KernelAPI] {X : PressOp d}

omit [TimeAPI] [TranslateAPI] in
private theorem col_cf (h : RegularKernel d X) (i) :
    d.waves.cf (d.waves.fn (X.col i)) = X.col i := by
  obtain ⟨_, b⟩ := h.exists_mbd
  cases d
  · exact scoeff_stoFn (b.col i).fits
  · exact coeff_toFn (b.col i).fits

theorem wheel_output (h : RegularKernel d X) (o g) :
    RegularKernel d (wheel d o g ⊚ X) ∧
    kernel d (wheel d o g ⊚ X) = (kernel d X ∘ drift d o g) := by
  let K := kernel d X ∘ drift d o g
  have c : Continuous (Function.uncurry K) :=
    h.cont.comp (((drift_cont ..).comp continuous_fst).prodMk continuous_snd)
  have p : d.Per K := (d.per_iff _).mpr fun x y e =>
    (d.per_iff _).mp (kernel_per d X).1 _ _ (drift_zero _ _ e)
  have q (x) : d.Per (K x) := (kernel_per d X).2 _
  have hh := regularKernel_kernelOp c p q
  have he := kernel_kernelOp c p q
  suffices wheel d o g ⊚ X = kernelOp d K from this.symm ▸ ⟨hh,he⟩
  apply MatOp.ext_col
  rintro ⟨k,i⟩
  have cx : Continuous (d.waves.fn (X.col (k,i))) := by
    rw [← MatOp.ap_unit]
    exact h.toFn_continuous ((FinSupp.unit _).fits _)
  rw [MatOp.mul_col, ← col_cf h, ← col_cf hh, wheel_pull _ _ cx]
  apply congrArg d.waves.cf
  funext x j
  rw [Function.comp_apply,h.col_eval,hh.col_eval,he]
  rfl

theorem wheel_input (h : RegularKernel d X) (o g) :
    RegularKernel d (X ⊚ wheel d o g⁻¹) ∧
    ∀ x y, kernel d (X ⊚ wheel d o g⁻¹) x y = kernel d X x (drift d o g y) := by
  have h' := wheel_output h.dag o g
  rw [show X ⊚ wheel d o g⁻¹ = (wheel d o g ⊚ X†)† by
    rw [MatOp.dag_mul, MatOp.dag_dag, wheel_dag]]
  refine ⟨h'.1.dag,fun x y => ?_⟩
  rw [h'.1.kernel_dag,h'.2, Function.comp_apply,h.kernel_dag,Matrix.conjTranspose_conjTranspose]

def ride (o : Bool) (g : S3) (X : PressOp d) : PressOp d :=
  (wheel d o g ⊚ X) ⊚ wheel d o g⁻¹

theorem ride_regular (h : RegularKernel d X) (o g) : RegularKernel d (ride o g X) :=
  (wheel_input (wheel_output h _ _).1 _ _).1

theorem ride_kernel (h : RegularKernel d X) (o g x y) :
    kernel d (ride o g X) x y = kernel d X (drift d o g x) (drift d o g y) := by
  rw [ride,(wheel_input (wheel_output h _ _).1 _ _).2,(wheel_output h _ _).2]
  rfl

omit [BaseAPI] [KernelAPI] in
theorem ride_pull (X : PressOp d) (o g) :
    (ride o g X - X) ⊚ wheel d o g = scrape (wheel d o g) X := by
  rw [ride,MatOp.sub_mul,(wheel_col d o g).mul_assoc,wheel_inv,MatOp.mul_one,scrape]

end

/-! ## Short steps -/

private theorem density_aux {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 1) : 1/4 ≤ Real.sinc x ^ 2 := by
  rcases hx.eq_or_lt with hx | hx
  · rw [← hx, Real.sinc_zero]; norm_num
  have l : 1/2 ≤ 2 / π := (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_le_four])
  have w : 1/2 ≤ Real.sinc x := by
    rw [Real.sinc_of_ne_zero hx.ne']
    exact l.trans ((le_div_iff₀ hx).mpr (Real.mul_le_sin hx.le (by linarith [Real.two_le_pi])))
  exact le_trans (by norm_num : (1:ℝ)/4 ≤ (1/2)^2) (pow_le_pow_left₀ (by norm_num) w _)

theorem short_space (x y : S3) (h : dist x y ≤ 1/4) :
    ∃ v, S3.exp v * x = y ∧ 1/4 ≤ Page.spatialDensity v ∧ dist x y ≤ 2 * ‖v‖ := by
  obtain ⟨v,e,q,_⟩ := S3.exists_stepQ le_rfl (p := x) (q := y) S3.cap_trivial S3.cap_trivial
  rw [S3.stepQ,one_smul] at e
  have hv : rad v ≤ 1 := q.le.trans ((S3.chi_mul_inv_le x y).trans (by linarith))
  refine ⟨v,e,?_,(S3.dist_le_chi_mul_inv ..).trans (q.ge.trans ((rad_le _).trans ?_))⟩
  · rw [Page.spatialDensity,ite_eq_left (by linarith [Real.two_le_pi])]
    exact density_aux (rad_nonneg _) hv
  · gcongr; rw [Real.sqrt_le_iff]; norm_num

theorem short_step [Period] (x y : d.M) (h : d.cdist x y ≤ 1/4) :
    ∃ v, d.cdist (d.step v x) y = 0 ∧ 1/4 ≤ d.density v ∧ d.cdist x y ≤ 2 * ‖v‖ := by
  cases d
  · obtain ⟨v,e,b⟩ := short_space x y h
    exact ⟨v,dist_eq_zero.mpr e,b⟩
  obtain ⟨w,e,a,b⟩ := short_space x.2 y.2 ((le_max_right ..).trans h)
  let v := vecT (fold (y.1-x.1)) w
  have t : |v 0| = arc x.1 y.1 := (arc_comm ..)
  refine ⟨v,?_,?_,max_le ?_ (b.trans ?_)⟩
  · change max (arc (x.1 + fold (y.1-x.1)) y.1) (dist (S3.exp (space v) * _) _) = 0
    have l : arc (x.1 + fold (y.1-x.1)) y.1 = arc (fold (y.1-x.1)) (y.1-x.1) := by
      unfold arc; rw [show x.1 + _ - y.1 = fold (y.1-x.1) - (y.1-x.1) by ring]
    rw [space_vecT,e,l,arc_fold_left,arc_self,dist_self,max_self]
  · have l : |v 0| < Period.len / 2 := by
      refine (t.le.trans ((le_max_left ..).trans h)).trans_lt ?_
      rw [Period.len]
      nlinarith [Real.two_le_pi, Period.valid]
    simpa only [Page.density,ite_eq_left l,v,space_vecT]
  · exact t.ge.trans ((norm_le_pi_norm v 0).trans (le_mul_of_one_le_left
      (norm_nonneg _) (by norm_num)))
  · have l : ‖space v‖ ≤ ‖v‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr
      fun i => norm_le_pi_norm v i.succ
    rw [space_vecT] at l
    gcongr

/-! ## Step comparison -/

theorem three_error {E : Type} [NormedAddCommGroup E] {x y u v : Hy E} {b : Budget} {a : Hy ℝ}
    (h : ‖x-u‖ ≲[b] a) (g : ‖y-v‖ ≲[b] a) (j : ‖u-v‖ ≲[b] a) : ‖x-y‖ ≲[b] a := by
  simp only [← dist_eq_norm_sub] at *
  refine Budget.Bound.trans (.of_le (.of_forall dist_nonneg) (.of_forall ?_)) ((h.add j).add g)
  intro
  rw [dist_comm y]
  exact dist_triangle4 ..

section
variable [Request] [Design] [Scene] [SnapAPI] {A p r : Hy ℝ}
  {X : Hy (PressOp d)} {a : Hy (PressSym d)}

theorem drift_step_cost (h : Snap d faint A p r 96 1 X a) (s : SnapRange faint p r)
    (g : Hy S3) (x : Hy d.M) (z : Hy d.Vec) :
    ‖stepKernel d p X (drift d true g x) z - stepKernel d p X x z‖ ≲[faint]
      A * r * (p⁻¹ + dist g 1) / (1 + ‖z‖)^5 := by
  let y : Hy d.M := drift d true g x
  have q : Ev (0 ≤ dist g 1) := .of_forall dist_nonneg
  have u : A * (r/p) / (1 + ‖z‖)^5 ≲[faint]
      A * r * (p⁻¹ + dist g 1) / (1 + ‖z‖)^5 := by aprice [q,s.hp]
  have h' := h.lower s.hp (by decide : 5+64 ≤ _)
  refine three_error ((h'.step s y z).trans u) ((h'.step s x z).trans u)
    (((((h.lower s.hp (by decide : 5+8 ≤ _)).profile.ift s.hr).lip y x) z).val.trans ?_)
  have e : d.cdist y x ≲[faint] 2*dist g 1 :=
    .of_le (.of_forall (d_good ..)) (.of_forall (drift_move ..))
  aprice [q,s.hp, e]

variable [KernelAPI]

theorem drift_short (h : Snap d faint A p r 96 1 X a) (s : SnapRange faint p r)
    (g : Hy S3) (x y : Hy d.M) (l : Ev (d.cdist x y ≤ 1/4)) :
    ‖kernel d X (drift d true g x) (drift d true g y) - kernel d X x y‖ ≲[faint]
      A * r * (p⁻¹ + dist g 1) * p^d.dim / (1+p*d.cdist x y)^5 := by
  obtain ⟨v,hv⟩ := ev_exists.mp (l.mono (short_step x y))
  let z : Hy d.Vec := -(p • v)
  have e : Ev ((kernel d X (drift d true g x) (drift d true g y) - kernel d X x y) =
      (p^d.dim / d.density v) •
      (stepKernel d p X (drift d true g x) z - stepKernel d p X x z)) := by
    filter_upwards [hv,s.ppos] with _ hv hp
    have ne : 0 < d.density v := lt_of_lt_of_le (by norm_num) hv.2.1
    have hz : -(p⁻¹ • z) = v := by simp [z,hp.ne']
    have pt (w) := (d.per_iff _).mp ((kernel_per d X).2 w)
    simp only [stepKernel,hz]
    rw [← drift_step,pt _ _ _ (drift_zero _ _ hv.1),pt _ _ _ hv.1, ← smul_sub,smul_smul,
      div_mul_div_cancel₀ ne.ne',div_self (pow_pos hp _).ne', one_smul]
  have hz : Ev (p*d.cdist x y ≤ 2 * ‖z‖) := by
    filter_upwards [hv,s.ppos] with _ hv hp
    simpa [z,norm_smul,abs_of_pos hp,mul_left_comm] using mul_le_mul_of_nonneg_left hv.2.2 hp.le
  have ne : Ev (1/4 ≤ d.density v) := hv.mono (·.2.1)
  have q : Ev (0 ≤ d.cdist x y) := .of_forall (d_good ..)
  apply Dew.nsame e
  simp only [norm_smul, Real.norm_eq_abs]
  aprice [drift_step_cost h s g x z, hz, s.ppos, ne, q]

theorem drift_right (h : Snap d faint A p r 96 1 X a) (s : SnapRange faint p r)
    (g : Hy S3) (x y : Hy d.M) :
    ‖kernel d X (drift d true g x) (drift d true g y) - kernel d X x y‖ ≲[faint]
      A * r * (p⁻¹ + dist g 1) * p^d.dim / (1+p*d.cdist x y)^5 := by
  rcases ev_or.mp (show Ev (d.cdist x y ≤ 1/4 ∨ _ ) from .of_forall (le_total _ _)) with l | l
  · exact drift_short h s g x y l
  have b (u v : Hy d.M) (e : Ev (d.cdist x y ≤ 2 * d.cdist u v)) :
      ‖kernel d X u v‖ ≲[faint] A*r*(p⁻¹ + dist g 1) * p^d.dim / (1+p*d.cdist x y)^5 := by
    refine ((h.lower s.hp (by decide : 6 ≤ 96)).swift.bound u v).trans ?_
    have q : Ev (0 ≤ dist g 1) := .of_forall dist_nonneg
    aprice [l,e,s.hp,s.hr,q]
  refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _))
    (.of_forall (norm_sub_le ..))) ((b _ _ (.of_forall ?_)).add (b _ _ (.of_forall ?_)))
  · intro
    exact le_trans (by rw [drift_ret,drift_ret]) (drift_lip true g⁻¹ _ _)
  · exact le_mul_of_one_le_left (d_good ..) (by norm_num)

theorem reverse_snap (h : Snap d faint A p r 128 1 X a) (s : SnapRange faint p r) :
    ∃ (Y : Hy (PressOp d)) (b : Hy (PressSym d)), Snap d faint A p r 96 1 Y b ∧
      Ev (kernel d Y = fun x y => kernel d X (reverse d x) (reverse d y)) := by
  cases d
  · refine ⟨_,_,h.reflect s .wall, h.swift.reg.mono fun hx => ?_⟩
    exact funext fun x => funext fun y => hx.kernel_reflect .wall x y
  · exact ⟨_,_,h.reflect_cyl s .wall⟩

theorem drift_kernel (h : Snap d faint A p r 128 1 X a) (s : SnapRange faint p r)
    (o : Hy Bool) (g : Hy S3) (x y : Hy d.M) :
    ‖kernel d X (drift d o g x) (drift d o g y) - kernel d X x y‖ ≲[faint]
      A * r * (p⁻¹ + dist g 1) * p^d.dim / (1+p*d.cdist x y)^5 := by
  rcases ev_or.mp (show Ev (o = true ∨ o = false) from
    .of_forall (by intro; cases o <;> simp)) with e | e
  · apply Dew.nsame _ (drift_right (h.lower s.hp (by decide)) s g x y)
    filter_upwards [e] with _ e; rw [e]
  obtain ⟨Y,b,f,k⟩ := reverse_snap h s
  have v := drift_right f s g (reverse d x) (reverse d y)
  simp only [reverse_iso] at v
  apply Dew.nsame _ v
  filter_upwards [e,k] with _ e k
  simp only [e,k,reverse_drift,reverse_self]

variable [TimeAPI] [BaseAPI] [TranslateAPI]

theorem scrape_wheel (h : Snap d faint A p r 128 1 X a) (s : SnapRange faint p r)
    (o : Hy Bool) (g : Hy S3) :
    OMB faint 1 1 (scrape (wheel d o g) X) (A*r*(p⁻¹+dist g 1)) := by
  have k : Swift d faint (A*r*(p⁻¹+dist g 1)) p 5 (ride o g X - X) := by
    refine ⟨h.swift.reg.mono fun f => (ride_regular f ..).sub f, fun x y => ?_⟩
    apply Dew.nsame _ (drift_kernel h s o g x y)
    filter_upwards [h.swift.reg] with _ j
    rw [kernel_sub,Pi.sub_apply,Pi.sub_apply,ride_kernel j]
  have w := (k.omb s.ppos (by decide)).mul (.of_mbd (.of_forall (wheel_mbd d o g)))
  simpa only [ride_pull,mul_one] using w

def roller : (d : Page) → Bool → S3 → PressOp d
  | .space => slide
  | .cyl => slideC

variable [JointAPI]

theorem scrape_roller (h : Snap d faint A p r 128 1 X a) (s : SnapRange faint p r)
    (o : Hy Bool) (g : Hy S3) :
    OMB faint 1 1 (scrape (roller d o g) X) (A*r*(p⁻¹+dist g 1)) := by
  have e : OMB faint 1 1 (roller d o g - wheel d o g) (dist g 1) := by
    cases d
    · exact price_slide o g
    · exact price_slideC o g
  have x := h.swift.omb s.ppos (by decide)
  have ng : Ev (0 ≤ dist g 1) := .of_forall dist_nonneg
  refine ((scrape_wheel h s o g).add (((e.mul x).trans ?_).sub ((x.mul e).trans ?_))).congr
    (.of_forall ?_)
  · aprice [s.hp,s.hr,ng]
  · aprice [s.hp,s.hr,ng]
  · intro; rw [scrape,scrape,MatOp.sub_mul,MatOp.mul_sub]; abel

end

/-! ## Sliding through a sandwich -/

theorem scrape_sandwich {I : Type} (L D T X : MatOp I I)
    (lr : L.RowFin) (lc : L.ColFin) (dr : D.RowFin) (dc : D.ColFin) :
    scrape (sandwich L D) T =
      sandwich L (scrape D X) + ((L ⊚ D ⊚ (L ⊚ T - X ⊚ L)) -
        (T ⊚ L - L ⊚ X) ⊚ D ⊚ L) := by
  rw [scrape_flat _ _ _ lr lc dr dc,sandwich,scrape]
  simp only [MatOp.sub_mul, MatOp.mul_sub, lr.mul_assoc, dr.mul_assoc, (dc.mul lc).mul_assoc,
    lc.mul_assoc]
  abel

section
variable {I : Type} {b : Budget} {a p q : Hy ℝ} {L D T X : Hy (MatOp I I)}

def Teeth {I : Type} (A : MatOp I I) := A.RowFin ∧ A.ColFin

theorem sandwich.scrape (hl : OMB b 1 1 L 1) (hd : OMB b 1 1 D p)
    (g : OMB b 1 1 (Printing.scrape D X) a)
    (hin : OMB b 1 1 (T ⊚ L - L ⊚ X) q) (hout : OMB b 1 1 (L ⊚ T - X ⊚ L) q)
    (gain : q*p ≲[b] a) (lt : Ev (Teeth L)) (dt : Ev (Teeth D)) :
    OMB b 1 1 (Printing.scrape (sandwich L D) T) a := by
  refine ((sandwich.price hl g).add (((hl.mul (hd.mul hout)).trans ?_).sub
    ((hin.mul (hd.mul hl)).trans ?_))).congr ?_
  · aprice [gain]
  · aprice [gain]
  · filter_upwards [lt,dt] with _ l d using (scrape_sandwich _ _ _ _ l.1 l.2 d.1 d.2).symm

theorem scrape_swap (h : OMB b 1 1 (scrape L X) a) : OMB b 1 1 (X ⊚ L - L ⊚ X) a := by
  simpa only [scrape,neg_sub] using h.neg

end

theorem sandwich_teeth {I : Type} {L D : MatOp I I} (l : Teeth L) (d : Teeth D) :
    Teeth (sandwich L D) :=
  ⟨l.1.mul (d.1.mul l.1),l.2.mul (d.2.mul l.2)⟩

theorem roller_mbd [TranslateAPI] [JointAPI] [BaseAPI] (d : Page) (o g) :
    MBd 1 1 (roller d o g) 1 := by
  cases d
  · exact mbd_slide ..
  · exact mbd_slideC ..

theorem roller_teeth [Period] [TimeAPI] [TranslateAPI] [JointAPI] (d : Page) (o g) :
    Teeth (roller d o g) := by
  cases d
  · exact ⟨row_slide _ _,col_slide _ _⟩
  · exact ⟨(instant_slide ..).rowFin,(instant_slide ..).colFin⟩

variable [Request] [Design] [Scene] [BaseAPI] [LocalGeoAPI]

section
variable [UIdx]

def lettering (d : Page) (v : PartVeil) (t : ℝ) (i : Tile) : d.M → ℂ :=
  stamp v i ∘ seat d t

def relief (d : Page) (v : PartVeil) (t : ℝ) (i : Tile) :=
  sandwich (roller d i.o (knob v.p i)) (film d (lettering d v t i))

def imprint (d : Page) (v : PartVeil) (t : ℝ) (i : Tile) :=
  sandwich (corePad.windowOp d v.p i) (relief d v t i)

variable [TimeAPI]

theorem lettering_shows (d : Page) (v t i) : Shows d (lettering d v t i) := by
  cases d
  · exact ⟨cont_stampAt .., trivial⟩
  · exact ⟨cont_stamp ..,(stamp_low v i).per⟩

theorem lettering_teeth (d : Page) (v t i) : Teeth (film d (lettering d v t i)) := by
  have h := instant_stamp v i
  cases d
  · exact ⟨h.slice_rowFin t,h.slice_colFin t⟩
  · exact ⟨h.rowFin,h.colFin⟩

theorem relief_teeth [TranslateAPI] [JointAPI] (d : Page) (v t i) :
    Teeth (relief d v t i) :=
  sandwich_teeth (roller_teeth ..) (lettering_teeth ..)

end

variable [TimeAPI] [RoughAPI] [GlideAPI] [KernelAPI]
  {v : Hy PartVeil} {t r s A : Hy ℝ} {i : Pieces} {T : Hy (PressOp d)} {a : Hy (PressSym d)}

theorem lettering_price (h : PartVeil.Basic v) (d : Page) (t : Hy ℝ) (i : Pieces) :
    OMB faint 1 1 (film d (lettering d v t i)) (N^(0.0001:ℝ)) := by
  cases d
  · exact price_stampAt h ..
  · exact price_stamp h ..

theorem lettering_lip (h : PartVeil.Basic v) (t : Hy ℝ) (i : Pieces) (x y : Hy d.M) :
    ‖lettering d v t i x - lettering d v t i y‖ ≲[faint]
      N^(0.021:ℝ) / v.R * d.cdist x y := by
  cases d
  · exact stampAt_lip h ..
  · exact stamp_lip h ..

theorem lettering_missed (h : PartVeil.Basic v) (t : Hy ℝ) (i : Pieces) (x : Hy d.M)
    (e : ¬ Ev (Nearby v (seat d t x))) :
    ‖lettering d v t i x‖ ≲[faint] v.p⁻¹ := by
  have a : coarse.Little ‖lettering d v t i x‖ 1 := stamp_faint h i _ (ev_not.mpr e)
  aprice [a,h.p_poly,h.p_pos,fine]

variable [SnapAPI]

namespace ReadyBench

theorem pull_ink (h : ReadyBench d v t r s A i T a) :
    OMB faint 1 1 (scrape (film d (lettering d v t i)) (innerOp d v.p i T))
      (A*s*N^(0.021:ℝ)/v.p) := by
  have g := h.inner.swift
  have hp := h.range.hp
  apply Swift.omb (d := d) _ h.p_pos (le_refl 5)
  constructor
  · exact g.reg.mono fun e => ((lettering_shows ..).before e).sub ((lettering_shows ..).after e)
  intro x y
  apply Dew.nsame (show Ev (kernel d _ x y =
      (lettering d v t i x - lettering d v t i y) • kernel d (innerOp d v.p i T) x y) from
    g.reg.mono fun e => by
      have f := lettering_shows d v t i
      rw [scrape,kernel_sub,Pi.sub_apply,Pi.sub_apply,f.kernel_before e,f.kernel_after e,sub_smul])
  simp only [norm_smul]
  have l : Ev (0 ≤ d.cdist x y) := d_nonneg
  by_cases e : Ev (Nearby v (seat d t x)) ∨ Ev (Nearby v (seat d t y))
  · refine ((lettering_lip h.veil t i x y).mul (h.kernel_near x y e)).trans ?_
    aprice [hp,h.veil.R_pos,l]
  obtain ⟨ex,ey⟩ := not_or.mp e
  have u := (lettering_missed h.veil t i x ex).add (lettering_missed h.veil t i y ey)
  refine (((Budget.Bound.of_le (.of_forall (norm_nonneg _))
    (.of_forall (norm_sub_le ..))).trans u).mul (g.bound x y)).trans ?_
  aprice [hp,big,l,h.one]

variable [TranslateAPI] [JointAPI]

theorem pull_relief (h : ReadyBench d v t r s A i T a) :
    OMB faint 1 1 (scrape (relief d v t i) (innerOp d v.p i T)) (A*s*N^(0.021:ℝ)/v.p) := by
  have k := scrape_roller h.inner h.range i.o (knob v.p i)
  refine sandwich.scrape (.of_mbd (.of_forall (roller_mbd ..))) (lettering_price h.veil d t i)
    h.pull_ink (scrape_swap k) k ?_ (.of_forall (roller_teeth ..))
    (.of_forall (lettering_teeth ..))
  aprice [big,h.rate,h.range.hp,knob_price v.p i]

theorem pull (h : ReadyBench d v t r s A i T a) :
    OMB faint 1 1 (scrape (imprint d v t i) T) (A*s*N^(0.021:ℝ)/v.p) :=
  sandwich.scrape ((h.cuts _).pad.swift.omb h.p_pos (by decide))
    (sandwich.price (.of_mbd (.of_forall (roller_mbd ..))) (lettering_price h.veil d t i))
    h.pull_relief h.into h.leave (by aprice [big,h.rate])
    (.of_forall ⟨corePad.window_row _ _ _,corePad.window_col _ _ _⟩)
    (.of_forall (relief_teeth ..))

end ReadyBench

/-! ## Phase commutators -/

attribute [local instance] pressData
variable [JointAPI] [TranslateAPI] [SpectralAPI]

theorem provideSpace : PressSpaceComm where
  comm := by
    intro v h t A _ X a hX hs
    simp only [sheet_eq,sheet_apply,sTile_eq,MatOp.smul_mul,MatOp.mul_smul,MatOp.sum_mul,
      MatOp.mul_sum, ← smul_sub, ← Finset.sum_sub_distrib]
    refine RMB.trans (tile_sum h.toScale fun i =>
      ((space_bench h.toScale hX hs i).ready h .rfl t).pull) ?_
    aprice [big]

open Action
variable [Kit] [EnergyAPI] [SymbolAPI]

theorem scrape_order {w : Hy Veil} (h : Veil.Basic w)
    {G : Hy InkC} {g : Hy (PressSym .cyl)}
    (hg : Principal faint 1 0 G g)
    (hs : Ev (∀ x ζ, 1 < ‖ζ‖ → Block (g x ζ)))
    {x y : Hy Wave} (hx : Ev (Fits (full 1) x)) (hy : Ev (Fits (full 1) y)) :
    ‖pair y (scrape (compress w.op) G x)‖ ≲[faint]
      N ^ (-0.69 : ℝ) * X opPath x * X opPath y := by
  refine veil_form h (by aprice [moderate,big]) .rfl hg (fun v _ hv i => ?_) hx hy
  have b := cyl_bench (A := 1) hv.toScale hg hs (by simp; exact .rfl) i
  refine (b.ready hv (by aprice [hv.R_pos,hv.R_le]) 0).pull.trans ?_
  aprice [hv.high,big]

theorem scrape_mom [Pace] [Span] {w : Hy Veil} (h : Veil.Basic w) (hp : Veil.Placed w)
    {z : Hy (ESU → V 4)} (hz : Coeff faint (N ^ (-0.3 : ℝ)) z)
    (hz' : ∀ (u : Hy PartVeil), Ev (u ∈ w) → ∀ p : Hy ESU,
      Ev (arc p.1 u.tc ≤ 3 * u.R) →
      beacon p ≲[faint] u.R →
      ‖z p‖ ≲[faint] N ^ (-0.3 : ℝ) * u.R)
    {x y : Hy Wave} (hx : Ev (Fits (full 1) x)) (hy : Ev (Fits (full 1) y)) :
    ‖pair y (scrape (compress w.op) (momOp z) x)‖ ≲[faint]
      N ^ (-0.1 : ℝ) * X opPath x * X opPath y := by
  refine veil_form h (by aprice [moderate,big]) (by aprice [big]) hz.principal_momOp
    (fun v hv hb i => ?_) hx hy
  refine (mom_ready hb hz (fun p e => hz' _ hv p ?_
    (near_beacon hb.toScale (hp _ hv) e)) i).pull.trans ?_
  · filter_upwards [near_time hb,e,hb.R_pos] with _ ht e hr
    exact (ht p e).le.trans (by linarith)
  · aprice [hb.p_pos,big]

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Front.Printing.provideSpace

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Printing
