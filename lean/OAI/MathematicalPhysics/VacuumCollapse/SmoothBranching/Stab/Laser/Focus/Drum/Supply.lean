module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus.Drum.Sail

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound

/-!
# Supplying a transport profile

Split the problem into two pieces. Both will use the same outer
formula; they differ in estimates, and in where we can join to the
inner formula without losing powers. We prepare the transport profile
for the piece, checking the hypotheses for the cylindrical flow and
then bringing that analysis back to Cartesian coordinates. Also checks
that the construction will respect the past condition from the problem.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus.Drum

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix Ultra.Grow

open WJ Ultra
open Filter MeasureTheory Set
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise Real
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {I : Type} [Fintype I]
local notation "V₀" => I → ℝ

variable {W : Scale} {B : Hy (Beam I)} {δ d s L m : Hy ℝ}
variable {clock : Hy (X → ℝ)} {w : Hy (X → I → ℝ)} {χ : Hy (X → ℝ)}
variable {x : Hy X} {z : Hy Z}

lemma coord_range (x : X) : |x 0| ≤ ‖x‖ ∧ radius x ≤ 2*‖x‖ := by
  refine ⟨norm_le_pi_norm x 0,(rad_le _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (by norm_num))⟩
  · rw [Real.sqrt_le_iff]; norm_num
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm x _

lemma bound_x (x : X) {r : ℝ} (ht : |x 0| ≤ r) (hx : radius x ≤ r) :
    ‖x‖ ≤ r := by
  refine (pi_norm_le_iff_of_nonneg ((radius_nonneg x).trans hx)).mpr fun i => ?_
  cases i using Fin.cases with
  | zero => exact ht
  | succ j => exact (norm_le_pi_norm (sp x) j).trans ((norm_le_rad _).trans hx)

abbrev Active (w : Hy (X → V₀)) (χ : Hy (X → ℝ)) (x : Hy X) :=
  Ev (x ∈ tsupport w ∧ x ∈ tsupport χ)

structure Studio (W : Scale) (B : Hy (Beam I)) (δ d s : Hy ℝ)
    (clock : Hy (X → ℝ)) (w : Hy (X → V₀)) : Prop where
  patch : Beam.Patch W B δ s clock
  input : Beam.Input W B δ s clock w
  area : (d ≲ δ) ∧ Ev (1024*δ ≤ d)
  room : Ev (∀ x ∈ tsupport w, ‖x‖ ≤ d/1024)

structure Piece (W : Scale) (B : Hy (Beam I)) (δ d s L m : Hy ℝ)
    (clock : Hy (X → ℝ)) (w : Hy (X → V₀)) (χ : Hy (X → ℝ)) : Prop
    extends Studio W B δ d s clock w where
  P : Spacing W d s L m
  short : (L ≲[W.sub] s) ∨ Ev (Beam.seam W s ≤ m)
  cut (x : Hy X) : Magnify W.sub 1 (rr W.K x) x 1 χ
  reach (x : Hy X) : Active w χ x →
    Ev (64*m ≤ radius x) ∧
    ((1 ≲[W.sub] L) ∨ radius x ≲[W.sub] L*s^8)

lemma room (hp : Beam.Patch W B δ s clock)
    (hw : Beam.Input W B δ s clock w) :
    ∃ d, Studio W B δ d s clock w := by
  have e : Ev (∃ x : X, (x = 0 ∨ x ∈ tsupport w) ∧ ∀ y ∈ tsupport w, ‖y‖ ≤ ‖x‖) := by
    filter_upwards [hw.sm] with i h
    obtain ⟨x,hx,k⟩ := (h.2.isCompact.insert 0).exists_isMaxOn
      (insert_nonempty ..) continuous_norm.continuousOn
    exact ⟨x,hx,fun _ hy => k (.inr hy)⟩
  obtain ⟨x,k⟩ := ev_exists.mp e
  have u : ‖x‖ ≲ δ := by
    rcases ev_or.mp (k.mono And.left) with a|a
    · have b : Ev (‖x‖ = 0) := a.mono fun e => by rw [e,norm_zero]
      ugrow [b]
    · exact (hw.supp x a).1
  refine ⟨1024*(δ + ‖x‖),hp,hw,⟨by ugrow [u],.of_forall (fun [_] => by linarith [norm_nonneg x])⟩,?_⟩
  filter_upwards [k,hp.small.1] with i k p y hy
  linarith [k.2 y hy]

def border (W : Scale) (s : Hy ℝ) : Hy ℝ := 64*(W.a^2/s)

def nearCut (W : Scale) (s : Hy ℝ) : Hy (X → ℝ) :=
  fun x => 1-shell (border W s) x

def farCut (W : Scale) (s : Hy ℝ) : Hy (X → ℝ) :=
  shell (border W s)

namespace Studio
variable (p : Studio W B δ d s clock w)
include p

lemma area' : Ev (0 < d) ∧ d ≺ 1 ∧ 1 ≲[W.sub] d := by
  refine ⟨?_,?_,?_⟩
  all_goals ugrow [p.area,p.patch.small]

lemma border_pos : Ev (0 < border W s) := by
  unfold border
  ugrow [W.a_pos,p.patch.gain]

lemma cut (x : Hy X) : Magnify W.sub 1 (rr W.K x) x 1 (farCut W s) :=
  mag_shell 1 p.border_pos (by
    unfold border
    ugrow [axes W,p.patch.gain,rr_size W x])

lemma near : Piece W B δ d s (W.a^2/s^12) (h W/64) clock w (nearCut W s) where
  toStudio := p
  P := by
    refine ⟨p.area',p.patch.gain,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_⟩
    all_goals ugrow [axes W,p.patch.gain]
  short := .inl (by ugrow [p.patch.gain])
  cut x := (JAt.const (by ugrow [])).sub (p.cut x)
  reach x hx := by
    refine ⟨?_,Or.inr ?_⟩
    · filter_upwards [(p.input.supp x (hx.mono And.left)).2] with i b
      linarith
    · have a : Ev (0 ≤ radius x ∧ radius x ≤ 2*border W s) := by
        filter_upwards [hx,p.border_pos] with i hx k
        refine ⟨radius_nonneg _,le_of_not_gt fun e => notMem_tsupport_iff_eventuallyEq.mpr
          ?_ hx.2⟩
        filter_upwards [continuous_radius.continuousAt.eventually (lt_mem_nhds e)] with y q
        exact sub_eq_zero.mpr (shell_one k q.le).symm
      unfold border at a
      ugrow [a,p.patch.gain]

lemma far : Piece W B δ d s 1 (W.a^2/s) clock w (farCut W s) where
  toStudio := p
  P := by
    refine ⟨p.area',p.patch.gain,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_⟩
    all_goals ugrow [axes W,p.patch.gain]
  short := .inr (.of_forall le_rfl)
  cut := p.cut
  reach x hx := by
    refine ⟨?_,Or.inl (by ugrow [])⟩
    filter_upwards [hx,p.border_pos] with i hx k
    change border W s ≤ radius x
    by_contra! e
    refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hx.2
    filter_upwards [continuous_radius.continuousAt.eventually (gt_mem_nhds e)] with y q
    exact shell_zero k q.le

end Studio

/-! ## Truncations -/

def hatch (d t : ℝ) := Real.smoothTransition (2-(t/d)^2)

lemma hatch_on {d t : ℝ} (hd : 0 < d) (ht : |t| ≤ d) : hatch d t = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [div_pow]
  have k : t^2/d^2 ≤ 1 :=
    (div_le_one (by positivity)).mpr (sq_le_sq.mpr (ht.trans (le_abs_self d)))
  linarith

lemma hatch_off {d t : ℝ} (hd : 0 < d) (ht : 2*d ≤ |t|) : hatch d t = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  rw [div_pow]
  have k : 2 ≤ t^2/d^2 := by
    have p := pow_le_pow_left₀ (by positivity) ht 2
    rw [sq_abs] at p
    exact (le_div_iff₀ (by positivity)).mpr (by nlinarith)
  linarith

lemma hatch_jet {b : Budget} {u : Hy E} {f : Hy (E → ℝ)}
    (h : SmoothJetAt b d f u) :
    SmoothJetAt b 1 (fun v => hatch d (f v)) u := by
  unfold hatch
  simp only [div_eq_mul_inv,sq]
  have a : SmoothJetAt b 1 (fun v => 2-(f v*d⁻¹)*(f v*d⁻¹)) u := by
    have k := h.mul (JAt.const (c := d⁻¹) (A := d⁻¹) (by ugrow []))
    exact (JAt.const (by ugrow [])).sub ((k.mul k).mono (by ugrow []))
  exact sj_transition ((a.sm_if trivial).mono fun h => h.continuousAt) fun _ => a

def window (d : ℝ) (z : Z) := hatch d z.1 * hatch d z.2.1

def sizeZ (z : Z) := max |z.1| |z.2.1|
lemma sizeZ_ct : Continuous sizeZ := by unfold sizeZ; fun_prop

lemma window_on {d : ℝ} (hd : 0 < d) {z : Z} (u : sizeZ z ≤ d) :
    window d z = 1 := by
  simp [window,hatch_on hd (max_le_iff.mp u).1,hatch_on hd (max_le_iff.mp u).2]

lemma window_off {d : ℝ} (hd : 0 < d) {z : Z} (u : 2*d ≤ sizeZ z) :
    window d z = 0 := by
  rcases le_max_iff.mp u with a|a <;> simp [window,hatch_off hd a]

def cloth (B : Beam I) (d : ℝ) (z : Z) : Mat4 :=
  eta 4 + window d z • fault (B.G (ray z))

abbrev Here (d : Hy ℝ) (z : Hy Z) := Ev (sizeZ z ≤ d)
abbrev Page (δ : Hy ℝ) (x : Hy X) := Ev (‖x‖ ≤ δ)

lemma Here.belt (u : Here d z) : Belt d z.1 := u.mono fun h => (max_le_iff.mp h).1
lemma Here.time (u : Here d z) : Belt d z.2.1 := u.mono fun h => (max_le_iff.mp h).2
lemma Here.ray_bound (u : Here d z) (hz : Ev (round z)) : ‖ray z‖ ≲ d := by
  have e : Ev (‖ray z‖ ≤ d) :=
    (u.and hz).mono fun p => bound_x _ (max_le_iff.mp p.1).2
      (by rw [radius_ray p.2]; exact (max_le_iff.mp p.1).1)
  ugrow [e]

lemma sizeZ_ray {z : Z} (hz : round z) : sizeZ z ≤ 2 * ‖ray z‖ :=
  max_le ((radius_ray hz).symm.trans_le (coord_range _).2)
    ((coord_range (ray z)).1.trans (by linarith [norm_nonneg (ray z)]))

namespace Studio
variable (p : Studio W B δ d s clock w)
include p

lemma page (l : Page δ (ray z)) (hz : Ev (round z)) : Here d z := by
  filter_upwards [l,hz,p.area.2,p.patch.small.1] with i l hz e u
  linarith [sizeZ_ray hz]

lemma data (k : ‖x‖ ≲ d) : Beam.At W B x := p.patch.data x (by ugrow [p.area,k])

lemma page_data (l : Page δ x) : Beam.At W B x :=
  p.patch.data x (by unfold Page at l; ugrow [l])

lemma agrees (k : Here d z) : Ev (cloth B d z = B.G (ray z)) := by
  filter_upwards [k,p.area'.1] with i k pos
  simp [cloth,window_on pos k,fault]

lemma tiny (u : Here d z) :
    R W z.1 ≺ 1 := by
  have l := u.belt
  unfold Belt at l
  ugrow [l,p.area',Rprops W z.1,W.K_sub]

lemma flat_germ (k : Page (2*d) x) (l : Ev (radius x ≤ (2*W.K)⁻¹)) :
    Ev (B.G =ᶠ[𝓝 x] fun _ => eta 4) := by
  have a : Ev (∀ y : X, ‖y‖ < 3*d → W.K*radius y ≤ 1 → B.G y = eta 4) :=
    ev_forall.mpr fun y => ev_imp.mpr fun h => (p.data (by ugrow [h])).flat_core
  filter_upwards [a,k,l,p.area'.1,W.K_pos] with i a k l pos kp
  have i1 : ‖x‖ < 3*d := by linarith
  have i2 : W.K*radius x < 1 :=
    calc
      _ ≤ W.K*(2*W.K)⁻¹ := by gcongr
      _ < 1 := by field_simp; norm_num
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds i1),
    (continuous_const.mul continuous_radius).continuousAt.eventually (gt_mem_nhds i2)]
    with y m n using a y m n.le

lemma mild (hz : Ev (round z)) : Mild W d (cloth B d) z := by
  by_cases u : Here (2*d) z
  · have hr := u.belt
    have ht := u.time
    unfold Belt at hr ht
    have page : Page (2*d) (ray z) :=
      (ht.and (hr.and hz)).mono fun p =>
        bound_x (ray z) p.1 (by rw [radius_ray p.2.2]; exact p.2.1)
    have data := p.data (x := ray z) (by unfold Page at page; ugrow [page])
    have win : View Budget.base W d z 1 (window d) := by
      have t : View Budget.base W d z d (fun w => w.2.1) := by
        simpa only [sub_add_cancel] using
          ((Lens.t_coord (b := Budget.base) (r := R W z.1) (n := 1) (t := d) (z := z)).add
            (JAt.const (c := z.2.1) (by ugrow [ht])))
      exact ((hatch_jet (Lens.rad (by ugrow [hr])
        (by ugrow [hr,Rprops W z.1,p.area',axes W]))).mul (hatch_jet t)).mono (by ugrow [])
    have calc1 {b : Budget} {a : Hy ℝ} (a0 : Ev (0 ≤ a))
        (mag : Magnify b 1 (rr W.K (ray z)) (ray z) (rr W.K (ray z) + a)
          (fun x => fault (B.G x))) :
        View b W d z (R W z.1 + a) (fun w => fault (cloth B d w)) := by
      unfold View Lens
      have e : ∀ [UIdx], ∀ w, fault (cloth B d w) = window d w • fault (B.G (ray w)) :=
        fun _ => by simp [cloth,fault]
      simp only [e]
      exact ((win.mono_budget b.base_le).smul
        (Lens.pull hz (by ugrow []) mag (by ugrow []) (rr_ne ..)
          (by ugrow [p.area']) (by ugrow [RRprops W hz])
          (by ugrow [RRprops W hz,Rprops W z.1,W.K_pos]))).mono
            (by ugrow [RRprops W hz,Rprops W z.1,a0])
    refine ⟨p.area',hz,?_,calc1 (by ugrow [W.a_pos]) data.metric_base,
      calc1 (by ugrow []) data.metric⟩
    intro or
    have l := or.resolve_left (not_not.mpr (by
      filter_upwards [hr,p.area'.1] with i hr d
      linarith))
    filter_upwards [p.flat_germ page ((hz.and l).mono fun p =>
      (radius_ray p.1).trans_le p.2)] with i e
    filter_upwards [sm_ray.continuousAt.tendsto.eventually e] with w ew
    simp [cloth,fault,ew]
  · have f : Ev (cloth B d =ᶠ[𝓝 z] fun _ => eta 4) := by
      have a : Ev (2*d < sizeZ z) := by unfold Here at u; ugrow [u]
      filter_upwards [a,p.area'.1] with i a pos
      filter_upwards [sizeZ_ct.continuousAt.eventually (lt_mem_nhds a)] with w k
      simp [cloth,window_off pos k.le]
    have e : Ev ((fun w => fault (cloth B d w)) =ᶠ[𝓝 z] (fun _ => 0)) :=
      f.mono fun h => h.mono fun _ e => by simp [e,fault]
    exact ⟨p.area',hz,fun _ => f,Lens.localize JAt.zero e,Lens.localize JAt.zero e⟩

lemma waters : Waters W d (cloth B d) :=
  make_waters p.area'.1 p.area'.2.1 fun _ => p.mild

lemma frame (hz : Ev (round z)) (hne : Ev (z.1 ≠ 0)) (u : Here d z) :
    Frame W.sub (R W z.1 + W.a^2) (cloth B d z) z := by
  have data := p.data (u.ray_bound hz)
  have m := p.mild hz
  refine ⟨?_,m.rate,m.tooth.value, by ugrow [p.tiny u,W.a_sub]⟩
  have n : Ev (mass (cloth B d z) z ≠ 0) := by ugrow [m.rate]
  filter_upwards [n,hz,hne,p.agrees u,data.symm,data.optical]
    with i n hz hne e sym opt
  have pos := ray_pos hz hne
  rw [e] at n ⊢
  refine ⟨hz,sym,?_,?_,n⟩
  · simpa only [eye_grad pos,eye_ray hz hne] using opt pos (branch z)
  · have k := opt pos (!(branch z))
    have a : Qv (mirror z) = -Pv z := by
      ext i
      cases i using Fin.cases <;> simp [qv_eq,q,pv_eq,mirror]
    rw [eye_grad pos,← eye_mirror,eye_ray hz hne,a] at k
    simpa [symb_eq,Matrix.mulVec_neg] using k

end Studio

lemma log_size (W : Scale) : Real.log W.K ≐[W.sub] 1 := by
  ugrow [W.log_slim,W.slim_le]

lemma rim (k : Exterior W x) :
    Ev (0 < radius x ∧ 2*W.K⁻¹ < radius x ∧ rr W.K x = radius x) := by
  filter_upwards [k,W.K_pos,W.huge.log 2 (.const 2)] with i k p h
  have l : 2*W.K⁻¹ < radius x := by
    rw [← div_eq_mul_inv,div_lt_iff₀ p]
    nlinarith
  exact ⟨lt_trans (by positivity) l,l,rr_large p l.le⟩

lemma rim_ray (hz : Ev (round z)) (k : Exterior W (ray z)) :
    (rr W.K (ray z) ≐ R W z.1) ∧
    (z.1 ≐ R W z.1) ∧ Ev (z.1 ≠ 0) := by
  have e : Ev (0 < |z.1| ∧ rr W.K (ray z) = |z.1|) :=
    (hz.and (rim k)).mono fun p => by rw [← radius_ray p.1]; exact ⟨p.2.1,p.2.2.2⟩
  exact ⟨RRprops W hz, by ugrow [RRprops W hz,e], e.mono fun p => abs_pos.mp p.1⟩

lemma rim_eye {σ : Hy Bool} (k : Exterior W x) :
    Ev (round (eye σ x) ∧ ray (eye σ x) = x) ∧
    ((eye σ x).1 ≐ rr W.K x) ∧
    R W (eye σ x).1 ≐ rr W.K x := by
  have a : Ev (|(eye σ x).1| = radius x) :=
    (rim k).mono fun p => by simp [eye,sign_abs,p.1.le]
  refine ⟨(rim k).mono fun p => ⟨eye_round p.1 _,ray_eye p.1 _⟩,by ugrow [a,rim k],?_⟩
  ugrow [a,Rprops W (eye σ x).1,rr_size W x,W.K_pos]

lemma spaced_rim (P : Spacing W d s L m) (hx : m ≲[W.sub] radius x) :
    Exterior W x := by
  have k : Ev (0 ≤ radius x) := .of_forall (radius_nonneg _)
  unfold Exterior
  ugrow [axes W,P.seam,hx,k,log_size W]

variable {σ : Hy Bool}

abbrev Screen (W : Scale) (x : Hy X) (A : Hy ℝ) (f : Hy (X → E)) :=
  Magnify W.sub 1 (rr W.K x) x A f

lemma through_eye {f : Hy (Z → E)} {A : Hy ℝ}
    (k : Exterior W x) (le : 1 ≲[W.sub] d)
    (h : View Budget.base W d (eye σ x) A f) :
    Screen W x A (limb σ f) := by
  have o : Open (R W (eye σ x).1) d 1 := by
    unfold Open; ugrow [Rprops W (eye σ x).1,le]
  exact Lens.exit ((rim k).mono And.left) (h.mono_budget W.sub.base_le) o
    (by ugrow [rim k]) (by ugrow [(rim_eye (σ := σ) k).2.2]) le (by ugrow [rim k])

/-- Transport source factor `χ λ/(2A)`. -/
def multiplier (B : Beam I) (d : ℝ) (χ : X → ℝ) (σ : Bool) (x : X) : V₀ :=
  ((χ x/2) / limb σ (fun z => mass (cloth B d z) z) x) • B.coeff σ x

def issue (B : Beam I) (d : ℝ) (w : X → V₀) (χ : X → ℝ) (σ : Bool) (x : X) :=
  multiplier B d χ σ x ⬝ᵥ w x

lemma issue_zero {B : Beam I} {d : ℝ} {w : X → V₀} {χ : X → ℝ}
    {σ : Bool} {x : X} (k : w x = 0 ∨ χ x = 0) :
    issue B d w χ σ x = 0 := by
  rcases k with h|h <;> simp [issue,multiplier,h]

lemma silence (k : ¬ Active w χ x) :
    Ev (∀ σ, issue B d w χ σ =ᶠ[𝓝 x] 0) := by
  filter_upwards [ev_not.mpr k] with i k σ
  rcases not_and_or.mp k with a|a
  · exact (notMem_tsupport_iff_eventuallyEq.mp a).mono fun _ e => issue_zero (.inl e)
  · exact (notMem_tsupport_iff_eventuallyEq.mp a).mono fun _ e => issue_zero (.inr e)

namespace Piece
variable (p : Piece W B δ d s L m clock w χ)
include p

lemma here (h : Active w χ x) : Page (d/1024) x :=
  (h.and p.room).mono fun k => k.2 x k.1.1

lemma outside (h : Active w χ x) : Exterior W x :=
  spaced_rim p.P (by ugrow [(p.reach x h).1,p.P.seam])

lemma small (h : Active w χ x) : rr W.K x ≺ 1 := by
  have k := p.here h
  unfold Page at k
  ugrow [k,radius_le x,p.area',rim (p.outside h)]

lemma data (h : Active w χ x) : Beam.At W B x := by
  have k := p.here h
  unfold Page at k
  exact p.toStudio.data (by ugrow [k])

lemma factor (h : Active w χ x) (σ : Bool) :
    Screen W x 1 (multiplier B d χ σ) := by
  have k := p.outside h
  have m := p.mild ((rim_eye (σ := σ) k).1.mono And.left)
  have a := through_eye k p.area'.2.2 m.mass
  unfold Screen Magnify multiplier
  simp only [div_eq_mul_inv]
  refine ((((p.cut x).mul (JAt.const (A := 1) (by ugrow []))).mul
    (a.inv ?_ ?_)).smul ((p.data h).coeff k σ)).mono (by ugrow [])
  all_goals simp only [zoom_zero,limb,Function.comp_apply]; ugrow [m.rate]

lemma crude :
    ∃ A : Hy ℝ, (A ≲[W.poly] 1) ∧ ∀ x : Hy X, ∀ σ : Bool,
      Magnify W.sub (h W) (h W) x A (issue B d w χ σ) := by
  obtain ⟨A,a,k⟩ := p.input.crude
  refine ⟨A,a,fun x σ => ?_⟩
  by_cases act : Active w χ x
  · have t := (p.reach x act).1
    exact (sj_dot ((p.factor act σ).shrink (by ugrow []) (rr_ne ..)
      (by ugrow [axes W]) (by ugrow [t,p.P.seam,rim (p.outside act)])) (k x)).mono
        (by ugrow [])
  · exact Magnify.local_eq (u := fun _ => 0) JAt.zero
      ((silence act).mono fun k => k σ)

lemma smooth :
    Ev (∀ σ : Bool, ContDiff ℝ ∞ (issue B d w χ σ)) := by
  obtain ⟨_,_,k⟩ := p.crude
  simp only [contDiff_iff_contDiffAt]
  exact ev_each fun σ => ev_forall.mpr fun x =>
    (k x σ).cd (by ugrow [axes W]) (by ugrow [axes W])

end Piece

section
open SmoothBranching.Extensions
variable {p f : X → I → ℝ} {x : X}

lemma pd_dot (a : DifferentiableAt ℝ p x) (b : DifferentiableAt ℝ f x) (i : Fin 4) :
    pd i (fun x => p x ⬝ᵥ f x) x = pd i p x ⬝ᵥ f x + p x ⬝ᵥ pd i f x := by
  have c := differentiableAt_pi.mp a
  have d := differentiableAt_pi.mp b
  unfold dotProduct
  rw [pd_fun_sum (φ := fun j x => p x j * f x j) (fun j _ => (c j).mul (d j))]
  simp only [pd_fun_mul (c _) (d _),pd_apply a,pd_apply b,Finset.sum_add_distrib]

lemma dot_diff (a : DifferentiableAt ℝ p x) (b : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun x => p x ⬝ᵥ f x) x :=
  DifferentiableAt.fun_sum fun _ _ =>
    (differentiableAt_pi.mp a _).mul (differentiableAt_pi.mp b _)

lemma dot_box (a : ContDiffAt ℝ ∞ p x) (b : ContDiffAt ℝ ∞ f x) (g : Mat4) :
    boxJet g (hess (fun x => p x ⬝ᵥ f x) x) =
      p x ⬝ᵥ boxJet g (hess f x) +
      ∑ i, ∑ j, g i j *
        (hess p x i j ⬝ᵥ f x + pd j p x ⬝ᵥ pd i f x + pd i p x ⬝ᵥ pd j f x) := by
  simp only [boxJet,dotProduct_sum,dotProduct_smul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have e : pd j (fun x => p x ⬝ᵥ f x) =ᶠ[𝓝 x]
      fun x => pd j p x ⬝ᵥ f x + p x ⬝ᵥ pd j f x :=
    ((evdf a).and (evdf b)).mono fun _ h => pd_dot h.1 h.2 j
  have u := a.differentiableAt (by decide)
  have v := b.differentiableAt (by decide)
  have c := (a.pd (m := ∞) j (by decide)).differentiableAt (by decide)
  have d := (b.pd (m := ∞) j (by decide)).differentiableAt (by decide)
  rw [hess,e.pd_eq,pd_fun_add (dot_diff c v) (dot_diff u d),
    pd_dot c v,pd_dot u d]
  simp only [hess,smul_eq_mul]
  ring
end

omit [NormedSpace ℝ E] in
lemma cost_hess (g : Hy (Hess E)) (i j : Fin 4) : ‖g i j‖ ≲ ‖g‖ := by
  ugrow [coord g i,coord (g i) j]

lemma cost_pd (f : Hy (X → E)) (x : Hy X) (i : Fin 4) :
    ‖pd i f x‖ ≲ ‖grad f x‖ := coord (grad f x) i

lemma cost_matrix (g : Hy Mat4) (i j : Fin 4) : g i j ≲ ‖g‖ := by
  have h : ‖g i j‖ ≲ ‖g‖ := cost_hess g i j
  ugrow [h]

lemma cost_fault (g : Hy Mat4) : ‖g‖ ≲ ‖fault g‖+1 := by
  have e : Ev (‖g‖ ≤ ‖fault g‖ + ‖eta 4‖) := .of_forall (norm_le_norm_sub_add ..)
  ugrow [e]

lemma screen_dot {p : Hy (X → V₀)} {M : Hy ℝ} {g : Hy Mat4}
    (a : Screen W x 1 p)
    (small : rr W.K x ≲[W.sub] 1)
    (sm : Ev (ContDiffAt ℝ ∞ w x))
    (gn : ‖g‖ ≲[W.sub] 1)
    (low : ‖w x‖ ≲[W.sub] M)
    (dw : rr W.K x * ‖grad w x‖ ≲[W.sub] M)
    (wave : rr W.K x ^ 2 * ‖boxJet g (hess w x)‖ ≲[W.sub] M) :
    let f : Hy (X → ℝ) := fun y => p y ⬝ᵥ w y
    (rr W.K x * ‖grad f x‖ ≲[W.sub] M) ∧
    rr W.K x ^ 2 * boxJet g (hess f x) ≲[W.sub] M := by
  dsimp only
  have t : Ev ((1:ℝ) ≠ 0) := by ugrow []
  have r := rr_ne W x
  have cd := (a.cd t r).and sm
  constructor
  · refine cost_pi fun i => ?_
    change rr W.K x * ‖pd i (fun y => p y ⬝ᵥ w y) x‖ ≲[_] _
    have e := cd.mono fun h => pd_dot (h.1.differentiableAt (by decide))
      (h.2.differentiableAt (by decide)) i
    ugrow [e,a.value,(a.pd_le t r small i).value,low,dw,cost_pd w x i,
      cost_dot (pd i p x) (w x),cost_dot (p x) (pd i w x)]
  · have e := cd.mono fun h => dot_box h.1 h.2 g
    have col i j : rr W.K x^2 * (pd j p x ⬝ᵥ pd i w x) ≲[W.sub] M := by
      ugrow [cost_dot (pd j p x) (pd i w x),(a.pd_le t r small j).value,dw,cost_pd w x i]
    pick_terms in e with i hi j hj
    ugrow [e,hi,hj,cost_dot (p x) (boxJet g (hess w x)),wave,a.value,cost_matrix g i j,gn,
      col i j,col j i,cost_dot (hess p x i j) (w x),low,
      (a.hess t r small).value,cost_hess (hess p x) i j]

structure Health (W : Scale) (s L : Hy ℝ) (g : Hy Cloth)
    (p : Hy (X → ℝ)) (z : Hy Z) (M : Hy ℝ) : Prop where
  cap : R W z.1 ≲[W.sub] L
  low : p (ray z) ≲[W.sub] M
  win : R W z.1 * p (ray z) ≲[W.sub] L*s^8*M
  dp : R W z.1 * ‖grad p (ray z)‖ ≲[W.sub] M
  wave : R W z.1 ^ 2 * boxJet (g z) (hess p (ray z)) ≲[W.sub] M

namespace Piece
variable (p : Piece W B δ d s L m clock w χ)
include p

lemma home (hz : Ev (round z)) (act : Active w χ (ray z)) :
    Here d z := by
  filter_upwards [hz,p.here act,p.area'.1] with i hz k d
  linarith [sizeZ_ray hz]

lemma healthy (σ : Bool) :
    Disk W fun z M => Active w χ (ray z) →
      Health W s L (cloth B d) (issue B d w χ σ) z M := by
  drum [disk_round,disk_pull p.input.bounds] with z M hz k act
  rcases k with ⟨N,ratio,low,dw,wave,tiny⟩
  have r := rim_ray hz (p.outside act)
  have n : N ≐ M := by ugrow [ratio,r]
  have a := p.factor act σ
  have small := p.small act
  have data := p.data act
  have gn : ‖B.G (ray z)‖ ≲[W.sub] 1 := by
    have cost : ‖fault (B.G (ray z))‖ ≲[W.sub] rr W.K (ray z)+W.a^2 := data.metric.value
    ugrow [cost,small,W.a_sub,cost_fault (B.G (ray z))]
  obtain ⟨dp,box⟩ := screen_dot a (by ugrow [small])
    (p.input.sm.mono fun h => h.1.contDiffAt) gn low dw wave
  have e : Ev (boxJet (cloth B d z) (hess (issue B d w χ σ) (ray z)) =
      boxJet (B.G (ray z)) (hess (issue B d w χ σ) (ray z))) :=
    (p.agrees (p.home hz act)).mono fun h => by rw [h]
  have reach : (1 ≲[W.sub] L) ∨ R W z.1 ≲[W.sub] L*s^8 :=
    (p.reach _ act).2.imp_right fun h => by ugrow [h,r.1,rim (p.outside act)]
  constructor
  · rcases reach with b|b <;> ugrow [b,small,r,p.P.gain]
  · unfold issue
    ugrow [low,n,a.value,cost_dot (multiplier B d χ σ (ray z)) (w (ray z))]
  · unfold issue
    rcases reach with b|b <;>
      ugrow [b,r.1,low,tiny,n,a.value,cost_dot (multiplier B d χ σ (ray z)) (w (ray z))]
  · unfold issue
    ugrow [dp,n,r.1]
  · unfold issue at *
    ugrow [e,box,n,r.1]

end Piece

structure Basket where
  cloth : Cloth
  d : ℝ
  issue : Bool → X → ℝ

namespace Basket

def keep (b : Basket) (f : Bool → Z → ℝ) (z : Z) :=
  if sizeZ z ≤ b.d/4 then f (branch z) z else 0
def fruit (b : Basket) := b.keep (fun σ => b.issue σ ∘ ray)
def cover (b : Basket) := b.keep (fun σ => endcap b.cloth (b.issue σ))
def profile (b : Basket) := cargo b.cloth b.fruit

section
variable {b : Basket} {z : Z}

lemma tail (hd : 0 < b.d) (k : b.d/2 < z.1 ∨ b.d < |tau z|) :
    b.fruit z = 0 ∧ b.cover z = 0 := by
  have e : ¬ sizeZ z ≤ b.d/4 := by
    intro h
    obtain ⟨a,p⟩ := max_le_iff.mp h
    rcases k with k|k
    · linarith [le_abs_self z.1]
    · unfold tau at k; linarith [abs_add_le z.2.1 z.1]
  simp [fruit,cover,keep,e]

lemma dry (k : ∀ σ, b.issue σ =ᶠ[𝓝 (ray z)] 0) :
    b.fruit =ᶠ[𝓝 z] 0 ∧ b.cover =ᶠ[𝓝 z] 0 := by
  have all : ∀ᶠ w in 𝓝 z, ∀ σ, b.issue σ =ᶠ[𝓝 (ray w)] 0 :=
    eventually_all.mpr fun σ =>
      sm_ray.continuousAt.tendsto.eventually (k σ).eventually_nhds
  constructor
  · filter_upwards [all] with w hw
    simp [fruit,keep,(hw (branch w)).self_of_nhds]
  · filter_upwards [all] with w hw
    simp [cover,keep,endcap,(hw (branch w)).fderiv_eq (𝕜 := ℝ)]

lemma full {σ : Bool} (s : Side σ z) (k : sizeZ z < b.d/4) :
    b.fruit =ᶠ[𝓝 z] b.issue σ ∘ ray ∧
      b.cover =ᶠ[𝓝 z] endcap b.cloth (b.issue σ) := by
  constructor <;>
    filter_upwards [sizeZ_ct.continuousAt.eventually (gt_mem_nhds k),branch_near s.ne] with w hw a
  · rw [fruit,keep,ite_eq_left hw.le,a.1,s.branch]
  · rw [cover,keep,ite_eq_left hw.le,a.1,s.branch]

end
end Basket

lemma branch_select (hz : Ev (round z)) (hne : Ev (z.1 ≠ 0)) :
    ∃ σ : Bool, Ev (Side σ z) := by
  have e : Ev (branch z = true) ∨ Ev (branch z = false) :=
    ev_or.mp (.of_forall (by simp))
  rcases e with a|a
  · exact ⟨true,(a.and (hz.and hne)).mono fun p => ⟨p.2.1,p.2.2,p.1⟩⟩
  · exact ⟨false,(a.and (hz.and hne)).mono fun p => ⟨p.2.1,p.2.2,p.1⟩⟩

def basket (B : Beam I) (d : ℝ) (w : X → V₀) (χ : X → ℝ) : Basket :=
  ⟨cloth B d,d,issue B d w χ⟩

namespace Piece
variable (p : Piece W B δ d s L m clock w χ)
include p

local notation "b" => basket B d w χ

omit p in
lemma dry (k : ¬Active w χ (ray z)) :
    Ev ((b).fruit =ᶠ[𝓝 z] 0 ∧ (b).cover =ᶠ[𝓝 z] 0) :=
  (silence k).mono fun h => Basket.dry h

lemma full (hz : Ev (round z)) (act : Active w χ (ray z)) :
    ∃ σ : Bool, Ev ((b).fruit =ᶠ[𝓝 z] issue B d w χ σ ∘ ray ∧
      (b).cover =ᶠ[𝓝 z] endcap (cloth B d) (issue B d w χ σ)) := by
  obtain ⟨σ,s⟩ := branch_select hz (rim_ray hz (p.outside act)).2.2
  refine ⟨σ,?_⟩
  filter_upwards [s,p.here act,p.area'.1] with i s k pos
  exact Basket.full («b» := b) s (show sizeZ z < d/4 by linarith [sizeZ_ray s.round])

lemma fruit_crude :
    ∃ A : Hy ℝ, (A ≲[W.poly] 1) ∧ ∀ z : Hy Z, Ev (round z) → Grain W z A (b).fruit := by
  obtain ⟨A,a,k⟩ := p.crude
  refine ⟨A,a,fun z hz => ?_⟩
  by_cases act : Active w χ (ray z)
  · obtain ⟨σ,e⟩ := p.full hz act
    have s : z.1 ≲ 1 := by
      have r := (p.home hz act).belt
      unfold Belt at r
      ugrow [r,p.area']
    have t : Ev (h W ≠ 0) := by ugrow [axes W]
    exact Lens.localize (Lens.pull hz (by ugrow [axes W]) (k _ σ)
      t t (by ugrow []) (by ugrow [axes W]) (by ugrow [s]))
      (e.mono And.left)
  · exact Lens.localize (f := fun _ => 0) JAt.zero ((dry act).mono And.left)

lemma fruit_goods : Ev (Goods d (b).fruit) := by
  obtain ⟨_,_,k⟩ := p.fruit_crude
  have s : Ev (Sm (b).fruit) :=
    ev_forall.mpr fun z => ev_imp.mpr fun hz => (k z hz).sm (grain_open W)
  filter_upwards [s,p.area'.1] with i s pos
  exact ⟨pos,s,fun _ h => (Basket.tail pos h).1⟩

lemma cover_goods : Ev (Goods d (b).cover) := by
  suffices Ev (Sm (b).cover) by
    filter_upwards [this,p.area'.1] with i s pos
    exact ⟨pos,s,fun _ h => (Basket.tail pos h).2⟩
  refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
  by_cases act : Active w χ (ray z)
  · obtain ⟨σ,e⟩ := p.full hz act
    filter_upwards [e,p.smooth,p.waters.tidy,hz] with i e k t hz
    exact (endcap_sm t hz (k σ).contDiffAt).congr_of_eventuallyEq e.2
  · filter_upwards [dry (B := B) (d := d) act] with i e
    exact contDiffAt_const.congr_of_eventuallyEq e.2

lemma gap (hz : Ev (round z)) (l : Belt (32*m) z.1) : ¬ Active w χ (ray z) := by
  intro act
  apply (show (¬ Ev False) from fun h => by obtain ⟨_,k⟩ := h.exists; exact k)
  filter_upwards [hz,l,(p.reach _ act).1,p.P.seam.1] with i hz l h pos
  linarith [radius_ray hz]

lemma seam :
    Ev (∀ z, round z → |z.1| ≤ 4*m → (b).fruit z = 0 ∧ (b).cover z = 0) :=
  ev_forall.mpr fun z => ev_imp.mpr fun hz => ev_imp.mpr fun l =>
    (dry (p.gap hz (l.and p.P.seam.1 |>.mono fun k => k.1.trans
      (by linarith [k.2])))).mono fun h => ⟨h.1.self_of_nhds,h.2.self_of_nhds⟩

omit p in
lemma dap_zero {z : Z} {f : Z → ℝ} (g : Cloth) (k : f =ᶠ[𝓝 z] 0) :
    dap g f z = 0 := by
  have a (i j) : O i (O j f) z = 0 :=
    (dz_congr (show O j f =ᶠ[𝓝 z] (fun _ => 0) from
      k.eventually_nhds.mono fun _ h => (dz_congr h).trans (dz_const 0))).trans (dz_const _)
  simp [dap,lap,a]

lemma feed : Feed W d s L m (cloth B d) (b).fruit (b).cover := by
  refine ⟨p.fruit_goods,p.cover_goods,p.fruit_crude,p.seam,?_⟩
  have q : Disk W (fun z M => ∀ σ : Bool, Active w χ (ray z) →
      Health W s L (cloth B d) (issue B d w χ σ) z M) := by
    apply Disk.all
    exact p.healthy
  drum [disk_round,q] with z M hz q
  by_cases act : Active w χ (ray z)
  swap
  · have e : Ev ((b).fruit z = 0 ∧ Dt (b).fruit z = 0 ∧ (b).cover z = 0 ∧
        dap (cloth B d) (b).fruit z + D (cloth B d) (b).cover z = 0) := by
      filter_upwards [dry (B := B) (d := d) act] with i k
      refine ⟨k.1.self_of_nhds,(dz_congr k.1).trans (dz_const 0),k.2.self_of_nhds,?_⟩
      rw [dap_zero _ k.1,zero_add]
      exact (dz_congr k.2).trans (dz_const 0)
    exact ⟨by ugrow [e],by ugrow [e],by ugrow [e],by ugrow [e]⟩
  obtain ⟨σ,k⟩ := p.full hz act
  let f : Hy (X → ℝ) := issue B d w χ σ
  have e : Ev ((b).fruit z = f (ray z) ∧ Dt (b).fruit z = grad f (ray z) 0 ∧
      (b).cover z = endcap (cloth B d) f z ∧
      dap (cloth B d) (b).fruit z + D (cloth B d) (b).cover z =
        dap (cloth B d) (f ∘ ray) z + D (cloth B d) (endcap (cloth B d) f) z) := by
    filter_upwards [k,p.fruit_goods,hz,p.smooth] with i k j hz h
    exact ⟨k.1.self_of_nhds,(dz_congr k.1).trans (dt_pull (h σ).contDiffAt),
      k.2.self_of_nhds,
      congrArg₂ (· + ·) (dap_on _ hz j.sm (fun _ _ => (h σ).contDiffAt.comp _ sm_ray)
        (k.1.mono fun _ e _ => e)) (dz_congr k.2)⟩
  have a : Health W s L (cloth B d) f z M := q σ act
  have r := (rim_ray hz (p.outside act)).2
  have u := p.home hz act
  have l : Belt (32*d) z.1 :=
    (u.belt.and p.area'.1).mono fun j => j.1.trans (by linarith [j.2])
  have t := p.mild hz
  have cost := dap_est (f := f) (A := M) («b» := W.sub)
    (p.waters.tidy.and ((p.frame hz r.2 u).light.and
      (r.2.and (p.smooth.mono fun h => h σ))))
    (fun i j => by ugrow [(t.check i j).value])
    (by ugrow [t.stern.value])
    (by ugrow [(t.D_cost l t.stern).value,r.1])
    (by ugrow [a.dp,r.1])
    (by ugrow [a.wave,r.1])
  exact ⟨by ugrow [e,a.win],by ugrow [e,a.dp,rat (grad f (ray z)) 0],
    by ugrow [e,cost.1,r.1,a.cap],by ugrow [e,cost.2,a.cap]⟩

lemma trip : Voyage W d s L m (cloth B d) (b).fruit (b).cover (b).profile :=
  journey p.P p.waters p.feed
end Piece

namespace Studio
variable (p : Studio W B δ d s clock w)
include p

lemma clock_sm (hx : ‖x‖ ≲ d) : Ev (DifferentiableAt ℝ clock x) :=
  (p.patch.clock x (by ugrow [p.area,hx])).1.mono fun h => h.differentiableAt (by decide)

lemma clock_rate (hx : ‖x‖ ≲ d) (v : Hy X) :
    fderiv ℝ clock x v - v 0 ≺₀ ‖v‖ := by
  have h : ‖grad clock x - T‖ ≺ 1 := by
    simpa only [T,dist_eq_norm] using near_nhds_iff.mp (p.patch.clock x (by ugrow [p.area,hx])).2
  have e : Ev (fderiv ℝ clock x v - v 0 = v ⬝ᵥ (grad clock x - T)) :=
    .of_forall (fun [_] => by rw [fdx,dotProduct_sub,T_eq,dotProduct_single,mul_one]; rfl)
  ugrow [e,cost_dot v (grad clock x - T),h]

lemma clock_bound (hx : ‖x‖ ≲ d) : Ev (‖fderiv ℝ clock x‖ ≤ 2) := by
  have k : Ev (∀ v, ‖fderiv ℝ clock x v‖ ≤ 2*‖v‖) := ev_forall.mpr fun v => by
    have l : Ev (|fderiv ℝ clock x v - v 0| ≤ ‖v‖) := by ugrow [p.clock_rate hx v]
    filter_upwards [l] with i l
    calc
      _ ≤ _ := norm_le_norm_sub_add _ (v 0)
      _ ≤ ‖v‖ + ‖v‖ := add_le_add l (norm_le_pi_norm _ _)
      _ = _ := by ring
  exact k.mono fun h => ContinuousLinearMap.opNorm_le_bound _ (by norm_num) h

lemma clock_lip :
    Ev (∀ x y : X, ‖x‖ ≤ d → ‖y‖ ≤ d → clock y - clock x ≤ 2*‖y-x‖) := by
  have k : Ev (∀ x ∈ Metric.closedBall (0:X) d,
      DifferentiableAt ℝ clock x ∧ ‖fderiv ℝ clock x‖ ≤ 2) := by
    simp only [Metric.mem_closedBall,dist_zero_right]
    exact ev_forall.mpr fun x => ev_imp.mpr fun h =>
      (p.clock_sm (by ugrow [h])).and (p.clock_bound (by ugrow [h]))
  filter_upwards [k] with i k x y hx hy
  exact (le_abs_self _).trans ((convex_closedBall (0:X) d).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (k z hz).1) (fun z hz => (k z hz).2)
    (by simpa using hx) (by simpa using hy))

lemma ray_speed (hz : Ev (round z)) :
    ‖D (cloth B d) ray z‖ ≲ 1 := by
  by_cases a : Ev (z.1 ≠ 0)
  · have e := a.mono fun h => congrArg norm (D_ray (cloth B d) h)
    ugrow [e,(p.mild hz).helm.value]
  · have k : Ev (‖D (cloth B d) ray z‖ = ‖Pv z‖) := by
      filter_upwards [ev_not.mpr a] with i a
      simp [D_eq,dr_ray,dt_ray,drift,not_not.mp a,Pv]
    ugrow [k,P_cost hz]

lemma falls :
    Ev (∀ z, round z → sizeZ z ≤ d →
      DifferentiableAt ℝ clock (ray z) ∧
      fderiv ℝ clock (ray z) (D (cloth B d) ray z) ≤ -1/2) := by
  refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ev_imp.mpr fun h =>
    (p.clock_sm (Here.ray_bound h hz)).and ?_
  have k : Ev (|fderiv ℝ clock (ray z) (D (cloth B d) ray z) -
      D (cloth B d) ray z 0| ≤ 1/2) := by
    ugrow [p.ray_speed hz,p.clock_rate (Here.ray_bound h hz) (D (cloth B d) ray z)]
  filter_upwards [k] with i k
  have a : D (cloth B d) ray z 0 = -1 := by simp [D,dz_ray,wind_eq]
  rw [a] at k
  linarith [(abs_le.mp k).2]

end Studio

lemma elapsed {g : Cloth} (t : Tidy g) {clock : X → ℝ}
    {d : ℝ} {z : Z} {s : ℝ} (hz : round z)
    (k : ∀ w, round w → sizeZ w ≤ d →
      DifferentiableAt ℝ clock (ray w) ∧ fderiv ℝ clock (ray w) (D g ray w) ≤ -1/2)
    (hs : 0 ≤ s) (lo : sizeZ z ≤ d) (hi : sizeZ (sail g z s) ≤ d) :
    clock (ray (sail g z s)) ≤ clock (ray z) - s/2 := by
  rcases hs.eq_or_lt with e|e
  · simp [← e,sail_zero]
  let f r := clock (ray (sail g z r))
  let v r := fderiv ℝ clock (ray (sail g z r)) (D g ray (sail g z r))
  have rate (r : ℝ) (hr : r ∈ Icc 0 s) : HasDerivAt f (v r) r ∧ v r ≤ -1/2 := by
    obtain ⟨a,b⟩ := k _ (t.unit hz r) (by
      simp only [sail,sizeZ,max_le_iff,abs_le] at lo hi ⊢
      constructor <;> constructor <;> linarith [hr.1,hr.2])
    exact ⟨a.hasFDerivAt.comp_hasDerivAt r
      (sm_ray.df.hasFDerivAt.comp_hasDerivAt r (t.rate hz r)),b⟩
  obtain ⟨r,h,q⟩ := exists_hasDerivAt_eq_slope f v e
    (fun x h => (rate _ h).1.continuousAt.continuousWithinAt)
    (fun _ h => (rate _ (Ioo_subset_Icc_self h)).1)
  rw [sub_zero] at q
  have a := (div_le_iff₀ e).mp (q.symm.trans_le (rate r (Ioo_subset_Icc_self h)).2)
  simp only [f,sail_zero] at a
  linarith

namespace Piece
variable (p : Piece W B δ d s L m clock w χ)
include p

local notation "b" => basket B d w χ

lemma loaded :
    Ev (∀ z, round z → (b).fruit z ≠ 0 →
      sizeZ z ≤ d ∧ 64*m ≤ |z.1| ∧ 0 < clock (ray z)) := by
  refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ev_imp.mpr fun n => ?_
  by_cases a : Active w χ (ray z)
  swap
  · exact (n.and (dry a)).mono fun k => (k.1 k.2.1.self_of_nhds).elim
  obtain ⟨σ,e⟩ := p.full hz a
  filter_upwards [n,e,p.home hz a,(p.reach _ a).1,hz,p.input.past]
    with i n e h r hz pst
  exact ⟨h,r.trans_eq (radius_ray hz),lt_of_not_ge fun k =>
    n (e.1.self_of_nhds.trans (issue_zero (.inl (pst _ k))))⟩

lemma delayed :
    Ev (∀ z, round z → sizeZ z ≤ d →
      (clock (ray z) ≤ 0 ∨ (z.1 = 0 ∧ clock (ray z) ≤ 32*m)) →
      (b).profile z = 0) := by
  filter_upwards [p.loaded,p.falls,p.waters.tidy] with i load fall t z hz u clk
  apply neg_eq_zero.mpr
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro s hs
  change (b).fruit (sail (cloth B d) z s) = 0
  by_contra n
  obtain ⟨v,r,c⟩ := load _ (t.unit hz s) n
  have a := elapsed t hz fall hs u v
  change 0 ≤ s at hs
  rcases clk with clk|⟨e,clk⟩
  · linarith
  · simp [sail,e,abs_of_nonneg hs] at r
    linarith

lemma early :
    Ev (∀ x, ‖x‖ ≤ δ → clock x ≤ 0 → ∀ z, round z → z.1 = 0 →
      ‖ray z - x‖ ≤ 8*m → (b).profile z = 0) := by
  have h : Ev (0 < m ∧ δ ≤ d ∧ 2*(8*m+δ) ≤ d) := by
    filter_upwards [p.P.seam.1,p.area.2,p.patch.small.1,
      (show Ev (64*m ≤ d) by ugrow [p.P.margin,p.area'])]
      with i a c t k
    exact ⟨a,by linarith,by linarith⟩
  filter_upwards [h,p.clock_lip,p.delayed] with i h k a x hx c z hz e l
  have n : ‖ray z‖ ≤ 8*m+δ := (norm_le_norm_sub_add _ x).trans (add_le_add l hx)
  refine a z hz ((sizeZ_ray hz).trans ?_) (.inr ⟨e,?_⟩)
  · linarith [h.2.2]
  · linarith [k x (ray z) (hx.trans h.2.1) (by linarith [h.2.2,norm_nonneg (ray z)]),h.1]

lemma equation (σ : Bool) :
    Ev (∀ z, Side σ z → D (cloth B d) (b).profile z = issue B d w χ σ (ray z)) := by
  refine ev_forall.mpr fun z => ev_imp.mpr fun s => ?_
  by_cases a : Active w χ (ray z)
  · filter_upwards [s,p.here a,p.area'.1,p.trip.eqn] with i s k l h
    exact (h _ s.round).trans
      (Basket.full («b» := b) s (show sizeZ z < d/4 by
        linarith [sizeZ_ray s.round])).1.self_of_nhds
  · filter_upwards [s,dry (B := B) (d := d) a,silence (B := B) (d := d) a,p.trip.eqn]
      with i s k u h
    exact (h _ s.round).trans (k.1.self_of_nhds.trans (u σ).self_of_nhds.symm)

end Piece

abbrev earing (B : Beam I) (d : ℝ) (w : X → V₀) (χ : X → ℝ) (σ : Bool) :=
  limb σ (basket B d w χ).profile

abbrev Loupe (W : Scale) (x : Hy X) (A : Hy ℝ) (f : Hy (X → E)) :=
  Magnify W.sub (h W) (W.K⁻¹ ^ 2) x A f

lemma Loupe.sm {A : Hy ℝ} {f : Hy (X → E)}
    (k : Loupe W x A f) : Ev (ContDiffAt ℝ ∞ f x) :=
  k.cd (by ugrow [axes W]) (by ugrow [axes W])

lemma Studio.eye_here (p : Studio W B δ d s clock w)
    (u : Page δ x) (hx : Ev (0 < radius x)) (σ : Hy Bool) :
    Here d (eye σ x) :=
  p.page ((hx.and u).mono fun k => by change ‖ray (eye σ x)‖ ≤ δ; rw [ray_eye k.1]; exact k.2)
    (hx.mono fun k => eye_round k _)

namespace Piece
variable (p : Piece W B δ d s L m clock w χ)
include p

local notation "Y" => earing B d w χ
local notation "y" => Basket.profile (basket B d w χ)

lemma earing_past (u : Page δ x) (hx : Ev (0 < radius x)) (σ : Bool) :
    Ev (clock x ≤ 0 → Y σ x = 0) := by
  filter_upwards [hx,p.eye_here u hx σ,p.delayed] with i hx u k h
  exact k _ (eye_round hx σ) u (.inl (by rw [ray_eye hx]; exact h))

lemma earing_zoom :
    ∃ A : Hy ℝ, (A ≲[W.poly] 1) ∧ ∀ (x : Hy X), Page δ x → Exterior W x →
      ∀ σ : Bool, Loupe W x A (Y σ) := by
  obtain ⟨A,a,k⟩ := p.trip.crude
  refine ⟨A,a,fun x u h σ => ?_⟩
  have r := rim h
  have hx := r.mono And.left
  refine Lens.exit hx (k _ (hx.mono fun h => eye_round h _) (p.eye_here u hx σ).belt)
    (grain_open W) ?_ ?_ ?_ ?_
  all_goals ugrow [r,axes W]

lemma earing_sm (hx : Ev (0 < radius x)) (σ : Bool) :
    Ev (ContDiffAt ℝ ∞ (Y σ) x) :=
  (hx.and p.trip.goods).mono fun k => Side.limb_cd k.2.sm k.1 σ

/-- The transport identity producing our target. -/
lemma earing_law (u : Page δ x) (hx : Ev (0 < radius x)) (σ : Bool) :
    Ev (2 * (((B.Q x).a *ᵥ grad (cone σ) x) ⬝ᵥ grad (Y σ) x)
      = χ x * (B.coeff σ x ⬝ᵥ w x)) := by
  have v := p.eye_here u hx σ
  have f := p.frame (hx.mono fun h => eye_round h _) (hx.mono fun h => eye_ne h _) v
  filter_upwards [hx,p.equation σ,p.trip.goods,f.light,p.agrees v] with i hx k h f e
  rw [ray_eye hx] at e
  have g := (side_eye hx σ).d h.sm (cloth B d)
  rw [k _ (side_eye hx σ),ray_eye hx] at g
  change 2 * ((B.G x *ᵥ _) ⬝ᵥ _) = _
  rw [eye_grad hx,← e,f.lead,smul_dotProduct]
  change 2 * (_ • (helm (cloth B d) (eye σ x) ⬝ᵥ grad (limb σ y) x)) = _
  rw [← g,issue,multiplier,smul_dotProduct]
  simp only [smul_eq_mul,limb,Function.comp_apply]
  field_simp [f.ne]

end Piece

lemma Side.other {z : Z} {σ : Bool} (s : Side σ z) : Side (!σ) (mirror z) := by
  have e := side_eye s.pos (!σ)
  rwa [← eye_mirror,s.eye] at e

lemma disk_side {P : Hy X → Hy ℝ → Prop} {σ : Bool}
    (h : Disk W (fun z M => Ev (Side σ z) → P (ray z) M)) :
    Disk W (fun z M => P (ray z) M) := by
  drum [disk_round,disk_ne,h,h.reflect] with z M hz n a b
  obtain ⟨j,s⟩ := branch_select hz n
  by_cases e : σ = j
  · exact a (by rw [e]; exact s)
  · have t : σ = !j := by revert e; cases σ <;> cases j <;> simp
    simp only [ray_mirror] at b
    exact b (by rw [t]; exact s.mono fun h => h.other)

structure EaringCost (W : Scale) (s L : Hy ℝ) (g : Hy Mat4) (x : Hy X) (M : Hy ℝ)
    (f : Hy (X → ℝ)) : Prop where
  low : f x ≲[W.sub] L*s^8*M
  grad : rr W.K x * ‖grad f x‖ ≲[W.sub] (L + rr W.K x)*M
  wave : rr W.K x^2 * boxJet g (hess f x) ≲[W.sub] (L + rr W.K x)*M
  hess : rr W.K x^2 * ‖hess f x‖ ≲[W.sub] W.K*rr W.K x*((L + rr W.K x)*M)

namespace Piece
variable (p : Piece W B δ d s L m clock w χ)
include p
local notation "Y" => earing B d w χ
local notation "y" => Basket.profile (basket B d w χ)

lemma issue_cost (σ : Bool) :
    Disk W (fun z M =>
      (issue B d w χ σ (ray z) ≲[W.sub] M) ∧
      R W z.1 * ‖grad (issue B d w χ σ) (ray z)‖ ≲[W.sub] M) := by
  drum [p.healthy σ] with z M k
  by_cases a : Active w χ (ray z)
  · exact ⟨(k a).low,(k a).dp⟩
  · have e : Ev (issue B d w χ σ (ray z) = 0 ∧ ‖grad (issue B d w χ σ) (ray z)‖ = 0) := by
      filter_upwards [silence (B := B) (d := d) a] with i e
      refine ⟨(e σ).self_of_nhds,?_⟩
      rw [norm_eq_zero]
      ext
      simp [grad,pd,(e σ).fderiv_eq (𝕜 := ℝ)]
    exact ⟨by ugrow [e],by ugrow [e]⟩

lemma dhelm (hz : Ev (round z)) (u : Here d z) (k : Exterior W (ray z))
    (σ : Bool) (i : Fin 4) :
    z.1 * ‖pd i (limb σ (helm (cloth B d))) (ray z)‖ ≲[W.sub] 1 := by
  have a := through_eye k p.area'.2.2
    (p.mild ((rim_eye (σ := σ) k).1.mono And.left)).helm
  have r := rim_ray hz k
  have b := (a.pd_le (by ugrow []) (rr_ne ..) (by ugrow [p.tiny u,r]) i).value
  ugrow [b,r]

omit p in
lemma time_est {f : Hy (Z → ℝ)} {M : Hy ℝ} (n : Readout W s L f z M) :
    (Dt (Dt f) z ≲[W.sub] W.K*M) ∧
    (∀ i, O i (Dt f) z ≲[W.sub] W.K*L*s^4*M) := by
  have a : Dt (Dt f) z ≲[W.sub] W.K^1*M := n.speed 1
  refine ⟨by ugrow [a],fun i => ?_⟩
  have b : O i (Dt f) z ≲[W.sub] W.K^1*L*s^4*M := n.o 1 i
  ugrow [b]

lemma earing_disk (σ : Bool) :
    Disk W (fun z M => Page δ (ray z) → Exterior W (ray z) →
      EaringCost W s L (B.G (ray z)) (ray z) M (Y σ)) := by
  refine disk_side (P := fun x M => Page δ x → Exterior W x →
    EaringCost W s L (B.G x) x M (Y σ)) (σ := σ) ?_
  drum [disk_round,p.trip.disk,p.issue_cost σ] with z M hz n a t l k
  have u := p.page l hz
  have r := rim_ray hz k
  have f := p.frame hz r.2.2 u
  have n : Readout W s L y z M := n.1 u.belt
  have costs : Ev (0 < L ∧ 0 < rr W.K (ray z)) :=
    p.P.extent.1.and (by ugrow [rr_size W (ray z)])
  obtain ⟨g,wave,h⟩ := limb_est
    (B := (L + rr W.K (ray z))*M)
    (C := W.K*rr W.K (ray z)*((L + rr W.K (ray z))*M)) f
    (t.and ((p.trip.goods.mono fun h => h.sm).and (p.waters.tidy.and (p.equation σ))))
    (p.dhelm hz u k σ)
    (by ugrow [n.time,r,costs])
    (fun i => by ugrow [n.rot i,costs,p.P.gain])
    (fun i j => by ugrow [n.twice i j,costs])
    (by ugrow [a.1,r,costs])
    (by ugrow [a.2,r,costs])
    (by ugrow [(time_est n).1,r,costs])
    (fun i => by ugrow [(time_est n).2 i,r,costs,p.P.gain])
    (by ugrow [rr_size W (ray z),axes W])
  unfold earing
  constructor
  · have e := t.mono fun k => k.on_ray y
    ugrow [e,n.zero]
  · ugrow [g,r]
  · have e := (p.agrees u).mono fun k =>
      congrArg (fun a => boxJet a (hess (limb σ y) (ray z))) k
    ugrow [e,wave,r]
  · ugrow [h,r]

end Piece

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus.Drum
