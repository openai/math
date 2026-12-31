module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Archive.Focus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Archive.Pages

/-!
# G archive: reading spacetime and pencil

On macro spacetime the translation for our drawing calculus can be
any integral number of periods in time. On the photon band we'll
also allow integral longitude turns. Thus real tests will be able to
use the entire range of arguments.

Here are basic operations and all we need for the pencil score.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Archive

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open ZoomCalc Ultra AxK
open scoped FastInstances Matrix
open scoped Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

def dt (t : ℝ) : V 4 := tx t 0
def dp (b : Ticks ℝ) (t φ : ℝ) : TS ℝ :=
  (t/b.m, vec3 φ 0 0, 0)

theorem dt_zero : dt 0 = 0 := by ext i; fin_cases i <;> rfl
theorem dp_zero (b : Ticks ℝ) : dp b 0 0 = 0 := by
  have : vec3 (0:ℝ) 0 0 = 0 := by ext i; fin_cases i <;> rfl
  simp only [dp,this,zero_div]
  rfl

theorem slide_zero (p : ℝ) : Slides p 0 := ⟨0,by simp⟩

variable [Zoom] {s : Seed K} {u : Hy (Seed ℝ)} {t φ : Hy ℝ}

structure Plate (s : Seed K) (u : Hy (Seed ℝ)) (t : Hy ℝ) : Prop extends Printed s u where
  slide : Ev (Slides u.period t)

structure Strip (s : Seed K) (u : Hy (Seed ℝ)) (t φ : Hy ℝ) : Prop extends Plate s u t where
  turn : Ev (Slides (2 * Real.pi) φ)

theorem Printed.plate (h : Printed s u) : Plate s u 0 :=
  ⟨h,.of_forall (slide_zero _)⟩

theorem Printed.strip (h : Printed s u) : Strip s u 0 0 :=
  ⟨h.plate,.of_forall (slide_zero _)⟩

theorem Plate.space (h : Plate s u t) : Ev (Slides u.spacePer (dt t)) := by
  filter_upwards [h.slide] with _ h i
  fin_cases i
  · exact h
  all_goals exact slide_zero _

theorem Plate.time (h : Plate s u t) : Ev (Slides (u.period / u.m) (t / u.m)) := by
  filter_upwards [h.slide] with _ h
  obtain ⟨i,hi⟩ := h
  exact ⟨i, by rw [hi, mul_div_assoc]⟩

theorem Strip.opt (h : Strip s u t φ) : Ev (Slides u.optPerR (dp u.toTicks t φ)) := by
  filter_upwards [h.toPlate.time, h.turn] with _ ht hp
  refine ⟨ht,fun i => ?_,fun i => slide_zero _⟩
  fin_cases i
  · exact hp
  all_goals exact slide_zero _

theorem focus_tile
    {A R B S : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [NormedAddCommGroup R] [NormedSpace ℝ R] [Reps A R] [RepsCart A R] [Deck R]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [Reps B S]
    {f : A → B} {g : Hy (R → S)} {x : A} {d p : Hy R}
    (h : Matches f g) (hs : Ev (Slides p d)) (ht : Ev (Tiled p g)) : Focus x d f g := by
  refine ⟨?_⟩
  have he : DrawsAt f g x := ⟨Set.univ,⟨0,Set.subset_univ _⟩,h.models,h.tame⟩
  refine he.congr_raw fun y _ => ?_
  filter_upwards [hs,ht] with _ hs ht using ht.tile hs _

variable {x : KV 4} {y : Hy (V 4)}

structure Spot (x : KV 4) (t : Hy ℝ) (y : Hy (V 4)) : Prop where
  reads : Reads x (y - dt t)

theorem Spot.zero (h : Reads x y) : Spot x 0 y :=
  ⟨by simpa [dt_zero] using h⟩

theorem Spot.of_pair (h : Reads (x 0) (y 0 - t)) (g : Reads (ksp x) (sp y)) : Spot x t y := by
  refine ⟨Fin.cases ?_ ?_⟩
  · exact h
  · intro i
    simpa [dt,tx,sp,ksp] using g.apply i

/-! ## Spacetime coordinates -/

theorem pi2 : Reads (K.pi / 2) (Real.pi / 2) :=
  Reads.pi_const.div (.ofNat 2) (by norm_num)

theorem spaceCoord : Focus x (dt t) ksp sp := by
  refine .pi fun i => (.congr (Focus.ident.apply i.succ) ?_)
  exact fun y _ => .of_forall (by intro; simp [sp,dt,tx])

theorem timeCoord : Focus x (dt t) (fun x => x 0) (fun x => x 0 - t) :=
  Focus.ident.apply 0

theorem Spot.space (h : Spot x t y) : Reads (ksp x) (sp y) :=
  spaceCoord.reads h.reads

theorem Spot.radius (h : Spot x t y) : Reads (srad x) (Ax.srad y) :=
  ((spaceCoord.dot spaceCoord).reads h.reads).sqrt

theorem Spot.z (h : Spot x t y) : Reads (z x) (zR y) :=
  pi2.sub h.radius

theorem radiusFocus (hp : 0 < srad x) : Focus x (dt t) srad Ax.srad :=
  (spaceCoord.dot spaceCoord).sqrt (K.sqrt_pos.mp hp)

theorem dirFocus (hp : 0 < srad x) :
    Focus x (dt t) sdir (fun x => dir (sp x)) :=
  ((radiusFocus hp).inv hp.ne').smul spaceCoord

theorem drFocus (hp : 0 < srad x) : Focus x (dt t) dr Ax.dr :=
  .finCons .zero (dirFocus hp)

theorem zFocus (hp : 0 < srad x) : Focus x (dt t) z zR :=
  .sub (.const pi2) (radiusFocus hp)

theorem omegaFocus (hp : 0 < srad x) : Focus x (dt t) omega omegaR :=
  (radiusFocus hp).cos

theorem axisFocus : Focus x (dt t) axis Ax.axis :=
  .vec4 .zero (spaceCoord.apply 1).neg (spaceCoord.apply 0) .zero

/-! ## Time-dependent rotations -/

theorem radius_rot (a : K) (x : KV 4) :
    srad (rot a x) = srad x := by
  unfold srad
  congr 1
  simp only [dotProduct, Fin.sum_univ_three]
  let b := K.cos a
  let c := K.sin a
  change (b*x 1 - c*x 2) * (b*x 1 - c*x 2) +
    (c*x 1 + b*x 2) * (c*x 1 + b*x 2) + x 3*x 3 =
    x 1*x 1 + x 2*x 2 + x 3*x 3
  have he : c^2 + b^2 = 1 := K.sin_sq_add_cos_sq _
  linear_combination ((x 1)^2 + (x 2)^2) * he

section

variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [NormedAddCommGroup R] [NormedSpace ℝ R] [Reps A R] [RepsCart A R]

structure Angle (a : A) (d : Hy R) (f : A → K) (g : Hy (R → ℝ)) : Prop where
  cos : Focus a d (fun y => K.cos (f y)) (fun y => Real.cos (g y))
  sin : Focus a d (fun y => K.sin (f y)) (fun y => Real.sin (g y))

variable {a : A} {d : Hy R} {f : A → K} {g g' : Hy (R → ℝ)}

theorem Angle.of_slide {δ : Hy ℝ} (h : Focus a d f g') (hs : Ev (Slides (2*Real.pi) δ))
    (he : ∀ y : Hy R, Ev (g y = g' y + δ)) : Angle a d f g where
  cos := h.cos.congr fun y _ => by
    filter_upwards [hs, he y] with _ hs he
    obtain ⟨i,hi⟩ := hs
    rw [he,hi,Real.cos_add_int_mul_two_pi]
  sin := h.sin.congr fun y _ => by
    filter_upwards [hs, he y] with _ hs he
    obtain ⟨i,hi⟩ := hs
    rw [he,hi,Real.sin_add_int_mul_two_pi]

omit [Module K A] [Arcs A] [Cart A] [RepsCart A R] in
theorem Angle.neg (h : Angle a d f g) :
    Angle a d (fun y => -f y) (fun y => -g y) :=
  ⟨by simpa [K.cos_neg] using h.cos,
   by simpa [K.sin_neg] using h.sin.neg⟩

omit [Module K A] [Arcs A] [Cart A] [RepsCart A R] in
theorem Angle.rotSpace {v : A → KV 4} {w : Hy (R → V 4)} (h : Angle a d f g)
    (hv : Focus a d (fun y => ksp (v y)) (fun y => sp (w y))) :
    Focus a d (fun y => ksp (rot (f y) (v y))) (fun y => sp (Ax.rot (g y) (w y))) := by
  refine .pi fun i => ?_
  fin_cases i
  · exact (h.cos.mul (hv.apply 0)).sub (h.sin.mul (hv.apply 1))
  · exact (h.sin.mul (hv.apply 0)).add (h.cos.mul (hv.apply 1))
  · exact hv.apply 2

omit [Module K A] [Arcs A] [Cart A] [RepsCart A R] in
theorem Angle.turnVec {v : A → KV 3} {w : Hy (R → V 3)} (h : Angle a d f g)
    (hv : Focus a d v w) :
    Focus a d (fun y => ksp (rot (f y) (ktx 0 (v y))))
      (fun y => sp (Ax.rot (g y) (tx 0 (w y)))) := by
  apply h.rotSpace
  refine .pi fun i => ?_
  simp only [ksp,ktx,sp,tx,Fin.cons_succ]
  exact hv.apply i

end

omit [Zoom] in
theorem spin_slide {a p z : ℝ} (ha : IsIntegralR (a*p/(2*Real.pi))) (hz : Slides p z) :
    Slides (2*Real.pi) (a*z) := by
  obtain ⟨n,hn⟩ := ha
  obtain ⟨i,hi⟩ := hz
  refine ⟨i*n, ?_⟩
  rw [hi, mul_left_comm, (div_eq_iff (by positivity)).mp hn, Int.cast_mul, mul_assoc]

namespace Plate

variable (h : Plate s u t)
include h

theorem spinAngle :
    Angle x (dt t) (fun x => s.spin * x 0) (fun x => u.spin * x 0) := by
  refine .of_slide ((Focus.const h.dial.spin).mul timeCoord) (δ := u.spin*t) ?_
    (fun _ => .of_forall (by intro; ring))
  filter_upwards [h.dial.raw,h.slide] with _ g hs using spin_slide g.spin_int hs

theorem yawAngle :
    Angle x (dt t) (fun x => s.yaw * x 0 / s.lam) (fun x => u.yaw * x 0 / u.lam) := by
  refine .of_slide (((Focus.const h.dial.yaw).mul timeCoord).div (.const h.dial.lam)
    h.dial.lam_pos.ne') (δ := u.yaw / u.lam * t) ?_ (fun _ => .of_forall (by intro; ring))
  filter_upwards [h.dial.raw,h.slide] with _ g hs
  exact spin_slide (by rw [div_mul_eq_mul_div]; exact g.yaw_int) hs

theorem yWallFocus (hp : 0 < srad x) :
    Focus x (dt t) s.yWall u.yWallR := by
  have hv := (h.yawAngle (x := x)).neg.rotSpace (v := id) (w := id) spaceCoord
  have hr : 0 < srad (rot (-(s.yaw * x 0 / s.lam)) x) := by rwa [radius_rot]
  unfold Ticks.yWall Ticks.yWallR
  simp only [neg_mul, neg_div]
  exact (((hv.dot hv).sqrt (K.sqrt_pos.mp hr)).inv hr.ne').smul hv

/-! ## Seed fields and pencil -/

theorem wallFocus : Focus x (dt t) s.wall u.wall :=
  focus_tile h.wall h.space (h.filed.mono (·.wall))

theorem TFocus : Focus x (dt t) s.T u.T :=
  focus_tile h.T h.space (h.filed.mono (·.T))

theorem clothFocus : Focus x (dt t) s.cloth u.cloth :=
  focus_tile h.cloth h.space (h.filed.mono (·.cloth))

theorem sendFocus : Focus x (dt t) s.send u.send :=
  focus_tile h.send h.space (h.filed.mono (·.send))

theorem recvFocus : Focus x (dt t) s.recv u.recv :=
  focus_tile h.recv h.space (h.filed.mono (·.recv))

theorem potFocus : Focus x (dt t) s.pot u.pot :=
  focus_tile h.pot h.space (h.filed.mono (·.pot))

theorem inkFocus : Focus x (dt t) s.ink u.ink :=
  focus_tile h.ink h.space (h.filed.mono (·.ink))

theorem qWallFocus : Focus x (dt t) s.qWall (fun y => u.qWallR y - t) :=
  (timeCoord.add h.wallFocus).congr fun _ _ => .of_forall (by intro; unfold Booth.qWallR; abel)

theorem gFocus : Focus x (dt t) s.g u.g :=
  (.smul (Focus.two.inv (by norm_num)) (h.clothFocus.add h.clothFocus.transpose))

variable (i : Bool)

theorem pFocus : Focus x (dt t) (s.pen.P i) (fun y => u.pen.P i y - dt t) :=
  (Focus.ident.add (h.sendFocus.apply i)).congr fun _ _ =>
    .of_forall (by intro; simp only [Seed.pen]; abel)

theorem qFocus : Focus x (dt t) (s.pen.Q i) (fun y => u.pen.Q i y - dt t) :=
  (Focus.ident.add (h.recvFocus.apply i)).congr fun _ _ =>
    .of_forall (by intro; simp only [Seed.pen]; abel)

variable (hy : Spot x t y)
include hy

theorem sendSpot : Spot (s.pen.P i x) t (u.pen.P i y) :=
  ⟨(h.pFocus i).reads hy.reads⟩

theorem recvSpot : Spot (s.pen.Q i x) t (u.pen.Q i y) :=
  ⟨(h.qFocus i).reads hy.reads⟩

theorem penTime : Reads (s.pen.q i x) (u.pen.qR i y - t) :=
  (h.recvSpot i hy).reads.apply 0

omit hy h in
theorem spotSub {x' : KV 4} {y' : Hy (V 4)} (h : Spot x t y) (h' : Spot x' t y') :
    Reads (x-x') (y-y') := by simpa using h.reads.sub h'.reads

theorem pq :
    Reads (s.pen.P i (s.pen.Q i x) - x) (u.pen.P i (u.pen.Q i y) - y) :=
  spotSub (h.sendSpot i (h.recvSpot i hy)) hy

theorem qp :
    Reads (s.pen.Q i (s.pen.P i x) - x) (u.pen.Q i (u.pen.P i y) - y) :=
  spotSub (h.recvSpot i (h.sendSpot i hy)) hy

theorem wallDiff (hp : 0 < srad x) :
    Reads (s.pen.Q i x - ktx (s.qWall x) (srad x • s.yWall x))
      (u.pen.Q i y - tx (u.qWallR y) (Ax.srad y • u.yWallR y)) := by
  refine spotSub (h.recvSpot i hy)
    (.of_pair (h.qWallFocus.reads hy.reads) ?_)
  intro j
  simp only [ksp,ktx,sp,tx,Fin.cons_succ]
  exact (hy.radius.smul ((h.yWallFocus hp).reads hy.reads)).apply j

omit hy
variable [TransferTheory]

theorem dq : Focus x (dt t) (s.pen.dq i) (u.pen.dqR i) := by
  refine .pi fun j => ?_
  have p : Focus x (dt t) (s.pen.q i) (fun y => u.pen.qR i y - t) :=
    (h.qFocus i).apply 0
  unfold Pencil.dq Pencil.dqR
  simpa only [fderiv_sub_const] using p.deriv (.basis j)

theorem defect (hp : 0 < srad x) (hg : (s.g x).det ≠ 0)
    (hq : 0 < srad (s.pen.Q i x)) :
    Focus x (dt t) (s.pen.defect s.g i) (u.pen.defectR u.g i) := by
  have hr : Focus x (dt t) (s.pen.ray s.g i) (u.pen.rayR u.g i) :=
    (h.gFocus.matrix_inv hg).mv (h.dq i)
  have p := (drFocus (t:=t) hq).over (g := u.pen.Q i) (h.qFocus i)
  unfold Pencil.defect Pencil.defectR
  refine .sub ?_ (((drFocus hp).dot hr).smul p)
  simpa only [fderiv_sub_const] using (h.qFocus i).deriv hr

end Plate

/-! ## Window and offset

The signed remainder has endpoint ambiguity, but we'll pair it with a
bump function.
-/

open Filter Topology

def bumpR (x : ℝ) := Real.smoothTransition (2 - 16*x^2)

omit [Zoom] in
theorem bump_off {x : ℝ} (h : 1/2 ≤ |x|) : bumpR x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have he := pow_le_pow_left₀ (by norm_num) h 2
  rw [sq_abs] at he
  linarith

theorem draws_bump (a : K) : DrawsAt smallBump bumpR a := by
  refine drawsAt_iff.mpr (.of_forall fun z x hx => ⟨?_, ?_⟩)
  · exact ((Reads.ofNat 2).sub ((Reads.ofNat 16).mul (hx.pow 2))).smoothTransition
  by_cases h : Ev (x ∈ Set.Icc (-1:ℝ) 1)
  · obtain ⟨y, _, hy⟩ := isCompact_iff_ultrafilter_le_nhds.mp
      (show IsCompact (Set.Icc (-1:ℝ) 1) from isCompact_Icc) (ultra.map @x) (le_principal_iff.mpr h)
    exact AllJetAt.of_near
      (Real.smoothTransition.contDiff.comp
        (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2)))).contDiffAt
      (show Near (𝓝 y) x from hy)
  · refine AllJetAt.zero.congr ?_
    filter_upwards [ev_not.mpr h] with _ hx
    have hp : (1:ℝ) < |x| := lt_of_not_ge (fun h => hx (abs_le.mp h))
    filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds hp)] with y hy
    exact bump_off (by linarith)

open Classical in
def folded (p : ℝ) (f : ℝ → ℝ) (y : ℝ) :=
  if h : ∃ i : ℤ, |y - i*p| < p/3 then f (y - h.choose*p) else 0

omit [Zoom] in
theorem folded_eq {f : ℝ → ℝ} {p y z : ℝ} (i : ℤ)
    (h : ∀ r, p/3 ≤ |r| → f r = 0) (he : y - i*p = z) (hz : |z| < 2*p/3) :
    folded p f y = f z := by
  subst z
  unfold folded
  split
  next g =>
    have hb := abs_lt.mp g.choose_spec
    have hc := abs_lt.mp hz
    have hp : 0 < p := by linarith
    have hs : (i : ℝ) < g.choose + 1 ∧ (g.choose : ℝ) < i + 1 := by
      constructor <;> apply lt_of_mul_lt_mul_right _ hp.le <;> linarith
    have hs' : i < g.choose + 1 ∧ g.choose < i + 1 := by exact_mod_cast hs
    rw [show g.choose = i by omega]
  next g => exact (h _ (not_lt.mp fun hb => g ⟨i,hb⟩)).symm

theorem draw_folded {p : K} {q : Hy ℝ} {f : K → K} {g : Hy (ℝ → ℝ)}
    (hp : 0 < p) (hr : Reads p q) (hf : ∀ x, DrawsAt f g x)
    (hs : Ev (Slides q t)) (hoff : Ev (∀ r, q/3 ≤ |r| → g r = 0)) (x : K) :
    Focus x t (fun x => f (remainder p x)) (folded q g) := by
  refine ⟨drawsAt_iff.mpr (.of_forall ?_)⟩
  intro a y hy
  let i := K.floor (a/p + 1/2)
  obtain ⟨n,hn⟩ := (show IntK i from .floor _)
  have ha : |a - i*p| < 2*p/3 := by
    have h₁ : (i-1/2)*p ≤ a := (le_div_iff₀ hp).mp ((sub_le_iff_le_add).mpr (K.floor_le _))
    have h₂ : a < (i+1-1/2)*p := (div_lt_iff₀ hp).mp ((lt_sub_iff_add_lt).mpr (K.lt_floor_add_one _))
    rw [abs_lt]
    constructor <;> linarith only [hp,h₁,h₂]
  have hb := (hy.sub (hn.mul hr)).abs.ev_lt
    (((Reads.ofNat 2).mul hr).div (.ofNat 3) (by norm_num)) ha
  have he : Ev ((fun y => folded q g (y+t)) =ᶠ[𝓝 y] fun y => g (y-n*q)) := by
    filter_upwards [hoff,hb,hs] with _ off hb hs
    obtain ⟨m,e⟩ := hs
    filter_upwards [(continuous_id.sub continuous_const).abs.continuousAt.eventually
      (gt_mem_nhds hb)] with y hy
    exact folded_eq (m+n) off (by rw [e,Int.cast_add]; ring) hy
  have hd : DrawsAt (fun a => f (a - i*p)) (fun y => g (y-n*q)) a :=
    (hf _).comp (DrawsAt.id.sub (.const (hn.mul hr)))
  exact ⟨(hd.reads hy).congr (he.mono fun h => h.self_of_nhds.symm),
    (hd.jet hy).congr he⟩

def offsetR (b : Ticks ℝ) (q : ℝ) :=
  folded b.step (fun x => x * bumpR x) (q-b.start)

def windowR (b : Ticks ℝ) (j q : ℝ) :=
  folded b.period (fun x => bumpR (x / b.pitch)) (q-b.center j)

omit [Zoom] in
theorem clock_raw {b : Ticks ℝ} (h : b.GoodR) :
    1.5 ≤ b.step ∧ 1.5 ≤ b.period ∧ Slides b.step b.period := by
  have hb : 0 < b.beats := zero_lt_two.trans_le h.beats_ge
  have he : b.step = b.lam * Real.pi := by
    unfold Ticks.step
    rw [div_eq_iff hb.ne', h.period_eq]
    ring
  have e : b.beats * b.step = b.period := mul_div_cancel₀ _ hb.ne'
  have hs : 1.5 ≤ b.step := by
    rw [he]
    exact le_trans (show 1.5 ≤ (0.999:ℝ)*2 by norm_num)
      (mul_le_mul_of_nonneg_right h.lam_mem.1 zero_le_two |>.trans
      (mul_le_mul_of_nonneg_left Real.two_le_pi ((by norm_num : (0:ℝ) ≤ 0.999).trans h.lam_mem.1)))
  obtain ⟨i,hi⟩ := h.beats_int
  rw [← e]
  exact ⟨hs,hs.trans (le_mul_of_one_le_left (by linarith) (one_le_two.trans h.beats_ge)),
    2*i, by rw [Int.cast_mul, Int.cast_ofNat, ← hi]; ring⟩

variable {b : Ticks K} {B : Hy (Ticks ℝ)}

theorem Dial.step (h : Dial b B) : Reads b.step B.step :=
  h.period.div h.beats h.beats_pos.ne'

theorem Dial.center (h : Dial b B) {j : K} {l : Hy ℝ} (hj : Reads j l) :
    Reads (b.center j) (B.center l) :=
  h.start.add (hj.mul h.step)

theorem Dial.step_pos (h : Dial b B) : 0 < b.step :=
  div_pos h.period_pos h.beats_pos

theorem Dial.slide (h : Dial b B) (hs : Ev (Slides B.period t)) : Ev (Slides B.step t) := by
  filter_upwards [h.raw, hs] with _ g hs
  obtain ⟨i,e⟩ := hs
  obtain ⟨n,hn⟩ := (clock_raw g).2.2
  exact ⟨i*n, by rw [e,hn,Int.cast_mul,mul_assoc]⟩

theorem Dial.focus_offset (h : Dial b B) (hs : Ev (Slides B.period t)) (a : K) :
    Focus a t b.u (offsetR B) := by
  have hd : Focus (a-b.start) t (fun y =>
      remainder b.step y * smallBump (remainder b.step y))
      (folded B.step (fun x => x * bumpR x)) := by
    refine draw_folded (f:=fun x => x*smallBump x)
      h.step_pos h.step (fun _ => DrawsAt.id.mul (draws_bump _)) (h.slide hs) ?_ _
    filter_upwards [h.raw] with _ g r hr
    rw [bump_off (by linarith only [hr,(clock_raw g).1]),mul_zero]
  refine hd.over (f := fun y => y-b.start) (g := fun y => y-B.start) ?_
  exact (Focus.ident.sub (.const h.start)).congr fun _ _ => .of_forall (by intro; ring)

theorem Dial.focus_window (h : Dial b B) (hs : Ev (Slides B.period t))
    {j : K} {l : Hy ℝ} (hj : Reads j l) (a : K) :
    Focus a t (b.window j) (windowR B l) := by
  unfold Ticks.window windowR
  refine Focus.over (f := fun y => y-b.center j) (g := fun y => y-B.center l)
    (draw_folded (f := fun y => smallBump (y/b.pitch)) h.period_pos h.period
      (fun _ => (draws_bump _).comp (DrawsAt.id.div (.const h.pitch) h.good.pitch_pos.ne'))
      hs ?_ _) ?_
  · filter_upwards [h.raw] with _ g r hr
    apply bump_off
    rw [abs_div, abs_of_pos g.pitch_pos, le_div_iff₀ g.pitch_pos]
    linarith only [hr,(clock_raw g).2.1,g.pitch_le]
  · exact (Focus.ident.sub (.const (h.center hj))).congr fun _ _ => .of_forall (by intro; ring)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Archive
