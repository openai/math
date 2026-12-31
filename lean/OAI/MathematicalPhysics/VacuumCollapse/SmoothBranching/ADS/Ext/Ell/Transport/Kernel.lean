module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Transport.Stress
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Transport.High
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Estimates on the smooth kernels

No uniform price is assumed on the higher *time* derivatives of
the paths. Estimate at fixed time, all through the averaging and
Volterra equations. The other variables are position (start)
and direction offset (bump variable).

Here is the bookkeeping (pitch means reciprocal width):

* H = 1/θ. Take as input metric jets through k + 3 on the annulus,
  priced 1 on pitch H, in addition to low-order control.
* Connection is bounded on pitch H²; drive (charge-motion coefficients)
  costs H² there.
* The actual ODE coefficient has order zero cost below log(1/h)^(1/2),
  thanks to path choice. The cost pays for Volterra inversion. And
  on pitch H⁴ all higher jets (through k + 1) have cost 1, in a budget
  already allowing the logarithmic prices.
* Final kernels differentiate in offset and pay another H (for ray
  width); thus cost H⁵ on pitch H⁴.

For low estimates only k = 1 is needed (under nominal hypotheses).
For runaway and for zoom-isotropic nominal estimates we'll use
this through arbitrary fixed orders.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Transport

set_option autoImplicit false

public section
noncomputable section

open scoped Extensions.Matrix Ultra.Grow

open Ultra Filter Pump Press Track
open ContinuousLinearMap
open scoped Topology ContDiff unitInterval Matrix Matrix.Norms.Elementwise Real
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix
open scoped Press.FastPress

/-! ## More pitch calculus -/

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {b : Budget} {k : ℕ}

@[expose] def Pitch.square (p : Pitch) : Pitch :=
  ⟨p.rate ^ 2, p.ge.mono fun h => one_le_pow₀ h⟩

lemma Pitch.square_le (p : Pitch) : p.rate ≲[b] p.square.rate := by
  change p.rate ≲[b] p.rate ^ 2
  ugrow [p.ge]

namespace Key
variable {p : Pitch} {f : Hy (E → F)} {x : Hy E} {A B : Hy ℝ}

lemma reset (h : Key b k p p.rate f x) (hv : ‖f x‖ ≲[b] 1) :
    Key b k p.square 1 f x := by
  apply Key.mk h.cd
  intro j hj
  cases j with
  | zero => simpa using hv
  | succ j =>
    refine (h.iter hj).trans (.of_abs_le (p.ge.mono fun hp => ?_))
    rw [one_mul, abs_of_nonneg (by have : 0 ≤ p.rate := zero_le_one.trans hp; positivity)]
    apply le_trans _ (le_abs_self _)
    change p.rate * _ ≤ (p.rate ^ 2) ^ _
    rw [← pow_succ', ← pow_mul]
    exact pow_le_pow_right₀ hp (by omega)

lemma neg (h : Key b k p A f x) : Key b k p A (fun y => -(f y)) x := h.jet.neg

lemma smul' {c : Hy (E → ℝ)} (h : Key b k p A c x) (h' : Key b k p B f x) :
    Key b k p (A * B) (fun y => c y • f y) x :=
  h.jet.smul h'.jet (.const _)

lemma sum {ι : Type} {s : Finset ι} {u : Hy (ι → E → F)}
    (hu : ∀ i ∈ s, Key b k p A (u i) x) :
    Key b k p A (fun y => ∑ i ∈ s, u i y) x := by
  apply JetAt.sum
  exact hu

lemma clm {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {u : Hy (E → F →L[ℝ] G)} {v : Hy (E → H →L[ℝ] F)}
    (hu : Key b k p A u x) (hv : Key b k p 1 v x) :
    Key b k p A (fun y => u y ∘L v y) x :=
  ((hu.map (compL ℝ H F G)).eval hv).mono (by simpa using (Budget.Bound.rfl (b := b) (x := A)))

lemma eval_const {u : Hy (E → F →L[ℝ] G)}
    (hu : Key b k p A u x) (z : F) :
    Key b k p A (fun y => u y z) x :=
  hu.map (ContinuousLinearMap.apply ℝ G z)

end Key

lemma center_jet (x : Hy E) : JetAt b k 1 (fun y => y - x) x := by
  have hx : ‖-x + x‖ ≲[b] 1 := by simpa using (Budget.Bound.const (b := b) 0)
  simpa only [sub_eq_neg_add] using
    JetAt.comp_add_left (x := x) (-x) (JetAt.id (k := k) hx)

namespace Kernels

abbrev Pair := V 4 × V 4

@[expose] def freeze {B : Type} (t : ℝ) (A : Kernel B) : Pair → B := fun q => A (t, q)

lemma freeze_dz (t : ℝ) {A : Kernel E} (h : ContDiff ℝ ∞ A) (i : Dir) :
    freeze t (dz i A) =
      fun q => fderiv ℝ (freeze t A) q (0, Pi.single i 1) := by
  ext q
  have c : ContDiff ℝ ∞ (freeze t A) := h.comp (contDiff_const.prodMk contDiff_id)
  change pd i (fun z => freeze t A (q.1, id z)) q.2 = _
  rw [pd, fderiv_fun_comp _ (c.differentiable (by simp) _)
    ((differentiableAt_const _).prodMk differentiableAt_id)]
  rw [((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)).fderiv]
  rfl

section
variable {p : Pitch} {q : Hy Pair} {t : Hy ℝ} {r : Hy (Ray 4)}

lemma apply_key (P : E →L[ℝ] F) (Q : Dir → E →L[ℝ] F)
    {A D : Hy (Kernel E)} {cost : Hy ℝ}
    (ha : Key b k p 1 (freeze t A) q)
    (hd : Key b (k + 1) p 1 (freeze t D) q)
    (cd : Ev (ContDiff ℝ ∞ D))
    (c0 : 1 ≲[b] cost) (cw : r.width⁻¹ * p.rate ≲[b] cost) :
    Key b k p cost (freeze t (r.applyK P Q A D)) q := by
  have ke i : Key b k p (1 * p.rate) (freeze t (dz i D)) q :=
    (hd.fderiv.eval_const (0, Pi.single i 1)).congr
      (cd.mono fun h => .of_forall (congrFun (freeze_dz t h i)))
  have w : Key b k p r.width⁻¹ (fun _ => r.width⁻¹) q :=
    Key.const (by ugrow [])
  apply Key.add ((ha.map P).mono c0)
  apply Key.sum
  exact fun i _ => ((w.smul' (ke i)).map (Q i)).mono (by simpa using cw)

lemma box_bound {z : Hy (V 4)} (hz : Ev (z ∈ box 4)) : ‖z‖ ≲[.base] 1 :=
  nb_le (hz.mono (mem_closedBall_zero_iff.mp))

lemma snd_jet (hz : Ev (q.2 ∈ box 4)) : JetAt b k 1 Prod.snd q :=
  JetAt.of_clm (L := snd ℝ (V 4) (V 4)) (.const _) ((box_bound hz).mono b.base_le)

lemma bump_key (hz : Ev (q.2 ∈ box 4)) :
    Key b k p 1 (fun w => bump w.2) q :=
  (Key.of_jet (snd_jet hz)).post (jet_smooth cd_bump (box_bound hz))

lemma coef_basic {L : Hy (V 4 → (Dir → E) →L[ℝ] E)} {cost : Hy ℝ}
    (hL : Key b k p cost L (q.1 + r.shift t q.2))
    (hy : JetAt b k 1 (fun v => v.1 + r.shift t v.2 - (q.1 + r.shift t q.2)) q)
    (hv : JetAt b k 1 (fun v => r.vel t v.2) q) :
    Key b k p cost (freeze t (r.coef L)) q := by
  have j := Key.comp_center (x := q) (f := fun v : Pair => v.1 + r.shift t v.2) hL hy
  have j' := (Key.of_jet (p := p) hv).map (tensor (B := E))
  have := (j.clm j').neg
  exact this

variable [CompleteSpace E] {L : Hy (V 4 → (Dir → E) →L[ℝ] E)}

private lemma tail_key (c : E) {m : Hy (Kernel (E →L[ℝ] E))}
    (cd : Ev (ContDiff ℝ ∞ m)) (ht : Ev (t ∈ I))
    (hz : Ev (q.2 ∈ box 4))
    (kc : ∀ s : Hy ℝ, Ev (s ∈ I) →
      Key b k p 1 (freeze s (m)) q)
    (exp : ∀ s : Hy ℝ, Ev (s ∈ I) → Real.exp ‖m (s, q)‖ ≲[b] 1) :
    Key b k p 1 (fun w => bump w.2 • Volterra.solve (fun s => t • m (t * s, w))
      (fun s => m (t * s, w) c) 1) q := by
  have bump := bump_key (b := b) (k := k) (p := p) hz
  have tk : Key b k p 1 (fun _ => t) q := .const (unit_bounded ht)
  have cd' : Ev (ContDiff ℝ k (fun w : Pair × ℝ => m (t * w.2, w.1))) :=
    cd.mono fun h => (h.comp
      (((contDiff_const (c := t)).mul contDiff_snd).prodMk contDiff_fst)).of_le
        (WithTop.coe_le_coe.mpr le_top)
  have ts (s : Hy ℝ) (hs : Ev (s ∈ I)) : Ev (t * s ∈ I) :=
    (ht.and hs).mono fun h => unitInterval.mul_mem h.1 h.2
  refine bump.smul (Key.solve (a := fun w => t • m (t * w.2, w.1))
    (g := fun w => m (t * w.2, w.1) c)
    (cd'.mono fun h => (contDiff_const (c := t)).smul h)
    (cd'.mono fun h => h.clm_apply (contDiff_const (c := c)))
    (fun s hs => tk.smul (kc _ (ts s hs)))
    (fun s hs => (kc _ (ts s hs)).eval_const c)
    ?_)
  intro s hs
  refine .trans (.of_abs_le ?_) (exp _ (ts s hs))
  refine ht.mono fun h => ?_
  rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), Real.exp_le_exp,
    norm_smul, Real.norm_of_nonneg h.1]
  exact mul_le_of_le_one_left (norm_nonneg _) h.2

lemma packet_key (c : E) (cd : Ev (ContDiff ℝ ∞ L)) (ht : Ev (t ∈ I))
    (hz : Ev (q.2 ∈ box 4))
    (kc : ∀ s : Hy ℝ, Ev (s ∈ I) →
      Key b k p 1 (freeze s (r.coef L)) q)
    (exp : ∀ s : Hy ℝ, Ev (s ∈ I) → Real.exp ‖r.coef L (s, q)‖ ≲[b] 1) :
    Key b k p 1 (freeze t (r.packet L c)) q ∧
      Key b k p 1 (freeze t (r.tail L c)) q := by
  have bump := bump_key (b := b) (k := k) (p := p) hz
  have tk : Key b k p 1 (fun _ => t) q := .const (unit_bounded ht)
  have h : Key b k p 1 (freeze t (r.tail L c)) q :=
    tail_key c (cd.mono fun h => r.cd_coef L h) ht hz kc exp
  exact ⟨(bump.smul (.const (.const ‖c‖))).add (tk.smul h), h⟩

omit [CompleteSpace E] in
lemma flux_key {A : Hy (Kernel E)}
    (hv : Key b k p 1 (fun w => r.vel t w.2) q)
    (ha : Key b k p 1 (freeze t A) q) :
    Key b k p 1 (freeze t (r.flux A)) q :=
  by
    have := (hv.map (tensor (B := E))).apply ha
    exact this

lemma schemes_key (S : Scheme 4 E F G)
    (c : E) (cd : Ev (ContDiff ℝ ∞ L)) (ht : Ev (t ∈ I))
    (hz : Ev (q.2 ∈ box 4)) {cost : Hy ℝ}
    (c0 : 1 ≲[b] cost) (cw : r.width⁻¹ * p.rate ≲[b] cost)
    (hv : Key b (k + 1) p 1 (fun w => r.vel t w.2) q)
    (kc : ∀ s : Hy ℝ, Ev (s ∈ I) →
      Key b (k + 1) p 1 (freeze s (r.coef L)) q)
    (exp : ∀ s : Hy ℝ, Ev (s ∈ I) → Real.exp ‖r.coef L (s, q)‖ ≲[b] 1) :
    Key b k p cost (freeze t (S.stress L r c)) q ∧
    Key b k p cost (freeze t (S.terminal L r c)) q := by
  obtain ⟨ka, kd⟩ := packet_key c cd ht hz kc exp
  have dt := cd.mono fun h => r.cd_tail c h
  exact ⟨apply_key 0 S.S (flux_key hv ka).prev (flux_key hv kd)
    (dt.mono fun h => r.cd_flux h) c0 cw, apply_key S.P S.Q ka.prev kd dt c0 cw⟩

end

open Loom

/-- Low certificate controlling the path exponentials. -/
structure Ground (l : Loom) : Prop extends l.SetUp where
  h : l.h ∈ Set.Ioc 0 1
  drops : 1 ≤ |Real.log l.h|
  exposure : ∀ i ∈ l.net, Exposure l.h l.θ i (l.line i)
  coef : ∀ i ∈ l.net, ∀ t ∈ I, ∀ q : Pair,
    q.2 ∈ box 4 → ‖coord l.θ i q.1‖ ≤ 1 →
    ‖(l.line i).coef (drive (ambient l.g)) (t, q)‖ ≤ √|Real.log l.h|

lemma Ground.small {l : Loom} (s : Ground l) : l.θ ≤ 1 :=
  s.basin.small.trans (pow_le_one₀ s.h.1.le s.h.2)

@[expose] def Ground.pitch {l : Hy Loom} (s : Ev (Ground l)) : Pitch :=
  ⟨l.θ⁻¹, s.mono fun h => (one_le_inv₀ h.basin.clearance).mpr h.small⟩

/-- A budget allowing the path exponentials. -/
structure Wind (b : Budget) (l : Hy Loom) : Prop where
  ground : Ev (Ground l)
  calm : Calm l.h l.g
  log : |Real.log l.h| ≲[b] 1
  cost : Real.exp (√|Real.log l.h|) ≲[b] 1

variable {l : Hy Loom}

namespace Wind

variable (w : Wind b l)

abbrev pitch : Pitch := Ground.pitch w.ground
abbrev high : Pitch := w.pitch.square.square

include w
lemma pos : Ev (0 < l.θ) := w.ground.mono fun h => h.basin.clearance
lemma small : Ev (l.θ ≤ 1) := w.ground.mono fun h => h.small

lemma setup : Ev (l.SetUp) := w.ground.mono fun h => h.toSetUp

variable {i : Hy Index} (hi : Ev (i ∈ l.net))
include hi

lemma width : Ev ((l.line i).width = l.θ / 4) :=
  (w.setup.and hi).mono fun h => (ray_true h.1.basin h.2).1

lemma exposure : Ev (Exposure l.h l.θ i (l.line i)) :=
  (w.ground.and hi).mono fun h => h.1.exposure _ h.2

lemma jet_vel {t : Hy ℝ} (ht : Ev (t ∈ I)) {q : Hy Pair} (hz : Ev (q.2 ∈ box 4)) :
    JetAt b k 1 (fun p => (l.line i).vel t p.2) q := by
  have d : ‖deriv (l.line i).ζ t‖ ≲[b] 1 := by
    have v : Ev (‖deriv (l.line i).ζ t‖ ≤ 2 * |Real.log l.h| ^ (0.1 : ℝ)) :=
      ((w.exposure hi).and ht).mono fun h => by
        simpa [Ray.vel] using h.1.speed _ h.2 0 (by simp [box])
    ugrow [v, w.log]
  exact (JetAt.const d).add (((snd_jet hz).const_smul
    (show (l.line i).width ≲[b] 1 by ugrow [w.width hi, w.small, w.pos])).mono (by ugrow []))

lemma jet_shift {t : Hy ℝ} (ht : Ev (t ∈ I)) (q : Hy Pair) :
    JetAt b k 1 (fun p => (l.line i).shift t p.2 - (l.line i).shift t q.2) q := by
  have m : t * (l.line i).width ≲[b] 1 := by
    ugrow [w.width hi, w.small, w.pos, unit_bounded (b := b) ht]
  simpa [Ray.shift, smul_sub] using ((center_jet (k := k) q).snd.const_smul m)

lemma jet_pos {t : Hy ℝ} (ht : Ev (t ∈ I)) (q : Hy Pair) :
    JetAt b k 1 (fun p => (p.1 + (l.line i).shift t p.2) -
      (q.1 + (l.line i).shift t q.2)) q := by
  simp only [add_sub_add_comm]
  exact (center_jet q).fst.add (w.jet_shift hi ht q)

lemma jet_back {t : Hy ℝ} (ht : Ev (t ∈ I)) (q : Hy Pair) :
    JetAt b k 1 (fun p => ((p.1 - (l.line i).shift t p.2, p.2) -
      (q.1 - (l.line i).shift t q.2, q.2))) q := by
  apply JetAt.prodMk _ (center_jet q).snd
  simp only [sub_sub_sub_comm]
  exact (center_jet q).fst.sub (w.jet_shift hi ht q)

end Wind

structure Blows (b : Budget) (k : ℕ) (l : Hy Loom) : Prop extends Wind b l where
  metric : ∀ x : Hy (V 4), Ev (x ∈ sourceAnn) →
    Key b (k + 3) toWind.pitch 1 l.g x

namespace Blows

variable (w : Blows b k l)
include w

lemma key_stamp {x : Hy (V 4)} (hx : Ev (x ∈ sourceAnn)) :
    Key b (k + 2) w.pitch.square 1 (stamp l.g) x := by
  have j := w.metric x hx
  apply Key.reset ((j.prev.mono (by ugrow [w.pitch.ge])).prod
    (j.fderiv.mono (by ugrow [])))
  obtain ⟨_, -, hn⟩ := w.calm.near_stamp (hx.mono fun h => ann_belt h)
  exact near_nb hn

lemma key_ambient {x : Hy (V 4)} (hx : Ev (x ∈ sourceAnn)) :
    Key b (k + 2) w.pitch.square 1 (ambient l.g) x :=
  (w.calm.key_lower (hx.mono fun h => ann_belt h) (w.key_stamp hx)).congr
    (hx.mono fun h => ambient_eq h)

lemma key_drive {x : Hy (V 4)} (hx : Ev (x ∈ sourceAnn)) :
    Key b (k + 1) w.pitch.square w.pitch.square.rate (drive (ambient l.g)) x := by
  have j := w.key_ambient hx
  have j' := (j.prev.mono (show 1 ≲[b] w.pitch.square.rate by ugrow [w.pitch.square.ge])).prod
    (j.fderiv.mono (by ugrow []))
  exact (j'.map wheelL).add (.const ((Budget.Bound.const ‖offset‖).trans
    (by ugrow [w.pitch.square.ge])))

variable {i : Hy Index} {q : Hy Pair}

lemma key_gate (hx : Ev (‖coord l.θ i q.1‖ ≤ 1)) :
    Key b k w.high 1 (fun p => gate l.θ i p.1) q := by
  have j := (center_jet (k := k) (b := b) q).fst.map nowL
  have j' := Key.zoom j w.pitch
  have u : Key b k w.pitch 1 (fun p => coord l.θ i p.1) q := by
    have v := ((j'.map ((10:ℝ) • ContinuousLinearMap.id ℝ (V 4)))).add
      (.const (nb_le (b := b) hx))
    apply v.congr
    refine .of_forall (.of_forall ?_)
    intro p
    simp only [coord, div_eq_mul_inv, smul_apply, id_apply, Prod.fst_sub, Prod.fst_zero, sub_self, map_zero,
      sub_zero, map_sub, show w.pitch.rate = l.θ⁻¹ by rfl, ← smul_assoc,
      smul_eq_mul, show now = ⇑nowL by rfl]
    rw [smul_sub, ← add_assoc, sub_add_cancel]
  exact (u.mono_pitch (w.pitch.square_le.trans w.pitch.square.square_le)).post
    (jet_smooth shape_cd (nb_le hx))

variable (hi : Ev (i ∈ l.net)) (hz : Ev (q.2 ∈ box 4))
  (hx : Ev (‖coord l.θ i q.1‖ ≤ 1)) {t : Hy ℝ} (ht : Ev (t ∈ I))

include hi hz hx ht

lemma coef_bound :
    Ev (‖(l.line i).coef (drive (ambient l.g)) (t, q)‖ ≤ √|Real.log l.h|) := by
  filter_upwards [w.ground, hi, hz, hx, ht] with j g hi hz hx ht
  exact g.coef _ hi _ ht _ hz hx

lemma coef_exp :
    Real.exp ‖(l.line i).coef (drive (ambient l.g)) (t, q)‖ ≲[b] 1 :=
  .trans (.of_abs_le ((w.coef_bound hi hz hx ht).mono fun h => by
    simpa [abs_of_pos (Real.exp_pos _)] using Real.exp_le_exp.mpr h)) w.cost

lemma coef_key :
    Key b (k + 1) w.high 1 (freeze t ((l.line i).coef (drive (ambient l.g)))) q := by
  have ha : Ev (q.1 + (l.line i).shift t q.2 ∈ sourceAnn) := by
    filter_upwards [w.exposure hi, hz, hx, ht] with j e hz hx ht
    exact (e.atPoint _ ht _ hz _ hx).1
  apply Key.reset
  · exact coef_basic (w.key_drive ha) (w.jet_pos hi ht q) (w.jet_vel hi ht hz)
  · change ‖(l.line i).coef (drive (ambient l.g)) (t, q)‖ ≲[b] 1
    ugrow [w.coef_bound hi hz hx ht, w.log]

lemma key_local (d : Dir) :
    Key b k w.high (l.θ⁻¹ ^ 5) (freeze t (l.warp i d)) q ∧
    Key b k w.high (l.θ⁻¹ ^ 5) (freeze t (l.hem i d)) q := by
  have c0 : 1 ≲[b] l.θ⁻¹ ^ 5 := by ugrow [w.pos, w.small]
  have cw : (l.line i).width⁻¹ * w.high.rate ≲[b] l.θ⁻¹ ^ 5 := by
    change _ * (l.θ⁻¹ ^ 2) ^ 2 ≲[b] _
    ugrow [w.width hi, w.pos]
  have cd := w.setup.mono fun h => drive_cd (ambient_cd h.body)
  obtain ⟨u, v⟩ := schemes_key (k := k) scheme (seed d) cd ht hz c0 cw
    (Key.of_jet (w.jet_vel hi ht hz)) (fun _ => w.coef_key hi hz hx) (fun _ => w.coef_exp hi hz hx)
  have pair := And.intro ((w.key_gate hx).smul u) ((w.key_gate hx).smul v)
  exact pair

end Blows

lemma sound_zero {q : Hy Pair} {θ : Hy ℝ} {i : Hy Index} {A : Hy (Kernel E)}
    (ha : Ev (Sound θ i A))
    (ho : Ev (¬ (q.2 ∈ box 4 ∧ ‖coord θ i q.1‖ ≤ 1)))
    (p : Pitch) (cost t : Hy ℝ) :
    Key b k p cost (freeze t A) q := by
  apply Key.zero.congr
  filter_upwards [ha, ho] with j s ho
  by_cases hz : q.2 ∈ box 4
  · have hx : 1 < ‖coord θ i q.1‖ := not_le.mp fun h => ho ⟨hz, h⟩
    have c := ((coord_cd θ i).continuous.comp continuous_fst (X := Pair)).norm
    exact (c.continuousAt.eventually (lt_mem_nhds hx)).mono fun v h => s.off _ _ _ h
  · have hx : 1 / 2 < ‖q.2‖ := lt_trans (by norm_num : (1:ℝ)/2 < 1) (not_le.mp
      (mt mem_closedBall_zero_iff.mpr hz))
    exact (continuous_snd.norm.continuousAt.eventually (lt_mem_nhds hx)).mono
      fun v h => s.small _ _ _ h

@[expose] def Fine (w : Wind b l) (k : ℕ) (A : Hy (Spools E)) : Prop :=
  Ev (l.OK A) ∧ ∀ (i : Hy Index), Ev (i ∈ l.net) → ∀ d (t : Hy ℝ), Ev (t ∈ I) →
    ∀ q : Hy Pair, Key b k w.high (l.θ⁻¹ ^ 5) (freeze t (A i d)) q

lemma fine_mk {w : Wind b l} {A : Hy (Spools E)} (ha : Ev (l.OK A))
    (h : ∀ (i : Hy Index), Ev (i ∈ l.net) → ∀ d (t : Hy ℝ), Ev (t ∈ I) →
      ∀ q : Hy Pair, Ev (q.2 ∈ box 4) → Ev (‖coord l.θ i q.1‖ ≤ 1) →
      Key b k w.high (l.θ⁻¹ ^ 5) (freeze t (A i d)) q) :
    Fine w k A := by
  refine ⟨ha, fun i hi d t ht q => ?_⟩
  by_cases e : Ev (q.2 ∈ box 4 ∧ ‖coord l.θ i q.1‖ ≤ 1)
  · exact h i hi d t ht q e.left e.right
  · exact sound_zero (ha.mono fun h => h i d) (ev_not.mpr e) ..

lemma Blows.warp (w : Blows b k l) : Fine w.toWind k l.warp :=
  fine_mk (w.setup.mono fun h => h.warp) fun _ hi d _ ht _ hz hx =>
    (w.key_local hi hz hx ht d).1

lemma Blows.hem (w : Blows b k l) : Fine w.toWind k l.hem :=
  fine_mk (w.setup.mono fun h => h.hem) fun _ hi d _ ht _ hz hx =>
    (w.key_local hi hz hx ht d).2

end Kernels

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Transport
