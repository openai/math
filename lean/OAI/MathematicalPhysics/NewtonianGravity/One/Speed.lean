module

public import OAI.MathematicalPhysics.NewtonianGravity.One.SpeedSpec
import OAI.MathematicalPhysics.NewtonianGravity.One.Match.Cost
import OAI.MathematicalPhysics.NewtonianGravity.One.Train.Speed
import OAI.MathematicalPhysics.NewtonianGravity.Scalar
import OAI.MathematicalPhysics.NewtonianGravity.Coordinates
import OAI.MathematicalPhysics.NewtonianGravity.NCBasic
import OAI.MathematicalPhysics.NewtonianGravity.Turn
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.IndexNC
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.Three.KnobTac

/-!
# Geometry of a terminal (Paper I §§ZB, M)

Speed and ray at a terminal. In common coordinates, the first
sticking row, its kinetic energy and traveler velocity already carry
the nondegeneracy tests of the layout. This gives a domain of regularity
with arbitrary transverse rows.

The rank-one comparison has each transverse row proportional to that
first row (keeping traveler velocity as part of the row). Speed then
agrees exactly with speed using just the first row; ray is fixed
in terms of the coefficients of proportionality.

First we do the terminal geometry in this row language. We prepare
the **collinear** profile, using just the first row. Then we work on
any frame. We use a fixed analytic template with parameters designed
so that the comparisons with collinear and rank-one are exact parameter
substitutions. From this:

* Cost estimates for all the quantities entering **full** profiles,
  including decay for differences from the comparison cases. Even
  Lipschitz costs on the pose interval and neighborhood of masses.
* NC playability of all the requests in full profiles.

This proves `Speed.spec`, to supply the geometry used in matching.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Speed

open Filter Set NC Match Blueprint
open Three (Dim)
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox
    OAI.MathematicalPhysics.NewtonianGravity.FastCoord RealInnerProductSpace

section Geometry

/-! ## Terminal geometry -/

variable {r : ℕ} {D : Dim}
  {t : Train D.Body D.Ext} {B : Blueprint D.p r}
  {m : Mass D.Body} {i : Option D.Ext} {s : Side}

variable {R : TipRow D.p} {C : ℝ}

/-- Regular domain condition on first row. -/
structure Good (D : Dim) (t : Train D.Body D.Ext) (m : Mass D.Body) (i : Option D.Ext)
    (s : Side) (R : TipRow D.p) : Prop where
  pos : m.Pos
  kinetic : 0 < SiteRow.kinetic (Y.joined (t.sep m) i) R.1
  speed : 0 < (s.time 1 * Train.sign i) * R.2

lemma good (hm : m.Pos) (hc : 0 < C) (h : Clear (t.sep m) i s C R) :
    Good D t m i s R :=
  ⟨hm, (inv_pos.mpr hc).trans_le h.kinetic, (inv_pos.mpr hc).trans_le h.speed⟩

namespace Good
variable (h : Good D t m i s R) (S Z : TipRow D.p)
include h

lemma snd_ne : R.2 ≠ 0 :=
  right_ne_zero_of_mul h.speed.ne'

lemma assembled : 0 < Y.kinetic (Y.joined (t.sep m) i) (assemble D.d R S Z).1 := by
  rw [Y.kinetic_rows]
  apply Finset.sum_pos'
  · exact fun _ _ => Y.kinetic_nonneg (Y.joined_pos (t.sep_pos h.pos) _) _
  · exact ⟨0, Finset.mem_univ _, h.kinetic⟩

lemma vel_ne : (assemble D.d R S Z).2 ≠ 0 :=
  fun e => h.snd_ne (congrArg (fun v : V D.d => v 0) e)

lemma positive :
    let w := wish D t m i (assemble D.d R S Z)
    0 < w.speed ∧ 0 < w.action ∧ 0 < w.circ :=
  have k := h.assembled S Z
  ⟨t.speed_pos h.pos k (h.vel_ne S Z), (t.units_pos h.pos k).action, t.circ_pos h.pos k _⟩

end Good

lemma compact_clear {X : Type} [TopologicalSpace X] [T2Space X]
    {k : Set X} (hk : IsCompact k)
    {m : X → Mass D.Body} {R : X → TipRow D.p}
    (hm : ContinuousOn m k) (hr : ContinuousOn R k)
    (hp : ∀ x ∈ k, (m x).Pos) :
    IsCompact {x ∈ k | Clear (t.sep (m x)) i s C (R x)} := by
  let Ke (a : Mass D.Body × Row D.p) := SiteRow.kinetic (Y.joined (t.sep a.1) i) a.2
  have ck a (ha : a.fst.Pos) : ContinuousAt Ke a :=
    (SiteRow.cd_kinetic (n := 1)
      (Y.nc_joined _ (t.ncAt_sep NCAt.id.fst)).analyticAt.contDiffAt contDiffAt_snd
      (Y.joined_pos (t.sep_pos ha) _)).continuousAt
  have ck' : ContinuousOn (fun x => Ke (m x, (R x).1)) k :=
    fun x hx => (ck _ (hp x hx)).comp_continuousWithinAt ((hm x hx).prodMk (hr x hx).fst)
  let f x := (‖R x‖, Ke (m x, (R x).1), (s.time 1 * Train.sign i) * (R x).2)
  have cf : ContinuousOn f k := hr.norm.prodMk (ck'.prodMk (continuousOn_const.mul hr.snd))
  have e : {x ∈ k | Clear (t.sep (m x)) i s C (R x)} =
      k ∩ (f ⁻¹' (Iic C ×ˢ Ici C⁻¹ ×ˢ Ici C⁻¹)) :=
    Set.ext fun _ => and_congr_right fun _ => ⟨fun h => ⟨h.norm, h.kinetic, h.speed⟩,
      fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
  rw [e]
  exact hk.of_isClosed_subset (cf.preimage_isClosed_of_isClosed hk.isClosed
    (isClosed_Iic.prod (isClosed_Ici.prod isClosed_Ici))) inter_subset_left

/-! ### Axes on a half -/

def rot (D : Dim) (h f g : ℝ) :=
  shortestRot (unitDir (tilt D.d h f g)) (axis D.d 0)

section
variable (D) (h f g : ℝ)

lemma norm_axis₀ : ‖axis D.d 0‖ = 1 := norm_axis (NeZero.pos _)

lemma tilt_apply₀ : tilt D.d h f g 0 = 1 := by
  simp [tilt]

lemma tilt_ne : tilt D.d h f g ≠ 0 :=
  fun e => one_ne_zero ((tilt_apply₀ ..).symm.trans (congrArg (fun v : V D.d => v 0) e))

lemma isRot_rot : IsRot (rot D h f g) :=
  isRot_shortestRot D.hd (norm_unitDir (tilt_ne D h f g)) (norm_axis₀ D)

lemma tilt_zero : tilt D.d 0 f g = axis D.d 0 := by simp [tilt]

lemma rot_zero : rot D 0 f g = 1 := by
  rw [rot, tilt_zero, unitDir_eq_self (norm_axis₀ D), shortestRot_self]

lemma tilt_inner :
    1 + ⟪unitDir (tilt D.d h f g), axis D.d 0⟫ ≠ 0 := by
  have e : ⟪tilt D.d h f g, axis D.d 0⟫ = 1 :=
    (inner_axis_right_fin (0 : Fin D.d) _).trans (tilt_apply₀ ..)
  rw [unitDir, real_inner_smul_left, e, mul_one]
  exact (add_pos_of_pos_of_nonneg zero_lt_one (inv_nonneg.mpr (norm_nonneg _))).ne'

end

/-! ### Rank-one comparison -/

lemma cases_coord (i : Fin D.d) : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by
  have := D.hd
  omega

lemma assembled_vel (D : Dim) (R S Z : TipRow D.p) :
    (assemble D.d R S Z).2 =
    R.2 • axis D.d 0 + S.2 • axis D.d 1 + Z.2 • axis D.d 2 := by
  ext i
  change (if i.val = 0 then R else if i.val = 1 then S else Z).2 = _
  rcases cases_coord i with h | h | h <;> rw [h] <;> simp [h]

def rankOne (D : Dim) (R : TipRow D.p) (h f g : ℝ) :=
  assemble D.d R ((h * f) • R) ((h ^ 2 * g) • R)

section
variable (R) (h f g : ℝ)

lemma rank_zero : rankOne D R 0 f g = assemble D.d R 0 0 := by simp [rankOne]

lemma rank_vel : (rankOne D R h f g).2 = R.2 • tilt D.d h f g := by
  rw [rankOne, assembled_vel, tilt]
  vector

lemma rank_y (i : Fin D.d) :
    (rankOne D R h f g).1 i = (tilt D.d h f g i) • R.1 := by
  change (if i.val = 0 then R else if i.val = 1 then (h * f) • R else (h ^ 2 * g) • R).1 = _
  rcases cases_coord i with e | e | e <;> rw [e] <;> simp [tilt, e]

lemma rank_K (μ : Mass (Option D.Ext)) :
    Y.kinetic μ (rankOne D R h f g).1 =
      ‖tilt D.d h f g‖ ^ 2 * SiteRow.kinetic μ R.1 := by
  rw [Y.kinetic_rows, EuclideanSpace.norm_sq_eq]
  simp only [rank_y, SiteRow.kinetic_smul, Real.norm_eq_abs, sq_abs, Finset.sum_mul]

lemma speed_formula (m : Mass D.Body) (i : Option D.Ext) :
    let μ := Y.joined (t.sep m) i
    (wish D t m i (rankOne D R h f g)).speed =
      Real.sqrt (Y.red (t.sep m) i) /
        (Real.sqrt (μ i) * Real.sqrt (2 * SiteRow.kinetic μ R.1 / μ i)) * ‖R.2‖ := by
  simp only [wish, Wish.speed, Train.speed, Train.speedCoeff, Train.units, Triple.Scale.vel,
    Triple.Scale.mass, Triple.Scale.speed]
  rw [rank_vel, norm_smul, rank_K, sub_zero, mul_left_comm 2, mul_div_assoc,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  vector [norm_ne_zero_iff.mpr (tilt_ne D h f g)]

lemma rank_speed (m : Mass D.Body) (i : Option D.Ext) :
    (wish D t m i (rankOne D R h f g)).speed =
      (wish D t m i (assemble D.d R 0 0)).speed := by
  rw [← rank_zero R f g, speed_formula, speed_formula]

end

lemma rank_ray (hr : Good D t m i s R) (h f g : ℝ) :
    rot D h f g (Train.ray i (s.time 1) (rankOne D R h f g).2) = axis D.d 0 := by
  have sign : s.time 1 * Train.sign i * R.2 = ‖R.2‖ := by
    rw [← abs_of_pos hr.speed, abs_mul, abs_mul, Train.abs_sign, Real.norm_eq_abs]
    cases s <;> simp [Side.time]
  have ray : Train.ray i (s.time 1) (rankOne D R h f g).2 = unitDir (tilt D.d h f g) := by
    rw [Train.ray, rank_vel]
    unfold unitDir
    rw [norm_smul]
    vector [sign, norm_ne_zero_iff.mpr hr.snd_ne]
  rw [ray]
  exact shortestRot_apply_self (norm_unitDir (tilt_ne D h f g)) (norm_axis₀ D)
    (tilt_inner D h f g)

/-- Explicit divided-slope remainder. -/
lemma divided (hr : Good D t m i s R) (S Z : TipRow D.p) {h : ℝ} (hh : h ≠ 0) :
    let v := (assemble D.d R (h • S) (h ^ 2 • Z)).2
    let ray := Train.ray i (s.time 1) v
    h⁻¹ • ((ray 0)⁻¹ • ray - axis D.d 0) - (R.2⁻¹ * S.2) • axis D.d 1 =
      (h * (R.2⁻¹ * Z.2)) • axis D.d 2 := by
  intro v ray
  have ray₀ : ray 0 = (s.time 1 * Train.sign i) * (‖v‖⁻¹ * R.2) := rfl
  have e : (ray 0)⁻¹ • ray = R.2⁻¹ • v := by
    rw [ray₀]
    unfold ray Train.ray unitDir
    vector [hr.speed, show ‖v‖ ≠ 0 from norm_ne_zero_iff.mpr (hr.vel_ne _ _)]
  rw [e]
  unfold v
  rw [assembled_vel]
  vector [hr.snd_ne, hh]

/-! ### Regularity -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E] {x : E}

lemma nc_rot {h f g : E → ℝ} (hh : NCAt h x) (hf : NCAt f x) (hg : NCAt g x) :
    NCAt (fun a => rot D (h a) (f a) (g a)) x := by
  have ht : NCAt (fun a => tilt D.d (h a) (f a) (g a)) x := by unfold tilt; nc
  have hu : NCAt (fun a => unitDir (tilt D.d (h a) (f a) (g a))) x := by
    unfold unitDir
    have hne := tilt_ne D (h x) (f x) (g x)
    nc [norm_ne_zero_iff.mpr hne]
  unfold rot
  nc [tilt_inner D (h x) (f x) (g x)]

lemma nc_assemble {p : ℕ} {R S Z : E → TipRow p}
    (hr : NCAt R x) (hs : NCAt S x) (hz : NCAt Z x) (d : ℕ) :
    NCAt (fun a => assemble d (R a) (S a) (Z a)) x := by
  have hall (j : Fin d) :
      NCAt (fun a => if j.val = 0 then R a else if j.val = 1 then S a else Z a) x := by
    split_ifs <;> assumption
  unfold assemble
  nc

lemma nc_wish {R S Z : E → TipRow D.p} {m : E → Mass D.Body}
    (hm : NCAt m x) (hr : NCAt R x) (hs : NCAt S x) (hz : NCAt Z x)
    (hg : Good D t (m x) i s (R x)) :
    NCAt (fun a => wish D t (m a) i (assemble D.d (R a) (S a) (Z a))) x := by
  have k := hg.assembled (S x) (Z x)
  unfold wish
  nc [nc_assemble hr hs hz D.d, hg.pos, hg.vel_ne (S x) (Z x), t.units_pos hg.pos k]

end

/-! ### Preparing the collinear profile -/

lemma compact_range {X : Type} [TopologicalSpace X] {k : Set X} (hk : IsCompact k)
    {f : X → ℝ} (hf : ContinuousOn f k) (pos : ∀ x ∈ k, 0 < f x) :
    ∀ᶠ b in atTop, ∀ x ∈ k, f x ∈ Icc b⁻¹ b := by
  obtain ⟨u, hu⟩ := (hk.image_of_continuousOn hf).bddAbove
  obtain ⟨v, hv⟩ := (hk.image_of_continuousOn (hf.inv₀ (fun x hx => (pos x hx).ne'))).bddAbove
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop u, eventually_ge_atTop v]
    with b hb bu bv x hx
  have h : (f x)⁻¹ ≤ v := hv ⟨x, hx, rfl⟩
  exact ⟨(inv_le_comm₀ hb (pos x hx)).mpr (h.trans bv), (hu ⟨x, hx, rfl⟩).trans bu⟩

lemma col_estimates (hm : m.Pos) (hc : 0 < C) :
    let k := {x | Clear (t.sep m) i s C x}
    let f := fun x => wish D t m i (assemble D.d x 0 0)
    ∀ᶠ b in atTop, Cost b k f ∧ ∀ x ∈ k, (f x).Box b := by
  intro k f
  have hk : IsCompact k := by
    have e : k = {x ∈ Metric.closedBall 0 C | x ∈ k} :=
      Set.ext fun _ => (and_iff_right_of_imp fun h => mem_closedBall_zero_iff.mpr h.norm).symm
    rw [e]
    exact compact_clear (isCompact_closedBall ..) continuousOn_const continuousOn_id (fun _ _ => hm)
  have g x (hx : x ∈ k) := good hm hc hx
  have hf : AnalyticOnNhd ℝ f k := fun x hx =>
    (nc_wish (x := (m, x)) NCAt.id.fst NCAt.id.snd .zero .zero (g x hx)).analyticAt.comp
      ((analyticAt_const (v := m)).prod analyticAt_id)
  have cf := hf.continuousOn
  have p x hx := (g x hx).positive 0 0
  filter_upwards [Cost.analytic hk hf,
    compact_range hk cf.fst (fun x hx => (p x hx).1),
    compact_range hk cf.snd.fst (fun x hx => (p x hx).2.1),
    compact_range hk cf.snd.snd (fun x hx => (p x hx).2.2)] with b cost speed action circ
  exact ⟨cost, fun x hx => ⟨speed x hx, action x hx, circ x hx⟩⟩

lemma collinear_valid {T : Theme r} {ε : ℝ} (hm : m.Pos) (h : B.Valid (t.sep m) T ε) :
    ∃ b, (collinear D t B m b).Valid T := by
  obtain ⟨C, radius, u⟩ := h.uniform
  have clear := (u.coherent (Metric.mem_closedBall_self u.radius.le)).clear
  have agree w J (hw : Tape.Prefix w T.pal J) e (he : e.i < J * T.K) :
      B.full (t.sep m) w e = B.full (t.sep m) (plain T) e := by
    have pos : 0 < T.K := Nat.pos_of_mul_pos_left ((Nat.zero_le _).trans_lt he)
    exact h.agree fun j hj => hw _ _ (hj.trans_lt ((Nat.div_lt_iff_lt_mul pos).mpr he))

  apply Filter.Eventually.exists (f := atTop)
  filter_upwards [eventually_gt_atTop 0, eventually_all.mpr fun i => eventually_all.mpr fun s =>
    col_estimates (t := t) (i := i) (s := s) hm u.coef] with b hb cost
  refine {
    site := h.site
    pos := hb
    box := fun _ _ _ => (cost _ _).2 _ (clear _ _ _)
    speed := fun d a j s _ => ((cost _ _).2 _ (u.clear ⟨d, j⟩ a s)).speed
    wish := ?_
    slope := ?_
    slopeBound := ⟨C, u.slope⟩
    rate := h.rate
    cmp := ⟨b * C, ?_⟩
    freedom := ⟨B.space, h.slopes, fun _ ho ⟨y, hb, hs⟩ => h.frames ho ⟨y, hs, hb⟩⟩
  }
  · intro w J hw e s he
    simp only [collinear, Blueprint.R, agree w J hw e he]
  · intro w J hw e s he
    simp only [collinear, Blueprint.slope, Blueprint.R, agree w J hw e he]
  intro w e s
  have site : B.site (e.enc s) = B.site (Edge.enc ⟨e.side, e.i % T.P⟩ s) := by
    have near := h.site e.side e.i
    have far : B.site (e.side.enc (e.i + 1)) = B.site (e.side.enc (e.i % T.P + 1)) := by
      rw [h.site _ (e.i % T.P + 1), Nat.mod_add_mod, ← h.site]
    rcases e with ⟨_ | _, _⟩ <;> cases s <;> first | exact near | exact far
  simp only [collinear, Col.comparison, Song.entry]
  rw [← site, ← h.periodic, mul_assoc]
  refine ((cost _ _).1.fst.lip _ (clear w e s) _ (u.clear _ _ _)).trans ?_
  rw [← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (u.close ..) hb.le

end Geometry

/-! ## Profiles on a frame -/

open Metric
variable {D : Dim} {r : ℕ}

/-- Bundle fixed parameters and guarantees on a frame. The numerical
extension will be defined on a closed ball of masses. -/
structure Stage (D : Dim) (r : ℕ) where
  t : Train D.Body D.Ext
  m : Mass D.Body
  B : Blueprint D.p r
  T : Theme r
  ε : ℝ
  y : Row D.p
  v : Row D.p
  C : ℝ
  radius : ℝ
  δ : ℝ
  valid : B.Valid (t.sep m) T ε
  u : B.Uniform (t.sep m) T C radius
  p : B.Predictable (t.sep m) T
  frame : B.frame y v
  δ_pos : 0 < δ
  pos : ∀ m' ∈ closedBall m δ, m'.Pos
  sep : MapsTo t.sep (closedBall m δ) (closedBall (t.sep m) radius)
  compute : MapsTo t.sep (closedBall m δ) (closedBall (t.sep m) p.compute.choose)

namespace Stage
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastBoxCLM

abbrev Input (D : Dim) := Mass D.Body × ℝ
abbrev Tag (D : Dim) := Option D.Ext × Side × Side
abbrev Operator (D : Dim) := Row D.p →L[ℝ] TipRow D.p
abbrev Data (D : Dim) := Input D × Operator D × Operator D

variable (q : Stage D r)

def area := box q.m q.δ
def profile := Speed.full D q.t q.B q.y q.v
def col := Speed.collinear D q.t q.B q.m

/-- Terminal tag (finite set). -/
def tag (e : Edge) (s : Side) : Tag D := (q.B.site (e.enc s), s, e.side)

/-- Data from the layout: inputs (mass, pose) plus full and tail operators. -/
def data (w : Song r) (e : Edge) (s : Side) (x : Input D) : Data D :=
  (x, q.B.full (q.t.sep x.1) w.tape e s, q.B.tail (q.t.sep x.1) w.tape e s)

variable {w : Song r} {x : Input D} {k : Tag D}

def first (z : Data D) := z.2.1 q.B.first

def domain (k : Tag D) : Set (Data D) :=
  {z ∈ q.area ×ˢ (closedBall 0 q.C ×ˢ closedBall 0 q.C) |
    Clear (q.t.sep z.1.1) k.1 k.2.1 q.C (q.first z)}

lemma compact (k : Tag D) : IsCompact (q.domain k) := by
  have area : IsCompact q.area := (isCompact_closedBall ..).prod isCompact_Icc
  exact compact_clear (area.prod ((isCompact_closedBall ..).prod (isCompact_closedBall ..)))
    continuous_fst.fst.continuousOn
    (continuous_snd.fst.clm_apply continuous_const).continuousOn
    (fun x hx => q.pos _ hx.1.1)

lemma good {z : Data D} (hz : z ∈ q.domain k) :
    Good D q.t z.1.1 k.1 k.2.1 (q.first z) :=
  Speed.good (q.pos _ hz.1.1.1) q.u.coef hz.2

lemma coherent (hx : x ∈ q.area) : q.B.Coherent (q.t.sep x.1) q.T q.C :=
  q.u.coherent (q.sep hx.1)

lemma maps (w e s) : MapsTo (q.data w e s) q.area (q.domain (q.tag e s)) :=
  fun _ hx =>
    have c := q.coherent hx
    ⟨⟨hx, mem_closedBall_zero_iff.mpr (c.full ..), mem_closedBall_zero_iff.mpr (c.tail ..)⟩,
      c.clear ..⟩

lemma nc_sep (m) : NCAt q.t.sep m := q.t.ncAt_sep NCAt.id

lemma lip : ∃ L ≥ 1, ∀ w e s, ∀ x ∈ q.area, ∀ y ∈ q.area,
    ‖q.data w e s x - q.data w e s y‖ ≤ L * ‖x - y‖ := by
  obtain ⟨l, c, pl⟩ := ((Cost.analytic (isCompact_closedBall q.m q.δ)
    (fun _ _ => (q.nc_sep _).analyticAt)).and (eventually_gt_atTop 0)).exists
  refine ⟨max 1 (q.C * l), le_max_left .., fun w e s x hx y hy => ?_⟩
  have h : q.C * dist (q.t.sep x.1) (q.t.sep y.1) ≤ max 1 (q.C * l) * ‖x - y‖ := by
    rw [dist_eq_norm]
    est [q.u.coef, pl, c.lip _ hx.1 _ hy.1, show ‖x.1 - y.1‖ ≤ ‖x - y‖ from le_max_left ..]
  have h1 := q.u.lip_full (q.sep hx.1) (q.sep hy.1) w.tape e s
  have h2 := q.u.lip_tail (q.sep hx.1) (q.sep hy.1) w.tape e s
  rw [dist_eq_norm] at h1 h2
  exact max_le (le_mul_of_one_le_left (norm_nonneg _) (le_max_left ..))
    (max_le (h1.trans h) (h2.trans h))

/-!
### A template with two parameters

The data above vary with mass and pose, and are Lipschitz.
Now use two independent small parameters

* `h` = central width,
* `a` = how much tail correction to *omit*. We use values 0 and
  `h * decay`, the latter taking us to rank one.

We evaluate all the needed quantities as smooth formulas in data and
these two parameters. In particular, we include as two of the outputs

* tilt: this will vanish at rank one;
* remainder in divided slope, written by a smooth formula (we only
  need it to give this remainder at `a=0`).
-/

abbrev Out (D : Dim) :=
  (Wish × (V D.d →L[ℝ] V D.d) × V D.d) × (V D.d × V D.d)

/-- At `a=0`, intended outputs. -/
def expected (w : Song r) (e : Edge) (s : Side) (x : Input D) : Out D :=
  let S := q.profile w
  let slope := q.B.slope (q.t.sep x.1) w.tape e s (q.y + x.2 • q.v)
  ((S.wish x e s, S.half x e.side, S.ray x e s),
    S.tilt x e s, S.divided x e s - slope • axis D.d 1)

def second (z : Data D) := q.y + z.1.2 • q.v
def third (z : Data D) := q.B.z q.y q.v z.1.2

def shift (k : Tag D) (h : ℝ) (z : Data D) :=
  rot D h (q.B.main k.2.2 (q.second z)) (q.B.main k.2.2 (q.third z))

def excess (h : ℝ) (z : Data D) :=
  (h * ((q.first z).2⁻¹ * (z.2.1 (q.third z)).2)) • axis D.d 2

def row2 (h a : ℝ) (z : Data D) :=
  h • z.2.1 (q.second z) - a • z.2.2 (q.second z)
def row3 (h a : ℝ) (z : Data D) :=
  h ^ 2 • z.2.1 (q.third z) - (h * a) • z.2.2 (q.third z)

def terminal (h a : ℝ) (z : Data D) :=
  assemble D.d (q.first z) (q.row2 h a z) (q.row3 h a z)

/-- Template map. -/
def template (k : Tag D) (p : (ℝ × ℝ) × Data D) : Out D :=
  let h := p.1.1
  let z := p.2
  let t := q.terminal h p.1.2 z
  let ray := Train.ray k.1 (k.2.1.time 1) t.2
  let U := q.shift k h z
  ((wish D q.t z.1.1 k.1 t, U, ray), U ray - axis D.d 0, q.excess h z)

def eval (w : Song r) (e : Edge) (s : Side) (p : ℝ × ℝ) (x : Input D) : Out D :=
  q.template (q.tag e s) (p, q.data w e s x)

lemma nc_template {p : (ℝ × ℝ) × Data D} (hp : p.2 ∈ q.domain k) :
    NCAt (q.template k) p := by
  obtain ⟨hy, hv, h0, h1⟩ := q.p.frame q.frame
  have nf : NCAt (fun x => q.first x.2) p := by unfold first; nc [q.p.first]
  have ns : NCAt (fun x => q.second x.2) p := by unfold second; nc
  have nt : NCAt (fun x => q.third x.2) p := by
    have e : q.B.z q.y q.v = _ := funext (q.valid.affine q.frame)
    unfold third
    rw [e]
    nc
  have n2 : NCAt (fun x => q.row2 x.1.1 x.1.2 x.2) p := by unfold row2; nc
  have n3 : NCAt (fun x => q.row3 x.1.1 x.1.2 x.2) p := by unfold row3; nc
  have nu : NCAt (fun x => q.shift k x.1.1 x.2) p := by
    unfold shift
    apply nc_rot <;> nc [q.p.main k.2.2]
  have sign (s : Side) : NCConst (s.time 1) := by cases s <;> simp only [Side.time] <;> nc
  have g := q.good hp
  have nv := g.vel_ne (q.row2 p.1.1 p.1.2 p.2) (q.row3 p.1.1 p.1.2 p.2)
  unfold template terminal excess
  nc [g.snd_ne, nc_wish NCAt.id.snd.fst.fst nf n2 n3 g, nc_assemble nf n2 n3 D.d]

/-! ### Evaluation at live parameters, zero, and rank-one shadow -/

def live (w : Song r) : ℝ × ℝ := (q.B.h w.c, 0)

lemma h_pos (c) : 0 < q.B.h c :=
  (Real.rpow_pos_of_pos (pow_pos zero_lt_two _) _).trans_le (q.valid.width c).1

lemma eval_live (hw : w.toTheme = q.T) (hx : x ∈ q.area) (e s) :
    q.eval w e s (q.live w) x = q.expected w e s x := by
  let z := q.data w e s x
  let h := q.B.h w.c
  have d := Speed.divided (q.good (q.maps w e s hx)) (z.2.1 (q.second z))
    (z.2.1 (q.third z)) (q.h_pos w.c).ne'
  let L := q.B.play D.d (q.t.sep x.1) w q.y q.v x.2
  let out := (L.y (e.enc s), L.vel (q.t.sep x.1) (w.step e) e s)
  have tip : assemble D.d (q.first z) (h • z.2.1 (q.second z)) (h ^ 2 • z.2.1 (q.third z)) = out :=
    (q.coherent hx).tip _ hw ..
  rw [tip] at d
  have t : q.terminal h 0 z = out := by
    rw [terminal, row2, row3, zero_smul, mul_zero, zero_smul, sub_zero, sub_zero]
    exact tip
  change q.template _ ((h, 0), z) = _
  simp only [template, t]
  exact Prod.ext rfl (Prod.ext rfl d.symm)

lemma unit (hw : w.toTheme = q.T) (hx : x ∈ q.area) (e s) :
    ‖(q.profile w).ray x e s‖ = 1 := by
  change ‖(q.expected w e s x).1.2.2‖ = 1
  rw [← q.eval_live hw hx]
  exact Train.norm_ray _ _ ((q.good (q.maps w e s hx)).vel_ne _ _)

/-- Collinear wish, extended in masses. -/
def reference (w : Song r) (e : Edge) (s : Side) (x : Input D) : Wish :=
  wish D q.t x.1 (q.tag e s).1 (assemble D.d (q.first (q.data w e s x)) 0 0)

lemma eval_zero (w : Song r) (e s x) :
    let o := q.eval w e s (0, 0) x
    o.1.1 = q.reference w e s x ∧ o.1.2.1 = 1 ∧ o.2.2 = 0 := by
  have t z : q.terminal 0 0 z = assemble D.d (q.first z) 0 0 := by
    simp [terminal, row2, row3]
  simp only [eval, template]
  constructor
  · rw [t]; rfl
  · exact ⟨rot_zero .., by simp [excess]⟩

def shadow (w : Song r) (e : Edge) := (q.B.h w.c, q.B.h w.c * q.B.decay e)

lemma eval_shadow (w : Song r) (hx : x ∈ q.area) (e s) :
    let o := q.eval w e s (q.shadow w e) x
    o.1.1.speed = (q.reference w e s x).speed ∧ o.2.1 = 0 := by
  let h := q.B.h w.c
  let z := q.data w e s x
  let M := q.B.main e.side
  have eq y : z.2.1 y = M y • q.first z + q.B.decay e • z.2.2 y :=
    (q.coherent hx).decomp ..
  have t : q.terminal h (h * q.B.decay e) z =
      rankOne D (q.first z) h (M (q.second z)) (M (q.third z)) := by
    rw [terminal, row2, row3, eq, eq, rankOne]
    apply congrArg₂ (assemble D.d _)
    · rw [smul_add, smul_smul, smul_smul, add_sub_cancel_right]
    · rw [smul_add, smul_smul, smul_smul, ← mul_assoc, pow_two, add_sub_cancel_right]
  simp only [eval, template, shadow]
  rw [t]
  exact ⟨rank_speed .., sub_eq_zero.mpr (rank_ray (q.good (q.maps w e s hx)) _ _ _)⟩

/-! ### Estimates from the two comparisons -/

def params : Set (ℝ × ℝ) := closedBall 0 (1 + q.C)

lemma rate_le (n : ℕ) : q.B.rate ^ n ≤ 1 :=
  pow_le_one₀ q.valid.rate.1.le q.valid.rate.2.le

lemma live_bound (w) : ‖q.live w‖ ≤ q.B.rate ^ w.c := by
  change max ‖q.B.h w.c‖ ‖(0 : ℝ)‖ ≤ _
  est [q.h_pos w.c, (q.valid.width w.c).2]

lemma live_mem (w) : q.live w ∈ q.params :=
  mem_closedBall_zero_iff.mpr (((q.live_bound w).trans (q.rate_le _)).trans
    (le_add_of_nonneg_right q.u.coef.le))

lemma estimates : ∃ K > 0, ∀ (w : Song r), w.toTheme = q.T → ∀ e s,
    Cost K q.area (q.expected w e s) ∧
    Cost (K * q.B.rate ^ w.c) q.area
      (fun x => q.expected w e s x - q.eval w e s (0, 0) x) ∧
    Cost (K * q.B.rate ^ (w.c + e.i)) q.area
      (fun x => q.expected w e s x - q.eval w e s (q.shadow w e) x) := by
  have rect k := Cost.rect (s := q.params) (isCompact_closedBall ..)
    (q.compact k) (convex_closedBall ..) (fun _ hx => (q.nc_template hx.2).analyticAt)
  obtain ⟨A, hA, rect⟩ := ((eventually_gt_atTop 0).and (eventually_all.mpr rect)).exists
  obtain ⟨L, hL, lip⟩ := q.lip
  let K := A * (1 + q.C) * L
  refine ⟨K, by unfold K; est [hA, hL, q.u.coef], fun w hw e s => ?_⟩
  specialize rect (q.tag e s)
  specialize lip w e s
  have live := q.live_mem w
  constructor
  · have c := (rect.slice _ live).pull (q.maps w e s) hL lip
    exact (c.congr (fun _ hx => q.eval_live hw hx e s)).weaken (by unfold K; est [hA, hL, q.u.coef])
  have diff p (hp : p ∈ q.params) a (ha : ‖q.live w - p‖ ≤ (1 + q.C) * a) :
      Cost (K * a) q.area (fun x => q.expected w e s x - q.eval w e s p x) := by
    have c := (rect.diff _ live p hp).pull (q.maps w e s) hL lip
    apply Cost.weaken (c.congr (fun _ hx => by rw [← q.eval_live hw hx]; rfl))
    unfold K
    est [hA, hL, ha]
  constructor
  · apply diff 0 (mem_closedBall_self (by est [q.u.coef]))
    rw [sub_zero]
    est [q.u.coef, q.live_bound w]
  have d : ‖q.live w - q.shadow w e‖ ≤ q.C * q.B.rate ^ (w.c + e.i) := by
    rw [pow_add]
    change max ‖q.B.h w.c - q.B.h w.c‖ ‖0 - q.B.h w.c * q.B.decay e‖ ≤ _
    est [q.h_pos w.c, (q.valid.width w.c).2, (q.u.decay e).1, (q.u.decay e).2]
  have p := pow_pos q.valid.rate.1 (w.c + e.i)
  apply diff
  · apply mem_closedBall_zero_iff.mpr
    est [q.live_bound w, d, q.rate_le (w.c + e.i), q.rate_le w.c, q.u.coef]
  · est [d, p]

/-! ### Agreement across terminals -/

lemma action (w x k s s') :
    ((q.profile w).wish x (edgeAt k s) s).action =
    ((q.profile w).wish x (edgeAt k s') s').action := by
  simp only [profile, Speed.full, wish, Wish.action, enc_edgeAt]

lemma circ (hw : w.toTheme = q.T) (hx : x ∈ q.area) (e) :
    ((q.profile w).wish x e e.side.flip).circ =
    (w.out e).2 * ((q.profile w).wish x e e.side).circ := by
  let c s := ((q.profile w).wish x e s).circ
  have phys : c .past = (w.step e).2 * c .future := by
    have tr := (q.coherent hx).transfer D.d hw q.y q.v x.2 e
    simp only [c, profile, Speed.full, wish, Wish.circ, Edge.enc_future, Edge.enc_past]
    rw [← tr, ← q.valid.src, ← q.valid.dst]
    simp only [Layout.vel, play]
    exact q.t.circ_step (q.B.leg e) (g := w.step e) (q.pos _ hx.1) (w.step_pos e)
      ((q.coherent hx).time_pos w.tape e) _
  change c _ = _ * c _
  unfold Song.step at phys
  cases h : e.side
  · rw [h] at phys
    exact phys
  · rw [h] at phys
    change c .past = (w.out e).2⁻¹ * c .future at phys
    change c .future = _ * c .past
    rw [phys, mul_inv_cancel_left₀ (w.out_pos e).2.ne']

/-! ### Scene validity -/

lemma center {a} (ha : a ∈ Icc (-1 : ℝ) 1) : (q.m, a) ∈ q.area :=
  ⟨mem_closedBall_self q.δ_pos.le, ha⟩

lemma restrict {E : Type} [SeminormedAddCommGroup E] {f : Input D → E} {c}
    (h : Cost c q.area f) : Cost c (Icc (-1) 1) (fun a => f (q.m, a)) :=
  h.pull_one (fun _ ha => q.center ha) (fun _ _ =>
    max_le (by change ‖q.m - q.m‖ ≤ _; rw [sub_self, norm_zero]; exact norm_nonneg _) le_rfl)

lemma scenes {A : ℝ} (ha : q.ε ≤ A / 1000) (b : ℝ) :
    ∃ K > 0, ∀ (w : Song r), w.toTheme = q.T →
      (q.profile w).Valid (q.col b) q.y q.v q.m A K q.δ w := by
  obtain ⟨K, hK, c⟩ := q.estimates
  refine ⟨K, hK, fun w hw => ?_⟩
  specialize c w hw
  refine {
    width := ⟨?_, (q.valid.width w.c).2⟩
    wish := fun e s => (c e s).1.fst.fst
    half := ?_
    isRot := fun _ _ _ => isRot_rot D _ _ _
    unit := fun _ hx => q.unit hw hx
    tilt := ?_
    speed := ?_
    close := ?_
    divided := ?_
    action := fun _ _ => q.action _ _
    circ := fun _ hx => q.circ hw (q.center hx)
  }
  · have h := (q.valid.width w.c).1
    rw [← hw] at h
    exact le_trans (Real.rpow_le_rpow_of_exponent_le
      (one_le_pow₀ (by norm_num)) (neg_le_neg ha)) h
  · intro d
    refine (c ⟨d, 0⟩ d).2.1.fst.snd.fst.congr ?_
    intro x hx
    dsimp only [Prod.fst_sub, Prod.snd_sub]
    rw [(q.eval_zero _ _ _ _).2.1]; rfl
  · intro e s
    refine (c e s).2.2.snd.fst.congr ?_
    intro x hx
    dsimp only [Prod.fst_sub, Prod.snd_sub]
    rw [(q.eval_shadow w hx e s).2, sub_zero]; rfl
  · intro e s
    refine (q.restrict (c e s).2.2.fst.fst.fst).congr ?_
    intro x hx
    exact congrArg (_ - ·) (q.eval_shadow w (q.center hx) e s).1
  · intro e s
    refine (q.restrict (c e s).2.1.fst.fst).congr ?_
    intro x hx
    exact congrArg (_ - ·) (q.eval_zero w e s _).1
  · intro e s
    refine (q.restrict (c e s).2.1.snd.snd).congr ?_
    intro x hx
    dsimp only [Prod.snd_sub]
    rw [(q.eval_zero _ _ _ _).2.2, sub_zero]; rfl

/-! ### Numerical access -/

lemma tendsto_set {α X : Type} [TopologicalSpace X] {x : α → X} {k : Set X}
    {l : Filter α} (h : ∀ᶠ a in l, x a ∈ k) : Tendsto x l (nhdsSet k) :=
  fun _ hs => h.mono fun _ hx => subset_of_mem_nhdsSet hs hx

lemma runs_indexed {α ι X Y : Type} [Finite ι] [Encode ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Coord X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Coord Y]
    {C : Ctx α} {x : α → X} {i : α → ι}
    {f : ι → X → Y} {k : ι → Set X}
    (hk : ∀ j, IsCompact (k j)) (hf : ∀ j z, z ∈ k j → NCAt (f j) z)
    (hi : Runs .nc C i) (hx : RunsR .nc C x) (hm : ∀ᶠ a in C.l, x a ∈ k (i a)) :
    RunsR .nc C (fun a => f (i a) (x a)) := by
  refine RunsR.finite_cases hi (fun j =>
    (NCAt.runsR_compact (hk j) (hf j) (hx.on _) (tendsto_set ?_)).congr ?_)
  · exact C.eventually_on.mpr (hm.mono fun a ha (e : i a = j) => e ▸ ha)
  · exact C.eventually_on.mpr (Eventually.of_forall (fun a (e : i a = j) => by subst j; rfl))

lemma playable : q.profile.Playable q.T q.m q.δ := by
  intro α C w x e hw _ hm known hx he
  have h := q.p.h known.runs_c known.poly_c
  have live : RunsR .nc C (fun a => q.live (w a)) := h.pair .zero
  have term s : RunsR .nc C (fun a => q.expected (w a) (e a) s (x a)) := by
    have sep := NCAt.runsR_compact (isCompact_closedBall q.m q.δ)
      (fun _ _ => q.nc_sep _) hx.fst (tendsto_set (hm.mono fun _ ha => ha.1))
    obtain ⟨_, ta, fu⟩ := q.p.compute.choose_spec.2 sep (hm.mono fun _ ha => q.compute ha.1)
      known he (Runs.const s)
      (Eventually.of_forall (fun _ => le_trans (Nat.div_le_self ..) (Nat.le_succ _)))
    have data : RunsR .nc C (fun a => q.data (w a) (e a) s (x a)) := hx.pair (fu.pair ta)
    have tag : Runs .nc C (fun a => q.tag (e a) s) :=
      (q.p.site (he.edge_enc (Runs.const s))).pair ((Runs.const s).pair he.edge_side)

    have peval := runs_indexed
      (fun k => (show IsCompact q.params from isCompact_closedBall ..).prod (q.compact k))
      (fun _ _ hz => q.nc_template hz.2) tag (live.pair data)
      (hm.mono fun _ ha => ⟨q.live_mem _, q.maps _ _ _ ha⟩)
    exact peval.congr ((hw.and hm).mono fun _ ha => q.eval_live ha.1 ha.2 _ _)
  exact ⟨h, (term .future).fst.snd.fst, RunsR.pi (fun s => (term s).fst.fst),
    RunsR.pi (fun s => (term s).fst.snd.snd)⟩

lemma profile_valid {A : ℝ} (ha : q.ε ≤ A / 1000) (b) :
    q.profile.Valid q.T (q.col b) q.y q.v q.m A := by
  obtain ⟨K, pos, h⟩ := q.scenes ha b
  exact ⟨q.δ, q.δ_pos, q.playable, K, pos, Eventually.of_forall (fun _ w hw _ => h w hw)⟩

end Stage

/-! ### Assembly -/

lemma full_valid {t : Train D.Body D.Ext} {B : Blueprint D.p r}
    {m : Mass D.Body} {T : Theme r} {y v} {ε A : ℝ}
    (hm : m.Pos) (h : B.Valid (t.sep m) T ε)
    (p : B.Predictable (t.sep m) T) (ha : ε ≤ A / 1000) (hf : B.frame y v) (b) :
    (Speed.full D t B y v).Valid T (collinear D t B m b) y v m A := by
  obtain ⟨C, radius, u⟩ := h.uniform
  have sep : ContinuousAt t.sep m := (t.ncAt_sep NCAt.id).analyticAt.continuousAt
  have pos : ∀ᶠ x in nhds m, x.Pos := eventually_all.mpr fun i =>
    (continuous_apply (A := fun _ => ℝ) i).continuousAt.eventually
      (eventually_gt_nhds (hm i))
  obtain ⟨δ, δp, d⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem pos (sep (inter_mem (closedBall_mem_nhds _ u.radius)
      (closedBall_mem_nhds _ p.compute.choose_spec.1))))
  let q : Stage D r := ⟨t, m, B, T, ε, y, v, C, radius, δ, h, u, p, hf, δp,
    fun _ hx => (d hx).1, fun _ hx => (d hx).2.1, fun _ hx => (d hx).2.2⟩
  exact q.profile_valid ha b

/-- From layout blueprints to collinear and full matching profiles. -/
public theorem spec (P : Problem) (h : P.Blueprints) : P.Profiles := by
  have small : ∀ᶠ k in Three.hierarchy, k.s ≤ k.A / 1000 := by knobs
  filter_upwards [h, small] with k h hk
  exact ⟨select_spec (collinear_valid P.m_pos h.valid),
    fun hf => full_valid P.m_pos h.valid h.predictable hk hf _⟩

end OAI.MathematicalPhysics.NewtonianGravity.One.Speed
