module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage.Lanes
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTransmitGeometry
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage.DryAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage.Coast -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Exits -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeCrossingAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CvJet -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.ZoomAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Winds.ThirdWedgeWindDecode -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSoftAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price

-- internal

/-!
# The installed flight tube

Site part of Kit.2, including comoving tests stable even over the
whole past, and assembly of flight geography with all the margins.

Input to `create_site`:
the station hypotheses (`Winds`) plus the availability of ruling lanes
(`HasLanes`). Target: see `Tube` for all required flight properties.
A dry dock theorem supplies the local geometry — periodic district near
the marking, short print shot, etc. A coast theorem gives the critical
*strict* inequalities (`Floats`) on a particular angular annulus
for the unperturbed station.

Here:
* `Quiet`: on an aperture around the marked direction, the good
  rank and separation properties already hold stably. This does not
  yet need any strict separation *from* the marked direction.
* `cross`: directions away from marked also have short crossing.
* `Stable`: with fixed displacement scale small enough for Coast
  and the short crossing, get through-tail bounds with margins,
  stably.
* `Plan`, `Ready`: play off these choices against each other.
  In particular, the separation floor on guiding directions
  (`σ/C`) dominates the launch offset bound (`Cσ²`); this lets us
  call on the lane guarantees for the ruling directions.
* `Ready.tube`: assemble.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage

set_option autoImplicit false

open Cyl

-- begin internal

namespace Site
open scoped Price

open Set Ray Wedge Lanes Filter Topology
open scoped Accelerate

variable {c : Source.Config}

/-! ## Quiet directions

Uniform tail estimates for an aperture about the marked generator.
Includes separation, dividing by elapsed time on short flights;
and the spatial test for detector rays. Proved by compactness and
first-jet comparisons including at infinity. This part independent
of actual site choices.
-/

def Cone (S : Station c) (e u : ℝ) (z : Phase 3) : Prop :=
  offset S u z.1 ≤ e ∧ freq z = 1 ∧ miss S u z.2 ≤ e

def Rank (z : Phase 3) (f : Phase 3 → X 2) : Prop :=
  ∀ q, z.2 ⬝ᵥ q = 0 → fderiv ℝ f z (0, q) = 0 → q = 0

def Look (q : Phase 3) (a : ℝ) (f : Phase 3 → Phase 3) : Prop :=
  ∀ v, ‖v‖ ≤ a * ‖fderiv ℝ (fun x => (f (x, q.2)).1) q.1 v‖

abbrev photo (T : Station c) (u t : ℝ) (z : Phase 3) :=
  T.zoom.sample u u z t

abbrev lastLabel (T : Station c) (u : ℝ) := T.zoom.label u u
abbrev tag (T : Station c) (u : ℝ) := yLabel T.zoom u u
abbrev frame (T : Station c) (u : ℝ) := T.zoom.read u u
abbrev emit (T : Station c) (u : ℝ) := T.zoom.emit u u

def Sight (T : Station c) (e u : ℝ) (z : Phase 3) : Prop :=
  T.zoom.Basin u z ∧
  Rank z (tag T u) ∧
  (∀ t < u, Projects 2 (prop (T.G .inner) u t z vertPlane)) ∧
  ∀ t ≤ u+e, Track T u t z →
    Look (frame T u z) e⁻¹ (photo T u t ∘ emit T u)

def Gap (T : Station c) (e u : ℝ) (x p q : X 3) : Prop :=
  e * dist p q ≤ dist (tag T u (x, p)) (tag T u (x, q)) ∧
  ∀ t < u, e * min (u-t) 1 * dist p q ≤
    dist (photo T u t (x, p)).1 (photo T u t (x, q)).1

/-- Unit launch close to the mark of `S` ⇒ flies well even in `T`:
label rank and basin, past vertical propagation, spatial block
(bound in comoving coordinates), sky separation. -/
def Quiet (S T : Station c) (e : ℝ) : Prop :=
  ∀ u x p, Cone S e u (x, p) →
    Sight T e u (x, p) ∧ ∀ q, Cone S e u (x, q) → Gap T e u x p q

variable {e : ℋ ℝ}

lemma rank {f : ℋ (Phase 3 → X 2)} {z : ℋ (Phase 3)} {z₀ : Phase 3}
    {f₀ : Phase 3 → X 2}
    (hz : Cv z z₀) (h : CvJet 1 f z f₀ z₀) (r : Rank z₀ f₀) :
    Ev (Rank z f) := by
  simp only [Rank, Ev.forall_iff, Ev.imp_iff]
  intro v hd hv
  by_contra hn
  obtain ⟨w, hw, hc⟩ := exists_cv_norm (Ev.not_iff.mpr hn)
  apply hw
  apply r
  · exact (hz.sndC.dotC hc).eq_constC (by evt [hd] with d; rw [dotProduct_smul, d, smul_zero])
  refine (h.toCvD.apply ((Cv.constC 0).pairC hc)).eq_constC ?_
  evt [hv] with hv
  rw [← smul_zero (A := X 3) ‖v‖⁻¹, ← Prod.smul_mk, map_smul, hv, smul_zero]

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- If the vector is still visible relative to scale `a`, any
infinitesimal factor gives us room. -/
lemma visible {a : ℋ ℝ} (ha : Ev (0 < a)) {x : ℋ F} (he : Cv e 0)
    (hn : ¬ Cv (a⁻¹ • x) 0) :
    Ev (e * a ≤ ‖x‖) := by
  by_contra h
  apply hn
  rw [Cv, tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Ev.all (norm_nonneg _)) ?_ he
  evt [Ev.not_iff.mpr h, ha] with h p
  rw [norm_smul, Real.norm_of_nonneg (by positivity), ← div_eq_inv_mul]
  exact (div_le_iff₀ p).mpr (lt_of_not_ge h).le

lemma look_apply {f : Phase 3 → Phase 3} {q : Phase 3}
    (h : DifferentiableAt ℝ f q) (v : X 3) :
    fderiv ℝ (fun x => (f (x, q.2)).1) q.1 v = (fderiv ℝ f q (v, 0)).1 := by
  have i := (hasFDerivAt_id (𝕜 := ℝ) q.1).prodMk (hasFDerivAt_const q.2 q.1)
  have k := (h.hasFDerivAt.comp q.1 i).fst
  exact DFunLike.congr_fun k.fderiv v

lemma look {f : ℋ (Phase 3 → Phase 3)} {f₀ : Phase 3 → Phase 3}
    {q : ℋ (Phase 3)} {q₀ : Phase 3} (h : CvJet 1 f q f₀ q₀)
    (t : ∀ v, Station.Winds.Tri v (fderiv ℝ f₀ q₀ v))
    (he : Cv e 0) (hp : Ev (0 < e)) : Ev (Look q e⁻¹ f) := by
  simp only [Look, Ev.forall_iff]
  intro v
  by_cases hn : Ev (v = 0)
  · evt [hn] with hv; simp [hv]
  obtain ⟨w, hw, hc⟩ := exists_cv_norm (Ev.not_iff.mpr hn)
  have hne : fderiv ℝ (fun x => (f₀ (x, q₀.2)).1) q₀.1 w ≠ 0 := by
    rw [look_apply h.toCvD.diff₀]
    intro he
    obtain ⟨h₁, _, h₂⟩ := t (w, 0)
    rw [he] at h₁ h₂
    exact hw (h₂ h₁.symm (by simp)).symm
  have k : CvJet 1 f (q.1, q.2) f₀ (q₀.1, q₀.2) := h
  have m := k.left.fst.toCvD.apply hc
  simp only [map_smul] at m
  have pos := (Ev.not_iff.mpr hn).mono (fun g => norm_pos_iff.mpr g)
  evt [hp, visible pos he (fun k => hne (tendsto_nhds_unique m k))] with hp k
  exact (le_inv_mul_iff₀ hp).mpr k

variable {S : Station c} {T : ℋ (Station c)} {u t B : ℋ ℝ} {u₀ t₀ : ℝ}

/-- A zero in the spatial variation survives reading into new coordinates. -/
lemma blank (h : Calm S) {u t : ℝ} {z v : Phase 3}
    (hs : Track S u t z) (hv : (fderiv ℝ (glide S u t) z v).1 = 0)
    (hd : DifferentiableAt ℝ (photo S u t) z) :
    (fderiv ℝ (photo S u t) z v).1 = 0 := by
  let f := fun z => (glide S u t z).1
  let k := fun x : X 3 => (S.zoom.read u t (x, 0)).1
  have hi : DifferentiableAt ℝ (fun x => (u, t, x, (0 : X 3))) (f z) := by fun_prop
  have hk : DifferentiableAt ℝ k (f z) :=
    (((h.charted.read_reg _ trivial).differentiableAt (by norm_num)).comp _ hi).fst
  have j := hd.hasFDerivAt.fst
  rw [show (fun z => (photo S u t z).1) = k ∘ f from
    funext fun z => read_spatial S.zoom u t (p := glide S u t z) rfl] at j
  have e := j.unique (hk.hasFDerivAt.comp z hs.flows.differentiableAt.hasFDerivAt.fst)
  have a : (fderiv ℝ (photo S u t) z v).1 =
      fderiv ℝ k (f z) (fderiv ℝ (glide S u t) z v).1 :=
    DFunLike.congr_fun e v
  rw [a, hv, map_zero]

lemma detect (h : Calm S) {w : X 3} (hw : (pole S u₀).2 ⬝ᵥ w = 0)
    (he : (fderiv ℝ (lastLabel S u₀) (pole S u₀) (0, w)).1 = 0) : w = 0 := by
  refine h.y_rank u₀ u₀ hw ?_
  unfold lastLabel at he
  rw [h.y_diff (h.basin_pole u₀), he]
  rfl

namespace Axis

variable (d : Drifts S T B) (hu : Cv (u-B) u₀)
include d hu

variable {z : ℋ (Phase 3)}

lemma cone (h : Ev (Cone S e u z)) (he : Cv e 0) : Cv z (pole S u₀) := by
  have k := d.pole_base hu
  apply k.dist_zeroC
  refine squeeze_zero' (Ev.all dist_nonneg) ?_ he
  exact h.mono fun h => by rw [Prod.dist_eq]; exact max_le h.1 h.2.2

section

variable (hz : Cv z (pole S u₀))
include hz

lemma basin : Ev (T.zoom.Basin u z) :=
  d.basin hu hz (d.base.genPole u₀).lt (d.base.basin_pole u₀)

lemma tag_cv : CvJet 1 (tag T u) z (tag S u₀) (pole S u₀) :=
  (d.y hu hu hz (d.base.genPole u₀).lt (d.base.basin_pole u₀)).right.right

lemma tail (ht : Follows (t-B) atBot) :
    CvJet 1 (photo T u t) z (lastLabel S u₀) (pole S u₀) :=
  (d.tail hu hu hz ht (d.base.genPole u₀).lt (d.base.basin_pole u₀)).right.right

omit hu in
lemma track (ht : Ev (t ≤ u)) : Ev (Track T u t z) := by
  have g := d.base.genPole u₀
  evt [d.toSoftLimit.worlds, hz.fstC.lenC.lt_constC g.lt, hz.sndC.neC g.snd, ht] with w h n t
  exact w.backward h.le n t

lemma finite_photo (ht : Cv (t-B) t₀) (hs : Ev (Track T u t z)) :
    CvJet 1 (photo T u t) z (photo S u₀ t₀) (pole S u₀) :=
  (d.sample hu hu hz ht (d.base.genPole u₀).snd hs).right.right

lemma finite_flow (ht : Cv (t-B) t₀) (hs : Ev (Track T u t z)) :
    CvJet 1 (glide T u t) z (glide S u₀ t₀) (pole S u₀) :=
  (d.flow_jet _ hu hz ht (d.base.genPole u₀).snd hs).right.right

lemma reframe {f : ℋ (Phase 3 → Phase 3)} {f₀ : Phase 3 → Phase 3}
    (hf : CvJet 1 f z f₀ (pole S u₀)) :
    CvJet 1 (f ∘ emit T u) (frame T u z) (f₀ ∘ emit S u₀) (frame S u₀ (pole S u₀)) := by
  refine CvJet.comp ?_ (d.emit hu hu (d.read hu hu hz).val).right.right
  have k : Ev (emit T u (frame T u z) = z) :=
    d.toSoftLimit.calm.mono fun h => h.charted.emit_read ..
  rw [show emit S u₀ (frame S u₀ (pole S u₀)) = (pole S u₀) from d.base.charted.emit_read ..]
  exact ⟨fun m hm => by evt [hf.uc m hm, k] with h e; rwa [e],
    hf.reg, fun m hm => (hf.cv m hm).congr_ev (by evt [k] with e; rw [e])⟩

/-- Spatial block. Finite centered time or the unlimited past:
both have triangular limit once we frame in comoving variables. -/
lemma looking (he : Cv e 0) (hp : Ev (0 < e))
    (ht : Ev (t ≤ u+e)) (hs : Ev (Track T u t z)) :
    Ev (Look (frame T u z) e⁻¹ (photo T u t ∘ emit T u)) := by
  have h : Cv ((u+e)-B) (u₀+0) := (hu.addC he).congr_ev (by evt []; ring)
  obtain ⟨a, ha, hq⟩ := d.base.axis u₀ u₀
  rcases time_before h ht with ⟨t₀, ht⟩ | ht
  · exact look (reframe d hu hz (finite_photo d hu hz ht hs))
      (d.base.winds.axis_sample_triangle ha hq) he hp
  · exact look (reframe d hu hz (tail d hu hz ht))
      (d.base.winds.axis_label_triangle ha hq) he hp

/-- Past vertical propagation test. In the unlimited past we detect
a rank failure by reading the endpoint spatially, hence in the limit
through the label. Finite times use ordinary propagation except as
elapsed time tends to zero, when we use a short-time lemma. -/
lemma vert (ht : Ev (t < u)) : Ev (Projects 2 (prop (T.G .inner) u t z vertPlane)) := by
  have le := ht.mono fun h => h.le
  have hs := track d hz le
  have hf := hs.mono fun h => h.flows
  rcases time_before hu le with ⟨t₀, ht'⟩ | ht'
  · have g := d.base.genPole u₀
    by_cases eq : t₀ = u₀
    · subst t₀
      exact d.local_vert hu ht' hz g.lt g.snd (ht.mono fun h => h.ne)
    refine ev_vert hf hz.sndC (fun hv hw he => ?_)
    exact (vert_iff (g.seg t₀).flows).mp (g.vert eq) _ hw
      (((finite_flow d hu hz ht' hs).toCvD.apply ((Cv.constC 0).pairC hv)).fstC.eq_constC he)
  · refine ev_vert hf hz.sndC (fun hv hw he => ?_)
    have j := (tail d hu hz ht').toCvD
    refine detect d.base hw ((j.apply ((Cv.constC 0).pairC hv)).fstC.eq_constC ?_)
    evt [d.toSoftLimit.calm, hs, he, j.diff] with h s e j
    exact blank h s e j

lemma sight (he : Cv e 0) (hp : Ev (0 < e)) : Ev (Sight T e u z) := by
  simp only [Sight, Ev.and_iff, Ev.forall_iff, Ev.imp_iff]
  exact ⟨basin d hu hz, rank hz (tag_cv d hu hz) (fun _ => d.base.y_rank u₀ u₀),
    fun _ => vert d hu hz,
    fun _ => looking d hu hz he hp⟩

/-- At finite centered times: if there is no separation (relative to a
given scale), this is also the case back in Eulerian variables. -/
lemma restore (ht : Ev (t ≤ u)) (ht' : Cv (t-B) t₀)
    {y : ℋ (Phase 3)} (hy : Cv y (pole S u₀)) {a : ℋ ℝ}
    (h : Cv (a • ((photo T u t z).1 - (photo T u t y).1)) 0) :
    Cv (a • ((glide T u t z).1 - (glide T u t y).1)) 0 := by
  have k (x : ℋ (Phase 3)) (hx : Cv x (pole S u₀)) :=
    (finite_photo d hu hx ht' (track d hx ht)).val.fstC
  have j := CvJet.secant (fun w hw =>
    (d.emit hu ht' (hw.pairC (Cv.constC 0))).right.right.left.fst)
    (k _ hy) (k _ hz) h
  rw [map_zero] at j
  refine j.congr_ev ?_
  evt [d.toSoftLimit.calm] with g
  have m (x : Phase 3) : (T.zoom.emit u t ((photo T u t x).1, 0)).1 =
      (glide T u t x).1 :=
    (emit_spatial T.zoom u t (q := photo T u t x) rfl).trans
      (congrArg Prod.fst (g.charted.emit_read u t (glide T u t x)))
  rw [m, m]

end

/-- Separation. For a limiting normalized sky secant, compare images
by first jet. The tail-time trichotomy is as for `vert`; for very short flights
normalize also by elapsed time. -/
lemma gap {x p q : ℋ (X 3)}
    (hz : Cv (x, p) (pole S u₀)) (hy : Cv (x, q) (pole S u₀))
    (hp : Ev (len p = 1)) (hq : Ev (len q = 1))
    (he : Cv e 0) (hpos : Ev (0 < e)) : Ev (Gap T e u x p q) := by
  by_cases eq : Ev (p = q)
  · evt [eq] with h
    simp [Gap, h]
  have ne := Ev.not_iff.mpr eq
  have rp := ne.mono fun n => dist_pos.mpr n
  obtain ⟨v, hn, hv, c⟩ := exists_cv_sky hz.sndC hy.sndC hp hq ne
  have w : Cv ((dist p q)⁻¹ • ((x, p) - (x, q))) (0, v) := by
    refine ((Cv.constC 0).pairC c).congr_ev ?_
    evt []
    simp [Prod.mk_sub_mk, Prod.smul_mk]
  simp only [Gap, Ev.and_iff, Ev.forall_iff, Ev.imp_iff]
  constructor
  · have k := CvJet.secant (fun _ hr => tag_cv d hu hr) hy hz w
    simpa only [dist_eq_norm] using
      visible rp he (fun h => hn (d.base.y_rank u₀ u₀ hv (tendsto_nhds_unique k h)))
  intro t ht
  have le := ht.mono fun h => h.le
  let z : ℋ (X 3) := (photo T u t (x, p)).1
  let y : ℋ (X 3) := (photo T u t (x, q)).1
  have get {a : ℋ ℝ} (ha : Ev (0 < a)) (m : Ev (min (u-t) 1 ≤ a))
      (hn : ¬ Cv ((a * dist p q)⁻¹ • (z-y)) 0) :
      Ev (e * min (u-t) 1 * dist p q ≤ dist z y) := by
    evt [visible ((ha.and rp).mono fun h => mul_pos h.1 h.2) he hn, m, hpos] with h m p
    rw [mul_assoc, dist_eq_norm z y]
    exact le_trans (by gcongr) h
  have full := get (Ev.all zero_lt_one) (Ev.all (min_le_right ..))
  simp only [one_mul] at full
  rcases time_before hu le with ⟨t₀, ht'⟩ | ht'
  · have g := d.base.genPole u₀
    by_cases eq : t₀ = u₀
    · subst t₀
      apply get (ht.mono (fun h => sub_pos.mpr h)) (Ev.all (min_le_left ..))
      intro h
      obtain ⟨b, nb, k⟩ := d.local_sky_dir hu ht' hz.fstC g.lt hp hq (ht.mono fun h => h.ne) ne
      apply nb
      have j := (restore d hu hz le ht' hy h).negC
      rw [neg_zero] at j
      refine tendsto_nhds_unique k (j.congr_ev ?_)
      evt []
      rw [← neg_smul, mul_inv, ← neg_mul, ← inv_neg, neg_sub, mul_smul]
    refine full (fun h => ?_)
    have k := (CvJet.secant
      (fun _ hr => finite_flow d hu hr ht' (track d hr le)) hy hz w).fstC
    exact hn ((vert_iff (g.seg t₀).flows).mp (g.vert eq) v hv
      (tendsto_nhds_unique k (restore d hu hz le ht' hy h)))
  · have k := (CvJet.secant (fun _ hr => tail d hu hr ht') hy hz w).fstC
    exact full (fun h => hn (detect d.base hv (tendsto_nhds_unique k h)))

end Axis

lemma quiet (s : Calm S) : ∃ e > 0, e < (1 : ℝ) ∧
    ∀ T : Station c, T.Winds → Station.soft e S T → Quiet S T e := by
  apply exists_small
  intro e he hp
  simp only [Quiet, Ev.and_iff, Ev.forall_iff, Ev.imp_iff]
  refine ⟨he.lt_constC zero_lt_one, ?_⟩
  intro T w g u x p h
  obtain ⟨B, u₀, d, hu⟩ := (SoftLimit.of_soft he s w g).anchor u
  have hz := Axis.cone d hu h he
  exact ⟨Axis.sight d hu hz he hp,
    fun q k => Axis.gap d hu hz (Axis.cone d hu k he)
      (h.mono fun h => h.2.1) (k.mono fun k => k.2.1) he hp⟩

/-! ## Short crossing away from the marked direction -/

def EarlyCross (S : Station c) (τ r o : ℝ) : Prop :=
  ∀ u z, offset S u z.1 ≤ o → freq z = 1 → r ≤ miss S u z.2 →
  Track S u (u+τ/4) z → 0 < tide S (u+τ/4) (glide S u (u+τ/4) z)

lemma cross (s : Calm S) {τ r : ℝ} (ht : 0 < τ) (hr : 0 < r) :
    ∃ o > 0, EarlyCross S τ r o := by
  apply exists_small
  intro o ho _
  simp only [EarlyCross, Ev.forall_iff, Ev.imp_iff]
  intro u z hx hf hm hs
  by_contra h
  have hb := (Ev.not_iff.mpr h).mono fun e => le_of_not_gt e
  obtain ⟨B, u₀, d, hu⟩ := s.soft.anchor u
  obtain ⟨p, hf, hp⟩ := exists_cv_unit hf
  let z₀ := ((S.mark.z u₀).1, p)
  have hz : Cv z z₀ :=
    ((d.mark_base hu).fstC.dist_zeroC (squeeze_zero' (Ev.all dist_nonneg) hx ho)).pairC hp
  have ht' : Cv ((u+τ/4)-B) (u₀+τ/4) :=
    (hu.addC (Cv.constC _)).congr_ev (by evt []; ring)
  have n : z₀.2 ≠ 0 := by
    change p ≠ 0
    rintro rfl; simp at hf
  have he := d.frost.segment .inner hu hz ht' n hs
  have hpos : 0 < tide S (u₀+τ/4) (glide S u₀ (u₀+τ/4) z₀) := by
    refine s.tide_after he (by price) (s.zero u₀) (fun g => ?_)
    have e : ang p = ang (S.mark.z u₀).2 :=
      congrArg Prod.snd (g.lift.symm.trans (s.gen u₀).lift)
    have := hr.trans_le ((Cv.constC r).leC (d.miss hu hp) hm)
    have k : ang p = p := by simp [ang, hf]
    rw [miss, ← e, k, dist_self] at this
    exact lt_irrefl _ this
  exact hpos.not_ge (d.frost.gap_nonpos .inner ht'
    (d.flow_jet .inner hu hz ht' n hs).val.fstC (Cv.constC 0) hb)

lemma EarlyCross.early {τ r o : ℝ} (h : EarlyCross S τ r o) (s : Calm S)
    (ht : 0 < τ) {u t : ℝ} {z : Phase 3}
    (hx : offset S u z.1 ≤ o) (hf : freq z = 1) (hm : r ≤ miss S u z.2)
    (hs : Track S u t z) (hb : tide S t (glide S u t z) ≤ 0) :
    t < u+τ/4 := by
  by_contra! hn
  have k := hs.mono (show u+τ/4 ∈ uIcc u t from mem_uIcc_of_le (by price) hn)
  exact (h _ _ hx hf hm k).not_ge (s.tide_before k hs hn hb)

/-! ## Stability for fixed displacement scale

These include the through-tail bounds in Run but not ranks (which
come from Quiet). Only the direction-independent region claim and
short crossing for the larger aperture (needed also for the ink
cone) have to work without label clearance.
-/

def Light (d : Design) (T : Station c) (u t : ℝ) (z : Phase 3) : Prop :=
  let w := glide T u t z
  let r := photo T u t z
  d.B⁻¹ ≤ ‖r.1‖ ∧ ‖r.1‖ ≤ d.B ∧
  (depth T.zoom.b u t ≤ d.B⁻¹ → d.B⁻¹ ≤ ‖X.tail r.1‖) ∧
  (tide T t w ≤ d.δ →
    Near T.zoom d (event t w) ∧ freq w ≤ d.B * (-w.2 0) ∧ r.2 0 < 0)

/-- Uniform bounds near the district (`Slip`). Exits in all
directions; short inside leg on directions sufficiently separated
from marked (`r` or more); good comoving bounds on the specified
annulus `[σ/C, a]` of direction deviations. -/
def Stable (S T : Station c) (C σ r a : ℝ) (d : Design) : Prop :=
  ∀ u x, Slip S C σ u x →
    (let y := X.cons u x
     rad y < 0.4 ∧ gap (T.H .inner) y < 0 ∧ Near T.zoom d y) ∧
    ∀ p, len p = 1 →
      (Exits T.G u (x, p) ∧ endTime T.G u (x, p) ≤ u+d.B) ∧
      (r ≤ miss S u p → Brief T.G (T.H .inner) d u (x, p)) ∧
      (miss S u p ∈ Icc (σ/C) a →
        d.B⁻¹ ≤ ‖tag T u (x, p)‖ ∧
        ∀ t ≤ endTime T.G u (x, p), Light d T u t (x, p))

variable {d : ℋ Design} {τ near : ℝ}

structure Large (d : ℋ Design) (τ near : ℝ) : Prop where
  small : Cv d.δ 0
  pos : Ev (0 < d.B)
  inv : Cv (d.B⁻¹) 0
  time : Ev (d.τ = τ)
  close : Ev (d.near = near)
  near_pos : 0 < near

lemma Large.dominates (L : Large d τ near)
    {b c : ℋ ℝ} {x y : ℝ} (hb : Cv b x) (hc : Cv c y) (hp : 0 < y) :
    Ev (b ≤ d.B * c) := by
  evt [(L.inv.mulC hb).ltC hc (by simpa), L.pos] with h p
  exact (inv_mul_le_iff₀ p).mp h.le

lemma Large.big (L : Large d τ near) {b : ℋ ℝ} {x : ℝ} (hb : Cv b x) :
    Ev (b ≤ d.B) := by
  simpa only [mul_one] using L.dominates hb (Cv.constC 1) zero_lt_one

lemma near_iff (s : Calm S) (d : Design) (u : ℝ) (x : X 3) :
    Near S.zoom d (X.cons u x) ↔ offset S u x < d.near := by
  simp only [Near, X.cons_zero, s.chart_pole, offset]
  change dist (X.cons u x) (X.cons u _) < _ ↔ _
  rw [dist_eq_norm, dist_eq_norm, ← X.cons_sub, sub_self, X.norm_cons]
  simp

lemma Large.within (L : Large d τ near) (g : Drifts S T B)
    {x : ℋ (X 3)} {x₀ : X 3} (hu : Cv (u-B) u₀) (hx : Cv x x₀)
    (hn : offset S u₀ x₀ < near) :
    Ev (Near T.zoom d (X.cons u x)) := by
  evt [g.toSoftLimit.calm, (hx.distC (g.pole_cv hu).fstC).lt_constC hn, L.close] with s h e
  rw [near_iff s, e]
  exact h

/-- Launch data converging to that of one such flight. -/
structure Journey (S : Station c) (T : ℋ (Station c)) (B u : ℋ ℝ)
    (z : ℋ (Phase 3)) (u₀ : ℝ) (z₀ : Phase 3) : Prop where
  g : Drifts S T B
  cu : Cv (u-B) u₀
  cz : Cv z z₀
  base : len z₀.1 < 1
  nz : z₀.2 ≠ 0
  exits : Exits S.G u₀ z₀

namespace Journey

variable {z : ℋ (Phase 3)} {z₀ : Phase 3} (J : Journey S T B u z u₀ z₀)
include J

lemma exits_ev : Ev (Exits T.G u z) :=
  J.g.frost.exits J.cu J.cz J.exits

lemma end_cv : Cv (endTime T.G u z-B) (endTime S.G u₀ z₀) :=
  J.g.frost.cv_endTime J.cu J.cz J.exits

lemma track (ht : Ev (t ≤ endTime T.G u z)) : Ev (Track T u t z) := by
  evt [J.exits_ev, J.g.toSoftLimit.worlds, ht] with h w k
  exact (h.inner_iff w.good3).mpr k

lemma flow (ht : Cv (t-B) t₀) (hs : Ev (Track T u t z)) :
    Cv (glide T u t z) (glide S u₀ t₀ z₀) :=
  (J.g.flow_jet _ J.cu J.cz ht J.nz hs).val

lemma track_base (ht : Cv (t-B) t₀) (hs : Ev (Track T u t z)) :
    Track S u₀ t₀ z₀ :=
  J.g.frost.segment _ J.cu J.cz ht J.nz hs

variable (L : Large d τ near)
include L

lemma nonpos (ht : Cv (t-B) t₀) (hs : Ev (Track T u t z))
    (hb : Ev (tide T t (glide T u t z) ≤ d.δ)) :
    tide S t₀ (glide S u₀ t₀ z₀) ≤ 0 :=
  J.g.frost.gap_nonpos .inner ht (J.flow ht hs).fstC L.small hb

lemma duration : Ev (endTime T.G u z ≤ u+d.B) := by
  evt [L.big (J.end_cv.sub_centerC J.cu)] with h
  exact (sub_le_iff_le_add').mp h

lemma brief
    (h : ∀ t, Track S u₀ t z₀ →
      tide S t (glide S u₀ t z₀) ≤ 0 → t < u₀ + τ/4) :
    Ev (Brief T.G (T.H .inner) d u z) := by
  have cu : Cv ((u+d.τ/4)-B) (u₀+τ/4) :=
    (J.cu.addC (Cv.constC (τ/4))).congr_ev (by evt [L.time] with e; rw [e]; ring)
  simp only [Brief, Ev.forall_iff, Ev.imp_iff]
  intro t ht hb
  rcases time_before J.end_cv ht with ⟨_, ct⟩ | ct
  · exact ct.lt_centerC cu (h _ (J.track_base ct (J.track ht))
      (J.nonpos L ct (J.track ht) hb))
  · exact bot_lt (bot_right ct cu)

lemma depth_finite (ct : Cv (t-B) t₀) : Ev (d.B⁻¹ < depth T.zoom.b u t) := by
  have k : Ev (T.zoom.b.κ = S.zoom.b.κ) := by
    evt [J.g.toSoftLimit.v] with e
    change T.v.κ = S.v.κ
    rw [e]
  exact L.inv.ltC
    (Tendsto.rexp (((Cv.constC S.zoom.b.κ).congr_ev (k.mono fun h => h.symm)).mulC
      (ct.sub_centerC J.cu)))
    (depth_pos ..)

variable (h : Floats S near u₀ z₀)
include h

lemma finite_light (ct : Cv (t-B) t₀) (hs : Ev (Track T u t z)) :
    Ev (Light d T u t z) := by
  obtain ⟨hne, hf⟩ := h.floats (J.track_base ct hs)
  have p := (J.g.sample J.cu J.cu J.cz ct J.nz hs).val
  simp only [Light, Ev.and_iff, Ev.imp_iff]
  refine ⟨(L.inv.ltC p.fstC.normC (norm_pos_iff.mpr hne)).mono (fun k => k.le),
    L.big p.fstC.normC,
    fun k => (Ev.not_iff.mp ((J.depth_finite L ct).mono fun h => h.not_ge) k).elim, ?_⟩
  intro hb
  obtain ⟨hx, hn, hp⟩ := hf (J.nonpos L ct hs hb)
  have w := J.flow ct hs
  exact ⟨L.within J.g ct w.fstC hx,
    L.dominates w.freqC (w.sndC.coordC 0).negC (neg_pos.mpr hn),
    (p.sndC.coordC 0).lt_constC hp⟩

lemma ratio_tail (ct : Follows (t-B) atBot) :
    Ev (Near T.zoom d (event t (glide T u t z))) ∧
    Ev (freq (glide T u t z) ≤ d.B * (-(glide T u t z).2 0)) := by
  obtain ⟨A, t₁, g, c⟩ := J.g.toSoftLimit.anchor t
  have cp := (g.pole_cv c).dist_zeroC
    (J.g.tail_approach J.cu J.cz J.base h.basin ct)
  constructor
  · exact L.within g c cp.fstC (by simpa [offset, pole, dir, Ray.dil] using L.near_pos)
  evt [L.dominates (Cv.constC 1) (cp.sndC.coordC 0).negC (neg_pos.mpr (g.base.neg t₁))] with h
  let w := glide T u t z
  change 1 ≤ d.B * (-((freq w)⁻¹ * w.2 0)) at h
  rw [← mul_neg, mul_left_comm] at h
  have hp : 0 < freq w := by
    refine lt_of_le_of_ne (len_nonneg _) (Ne.symm fun e => ?_)
    rw [e, inv_zero, zero_mul] at h
    exact not_le_of_gt zero_lt_one h
  exact (mul_one _).symm.le.trans ((le_inv_mul_iff₀ hp).mp h)

lemma tail_light (ct : Follows (t-B) atBot) : Ev (Light d T u t z) := by
  have p := (J.g.tail J.cu J.cu J.cz ct J.base h.basin).val
  have hy : 0 < ‖X.tail (S.zoom.label u₀ u₀ z₀).1‖ := norm_pos_iff.mpr h.y_ne
  have hx : 0 < ‖(S.zoom.label u₀ u₀ z₀).1‖ :=
    norm_pos_iff.mpr (fun e => by rw [e] at hy; simp at hy)
  simp only [Light, Ev.and_iff, Ev.imp_iff]
  obtain ⟨k, w⟩ := J.ratio_tail L h ct
  exact ⟨(L.inv.ltC p.fstC.normC hx).mono (fun k => k.le), L.big p.fstC.normC,
    fun _ => (L.inv.ltC p.fstC.tailC.normC hy).mono fun k => k.le,
    fun _ => ⟨k, w, (p.sndC.coordC 0).lt_constC (h.basin.label_neg _)⟩⟩

lemma floats :
    Ev (d.B⁻¹ ≤ ‖tag T u z‖) ∧
      ∀ t : ℋ ℝ, Ev (t ≤ endTime T.G u z) → Ev (Light d T u t z) := by
  have k := (J.g.y J.cu J.cu J.cz J.base h.basin).val
  refine ⟨(L.inv.ltC k.normC (norm_pos_iff.mpr h.y_ne)).mono (fun h => h.le), fun t ht => ?_⟩
  rcases time_before J.end_cv ht with ⟨_, ct⟩ | ct
  · exact J.finite_light L h ct (J.track ht)
  · exact J.tail_light L h ct

end Journey

variable {C σ a r : ℝ}

lemma slip (g : Drifts S T B) {x : ℋ (X 3)} (hu : Cv (u-B) u₀)
    (h : Ev (Slip S C σ u x)) :
    ∃ x₀, Cv x x₀ ∧ Slip S C σ u₀ x₀ := by
  have k := g.mark_base hu
  have b : Ev (‖x - (S.mark.z u).1‖ ≤ C*σ^2) := by
    evt [h] with h; rw [← dist_eq_norm]; exact h.1
  have m : Ev (x - (S.mark.z u).1 ∈ Metric.closedBall 0 (C*σ^2)) := by simpa using b
  obtain ⟨v, _, hv⟩ := exists_cv_mem (isCompact_closedBall ..) m
  let x₀ := v + (S.mark.z u₀).1
  have hx : Cv x x₀ := (hv.addC k.fstC).congr_ev (by evt []; rw [sub_add_cancel])
  exact ⟨x₀, hx, (g.offset hu hx).leC (Cv.constC _) (h.mono fun h => h.1),
    (Cv.constC _).leC (k.sndC.dotC (hx.subC k.fstC)) (h.mono fun h => h.2)⟩

lemma stable (cst : Coast S C near a) (cr : EarlyCross S τ r (C*σ^2))
    (ht : 0 < τ) (hs : σ ∈ Ioc 0 a)
    (L : Large d τ near) (s : SoftLimit S T) :
    Ev (Stable S T C σ r a d) := by
  simp only [Stable, Ev.and_iff, Ev.forall_iff, Ev.imp_iff]
  intro u x hx
  obtain ⟨B, u₀, g, hu⟩ := s.anchor u
  obtain ⟨x₀, cx, sx⟩ := slip g hu hx
  obtain ⟨hx₀, hgap, hn⟩ := cst.region hs sx
  constructor
  · refine ⟨?_, g.frost.gap_neg .inner hu cx (Cv.constC 0) hgap, L.within g hu cx hn⟩
    simpa [rad] using cx.lenC.lt_constC hx₀
  intro p hp
  obtain ⟨p₀, hp₀, cp⟩ := exists_cv_unit hp
  have nz : p₀ ≠ 0 := len_pos.mp (by rw [hp₀]; norm_num)
  have J : Journey S T B u (x, p) u₀ (x₀, p₀) :=
    ⟨g, hu, cx.pairC cp, hx₀.trans (by norm_num), nz, s.base.world.exits hgap nz⟩
  refine ⟨⟨J.exits_ev, J.duration L⟩, fun hm => ?_, fun hm => ?_⟩
  · exact J.brief L (fun _ => cr.early s.base ht sx.1 hp₀
      ((Cv.constC _).leC (g.miss hu cp) hm))
  · exact J.floats L (cst.launch hs sx hp₀
      ((g.miss hu cp).mem_closed isClosed_Icc hm))

/-! ## Assembly

Pick a dry design first and tune its final cost and buffer later.
This allows choosing the stability radius after fixing all aperture
and offset scales. The quiet aperture is independent of these choices.
-/

def tune (d : Design) (p : ℝ) : Design := {d with δ := p, B := p⁻¹}

structure Local (T : Station c) (d : Design) : Prop where
  ok : d.district.Ok (T.G .inner)
  short : Short (T.G .inner) d
  ink : ∀ u z, freq z = 1 → dist (event u z) d.site ≤ d.gateRadius →
    dist z.2 d.ink ≤ d.gateRadius → Ink T.zoom d u z
  print : ∃ p w, Print (T.G .inner) T.zoom d p w

lemma Local.tuned {T : Station c} {d : Design} (h : Local T d) (hb : 0 < d.B)
    {p : ℝ} (hp : d.B ≤ p⁻¹) : Local T (tune d p) := by
  obtain ⟨x, w, k⟩ := h.print
  refine ⟨h.ok, ⟨h.short.good, ?_⟩, ?_, x, w, k.unit, k.cone, k.short, k.hit⟩
  · intro u t e x p q hx h1 h2
    exact (h.short.sky u t e x p q hx h1 h2).trans
      (mul_le_mul_of_nonneg_right hp dist_nonneg)
  intro u z hz hx hm
  have i := h.ink u z hz hx hm
  refine ⟨i.near, fun s t hs ht he => ?_⟩
  obtain ⟨a, b⟩ := i.secant s t hs ht he
  have n := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans b) hb
  exact ⟨a.trans (mul_le_mul_of_nonneg_right hp n), b.trans (mul_le_mul_of_nonneg_right hp n)⟩

/-- Parameters chosen before final tuning. -/
structure Plan (S : Station c) (e C a b σ : ℝ) (l : Lanes) (d : Design) : Prop where
  unit : e ∈ Ioo 0 1
  quiet (T : Station c) : T.Winds → Station.soft e S T → Quiet S T e
  coast : Coast S C d.near a
  aperture : a ≤ e
  lanes : l.Band S a
  aim : l.Works S
  pos : 0 < d.near
  time : d.τ ∈ Ioc 0 (min d.near l.r)
  dry : Dry S l C b σ d
  scale : σ ∈ Ioc 0 a
  floor : σ/C ≤ l.r
  ceil : C*σ^2 ≤ l.r
  room : C*σ^2 < l.r*(σ/C)
  cross : EarlyCross S d.τ (min b l.r) (C*σ^2)

lemma shrink {C n a a' : ℝ} (h : Coast S C n a) (k : a' ≤ a) :
    Coast S C n a' :=
  ⟨fun hs => h.region ⟨hs.1, hs.2.trans k⟩,
    fun hs hx hf m => h.launch ⟨hs.1, hs.2.trans k⟩ hx hf ⟨m.1, m.2.trans k⟩⟩

lemma scale {C a r o : ℝ} (hc : 0 < C) (ha : 0 < a) (hr : 0 < r) (ho : 0 < o) :
    ∃ s > 0, ∀ σ ∈ Ioc 0 s, σ ≤ a ∧ σ/C ≤ r ∧ C*σ^2 ≤ r ∧ C*σ^2 < r*(σ/C) ∧ C*σ^2 ≤ o := by
  refine (nhdsGT_basis_Ioc (0 : ℝ)).eventually_iff.mp ?_
  have t : Tendsto (fun σ : ℝ => σ) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have small : Tendsto (fun σ : ℝ => C * σ^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (t.pow 2).const_mul C
  filter_upwards [t.eventually (gt_mem_nhds ha),
    (t.div_const C).eventually_lt tendsto_const_nhds (by simpa using hr),
    small.eventually (gt_mem_nhds hr), small.eventually (gt_mem_nhds ho),
    (t.const_mul C).eventually_lt (tendsto_const_nhds (x := r/C)) (by simpa using div_pos hr hc),
    self_mem_nhdsWithin] with σ x y z w v p
  refine ⟨x.le, y.le, z.le, ?_, w.le⟩
  rw [sq, ← mul_assoc, show r*(σ/C) = (r/C)*σ by ring]
  exact mul_lt_mul_of_pos_right v p

lemma plan (h : Calm S) (l : HasLanes S) (t : ℝ) (hn : 0 < near) :
    ∃ e C a b σ l d, Plan S e C a b σ l d ∧ d.time = t ∧ d.near = near := by
  obtain ⟨e, ep, eu, q⟩ := quiet h
  obtain ⟨C, hC, setup⟩ := dry_site h.tiny h.winds t hn
  obtain ⟨A, hA, c⟩ := h.coast hC hn
  have cp : 0 < C := zero_lt_one.trans hC
  obtain ⟨a, ha, k⟩ := exists_between (show 0 < min C⁻¹ (min e A) by positivity)
  obtain ⟨l, band, w⟩ := l a ha
  obtain ⟨b, hb, τ, ht, start⟩ := setup a ha (by price) l band
  obtain ⟨o, oh, j⟩ := cross h ht.1 (lt_min hb band.pos)
  obtain ⟨s, hs, small⟩ := scale cp ha band.pos oh
  obtain ⟨σ, hs, d, rfl, rfl, rfl, dry⟩ := start s hs
  obtain ⟨m, f, g, u, v⟩ := small σ hs
  exact ⟨_, _, _, _, _, _, _,
    ⟨⟨ep, eu⟩, q, shrink c (by price), by price, band, w, hn, ht, dry,
      ⟨hs.1, m⟩, f, g, u, fun u z hx => j u z (hx.trans v)⟩, rfl, rfl⟩

structure Ready (S T : Station c) (e C a b σ : ℝ) (l : Lanes) (d : Design) (p : ℝ) : Prop
    extends Plan S e C a b σ l d where
  calm : Calm T
  soft : Station.soft p S T
  buffer : p ∈ Ioc 0 l.r
  budget : p + C*σ^2 < l.r*(σ/C)
  big : d.B ≤ p⁻¹
  separation : (e*d.τ)⁻¹ ≤ p⁻¹
  stable : Stable S T C σ (min b l.r) a (tune d p)
  dock : Local T (tune d p)

lemma cone_region {d : Design} {f : X 4 → Set (X 3)} {x : X 4} {p : X 3}
    (h : d.Cone f x p) : x ∈ closure d.district.region :=
  closure_minimal (t := {z : X 4 × X 3 | z.1 ∈ closure d.district.region})
    (fun _ h => subset_closure h.1) (isClosed_closure.preimage continuous_fst) h

section

variable {T : Station c} {e b p : ℝ} {l : Lanes} {d : Design}

namespace Ready

variable (h : Ready S T e C a b σ l d p)
  {u : ℝ} {x y : X 3} {z : Phase 3}
include h

lemma aperture_bound : l.r ≤ e := h.lanes.lt.le.trans h.aperture

lemma aperture_use : Quiet S T e :=
  h.quiet T h.calm.winds (h.soft.mono (h.buffer.2.trans h.aperture_bound))

lemma rule (hn : len y = 1) (hr : d.Rule (X.cons u x) y) :
    miss S u y ∈ Ioo l.r a :=
  h.lanes.bound _ _ (h.dry.rule hr) hn

lemma spans (hn : len y = 1) (ha : d.Admits (X.cons u x) y) :
    Slip S C σ u x ∧ miss S u y ∈ Icc (σ/C) a := by
  rcases ha with g | g
  · have m := h.dry.guide hn g
    exact ⟨h.dry.region (cone_region g), m.1, m.2.trans h.lanes.lt.le⟩
  · have m := h.rule hn g
    exact ⟨h.dry.region (cone_region g), h.floor.trans m.1.le, m.2.le⟩

lemma cone (hn : len y = 1) (ha : d.Admits (X.cons u x) y) : Cone S e u (x, y) :=
  ⟨(h.spans hn ha).1.1.trans (h.ceil.trans h.aperture_bound), hn,
    (h.spans hn ha).2.2.trans h.aperture⟩

lemma run (hz : freq z = 1) (ha : d.Admits (event u z) z.2) :
    Run T.G (T.H .inner) T.zoom (tune d p) u z := by
  obtain ⟨k, m⟩ := h.spans hz ha
  obtain ⟨label, bounds⟩ := ((h.stable _ _ k).2 _ hz).2.2 m
  obtain ⟨basin, rank, past, _⟩ := (h.aperture_use u _ _ (h.cone hz ha)).1
  exact ⟨basin, label, rank, bounds, past⟩

lemma e_cost : e⁻¹ ≤ p⁻¹ :=
  (inv_le_inv₀ h.unit.1 h.buffer.1).mpr (h.buffer.2.trans h.aperture_bound)

lemma time_bound : d.τ ≤ e :=
  (h.time.2.trans (min_le_right ..)).trans h.aperture_bound

lemma sep {w : X 3} (hy : len y = 1) (hw : len w = 1)
    (ha : d.Admits (X.cons u x) y) (hb : d.Admits (X.cons u x) w) :
    Separation T.zoom (tune d p) u x y w := by
  obtain ⟨a, b⟩ := (h.aperture_use u x y (h.cone hy ha)).2 w (h.cone hw hb)
  constructor
  · intro t ht
    change t ≤ u-d.τ at ht
    have m : d.τ ≤ min (u-t) 1 := by price [h.time_bound, h.unit.2]
    have z := b t (by price [h.time.1])
    exact le_trans ((le_inv_mul_iff₀ (mul_pos h.unit.1 h.time.1)).mpr
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left m h.unit.1.le) dist_nonneg).trans z))
      (mul_le_mul_of_nonneg_right h.separation dist_nonneg)
  · exact le_trans ((le_inv_mul_iff₀ h.unit.1).mpr a)
      (mul_le_mul_of_nonneg_right h.e_cost dist_nonneg)

lemma aimed (hz : freq z = 1) (hr : d.Rule (event u z) z.2) :
    (¬ d.Guide (event u z) z.2) ∧ Brief T.G (T.H .inner) (tune d p) u z ∧
      ∃ stop, Aimed c.count T.G T.H T.zoom (tune d p) u z stop := by
  have k := h.dry.region (cone_region hr)
  have m := (h.rule hz hr).1
  have v := h.stable _ _ k
  refine ⟨fun g => m.not_ge (h.dry.guide hz g).2,
    (v.2 _ hz).2.1 ((min_le_right ..).trans m.le), ?_⟩
  refine h.aim.aim (d := tune d p) h.calm.winds h.buffer.2 h.soft
    (h.time.2.trans (min_le_right ..)) h.buffer.2
    ((inv_le_inv₀ h.lanes.pos h.buffer.1).mpr h.buffer.2)
    hz (k.1.trans h.ceil) (h.dry.rule hr) v.1.2.1 ?_
  intro q hn hg
  have n := h.dry.guide hn hg
  exact ⟨n.2, lt_of_le_of_lt (add_le_add (le_refl p) k.1)
    (lt_of_lt_of_le h.budget (mul_le_mul_of_nonneg_left n.1 h.lanes.pos.le))⟩

lemma brief (hz : freq z = 1) (hx : dist (event u z) d.site ≤ d.gateRadius)
    (hm : b ≤ miss S u z.2) : Brief T.G (T.H .inner) (tune d p) u z :=
  ((h.stable _ _ (h.dry.region (subset_closure (h.dry.gate hx)))).2 _ hz).2.1
    ((min_le_left ..).trans hm)

lemma tube : Tube c.count T.G T.H T.zoom (tune d p) where
  radius := h.dry.radius
  time := h.time.1
  buffer := h.buffer.1
  large := h.dry.large.trans h.big
  positive := h.pos
  ok := h.dock.ok
  fan := h.dry.fan
  ink := h.dry.ink
  region x := by
    rw [← X.cons_tail x]
    exact fun hx => (h.stable _ _ (h.dry.region hx)).1
  site _ := h.dry.gate
  short := h.dock.short
  exits _ _ hx hz := ((h.stable _ _ (h.dry.region hx)).2 _ hz).1
  run _ _ := h.run
  sep _ _ _ _ := h.sep
  aim _ _ := h.aimed
  fanCone u z hz hx hp := by
    obtain ⟨k, m⟩ := h.dry.fanCone hz hx hp
    exact ⟨k, h.brief hz hx m⟩
  spatial u z hz hx hp t ht hb := by
    obtain ⟨k, m⟩ := h.dry.fanCone hz hx hp
    have hg : d.Admits (event u z) z.2 :=
      Or.inl (subset_closure (show event u z ∈ d.district.region ∧ _ from ⟨h.dry.gate hx, k⟩))
    have hs := (h.aperture_use _ _ _ (h.cone hz hg)).1
    have he := ((h.stable _ _ (h.spans hz hg).1).2 _ hz).1.1
    have short : t < u+d.τ/4 := h.brief hz hx m t ht hb
    have look := hs.2.2.2 t (by price [h.time_bound, h.unit.1])
      ((he.inner_iff h.calm.world.good3).mpr ht)
    exact fun v => le_trans (look v) (mul_le_mul_of_nonneg_right h.e_cost (norm_nonneg _))
  inkCone u z hz hx hp := by
    obtain ⟨k, m⟩ := h.dry.inkCone hz hx hp
    exact ⟨k, h.brief hz hx m, h.dock.ink u z hz hx hp⟩

end Ready

lemma prepare (s : Calm S) (h : Plan S e C a b σ l d) :
    ∃ p > 0, ∀ T : Station c, T.Winds → Station.soft p S T →
      Ready S T e C a b σ l d p := by
  obtain ⟨r, hr, k⟩ := h.dry.robust
  apply exists_small
  intro p hp hz
  simp only [Ev.forall_iff, Ev.imp_iff]
  intro T w g
  have j := SoftLimit.of_soft hp s w g
  have L : Large (tune d p) d.τ d.near :=
    ⟨hp, hz.mono (fun h => inv_pos.mpr h),
      hp.congr_ev (Ev.all (inv_inv _).symm), Ev.all rfl, Ev.all rfl, h.pos⟩
  have v := stable h.coast h.cross h.time.1 h.scale L j
  have room : Ev (p+C*σ^2 < l.r*(σ/C)) :=
    (hp.addC (Cv.constC _)).lt_constC (by rw [zero_add]; exact h.room)
  evt [hz, hp.lt_constC h.lanes.pos, hp.lt_constC hr, room, w, g, j.calm, v,
       L.big (Cv.constC d.B), L.big (Cv.constC (e*d.τ)⁻¹)] with hz m n q w g hc v bg sep
  obtain ⟨i, f, o, p⟩ := k T w (g.mono n.le)
  have pos : 0 < d.B := lt_of_lt_of_le (by norm_num) h.dry.large
  exact ⟨h, hc, g, ⟨hz, m.le⟩, q, bg, sep, v, Local.tuned ⟨i, f, o, p⟩ pos bg⟩

end

end Site

-- end internal

open Site in -- internal
/-- Install a tube (with periodic district) with given site time, with
arbitrarily small short time scale and nearness parameter.
Stable conclusion: tube properties and print shot available
on the indicated soft neighborhood of `S` (among `Winds`). -/
public theorem create_site {c : Source.Config}
    (tiny : c.α < 1 / (10 ^ 9 * c.M)) {S : Station c}
    (hs : S.Winds) (lanes : HasLanes S)
    (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (d : Design) (δ : ℝ), 0 < δ ∧ d.time = t ∧ d.τ < ε ∧ d.near < ε ∧
      d.district.Periodic S.L ∧
      ∀ T : Station c, T.Winds → Station.soft δ S T →
      Tube c.count T.G T.H T.zoom d ∧ ∃ p w, Print (T.G .inner) T.zoom d p w := /-impl-/ by
  have s : Calm S := ⟨tiny, hs⟩
  obtain ⟨n, hn, k⟩ := exists_between hε
  obtain ⟨_, _, _, _, _, _, d, h, rfl, rfl⟩ := plan s lanes t hn
  obtain ⟨p, hp, r⟩ := prepare s h
  exact ⟨tune d p, p, hp, rfl, lt_of_le_of_lt (h.time.2.trans (min_le_left ..)) k, k,
    h.dry.periodic, fun T w g => ⟨(r T w g).tube, (r T w g).dock.print⟩⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage
