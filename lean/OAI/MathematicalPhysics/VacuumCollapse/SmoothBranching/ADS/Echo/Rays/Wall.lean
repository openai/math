module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Rays.Band
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.PaletteBasicAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveLongitudeHol
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackAPITubeAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Echo on the wall

ADS qecho: identification of the box wave-front criterion for face coefficients
with the packet tube description from qpackwall.

* In the edge chart, at a nonzero label, we see either zero or a single modulation
  determined by a shot. This uses the rim classification in the ray geometry.
  Thus we have a box-holomorphy test at the given modulation.
* We convert this to and from the longitude chart (film test) on the marked bands.
  The key estimate is agreement of the two phases across the box, up to constants
  and price-zero errors (independent of which longitude in the box is used to
  sample the rimwise frequency).
* We can therefore go between the WF test and a blend of one/two film tube tests.
  Distinct tubes (ordinary vs extended chamber) split by a cutoff in time.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Rays

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped KArith
open ZoomCalc Wave Box
open scoped Matrix

variable [Request] [Design] [Block] [Loom]
variable {P : Plan} {r r' : Ray} {x y : KCyl} {v : Vec} {f : KCyl → KC}

/-! ## Edge chart -/

section
omit [Loom]

def onWall (x : KCyl) : KESU := (x.1, KS3.equator x.2)
def toWall (y : KESU) : KCyl := (y.1, KSph.toSph (KS3.xyz y.2))

lemma z_wall (x : KCyl) : KESU.z (onWall x) = 0 := KS3.z_equator _

lemma χ_wall (x : KCyl) : χ (onWall x) = K.pi/2 := KS3.chi_equator _

lemma n_wall (x : KCyl) : n (onWall x) = x.2.1 := by
  rw [n, s, χ_wall, K.sin_pi_div_two, inv_one, one_smul]
  exact KS3.xyz_equator _

lemma toWall_onWall (x : KCyl) : toWall (onWall x) = x := by
  unfold toWall onWall
  rw [KS3.xyz_equator, KSph.toSph_val_self]

lemma onWall_inj : Function.Injective onWall :=
  Function.LeftInverse.injective toWall_onWall

lemma exists_wall {y : KESU} (h : KESU.z y = 0) : ∃ x, onWall x = y := by
  refine ⟨toWall y, Prod.ext rfl ?_⟩
  have e := KS3.polar_chi y.2
  rw [(KS3.z_eq_zero_iff y.2).mp h, KS3.polar_pi_div_two] at e
  exact e

lemma arc_wall {u : K → KCyl} (h : Arc u) : Arc (fun t => onWall (u t)) := by
  refine h.fst.pair ?_
  change Arc (fun t => packQ (u t).2.1 0)
  have a : Arc (fun t => (u t).2.1) := h.snd
  intro i
  fin_cases i
  · exact a.apply 0
  · exact a.apply 1
  · exact a.apply 2
  · exact Arc.const 0

lemma pair_vec (v w : Vec) : pairZ v w = v ⬝ᵥ w := by
  simp only [pairZ_pi, pairZ_k, dotProduct]

end

lemma rim_wall (P : Plan) (x : KCyl) : Rim P.s.L P.p (onWall x) :=
  rim_of_zero (z_wall _)

/-- Direct wall version of the edge patch. -/
def window (P : Plan) (x : KCyl) (v : Vec) : KCyl :=
  (x.1 + spanAt P.s.L P.p (mid (onWall x)) * pairZ x.2.1 v,
    moveN x.2.1 (mon P.p • v))

def panes (P : Plan) (x y : KCyl) : Vec :=
  (inChart P.s.L P.p (onWall x) (onWall y)).2

namespace Ready
variable (h : Ready P)
include h

lemma edge_eq (x : KCyl) (v : Vec) :
    edge P.s.L P.p (onWall x) v = onWall (window P x v) := by
  rw [edge, chart_rim h.width h.pos (rim_wall ..), rimMap]
  simp only [χ_wall, n_wall, mul_zero, add_zero, KS3.polar_pi_div_two, window]
  rw [pair_vec x.2.1]; rfl

variable [ChartTheory]

lemma hol_window (x : KCyl) : Hol (window P x) (tile Vec) := by
  intro g ag mg
  unfold window
  refine Arc.pair ?_ ?_
  · exact ((Arc.const _).add ((Arc.const _).mul (ag.linear (pairZLinear x.2.1))))
  · have z := hol_moveN ((Arc.const x.2).pair ((Arc.const (mon P.p)).smul ag)) fun t ht =>
      ⟨Set.mem_univ _, ((Price.mon P.p).smul (show Price 0 (g t) from mg ht)).mono
        (by simpa using h.pos.le)⟩
    exact z

lemma window_zero (x : KCyl) : window P x 0 = x := by
  apply onWall_inj
  rw [← h.edge_eq]
  exact (chart_lens h.width h.pos (onWall x)).zero

lemma adj_window (x : KCyl) (hv : Price 0 v) :
    Adj P.s.L P.p (onWall x) (onWall (window P x v)) := by
  rw [← h.edge_eq]
  exact adj_edge h.width h.pos hv

lemma panes_spec (g : Adj P.s.L P.p (onWall x) (onWall y)) :
    Price 0 (panes P x y) ∧ window P x (panes P x y) = y := by
  have L := chart_lens h.width h.pos (onWall x)
  refine ⟨(L.maps_patch g).2, onWall_inj ?_⟩
  rw [← h.edge_eq, edge, show ((0, panes P x y) : Patch) =
      inChart P.s.L P.p (onWall x) (onWall y) from Prod.ext ?_ rfl]
  · exact L.right_patch g
  · rw [inChart_rim h.width h.pos (rim_wall ..), rimIn]
    simp only [χ_wall, sub_self, zero_div]

lemma hol_panes (x : KCyl) : Hol (panes P x)
    {y | Adj P.s.L P.p (onWall x) (onWall y)} :=
  fun _ ag mg => ((chart_lens h.width h.pos (onWall x)).hol_patch (arc_wall ag) mg).snd

end Ready

lemma lifts_window [ChartTheory] (P : Plan) (x : KCyl) : Lifts (window P x) :=
  ((LiftsOn.const _).add ((LiftsOn.const _).mul ((LiftsOn.const _).pairZ .id))).pair
    (lifts_moveN.comp ((LiftsOn.const x.2).pair ((LiftsOn.const _).smul .id))
      (Set.mapsTo_univ ..))

variable {ν : Phase}

lemma Ready.brush_iff (h : Ready P) :
    P.Brush ν f ↔ ∀ x k, WF (f ∘ window P x) k →
      Allow P (onWall x) ν (dual P.s.L P.p (onWall x) (0, k)) := by
  have e (x) : (fun v => f (toWall (edge P.s.L P.p (onWall x) v))) = f ∘ window P x := by
    funext v
    rw [h.edge_eq, toWall_onWall]
    rfl
  change (∀ y, KESU.z y = 0 → ∀ η, Saw _ _ _ (fun z => f (toWall z)) η → _) ↔ _
  constructor
  · intro g x k wk
    apply g (onWall x) (z_wall _)
    rw [saw_rim (rim_wall ..), e]
    exact ⟨rfl, wk⟩
  · rintro g y hy ⟨t, k⟩ w
    obtain ⟨x, rfl⟩ := exists_wall hy
    rw [saw_rim (rim_wall ..), e] at w
    have et : t = 0 := w.1
    subst t
    exact g x k w.2

/-! ## Key of a marked point -/

/-- Mark with row witness. -/
structure Marked (P : Plan) (r : Ray) (x : KCyl) : Prop
    extends Band P r (mid (onWall x)) x.2.1

lemma Marked.adj (m : Marked P r x)
    (g : Adj P.s.L P.p (onWall x) (onWall y)) : Marked P r y := by
  rw [Adj.rim_at_iff m.width m.pos (rim_wall ..) m.pinned, n_wall, n_wall] at g
  refine ⟨(m.toBand.tilt g.2.2).shift ?_⟩
  rw [mid, mid, sub_sub_sub_cancel_right, add_comm]
  exact g.1.sin_of

/-- Modulation of an edge patch at a mark. -/
def wallNote (P : Plan) (r : Ray) (x : KCyl) : Vec :=
  let a := tone P r x.2.1
  mon P.p • (a.2.2 - (P.s.L (mid (onWall x)) * a.2.1) • x.2.1)

section
variable [ChartTheory]

lemma Ready.project (h : Ready P) {y : KESU} {z : View} (q : Allow P y ν z) :
    Allow P y ν (dual P.s.L P.p y (readout P.s.L P.p y z)) :=
  Allow.inductionOn (motive := fun i w =>
    Allow P y i (dual P.s.L P.p y (readout P.s.L P.p y w))) q
    (fun _ low => .of_price
      ((price_dual h.width h.pos _ (price_readout h.width h.pos _ low)).mono (by simp)))
    (fun _ _ atom => by
      rw [← mute_pull h.width h.pos, dual_mute h.width h.pos,
        dual_pull h.width h.pos atom.null.tan]
      exact atom.allow)
    (fun a b => by rw [readout_add, dual_add]; exact a.add b)

lemma Marked.at_wallNote (m : Marked P r x) :
    Allow P (onWall x) (charge r) (dual P.s.L P.p (onWall x) (0, wallNote P r x)) := by
  have w := rim_wall P x
  have b : Band P r (mid (onWall x)) (n (onWall x)) := by rw [n_wall]; exact m.toBand
  have d := m.toReady.project (b.allow_rimView w)
  rw [readout, ite_eq_right (w.not_core m.width m.pos), ite_eq_left w,
    n_wall, Prod.smul_mk, smul_zero] at d
  exact d

lemma Marked.wallNote_iff (m : Marked P r x) (v : Vec) :
    Allow P (onWall x) (charge r) (dual P.s.L P.p (onWall x) (0, v)) ↔
      Price 0 (v - wallNote P r x) := by
  have w := rim_wall P x
  have t :
      Price (-P.p) (dual P.s.L P.p (onWall x) (0, v) -
        dual P.s.L P.p (onWall x) (0, wallNote P r x)) ↔ Price 0 (v - wallNote P r x) := by
    rw [← dual_sub, price_dual_iff m.width m.pos, mute, ite_eq_left w, neg_add_cancel]
    exact (show Price 0 ((0 : K), v-wallNote P r x) ↔ Price 0 (v-wallNote P r x) from
      ⟨fun p => p.2, fun p => ⟨.zero, p⟩⟩)
  rw [← t]
  refine ⟨fun g => ?_, m.at_wallNote.offset⟩
  have a := g.sub m.at_wallNote
  rw [sub_self] at a
  exact m.toReady.rim_zero w a

lemma lifts_tile (hf : Lifts f) (P : Plan) (x : KCyl) :
    LiftsOn (f ∘ window P x) (tile Vec) :=
  (hf.comp (lifts_window P x) (Set.mapsTo_univ ..)).mono (Set.subset_univ _)

variable [LocalTheory]

lemma Ready.marked (h : Ready P) (n : ν ≠ 0) (hf : Lifts f)
    (b : P.Brush ν f) (hx : f x ≠ 0) :
    ∃ r, Marked P r x ∧ ν = charge r := by
  have a : (f ∘ window P x) 0 ≠ 0 := by rwa [Function.comp_apply, h.window_zero]
  obtain ⟨_, w⟩ := exists_wf (lifts_tile hf P x) (show Price 0 (0 : Vec) from .zero) a
  obtain ⟨_, m, e, _⟩ := (h.allow_rim (rim_wall ..) n).mp (h.brush_iff.mp b x _ w)
  rw [n_wall] at m
  exact ⟨_, ⟨m⟩, e⟩

/-- Edge modulation phase. -/
def demod (P : Plan) (r : Ray) (x : KCyl) (v : Vec) : K :=
  pairZ (-wallNote P r x) v

def PatchTest (P : Plan) (r : Ray) (f : KCyl → KC) (x : KCyl) : Prop :=
  Hol (fun v => KC.phase (demod P r x v) * f (window P x v)) (tile Vec)

lemma Marked.patch_iff (m : Marked P r x) (hf : Lifts f) :
    PatchTest P r f x ↔ ∀ k, WF (f ∘ window P x) k →
      Allow P (onWall x) (charge r) (dual P.s.L P.p (onWall x) (0, k)) := by
  let g := f ∘ window P x
  have l : LiftsOn (fun v => KC.phase (pairZ (-wallNote P r x) v) * g v) (tile Vec) :=
    ((LiftsOn.const _).pairZ .id).phase.mul (lifts_tile hf P x)
  refine (hol_tile_iff_wf l).trans ?_
  simp only [wf_modulate_iff, m.wallNote_iff, sub_neg_eq_add]
  constructor
  · exact fun h k w => h _ (by rwa [sub_add_cancel])
  · exact fun h k w => add_sub_cancel_right k _ ▸ h _ w

lemma Marked.patch (m : Marked P r x) (hf : Lifts f) (b : P.Brush (charge r) f) :
    PatchTest P r f x :=
  (m.patch_iff hf).mpr (m.toReady.brush_iff.mp b x)

lemma Ready.brush_patch (h : Ready P) (hf : Lifts f)
    (supp : ∀ x, f x ≠ 0 → Marked P r x)
    (test : ∀ x, Marked P r x → PatchTest P r f x) :
    P.Brush (charge r) f := by
  refine h.brush_iff.mpr ?_
  intro x k w
  obtain ⟨v, hv, nz⟩ := w.exists_ne
  have m := (supp (window P x v) nz).adj ((h.adj_window x hv).symm h.width h.pos)
  exact (m.patch_iff hf).mp (test x m) k w

end

/-! ## Longitude increments

For directions near the equator, longitude increment is approximated
by pairing the infinitesimal rotation vector with the axis.
-/

section
omit [Loom]

lemma rotate_cross (q : KS3) (u v : Vec) :
    KS3.rotate q *ᵥ cross3 u v = cross3 (KS3.rotate q *ᵥ u) (KS3.rotate q *ᵥ v) :=
  ((Reads.rep q).rotate_mulVec ((Reads.rep u).cross3 (.rep v))).eq
    (((Reads.rep q).rotate_mulVec (.rep u)).cross3 ((Reads.rep q).rotate_mulVec (.rep v)))
    (.of_forall (S3.rotate_cross3 ..))

lemma cross_lon (q : KS3) (φ z ψ w : K) :
    lat q (cross3 (Pack.lon q φ z).1 (Pack.lon q ψ w).1) =
      K.sqrt (1-z^2) * K.sqrt (1-w^2) * K.sin (ψ-φ) := by
  change lat q (cross3 (KS3.rotate q *ᵥ (KS2.longitude _ _).1)
    (KS3.rotate q *ᵥ (KS2.longitude _ _).1)) = _
  rw [← rotate_cross, lat_rotate, KS2.longitude_val', KS2.longitude_val', K.sin_sub]
  change K.sqrt _ * K.cos φ * (_ * K.sin ψ) - _ * K.sin φ * (_ * K.cos ψ) = _
  karith

variable {a p : ℝ} {q : KS3} {φ ψ z w : K}

lemma actual_z (h : Price a (lat q (Pack.lon q φ z).1)) (ha : 0 < a) :
    lat q (Pack.lon q φ z).1 = z := by
  rw [lat_lon] at *
  exact KS2.longitude_z_of_high (h.high ha)

lemma round_one (h : Price a z) (ha : 0 < a) : Price a (K.sqrt (1-z^2)-1) := by
  simpa using KS2.price_round_sub (h.high ha) High.zero (show Price a _ by rwa [sub_zero])

lemma price_cross_lon (ha : 0 < a) (hp : a ≤ p)
    (hz : Price a z) (hw : Price a w) (d : Price p (ψ-φ)) :
    Price (p+a) (ψ-φ-lat q (cross3 (Pack.lon q φ z).1 (Pack.lon q ψ w).1)) := by
  have e : Price a (K.sqrt (1-z^2)*K.sqrt (1-w^2)-1) := by
    rw [show ∀ x y : K, x*y-1 = x*(y-1)+(x-1) by intros; karith]
    exact (((KS2.exact_round (hz.high ha)).price.mul (round_one hw ha)).mono
      (zero_add a).ge).add (round_one hz ha)
  rw [cross_lon, show ∀ x y : K, x-y*K.sin x = x-K.sin x - K.sin x*(y-1) by intros; karith]
  exact ((d.sub_sin).mono (by karith [ha, hp])).sub (d.sin_of.mul e)

lemma price_lat_wall {v : Vec} (q : KS3) (pv : Price p v) : Price p (lat q v) := by
  rw [lat, ← pair_vec]
  exact ((exact_axis q).price.pairZ pv).mono (zero_add p).ge

lemma price_lat_step [ChartTheory] (ha : 0 < a) (hp : a ≤ p) {x y : KS2}
    (hl : Price a (lat q x.1)) (hy : moveN x.1 v = y) (hv : Price p v) :
    Price (p+a) (lat q v - lat q (cross3 x.1 y.1)) := by
  have px := (KSph.exactPrice_val x).price
  have dd : Price p (x.1 ⬝ᵥ y.1 - 1) := by
    subst y
    rw [show ∀ w : Vec, x.1 ⬝ᵥ w - 1 = x.1 ⬝ᵥ (w-x.1) by intro; rw [dotProduct_sub, x.2], ← pair_vec]
    exact (px.pairZ (price_moveN x hv)).mono (zero_add p).ge
  have d := ExactPrice.one.also (dd.high (ha.trans_le hp))
  have e : cross3 x.1 y.1 = (x.1 ⬝ᵥ y.1) • (v - (x.1 ⬝ᵥ v) • x.1) := by
    rw [← diffN_moveN, hy, diffN, smul_inv_smul₀ d.ne_zero]
  rw [e, lat, lat, dotProduct_smul, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, smul_eq_mul,
    show ∀ c d f : K, c - d*(c-f) = c*(1-d) + d*f by intros; karith]
  refine ((price_lat_wall q hv).mul (dd.sub_symm.mono hp)).add ?_
  have xv : Price p (x.1 ⬝ᵥ v) := by
    rw [← pair_vec]
    exact (px.pairZ hv).mono (zero_add p).ge
  exact (d.price.mul (xv.mul hl)).mono (zero_add _).ge

end

/-! ## Film coordinates and overlap -/

variable {a b : Pack.Polar}

def imageOf (P : Plan) (r : Ray) (a : Pack.Polar) : KCyl :=
  (a.1, Pack.lon (row P r).r a.2.1 a.2.2)

lemma image_onto (P : Plan) (r : Ray) (x : KCyl) : ∃ a, imageOf P r a = x :=
  let ⟨_, d⟩ := exists_lon (row P r).r x.2.2
  ⟨(_, _, _), Prod.ext rfl (Subtype.ext d)⟩

structure Overlap (P : Plan) (r : Ray) (a b : Pack.Polar) : Prop where
  time : Price (P.p+U P r.i) (b.1 - a.1)
  angle : Price P.p (b.2 - a.2)

lemma Overlap.refl (P : Plan) (r : Ray) (a : Pack.Polar) : Overlap P r a a :=
  ⟨by rw [sub_self]; exact .zero, by rw [sub_self]; exact .zero⟩

lemma Overlap.symm (h : Overlap P r a b) : Overlap P r b a :=
  ⟨h.time.sub_symm, h.angle.sub_symm⟩

/-- Film modulation phase, with frequencies taken at φ. -/
def lead (P : Plan) (r : Ray) (φ : K) (a : Pack.Polar) : K :=
  (row P r).F φ / P.g.u r.i * a.1 - (row P r).G φ * a.2.1

namespace Marked

variable (m : Marked P r (imageOf P r a))
include m

lemma price_z : Price (gain P r) a.2.2 :=
  (actual_z m.belt m.gain_pos) ▸ m.belt

lemma high_z : High 0 a.2.2 := m.price_z.high m.gain_pos

lemma adj_overlap (o : Overlap P r a b) :
    Adj P.s.L P.p (onWall (imageOf P r a)) (onWall (imageOf P r b)) := by
  have hz : Price (gain P r) b.2.2 := m.price_z.also (o.angle.snd.mono m.gain_le)
  rw [Adj.rim_at_iff m.width m.pos (rim_wall ..) m.pinned, χ_wall, χ_wall, sub_self,
    n_wall, n_wall]
  exact ⟨o.time, .zero, price_lon_iff.mpr (KS2.price_longitude_sub
    (hz.high m.gain_pos) m.high_z o.angle.fst o.angle.snd)⟩

lemma overlap (o : Overlap P r a b) : Marked P r (imageOf P r b) :=
  m.adj (m.adj_overlap o)

lemma of_adj (d : Adj P.s.L P.p (onWall (imageOf P r a)) (onWall x)) :
    ∃ b, Overlap P r a b ∧ imageOf P r b = x := by
  obtain ⟨⟨t, ψ, w⟩, rfl⟩ := image_onto P r x
  rw [Adj.rim_at_iff m.width m.pos (rim_wall ..) m.pinned, n_wall, n_wall] at d
  obtain ⟨φ, e, p, q⟩ := KS2.exists_longitude_price (x := KS2.longitude ψ w)
    m.high_z m.pos (price_lon_iff.mp d.2.2)
  exact ⟨(t, _, _), ⟨d.1, p, q⟩, Prod.ext rfl (congrArg (KS2.rotate _) e)⟩

omit m in
lemma demod_window (P : Plan) (r : Ray) (x : KCyl) (v : Vec) :
    demod P r x v =
      (row P r).F (az P r x.2.1) * (((window P x v).1 - x.1) / P.g.u r.i)
      - (row P r).G (az P r x.2.1) * lat (row P r).r (mon P.p • v) := by
  simp only [demod, wallNote, tone, window, lat, spanAt]
  rw [pairZ_neg_left, pairZ_smul_left, pairZ_sub_left, pairZ_smul_left, pairZ_smul_left,
    dotProduct_smul, ← pair_vec, smul_eq_mul]
  karith

lemma heading {φ : K} (p : Price P.p (φ-a.2.1)) :
    Price (gain P r)
      (head (row P r).r φ - head (row P r).r (az P r (imageOf P r a).2.1)) := by
  refine Price.sub_trans ?_ (m.heading_best (imageOf P r a).2.2)
  exact price_lon_iff.mpr (KS2.price_longitude_sub High.zero m.high_z (p.mono m.gain_le)
    (by rw [zero_sub]; exact m.price_z.neg))

lemma phase_error [ChartTheory] {φ : K}
    (p : Price P.p (φ-a.2.1)) (o : Overlap P r a b) (hv : Price 0 v)
    (e : window P (imageOf P r a) v = imageOf P r b) :
    Price 0 (lead P r φ b - lead P r φ a - demod P r (imageOf P r a) v) := by
  obtain ⟨f, g⟩ := m.heading_gain (m.heading p)
  have ang : Price (P.p + gain P r)
      (b.2.1 - a.2.1 - lat (row P r).r (mon P.p • v)) := by
    refine (price_cross_lon (q := (row P r).r) m.gain_pos m.gain_le
      m.price_z (m.overlap o).price_z o.angle.fst).sub_trans ?_
    have k : moveN (imageOf P r a).2.1 (mon P.p • v) = (imageOf P r b).2 :=
      congrArg Prod.snd e
    exact (price_lat_step m.gain_pos m.gain_le m.belt k
      (((Price.mon _).smul hv).mono (add_zero _).ge)).sub_symm
  rw [demod_window, e, lead, lead]
  have alg (t s v w u f g f₀ g₀ z : K) :
      f/u*t-g*v-(f/u*s-g*w) - (f₀*((t-s)/u)-g₀*z) =
        (f-f₀)*((t-s)/u) - (g-g₀)*(v-w) - g₀*(v-w-z) := by karith
  erw [alg]
  exact (((f.mul (o.time.div m.scale.low)).mono (by karith)).sub
    ((g.mul o.angle.fst).mono (by karith))).sub
    (((m.G _).price.mul ang).mono (by unfold gain; karith))

end Marked

/-! ## Arc tests -/

lemma Overlap.trans {c : Pack.Polar} (h : Overlap P r a b) (g : Overlap P r b c) :
    Overlap P r a c := ⟨g.time.sub_trans h.time, g.angle.sub_trans h.angle⟩

def discFilm (P : Plan) (r : Ray) (a : Pack.Polar) : Set Pack.Polar :=
  {b | High P.p ((b.1-a.1)/P.g.u r.i) ∧ High P.p (b.2-a.2)}

lemma Live.overlap_disc (h : Live P r) (d : b ∈ discFilm P r a) :
    Overlap P r a b := ⟨(h.scale.div_high_iff.mp d.1).price, d.2.price⟩

def FilmTest (P : Plan) (r : Ray) (f : KCyl → KC) (a : Pack.Polar) : Prop :=
  Hol (fun b => KC.phase (lead P r a.2.1 b) * f (imageOf P r b)) (discFilm P r a)

omit [Loom] in
lemma arc_rotate_iff {g : K → Vec} (q : KS3) :
    Arc (fun t => KS3.rotate q *ᵥ (g t)) ↔ Arc g := by
  have j : Function.Injective (fun v => KS3.rotate q *ᵥ v) := by
    intro x y e
    dsimp only at e
    rw [← sub_eq_zero, ← krad_eq_zero, ← rad_rotate q, Matrix.mulVec_sub, e, sub_self, krad_zero]
  let R := LinearEquiv.ofBijective (KS3.rotate q).mulVecLin ⟨j, rotate_surj q⟩
  exact ⟨fun h => (h.linear R.symm.toLinearMap).congr (fun t _ => R.symm_apply_apply (g t)),
    fun h => h.linear R.toLinearMap⟩

section

variable [ElemTheory]

omit [Loom] in
lemma arc_phase_of {F G : K → K} {A B : K → KC} (hf : Arc F) (hg : Arc G)
    (p : ∀ t ∈ delta, Price 0 (G t - F t - (G 0 - F 0))) (e : Set.EqOn A B delta)
    (h : Arc (fun t => KC.phase (F t) * A t)) :
    Arc (fun t => KC.phase (G t) * B t) := by
  refine (((hg.sub hf).phase p).mul h).congr fun t ht => ?_
  dsimp only
  rw [← mul_assoc, ← KC.phase_add, sub_add_cancel, e ht]

omit [Loom] in
lemma arc_phase_iff {F G : K → K} {A B : K → KC} {c : K} (hf : Arc F) (hg : Arc G)
    (p : ∀ t ∈ delta, Price 0 (G t - c - F t)) (e : Set.EqOn A B delta) :
    Arc (fun t => KC.phase (F t) * A t) ↔ Arc (fun t => KC.phase (G t) * B t) := by
  have d (t) (ht : t ∈ delta) : Price 0 (G t - F t - (G 0 - F 0)) := by
    rw [show G t - F t - (G 0 - F 0) = (G t - c - F t) - (G 0 - c - F 0) by karith]
    exact (p t ht).sub (p _ zero_mem_delta)
  refine ⟨arc_phase_of hf hg d e, arc_phase_of hg hf ?_ e.symm⟩
  intro t ht
  rw [show F t - G t - (F 0 - G 0) = -(G t - F t - (G 0 - F 0)) by karith]
  exact (d t ht).neg

namespace Marked
variable (m : Marked P r (imageOf P r a)) {g : K → Pack.Polar}
include m

lemma arc_modulation [ChartTheory] {u : K → Vec} {φ : K} (f : KCyl → KC)
    (p : Price P.p (φ-a.2.1)) (ag : Arc g) (au : Arc u)
    (o : ∀ t ∈ delta, Overlap P r a (g t))
    (mu : Set.MapsTo u delta (tile Vec))
    (e : ∀ t ∈ delta, window P (imageOf P r a) (u t) = imageOf P r (g t)) :
    Arc (fun t =>
      KC.phase (demod P r (imageOf P r a) (u t)) * f (window P (imageOf P r a) (u t))) ↔
      Arc (fun t => KC.phase (lead P r φ (g t)) * f (imageOf P r (g t))) := by
  refine arc_phase_iff ?_ ?_ (fun t ht => m.phase_error p (o t ht) (mu ht) (e t ht))
    (fun t ht => congrArg f (e t ht))
  · exact au.linear (pairZLinear _)
  · exact ((Arc.const _).mul ag.fst).sub ((Arc.const _).mul ag.snd.fst)

variable [ArcTheory]

lemma arc_image (o : ∀ t ∈ delta, Overlap P r a (g t)) :
    Arc (fun t => imageOf P r (g t)) ↔ Arc g := by
  change (_ ∧ Arc (fun t =>
    KS3.rotate _ *ᵥ (KS2.longitude (g t).2.1 (g t).2.2).1)) ↔ _
  rw [arc_rotate_iff]
  exact and_congr_right fun _ =>
    KS2.arc_longitude_iff (φ := fun t => (g t).2.1) (z := fun t => (g t).2.2)
      (fun t ht => ((o _ zero_mem_delta).symm.trans (o t ht)).angle.fst.high m.pos)
      (fun t ht => (m.overlap (o t ht)).high_z)

variable [ChartTheory]

lemma film_of_patch (h : PatchTest P r f (imageOf P r a)) : FilmTest P r f a := by
  intro g ag mg
  have o t ht := m.overlap_disc (@mg t ht)
  have d t ht := m.adj_overlap (o t ht)
  let x := imageOf P r a
  let u t := panes P x (imageOf P r (g t))
  have au : Arc u := m.toReady.hol_panes x ((m.arc_image o).mpr ag) (fun t ht => d t ht)
  have mu : Set.MapsTo u delta (tile Vec) := fun t ht => (m.panes_spec (d t ht)).1
  exact (m.arc_modulation (φ := a.2.1) f (by rw [sub_self]; exact .zero) ag au o mu
    (fun t ht => (m.panes_spec (d t ht)).2)).mp (h au mu)

lemma patch_of_film (h : ∀ b, FilmTest P r f b) : PatchTest P r f (imageOf P r a) := by
  intro u au mu
  let x := imageOf P r a
  have d (t) (ht : t ∈ delta) := m.of_adj (m.adj_window x (mu ht))
  choose! g o e using d
  have ag : Arc g := (m.arc_image o).mp ((m.hol_window x au mu).congr
    (fun t ht => (e t ht).symm))
  have n := o _ zero_mem_delta
  have mg : Set.MapsTo g delta (discFilm P r (g 0)) := fun _ ht =>
    ⟨m.scale.div_high_iff.mpr (ag.fst.high_sub_zero
      (fun t ht => (n.symm.trans (o t ht)).time) ht),
      ag.snd.high_sub_zero (fun t ht => (n.symm.trans (o t ht)).angle) ht⟩
  exact (m.arc_modulation (φ := (g 0).2.1) f n.angle.fst ag au o mu
    (fun t ht => (e t ht).symm)).mpr (h (g 0) ag mg)

end Marked

end

/-! ## A single piece -/

structure Strand (P : Plan) (r : Ray) (f : KCyl → KC) : Prop where
  lifts : Lifts f
  support (x : KCyl) : f x ≠ 0 → Marked P r x
  test (a : Pack.Polar) : FilmTest P r f a

namespace Strand

lemma iff_tube (h : Live P r) :
    Strand P r f ↔ Pack.WallTube (P.g.q r.i) (P.g.u r.i) P.p (row P r) (Function.curry f) := by
  have e t : t - P.g.q r.i - P.g.u r.i * (row P r).τ - K.pi/2 =
      t - K.pi/2 - theta P r := by unfold theta; karith
  have hf := h.F 0
  constructor
  · intro s
    refine ⟨s.lifts, ?_, s.test⟩
    intro t φ z nz
    have m := s.support (imageOf P r (t, φ, z)) nz
    rw [e, h.scale.div_price_iff]
    exact ⟨(hf.price.mul m.synced).mono (by unfold gain; karith),
      (hf.price.mul m.price_z).mono (by unfold gain; karith)⟩
  · intro s
    refine ⟨s.lifts, ?_, s.hol⟩
    intro x nz
    obtain ⟨⟨t, φ, z⟩, rfl⟩ := image_onto P r x
    obtain ⟨p, q⟩ := s.support t φ z nz
    rw [e, h.scale.div_price_iff] at p
    have hz : Price (gain P r) z := pricedK hf q (by unfold gain; karith)
    refine ⟨⟨h, pricedK hf p (by unfold gain; karith), ?_⟩⟩
    rw [imageOf]
    simp only [lat_lon, KS2.longitude_z _
      (KS2.equator_abs_lt_one (hz.high h.gain_pos)).le]
    exact hz

lemma zero : Strand P r 0 := by
  refine ⟨.const _, fun _ g => (g rfl).elim, fun _ => ?_⟩
  simp only [FilmTest, Pi.zero_apply, mul_zero]
  exact .const _

variable [ElemTheory] [ArcTheory] [ChartTheory] [LocalTheory]

lemma brush (s : Strand P r f) (h : Ready P) : P.Brush (charge r) f := by
  refine h.brush_patch s.lifts s.support ?_
  intro x
  obtain ⟨_, rfl⟩ := image_onto P r x
  exact fun m => m.patch_of_film s.test

lemma cut {g : KCyl → KC} (h : Live P r) (lf : Lifts f) (b : P.Brush (charge r) f)
    (lg : Lifts g) (supp : ∀ x, g x ≠ 0 → Marked P r x)
    (eq : ∀ x, Marked P r x → g x = f x) :
    Strand P r g := by
  refine ⟨lg, supp, ?_⟩
  intro a
  by_cases m : Marked P r (imageOf P r a)
  · refine Hol.congr (m.film_of_patch (m.patch lf b)) ?_
    exact fun _ hb => congrArg (_ * ·) (eq _ (m.overlap (h.overlap_disc hb))).symm
  · refine (Hol.const (0 : KC)).congr ?_
    intro b hb
    have z : g (imageOf P r b) = 0 := by
      by_contra nz
      exact m ((supp _ nz).overlap (h.overlap_disc hb).symm)
    exact (mul_eq_zero_of_right _ z).symm

end Strand

/-! ## Splitting -/

omit [Loom] in
lemma separator {d : ℝ} {α β : K} (gap : ¬ Price d (K.sin (β-α))) :
    ∃ c : KCyl → K, Lifts c ∧
      (∀ x, Price d (K.sin (mid (onWall x) - α)) → c x = 1) ∧
      (∀ x, Price d (K.sin (mid (onWall x) - β)) → c x = 0) := by
  have n : K.sin (β-α) ≠ 0 := fun e => gap (by rw [e]; exact .zero)
  obtain ⟨a, h⟩ := exists_exact n
  obtain ⟨b, hb, bd⟩ := exists_between (lt_of_not_ge fun le => gap (h.price.mono le))
  have s := ExactPrice.mon b
  refine ⟨fun x => min 1 (max 0 (2 - |K.sin (mid (onWall x) - α) / mon b|)), ?_, ?_, ?_⟩
  · exact (LiftsOn.const _).min ((LiftsOn.const _).max ((LiftsOn.const _).sub
      ((((LiftsOn.id.fst.sub (.const _)).sub (.const _)).sin.div (.const _)
        (fun _ _ => s.ne_zero)).abs)))
  · intro x d
    have e := KS2.equator_abs_lt_one (s.div_high_zero_iff.mpr (d.high bd))
    exact min_eq_left (le_max_of_le_right (by karith [e]))
  · intro x d
    dsimp only
    rw [max_eq_left, min_eq_right zero_le_one]
    apply sub_nonpos.mpr
    by_contra! f
    have g := s.div_price_zero_iff.mp
      ((Price.ofNat 2).of_abs_le (f.le.trans (le_abs_self _)))
    exact h.low ((sin_chain ((sin_rev d).mono bd.le) g).high hb)

variable {i : Site} {w : Word}

lemma site_of_single {j : Site} {v : Word}
    (e : Phase.single i w = Phase.single j v) (n : Phase.single j v ≠ 0) :
    i = j ∧ w = v := by
  by_cases h : i = j
  · subst j
    exact ⟨rfl, by rw [← Phase.single_same i w, e, Phase.single_same]⟩
  · have hv : v = 0 := by rw [← Phase.single_same j v, ← e, Phase.single_ne (Ne.symm h)]
    exact (n (hv ▸ Phase.single_zero _)).elim

/-- Label at a present shot. -/
structure Needle (P : Plan) (i : Site) (w : Word) : Prop extends Cell P i where
  shot : (P.c i).Shot w

namespace Needle
variable (h : Needle P i w)
include h

lemma left : Live P ⟨i, w, false⟩ :=
  ⟨h.toCell, h.present, h.shot, fun _ => by contradiction⟩

lemma right : Live P ⟨i, w, P.useExt i⟩ :=
  ⟨h.toCell, h.present, h.shot, fun e => by simpa [Plan.useExt] using e⟩

lemma charge_ne : Phase.single i w ≠ 0 := h.left.active.charge_ne_zero

lemma either (g : Active P r) (e : Phase.single i w = charge r) :
    r = ⟨i, w, false⟩ ∨ r = ⟨i, w, P.useExt i⟩ := by
  obtain ⟨rfl, rfl⟩ := site_of_single e g.charge_ne_zero
  rcases r with ⟨i, w, _|_⟩
  · exact .inl rfl
  · have k : P.useExt i = true := by simpa [Plan.useExt] using g.extension rfl
    exact .inr (by rw [show P.useExt _ = true from k])

def Split (P : Plan) (i : Site) (w : Word) (f : KCyl → KC) : Prop :=
  Pack.Blend (Strand P ⟨i, w, false⟩) (Strand P ⟨i, w, P.useExt i⟩) f

lemma split_tube :
    Split P i w f ↔ (P.c i).WTube (P.useExt i) (P.g.q i) (P.g.u i) P.p w f := by
  constructor
  · rintro ⟨_, _, s, t, rfl⟩
    exact ⟨_, _, (Strand.iff_tube h.left).mp s, (Strand.iff_tube h.right).mp t, rfl⟩
  · rintro ⟨x, y, s, t, e⟩
    exact ⟨Function.uncurry x, Function.uncurry y, (Strand.iff_tube h.left).mpr s,
      (Strand.iff_tube h.right).mpr t, congrArg Function.uncurry e⟩

variable [ElemTheory] [ArcTheory] [ChartTheory] [LocalTheory]

lemma split (lf : Lifts f) (b : P.Brush (Phase.single i w) f) : Split P i w f := by
  let L : Ray := ⟨i, w, false⟩
  let R : Ray := ⟨i, w, P.useExt i⟩
  have both (x) (n : f x ≠ 0) : Marked P L x ∨ Marked P R x := by
    obtain ⟨_, m, e⟩ := h.marked h.charge_ne lf b n
    rcases h.either m.active e with rfl|rfl
    · exact .inl m
    · exact .inr m
  by_cases p : Price (U P i + gain P L) (K.sin (theta P R-theta P L))
  · -- A single band suffices.
    refine Pack.Blend.left (Strand.cut h.left lf b lf ?_ (fun _ _ => rfl)) Strand.zero
    intro x n
    exact (both x n).elim id fun m => ⟨⟨h.left, sin_chain m.synced p, m.belt⟩⟩
  · -- Split in time.
    obtain ⟨c, lc, l, r⟩ := separator p
    refine ⟨fun x => c x • f x, fun x => (1-c x) • f x,
      Strand.cut h.left lf b (lc.smul lf) ?_ ?_,
      Strand.cut h.right lf b (((LiftsOn.const _).sub lc).smul lf) ?_ ?_, ?_⟩
    · intro x n
      obtain ⟨t, s⟩ := smul_ne_zero_iff.mp n
      exact (both x s).resolve_right fun m => t (r x m.synced)
    · exact fun x m => by rw [l x m.synced, one_smul]
    · intro x n
      obtain ⟨t, s⟩ := smul_ne_zero_iff.mp n
      exact (both x s).resolve_left fun m => t (sub_eq_zero.mpr (l x m.synced).symm)
    · exact fun x m => by rw [r x m.synced, sub_zero, one_smul]
    · funext x
      rw [Pi.add_apply, ← add_smul, add_sub_cancel, one_smul]

lemma iff_split : Lifts f ∧ P.Brush (Phase.single i w) f ↔ Split P i w f :=
  ⟨fun z => h.split z.1 z.2, by
    rintro ⟨_, _, s, t, rfl⟩
    exact ⟨s.lifts.add t.lifts, (s.brush h.toReady).add (t.brush h.toReady)⟩⟩

theorem iff_tube :
    Lifts f ∧ P.Brush (Phase.single i w) f ↔
      (P.c i).WTube (P.useExt i) (P.g.q i) (P.g.u i) P.p w f :=
  h.iff_split.trans h.split_tube

end Needle

lemma Ready.needle [ChartTheory] [LocalTheory] (h : Ready P)
    (lf : Lifts f) (b : P.Brush ν f) (n : ν ≠ 0) (z : f ≠ 0) :
    ∃ i w, Needle P i w ∧ ν = Phase.single i w := by
  obtain ⟨_, hx⟩ := Function.ne_iff.mp z
  obtain ⟨_, m, e⟩ := h.marked n lf b hx
  exact ⟨_, _, ⟨m.toCell, m.shot⟩, e⟩

/-! ## Time sweep

The time primitive on odd signals can be implemented by integration
over the next half period. This operation preserves marked pieces,
without any periodicity assumption. Modulated holomorphy is preserved
by integration. For support, observe that away from the mark the output
is locally constant in time (the integrand vanishes near both endpoints).
But modulated holomorphy forces such constants to be zero by high
temporal frequency.
-/

section
omit [Loom]

lemma high_modulation [ArcTheory] {d : ℝ} {g : K} {z : KC} {c : K}
    (hd : d < 0) (hg : ExactPrice d g) (a : Arc (fun t => KC.phase (c+g*t) * z)) :
    z = 0 := by
  by_contra n
  have b : Arc (fun t => KC.phase (c+g*t)) :=
    (a.mul (Arc.const z⁻¹)).congr (fun _ _ => mul_inv_cancel_right₀ n _)
  have p := (ExactPrice.pi_const.div hg).price.high (by karith [hd] : 0 < 0-d)
  have w := b.high_sub (fun _ _ => Price.phase _) zero_mem_delta (show K.pi/g ∈ delta from p)
  rw [mul_zero, add_zero, mul_div_cancel₀ _ hg.ne_zero, KC.phase_add,
    KC.phase_pi, mul_neg_one, sub_neg_eq_add, ← two_smul K] at w
  exact (exactPrice_two.smul (.phase c)).low (by rwa [add_zero])

lemma between {a : ℝ} {t u v : K} (p : Price a (u-t)) (h : v ∈ Set.uIcc t u) :
    Price a (v-t) := by
  refine p.of_abs_le ?_
  rcases Set.mem_uIcc.mp h with ⟨l,r⟩|⟨l,r⟩ <;>
    exact abs_le.mpr ⟨by karith [l, r, le_abs_self (u-t), neg_le_abs (u-t)],
      by karith [l, r, le_abs_self (u-t), neg_le_abs (u-t)]⟩

def sweep (f : KCyl → KC) (x : KCyl) : KC :=
  ∫ᶻ t in x.1..(x.1+K.pi), f (t, x.2)

lemma sweep_add (f g : KCyl → KC) : sweep (f+g) = sweep f + sweep g :=
  funext fun _ => integralZ_add ..

variable [IntegrationTheory]

lemma lifts_sweep (l : Lifts f) : Lifts (sweep f) :=
  liftsOn_boxZ LiftsOn.id.fst (LiftsOn.id.fst.add (.const _))
    (l.comp (LiftsOn.id.snd.pair LiftsOn.id.fst.snd) (Set.mapsTo_univ ..))

lemma phase_sweep (l : Lifts f) (x : KCyl) (z : K) :
    KC.phase z * sweep f x = ∫ᶻ t in 0..K.pi, KC.phase z * f (t+x.1, x.2) := by
  have e := boxZ_translate (a := 0) (b := K.pi) (t := x.1)
    (l.comp (LiftsOn.id.pair (.const x.2)) (Set.mapsTo_univ ..))
  simp only [zero_add, add_comm K.pi] at e
  rw [sweep, ← e]
  exact map_integralZ _ (fun t => f (t+x.1, x.2)) (LinearMap.mulLeft K (KC.phase z))

end

lemma Strand.off (s : Strand P r f) (no : ¬ Marked P r x) {t}
    (p : Price (P.p + U P r.i) (K.sin (t-x.1))) :
    f (t, x.2) = 0 := by
  by_contra n
  refine no ⟨(s.support _ n).shift ?_⟩
  rw [mid, mid, sub_sub_sub_cancel_right, add_comm]
  exact sin_rev p

variable [IntegrationTheory]

lemma Strand.sweep_const (s : Strand P r f) (no : ¬ Marked P r x) {u}
    (p : Price (P.p + U P r.i) (u-x.1)) :
    sweep f (u, x.2) = sweep f x := by
  let g t := f (t, x.2)
  let I a b := integralZ (boxZ a b) g
  have cut (a b c) : I a b + I b c = I a c :=
    boxZ_add_k (s.lifts.comp (LiftsOn.id.pair (.const x.2)) (Set.mapsTo_univ ..))
  have z (a b) (pa : Price (P.p + U P r.i) (K.sin (a-x.1))) (pb : Price (P.p + U P r.i) (b-a)) :
      I a b = 0 := by
    refine (integralZ_congr ?_).trans (integralZ_zero _)
    rw [boxZ_set_k]
    exact fun _ ht => s.off no (sin_chain (between pb ht).sin_of pa)
  have a := cut x.1 u (u+K.pi)
  rw [z x.1 u (by rw [sub_self, K.sin_zero]; exact .zero) p, zero_add,
    ← cut x.1 (x.1+K.pi), z (x.1+K.pi) (u+K.pi) _ _, add_zero] at a
  · exact a
  · rw [add_sub_cancel_left, K.sin_pi]; exact .zero
  · rwa [add_sub_add_right_eq_sub]

lemma Strand.sweep_test (s : Strand P r f) (a : Pack.Polar) : FilmTest P r (sweep f) a := by
  intro g ag mg
  simp only [phase_sweep s.lifts]
  refine arc_integralZ_finite ?_ ?_
  · intro u _
    let b : Pack.Polar := (u+a.1, a.2)
    have h := s.test b (((Arc.const u).add ag.fst).pair ag.snd)
      (fun t ht => show (u+(g t).1, (g t).2) ∈ discFilm P r b from by
        unfold discFilm
        simp only [Set.mem_ofPred_eq, b, add_sub_add_left_eq_sub]
        exact mg ht)
    let c := -((row P r).F a.2.1 / P.g.u r.i * u)
    refine ((Arc.const (KC.phase c)).mul h).congr ?_
    intro t _
    dsimp only
    rw [← mul_assoc, ← KC.phase_add]
    have k : c + lead P r b.2.1 (u+(g t).1, (g t).2) = lead P r a.2.1 (g t) := by
      simp only [lead, c, b]
      karith
    rw [k]
    rfl
  · exact fun _ _ => (LiftsOn.const _).mul
      (s.lifts.comp ((LiftsOn.id.add (.const _)).pair (.const _)) (Set.mapsTo_univ ..))

variable [ArcTheory]

lemma Strand.swept (s : Strand P r f) (h : Live P r) : Strand P r (sweep f) := by
  refine ⟨lifts_sweep s.lifts, ?_, s.sweep_test⟩
  intro x n
  by_contra no
  obtain ⟨a, rfl⟩ := image_onto P r x
  let g (t : K) : Pack.Polar := (a.1 + mon P.p * P.g.u r.i * t, a.2)
  have ag : Arc g := ((Arc.const _).add ((Arc.const _).mul Arc.id)).pair (.const _)
  have p {t} (ht : t ∈ delta) : High (P.p + U P r.i) ((g t).1 - a.1) := by
    rw [show (g t).1 - a.1 = _ from add_sub_cancel_left ..]
    simpa only [add_zero] using ((Price.mon P.p).mul h.scale.price).mul_high (show High 0 t from ht)
  have w := s.sweep_test a ag (fun _ ht =>
    ⟨h.scale.div_high_iff.mpr (p ht), by simp only [g, sub_self]; exact .zero⟩)
  refine n (high_modulation (c := lead P r a.2.1 a) (by karith [h.hot])
    ((h.F a.2.1).mul (ExactPrice.mon P.p)) ?_)
  refine w.congr ?_
  intro t ht
  have e : lead P r a.2.1 (g t) =
      lead P r a.2.1 a + (row P r).F a.2.1 * mon P.p * t := by
    simp only [lead, g]
    rw [mul_add, mul_comm (mon P.p), mul_assoc (P.g.u r.i), ← mul_assoc,
      div_mul_cancel₀ _ h.present]
    karith
  exact congrArg₂ _ (congrArg KC.phase e) (s.sweep_const no (p ht).price)

theorem Ready.brush_sweep [ElemTheory] [ChartTheory] [LocalTheory] (h : Ready P)
    (lf : Lifts f) (b : P.Brush ν f) (n : ν ≠ 0) : P.Brush ν (sweep f) := by
  by_cases z : f = 0
  · have : sweep f = 0 := funext fun _ => by rw [z]; exact integralZ_zero _
    rw [this]
    exact Plan.Brush.zero
  obtain ⟨_, _, g, rfl⟩ := h.needle lf b n z
  obtain ⟨_, _, s, t, rfl⟩ := g.split lf b
  rw [sweep_add]
  exact ((s.swept g.left).brush h).add ((t.swept g.right).brush h)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Rays
