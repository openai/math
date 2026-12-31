module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChamberSolution.Display
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChamberSolution.Place
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.InteriorSeam.Flow
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.InteriorSeam.Unrolled
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalLayer.CalculusInLayerCoordinates
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.Flow.RoomAPI

/-!
# Generic unrolling theorem

We establish `Yarn.Good.realize`, our key unrolling theorem, starting
from the ribbon analysis of Place. This is the bridge from spools of
movie data (in wide layer coordinates) to a trial (`PhysicalLayer.Trial`) on a
whole toroidal slab in physical space. The exact overlap on both spools
lets us do the unrolling by simply reading out from the appropriate
pin on each level. We characterize the unrolling by display identities
including pin compatibility as germs and integration across the layer.
Verify the interior, with markers and forcing, then quantitative bounds
(“tags”), the exterior and boundary laws, and material chart existence.
We don't yet prove fluid/vacuum velocity matching; like verification,
unrolling will be used for both early and late reels.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.ChamberSolution

open Analysis.AsymptoticField Filter Set FiberEquations
open scoped Matrix Topology FastCol

open InteriorSeam
open PhysicalLayer (ax dt)
variable [Scale]

/-! ## A displayed trial -/

namespace Yarn

def feed (σ : 𝓡) (n : Node) (q : 𝓡) : Spot := ((n.t, σ), n.atHeight q)

lemma feed_regular (σ n) : Regular (feed σ n) := InteriorSeam.reg_setQ (feed σ n 0)

lemma feed_der (σ n q) : HasRegularDerivAlongAt q 1 (feed σ n) (ax 2) :=
  ⟨(feed_regular σ n).regAt univ_mem, dirDerivWithin_setQ (feed σ n 0) q⟩

variable [par : Params] {y : Yarn} {p : StripGridPoint} {s : Spot}

lemma full_open (y : Yarn) : IsOpen y.slab.full :=
  y.window.open_strip wide.isOpen_dom

variable [Skyline]

/-- Working state after establishing overlap. -/
structure Finished (y : Yarn) : Prop extends y.Good where
  unrolled : Unrolled y.window y.graph y.layer
  thread : y.line.Melted y.window

/-- The trial: unroll the two spools, use incident data from the reel,
and provisionally accept arbitrary vacuum. -/
def trial (y : Yarn) (v : Gap.Water) : PhysicalLayer.Trial where
  toSlab := y.slab
  H := Prod.snd ∘ y.f.inc
  bVac := Prod.snd ∘ v
  coeff z := y.k z.2
  v := y.layer.whole.v
  p := y.layer.whole.pressure
  w := y.line.melt
  a := root
  cut := cut

namespace Finished

variable (h : y.Finished)
include h

lemma height : RegularOn y.f.height y.slab.full :=
  h.unrolled.reg.snd.fst.snd

lemma surface (hs : s ∈ y.slab.full) : SurfaceAt y.layer.whole y.graph s :=
  h.unrolled.surface s hs

lemma mem (hs : s ∈ y.slab.full) : Gap.surface y.f.height s ∈ y.C.tube :=
  (h.surface hs).mem

lemma chart (s) : y.slab.Y s = y.C.chart (Gap.surface y.f.height s) :=
  h.place _ _

lemma det (hs : s ∈ y.slab.full) : y.slab.J s = -y.layer.whole.m s :=
  (h.surface hs).det

lemma det_dirDerivWithin (hs : s ∈ y.slab.full) (d) :
    dirDerivWithin univ d y.slab.J s = -dirDerivWithin univ d y.layer.whole.m s :=
  (dirDerivWithin_congr_near ((y.full_open.eventually_mem hs).mono fun _ => h.det) d).trans
    ((h.unrolled.reg.snd.fst.fst.regAt (y.full_open.mem_nhds hs)).cdr.dirDerivWithin_neg d)

lemma neg (hs : s ∈ y.slab.full) : y.slab.J s < 0 :=
  ((h.surface hs).det.trans_lt (neg_neg_of_pos (h.unrolled.positive _ hs)))

lemma jac_pos (hs : s ∈ y.slab.full) : 0 < y.F.jac (node s) (y.f.height s) :=
  h.jac (h.mem hs)

lemma rising (hs : s ∈ y.slab.full) : 0 < dirDerivWithin univ (ax 2) y.f.height s :=
  (h.surface hs).height_pos h.frame (h.unrolled.positive _ hs)

lemma rise (hs : s ∈ y.slab.full) :
    y.F.jac (node s) (y.f.height s) * dirDerivWithin univ (ax 2) y.f.height s = -y.slab.J s := by
  refine ((eq_inv_mul_iff_mul_eq₀ (h.jac_pos hs).ne').mp (h.surface hs).height).trans ?_
  exact (neg_eq_iff_eq_neg.mpr (h.surface hs).det).symm

lemma periods [FarApart] {E : Type} (proj : Values → AsymptoticVector3 → E) :
    y.slab.Periodic (fun s => proj (y.layer.whole s) (y.line.melt s)) :=
  ⟨fun _ hs => congrArg₂ proj (h.periodic hs .dx).1 (h.periodic hs .dx).2,
    fun _ hs => congrArg₂ proj (h.periodic hs .da).1 (h.periodic hs .da).2⟩

lemma fit [FarApart] : Gap.Fit y.slab y.C y.f.height where
  valid := h.valid
  period := h.period
  base := h.base.symm
  top_pos := wide_hi_pos
  levels_open := wide.isOpen_dom
  levels_interval := wide.ordConnected
  cover := wide.Icc_dom
  reg := h.height
  per := h.periods (fun a _ => a.2.1.2)
  mono _ := h.rising
  maps _ := h.mem
  eqn _ _ := h.chart _

/-! Pin compatibility: readout as germs -/

lemma melt (hs : s ∈ y.slab.full) (hp : p.Covers (s.2 2)) :
    y.layer.whole =ᶠ[𝓝 s] y.film p :=
  h.unrolled.agree hs hp

lemma high_melt (hs : s ∈ y.slab.full) (hp : p.Covers (s.2 2)) :
    y.f.height =ᶠ[𝓝 s] (y.film p).height :=
  Film.height_eq (h.melt hs hp)

lemma Y_melt (hs : s ∈ y.slab.full) (hp : p.Covers (s.2 2)) :
    y.slab.Y =ᶠ[𝓝 s] (y.film p).place y.graph :=
  Film.place_eq (h.melt hs hp) y.graph

lemma rim (hs : s ∈ y.slab.full) {i} (e : s.2 2 = lip i) :
    y.f.height s = ((y.f s.1.2).rim i (node s)).h := by
  rw [← y.f.rim i e]
  exact (h.high_melt hs (e.symm ▸ edge_covers i)).eq_of_nhds

/-- Mass in wide coordinates as a primitive difference between edges
of the layer. -/
lemma integral {σ n} (hs : (n.t, σ) ∈ y.slab.base) (A : 𝓡 → 𝓡)
    (r : Regular A) (d : ∀ h, dirDerivWithin univ 1 A h = y.F.jac n h) :
    intervalIntegral 0 y.slab.top (fun q => -y.slab.J (feed σ n q)) =
      A ((y.f σ).rim .outer n).h - A ((y.f σ).rim .inner n).h := by
  have m : MapsTo (feed σ n) (uIcc 0 y.slab.top) y.slab.full :=
    fun _ hq => ⟨hs, wide.ordConnected.uIcc_subset wide.lo_mem wide.hi_mem hq⟩
  have e (i) : y.f.height (feed σ n (lip i)) = ((y.f σ).rim i n).h :=
    h.rim (s := feed σ n (lip i)) (i := i) ⟨hs, lip_mem i⟩ rfl
  rw [← e, ← e]
  refine intervalIntegral_eq_sub ((r.comp
    (h.height.comp ((feed_regular σ n).mono (subset_univ _)) m) (mapsTo_univ _ _)).ni) ?_
  intro q hq
  rw [← h.rise (m hq)]
  have b := (feed_der σ n q).after y.f.height (h.height.regAt (full_open y |>.mem_nhds (m hq)))
  have a x : HasRegularDerivAlongAt x 1 A _ := ⟨r.regAt univ_mem, d x⟩
  exact ((a _).hasDerivAt.comp q b.hasDerivAt).hasDerivWithinAt

variable {v : Gap.Water}

lemma vel_melt (hs : s ∈ y.slab.full) (hp : p.Covers (s.2 2)) :
    (y.trial v).v =ᶠ[𝓝 s] (y.film p).v :=
  Film.v_eq (h.melt hs hp)

lemma w_melt (hs : s ∈ y.slab.full) (hp : p.Covers (s.2 2)) :
    (y.trial v).w =ᶠ[𝓝 s] y.string p :=
  h.thread.agree hs hp

lemma strand_melt (hs : s ∈ y.slab.full) (hp : p.Covers (s.2 2)) :
    (y.trial v).strand =ᶠ[𝓝 s] y.strand p := by
  filter_upwards [(h.Y_melt hs hp).eventuallyEq_nhds, h.w_melt (v := v) hs hp] with z a b
  rw [PhysicalLayer.Trial.strand, b]
  exact dirDerivWithin_congr_near a _

lemma tension (hs : s ∈ y.slab.full) (hp : p.Covers (s.2 2)) :
    y.k s.1.2 • (y.trial v).tension s = y.force p s := by
  rw [PhysicalLayer.Trial.tension, ← mul_smul, (h.w_melt hs hp).eq_of_nhds,
    dirDerivWithin_congr_near ((h.strand_melt hs hp).fun_comp PhysicalLayer.unitVec)]
  rfl

variable [FarApart]

lemma pin (hs : s ∈ y.slab.full) (hp : p.Covers (s.2 2)) :
    ∀ᶠ z in 𝓝 s, y.f.AtPin y.F (y.trial v) p z := by
  filter_upwards [h.melt hs hp, h.high_melt hs hp, (h.Y_melt hs hp).eventuallyEq_nhds,
    h.vel_melt (v := v) hs hp, h.w_melt (v := v) hs hp, y.full_open.eventually_mem hs,
    (y.room_open p).eventually_mem (ribbon_mem hs hp)] with z e height py u w hz hr
  exact
    { height := height
      Y := py.eq_of_nhds
      v := u
      w := w
      pressure := congrArg (fun x : Values => x.2.2.1) e
      J := (h.surface hz).det.trans (congrArg (fun x : Values => -x.2.1.1) e)
      V := by
        rw [PhysicalLayer.Trial.V, PhysicalLayer.Trial.D, u]
        change Trip.cyl _ (dirDerivWithin univ _ y.slab.Y z) = _
        rw [dirDerivWithin_congr_near py]
        exact h.velocity hr }

lemma displays : y.f.Displays y.F y.I y.k (y.trial v) where
  base := rfl
  levels := rfl
  top := rfl
  period := rfl
  coeff := rfl
  a := rfl
  cut := rfl
  pin := h.pin
  incident _ := rfl
  neg _ := h.neg
  integral := h.integral

/-!
## Mechanical interior

Translate spool symmetry and law to the trial's own coordinates.
-/

lemma symmetry (hs : s ∈ y.slab.full) (ht : s.1.1 ∈ y.K) :
    y.line.melt s = asymptoticUnitVec 1 ∧ dirDerivWithin univ (ax 1) y.slab.J s = 0 := by
  obtain ⟨p, hp⟩ := exists_cover (s.2 2)
  rw [h.det_dirDerivWithin hs, dirDerivWithin_congr_near (Film.m_eq (h.melt hs hp)), neg_eq_zero,
    (h.thread.agree hs hp).eq_of_nhds]
  exact h.symmetric ⟨⟨ht, hs.1.2⟩, hp.mem hs.2⟩

variable [Layout] [ChargingGeometry.Selected] [SkylineLaw]

lemma law (hs : s ∈ y.slab.full) : (y.trial v).EquationsAt s := by
  obtain ⟨p, hp⟩ := exists_cover (s.2 2)
  have z : s ∈ y.room p := ribbon_mem hs hp
  have hf := h.melt hs hp
  constructor
  · change dirDerivWithin univ ((1, 0), y.layer.whole.v s) y.slab.J s +
      PhysicalLayer.divX y.layer.whole.v s * y.slab.J s = 0
    rw [h.det_dirDerivWithin hs, h.det hs, mul_neg, ← neg_add, neg_eq_zero]
    have r : RegularAt y.layer.whole.v (s.1, s.2) :=
      h.unrolled.reg.fst.regAt (y.full_open.mem_nhds hs)
    simp only [PhysicalLayer.divX, cdiv, r.dirDerivWithin_right]
    exact h.unrolled.continuity _ hs
  · change MotionAt y.layer.whole y.graph s (y.k s.1.2 • (y.trial v).tension s)
    rw [h.tension hs hp]
    exact (h.motion z).congr hf
  · have hw := h.thread.agree hs hp
    change y.layer.whole.D y.line.melt s = dirDerivWithin univ (0, y.line.melt s) y.layer.whole.v s
    rw [(Film.D_eq hf hw).eq_of_nhds, hw.eq_of_nhds, dirDerivWithin_congr_near (Film.v_eq hf)]
    exact (h.acts z).transport
  · rw [(h.vel_melt hs hp).eq_of_nhds]; exact (h.marker z).1
  · rw [(h.vel_melt hs hp).eq_of_nhds]; exact (h.marker z).2

lemma interior : PhysicalLayer.Interior (y.trial v) where
  toAtlas := h.fit.atlas (fun _ hs => (h.neg hs).ne)
  vReg := h.unrolled.reg.fst
  pReg := h.unrolled.reg.snd.snd.fst
  wReg := h.thread.reg
  vPeriodic := h.periods (fun a _ => a.1)
  wPeriodic := h.periods (fun _ b => b)
  equations _ hs := h.law ⟨hs.1, wide.Icc_dom hs.2⟩
  aReg := thread_masked.reg
  cutReg := hem_masked.reg
  coeffReg := h.regular_k.comp RegularOn.id.snd (mapsTo_univ _ _)
  buffer := fun _ => buffer
  edge := by
    rintro _ (rfl|rfl)
    · exact cut_lip .inner
    · exact cut_lip .outer

end Finished
end Yarn

/-!
## Tags for a finished layer

Pay only a cheap tag for the chart data, using light caps; allow a
variable time rate. Regularity and overlap already used heavy caps.
-/

section

variable [par : Params] [FarApart]

def tagCap (r) := Vortex.priceDirs tagCost (max 1 r)⁻¹

lemma tag_toe (r) : tagCap r ⊆ toeCap r := by
  intro d hd
  simp only [tagCap, Vortex.priceDirs, mem_prod, Metric.mem_closedBall, dist_zero_right] at hd
  obtain ⟨⟨t, a⟩, x⟩ := hd
  rw [div_eq_mul_inv] at t
  have hp : 0 < max 1 r := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have z := (le_inv_mul_iff₀ hp).mp t
  have u : tagCost⁻¹ ≤ toe := by tfast
  refine ⟨?_, ((mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)).trans z).trans u⟩
  rw [Prod.norm_def, Prod.norm_def]
  exact (max_le (max_le ((le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)).trans z) a)
    x).trans u

variable {s : Spot} {r : ℝ}

omit [FarApart] in
lemma toe_proj (i : Fin 3) {x} (h : toe ≤ x) :
    PositiveOrderJetBound (toeCap r) (fun s => s.2 i) s {d | ‖d‖ ≤ x} :=
  map_of_affine (fun _ _ => HasRegularDerivAlongAt.id.snd.apply i)
    (norm_zero.le.trans ((Real.exp_pos _).le.trans h))
    (fun _ d => ((slices d.1).2.2 i).trans h)

lemma toe_base :
    PositiveOrderJetBound (toeCap r) (fun s => (node s).1) s {d | ‖d‖ ≤ Real.exp (-par.B 240)} := by
  refine map_of_affine (fun z d => (cd_node z d).fst)
    (norm_zero.le.trans (Real.exp_pos _).le) fun d e => ?_
  obtain ⟨a, _, x⟩ := slices e.1
  exact (Prod.norm_def _).le.trans ((max_le a (x 0)).trans (by tfast))

lemma toe_cart {f : Spot → Trip 𝓡} {A} (h : JetBound (toeCap r) f s A) :
    JetBound (toeCap r) (fun z => Trip.cart (z.2 1) (f z)) s A :=
  Trip.cjet_cart h (toe_proj 1 (by tfast))

omit [FarApart] in
lemma toe_strand {f w : Spot → AsymptoticVector3} {A B} (h : JetBound (toeCap r) f s A)
    (k : JetBound (toeCap r) w s B) :
    JetBound (toeCap r) (fun x => dirDerivWithin univ (0, w x) f x) s (B * (A / toe)) := by
  simp_rw [PhysicalLayer.dir_spatial]
  have pos : 0 < toe := Real.exp_pos _
  refine JetBound.sum (mul_nonneg k.nonneg (div_nonneg h.nonneg pos.le))
    fun i _ => (k.apply i).smul (h.dirDerivWithin_of_width _ pos fun c hc => ?_)
  rw [ax, Prod.smul_mk, smul_zero]
  exact toe_spatial _ (by simp [norm_smul, asymptoticUnitVec, Pi.norm_single, hc]) r

namespace Yarn.Finished

variable [Skyline]
variable {y : Yarn} (h : y.Finished) (hs : s ∈ y.slab.full) {v : Gap.Water}
include h hs

lemma y_cap : JetBound (toeCap (y.R s.1.1)) y.slab.Y s denseCost := by
  have hp := readPin_covers (s.2 2)
  have H : JetBound (toeCap (y.R s.1.1)) y.f.height s fare :=
    (h.toGood.toe_patch (ribbon_mem hs hp)).fst.fst.snd.snd.fst.congr (h.high_melt hs hp)
  have e : y.slab.Y = fun s => Trip.cart (s.2 1)
      (.mk (y.F.r (node s) (y.f.height s)) (y.F.z (node s) (y.f.height s)) 0) :=
    funext fun _ => y.F.place_eq _ _
  have w := (h.wall _).comp (toe_base (r := y.R s.1.1) (s := s))
  rw [e]
  apply toe_cart
  refine JetBound.prod_same ((w.fst.fst.add (H.mul w.snd.fst)).mono (by tfast))
    (JetBound.prod_same ((w.fst.snd.add (H.mul w.snd.snd)).mono (by tfast)) (.zero (by tfast)))

lemma vel_cap : JetBound (toeCap (y.R s.1.1)) (y.trial v).V s fare := by
  have hp := readPin_covers (s.2 2)
  have a := h.pin (v := v) hs hp
  refine (toe_cart (h.toGood.toe_patch (ribbon_mem hs hp)).snd).congr ?_
  filter_upwards [a] with z e
  exact (Trip.cart_cyl _ _).symm.trans (congrArg (Trip.cart _) e.V)

lemma strand_cap : JetBound (toeCap (y.R s.1.1)) (y.trial v).strand s tagCost :=
  have hp := readPin_covers (s.2 2)
  (toe_strand (h.y_cap hs)
    ((h.toGood.toe_w (ribbon_mem hs hp)).congr (h.w_melt (v := v) hs hp))).mono (by tfast)

lemma jac_tag : tagCost⁻¹ ≤ ‖(y.trial v).J s‖ := by
  have hp := readPin_covers (s.2 2)
  rw [(h.pin hs hp).self_of_nhds.J, norm_neg]
  exact le_trans (by tfast) (h.lower (ribbon_mem hs hp))

lemma lower_tag : tagCost⁻¹ ≤ ‖(y.trial v).strand s‖ := by
  have hp := readPin_covers (s.2 2)
  have u := ribbon_mem hs hp
  rw [(h.strand_melt hs hp).eq_of_nhds, inv_le_iff_one_le_mul₀ (show 0 < tagCost by tfast)]
  have e := (h.toGood.toe_patch u).fst.snd.snd.snd.norm
  exact (h.thick u).symm.trans_le (mul_le_mul_of_nonneg_left (e.trans (by tfast)) (norm_nonneg _))

omit hs
variable [Layout] [ChargingGeometry.Selected] [SkylineLaw]

lemma tag (a) (_ha : a ∈ y.slab.base) :
    PhysicalLayer.SceneTag tagCost (max 1 (y.R a.1))⁻¹ (y.trial v) a := by
  have m : (y.trial v).film ⊆ y.slab.full := fun _ hx => ⟨hx.1, wide.Icc_dom hx.2⟩
  have large : 1 ≤ tagCost := by tfast
  have etd : toe ≤ ‖eta‖ := by tfast
  exact
    { large := large
      pos := by positivity
      jac := fun _ hx => h.jac_tag (m hx)
      lower := fun _ hx => h.lower_tag (m hx)
      y := fun _ hx => ((h.y_cap (m hx)).mono (by tfast)).mono_set (tag_toe _)
      vel := fun _ hx => ((h.vel_cap (m hx)).mono (by tfast)).mono_set (tag_toe _)
      strand := fun _ hx => (h.strand_cap (m hx)).mono_set (tag_toe _)
      a := fun _ _ => (((thread_masked.jet _).comp (toe_proj 2 etd)).mono large).mono_set
        (tag_toe _)
      cut := fun _ _ => (((hem_masked.jet _).comp (toe_proj 2 etd)).mono large).mono_set
        (tag_toe _) }

end Yarn.Finished
end

/-!
## Banks and exterior

The inlay theorem extends with vacuum, using the two potential branches.
We get the kinematic and Bernoulli conditions on the banks from the
archived edge laws (using the chart to push tangential information). With
the vacuum traces, these give the two boundary conditions of our outcome.

See `equations`, `bern`, `kin` and the proof of `outcome` at file end.
-/

namespace Yarn

variable [par : Params] (y : Yarn)

def vac := (y.ext, y.f.branch)
def bank := Gap.bank y.slab y.f.height y.vac y.f.inc

lemma face (i) : Gap.faceLevel y.slab i = lip i := by cases i <;> rfl

lemma face_some {s} (hs : s ∈ y.slab.faces) : ∃ i, s.2 2 = lip i :=
  (Gap.face_some hs).imp fun i e => e.trans (y.face i)

variable {y} {s : Spot}

lemma face_rims (hs : s ∈ y.slab.faces) : s.2 2 ∈ wide.rims :=
  (pair_subset wide.lo_rim wide.hi_rim) hs.2

lemma face_mem (hs : s ∈ y.slab.faces) : s ∈ y.slab.full :=
  ⟨hs.1, wide.rims_subset (face_rims hs)⟩

variable [Skyline]

def Inlay (y : Yarn) (v : Gap.Water) : Prop :=
  Gap.Inlay (y.trial v) y.C y.f.height y.vac v y.f.inc

namespace Finished

variable (h : y.Finished)
include h

lemma image (hs : s ∈ y.slab.full) : y.slab.place s ∈ y.C.move '' y.C.tube :=
  ⟨_, h.mem hs, Prod.ext rfl (h.chart _).symm⟩

lemma Y_reg : RegularOn y.slab.Y y.slab.full := h.unrolled.place

lemma bank_reg (i) : RegularOn (y.bank i) y.slab.full := by
  have r : RegularOn (Gap.surface y.f.height) y.slab.full :=
    regular_uncurry_setQ.comp (RegularOn.id.prod h.height) (mapsTo_univ _ _)
  exact ((h.clear.good.branch i).reg.comp r (fun _ => h.mem)).add
    (h.clear.harmonic.reg.comp (RegularOn.id.fst.prod h.Y_reg) (fun _ => h.image))

variable {i : Side}

lemma bank_edge (hs : s ∈ y.slab.full) (e : s.2 2 = lip i) :
    (y.f s.1.2).total y.F i (node s) = y.bank i s := by
  rw [Pic.total, Pic.bank, ← h.rim hs e]; rfl

lemma rim_p (hs : s ∈ y.slab.full) (e : s.2 2 = lip i) :
    ((y.f s.1.2).rim i (node s)).film.p = y.layer.whole.pressure s := by
  rw [← y.f.rim i e, Film.pressure, (h.melt hs (e.symm ▸ edge_covers i)).eq_of_nhds]
  rfl

variable [FarApart]

lemma equations (hs : s ∈ y.slab.full) (e : s.2 2 = lip i) :
    Boundary y.slab.Y (y.bank i) s (y.layer.whole.pressure s) := by
  have nh := y.full_open.mem_nhds hs
  obtain ⟨_, op, ht, ⟨au⟩⟩ := (h.stamp hs.1.2).auth _ hs.1.1
  rw [← h.rim_p hs e]
  refine au.boundary (H := y.f.height)
    (continuous_fst.fst.continuousAt.eventually (op.eventually_mem ht)) h.smooth
    (h.height.regAt nh) (h.jac_pos hs).ne' ((h.bank_reg i).regAt nh) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds nh] with z hz m
  rw [← hz.1]
  exact ⟨(h.rim m (hz.2.trans e)).symm, h.bank_edge m (hz.2.trans e)⟩

lemma bern (v) : Gap.Bernoulli (y.trial v) y.f.height y.vac y.f.inc :=
  fun _ hs _ e => (h.equations (face_mem hs) (e.trans (y.face _))).bern

lemma inlay : ∃ v, y.Inlay v := by
  obtain ⟨v, hv⟩ := Gap.Collar.Valid.refill h.valid h.clear.good (Gap.Fit.cut h.fit)
  refine ⟨v, {
    toFit := h.fit
    good := h.clear.good
    decay := h.clear.decay
    refill := hv
    vac_eq := rfl
    inc_reg := h.clear.reg.snd.mono (prod_mono_left (subset_of_eq h.base.symm))
    inc_local := ?_
  }⟩
  exact ⟨_, (h.valid.open_image (Gap.Collar.Valid.open_tube h.valid) Subset.rfl).isOpen,
    fun _ hs => h.image ⟨hs.1, wide.Icc_dom hs.2⟩, h.clear.harmonic, fun _ _ => rfl⟩

variable {v : Gap.Water} (l : y.Inlay v)
include l

omit [FarApart] in
lemma trace (hs : s ∈ y.slab.faces) (e : s.2 2 = Gap.faceLevel y.slab i) :
    (y.trial v).Vvac (y.slab.place s) = ((y.f s.1.2).total y.F i (node s)).2 := by
  rw [h.bank_edge (face_mem hs) (e.trans (y.face _))]
  exact Gap.Inlay.trace l _ hs _ e

lemma kin (hs : s ∈ y.slab.faces) :
    ∃ d : AsymptoticVector3, d 2 = 0 ∧ (y.trial v).V s - (y.trial v).Vvac (y.slab.place s)
      = dirDerivWithin univ (0, d) y.slab.Y s := by
  obtain ⟨i, e⟩ := y.face_some hs
  have m := face_mem hs
  obtain ⟨d, hd, u⟩ := (h.equations m e).kin
  have b : (y.trial v).Vvac (y.slab.place s) =
      dirDerivWithin univ (0, d) y.slab.Y s + dirDerivWithin univ dt y.slab.Y s :=
    (Gap.Inlay.trace l _ hs _ (e.trans (y.face i).symm)).trans (sub_eq_iff_eq_add.mp u)
  refine ⟨(y.trial v).v s - d,
    sub_eq_zero.mpr ((h.unrolled.collar _ m (face_rims hs)).trans hd.symm), ?_⟩
  rw [b]
  change dirDerivWithin univ ((1, 0), (y.trial v).v s) y.slab.Y s - _ = _
  simp only [dirDerivWithin, ← map_add, ← map_sub]
  congr 1
  simp [dt]

lemma scene [Layout] [ChargingGeometry.Selected] [SkylineLaw] : PhysicalLayer.Scene (y.trial v) :=
  Gap.Inlay.scene l h.interior

end Finished
end Yarn

/-!
## Material chart and conclusion

Adapt the forward charts of Cloth to the trial. The needed particle
stability transfers from the ribbon data. Use heavy caps/duration for
the existence of this chart; the outcome also records a much cheaper
bound on stability.
-/

namespace Yarn

lemma shift_displacement {W : Window} {f : Film} {C} {F : Spot → AsymptoticVector3}
    (h : IsChart W wide f C F) (d : AsymptoticVector3) (hd : d 2 = 0)
    (hp : ∀ s ∈ W.strip wide.dom, f.v (s + (0, d)) = f.v s)
    (s) (hs : s ∈ W.strip wide.dom) :
    F (s + (0, d)) - (s + (0, d)).2 = F s - s.2 := by
  have he (x : Spot) : x + (0, d) = (x.1, x.2 + d) := Prod.ext (add_zero _) rfl
  simp_rw [he] at hp ⊢
  rw [h.shift d hd hp hs]
  exact add_sub_add_right_eq_sub ..

variable [par : Params] [Skyline] {y : Yarn}

lemma forward {C F v} (hp : PhysicalLayer.Interior (y.trial v))
    (h : IsChart y.window wide y.layer.whole C F) :
    (y.trial v).HasForward y.start F where
  regular := h.reg
  start := h.start
  speed := h.dirDerivWithin_time
  maps _ hs := ⟨hs.1, (h.core ⟨hs.1, wide.Icc_dom hs.2⟩).mpr hs.2⟩
  periods :=
    ⟨shift_displacement h (_ • asymptoticUnitVec 0)
      (by simp [asymptoticUnitVec]) hp.vPeriodic.meridian,
      shift_displacement h (_ • asymptoticUnitVec 1) (by simp [asymptoticUnitVec]) hp.vPeriodic.angle⟩
  boundary s hs := by
    refine ⟨hs.1, show F s 2 ∈ ({wide.lo, wide.hi} : Set 𝓡) from ?_⟩
    rw [h.freeze _ (face_mem hs) (.inl (face_rims hs))]
    exact hs.2
  covers s hs := by
    obtain ⟨x, hx, he⟩ :=
      (h.bij s.1 hs.1).surjOn (show s.2 ∈ wide.space from wide.Icc_dom hs.2)
    refine ⟨x, ⟨hs.1, (h.core (s := (s.1, x)) ⟨hs.1, hx⟩).mp ?_⟩, he⟩
    change F (_, _) = _ at he
    rw [he]; exact hs.2

variable [FarApart]

lemma Good.lanes (h : y.Good) : y.layer.Ferries y.window y.cost := by
  intro p σ hs
  suffices e : (fun t x => y.layer.laneVelocity p ((t, σ), x)) =
      (y.f σ).drift p.block p.strip p.y by
    rw [e]; exact (h.stamp hs).ferries _ _ p.y_mem
  funext t x
  exact (stretch_mul _ _ ((y.f σ).drift p.block p.strip p.y t x)).symm.trans (by
    rw [inv_mul_cancel₀ (pitch_ne_zero _), stretch_one])

lemma Finished.bound (h : y.Finished) (s) (hs : s ∈ y.slab.full) :
    ‖y.layer.whole.v s‖ ≤ fare := by
  have hp := readPin_covers (s.2 2)
  rw [InteriorSeam.Film.v, (h.melt hs hp).eq_of_nhds]
  exact (h.toGood.toe_v (ribbon_mem hs hp)).norm

variable [Layout] [ChargingGeometry.Selected] [SkylineLaw]

lemma Finished.reach (h : y.Finished) {v} (l : y.Inlay v) :
    y.f.Reach y.F y.C y.ext y.I y.R y.k (y.trial v) where
  toDisplays := h.displays
  inlay := ⟨v, l⟩
  tag := h.tag
  duct := h.unrolled.duct h.bound
  ferries σ hs := (h.unrolled.ferries h.lanes σ hs).mono Subset.rfl
      ((mul_le_mul_of_nonneg_right h.cost (by positivity)).trans (by tfast))

lemma Finished.outcome (h : y.Finished) {v} (l : y.Inlay v) :
    y.Outcome (y.trial v) where
  toReach := h.reach l
  scene := h.scene l
  trace := fun _ _ => h.trace l
  symmetry _ := h.symmetry
  forward := by
    have t := h.unrolled.traffic h.caps_layer (fun _ _ hs => le_trans (by tfast) (h.lower hs))
    obtain ⟨F, hF⟩ := t.exists_chart (par.B_pos _ |>.le)
      (fun s hs => by
        rw [sub_eq_add_neg]
        apply (IsUltrametricDist.norm_add_le_max ..).trans
        rw [norm_neg]
        exact (max_le (h.bounded _ hs) (h.bounded _ y.start_mem)).trans (by tfast))
      (fun w hw => ((h.reach l).ferries _ hw.2).mono Subset.rfl (by tfast))
      h.unrolled.collar
    exact ⟨F, forward h.interior hF⟩
  kinematic := fun _ => h.kin l
  dynamic := Gap.Inlay.dynamic l (h.scene l).pReg (h.bern _)

/-- Unrolling theorem. The verified film and inlay give the promised
trial; we don't yet prove vacuum velocity matching here. -/
public theorem Good.realize (h : y.Good) : ∃ T, y.Outcome T := by
  have r : y.Finished := ⟨h, h.sound.unrolled h.overlap.1, h.line.melted h.overlap.2⟩
  obtain ⟨_, l⟩ := r.inlay
  exact ⟨_, r.outcome l⟩

end Yarn
end HarmonicTransfer.ChamberSolution

end

end OAI.MathematicalPhysics.NavierStokes
