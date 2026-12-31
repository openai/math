module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Vertical.Band.Problem.CalculusOfRXAmplitudes
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Vertical.Band.Geometry
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Principal.Criteria
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.StaticDataCompatibility
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Banner.PermissibleAngularDependencies
public import OAI.Analysis.AsymptoticField.PlanarIsometry.Basic
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Lens
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.DepthNormalization


open OAI.Analysis.AsymptoticField PlanarIsometry
open SeparatedParameters
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Vertical.Band

open PressureFeedback Analysis.AsymptoticField Set PolarPhase MovingDomain NonlinearStack Principal
open Realm Matrix
open Real (exp)
open scoped FastCol Matrix.Norms.Elementwise Principal.Fast

namespace Problem

/-! ## Real base -/

variable [Scale] [par : Params] [Separated par]
  {r : Problem}

def Port.pt (e : r.Port) (t : 𝓡) (θ : Ang KP) : Pt KP := (t, e.x, θ)

theorem Port.here (e : r.Port) {t : 𝓡} (ht : t ∈ r.w.c.dom) (θ) :
    e.pt t θ ∈ r.w.sky := ⟨ht, e.site, trivial⟩

theorem sites {Q : 𝓡 → Pt KP → Prop}
    (h : ∀ (e : r.Port) (t), t ∈ r.w.c.dom → ∀ θ, Q e.ξ (e.pt t θ)) :
    ∀ ξ ∈ r.I, ∀ p ∈ r.w.sky, Q ξ p :=
  fun ξ hξ p hp => h ⟨ξ, p.2.1, hξ, hp.2.1⟩ p.1 hp.1 p.2.2

/-- Nearby ports/sites (using the band-independent ledger;
we include `close` explicitly for convenience). -/
structure Near (e e' : r.Port) (δ : Ang KP) : Prop where
  carrier : e'.ξ = e.ξ
  close : ‖e'.x - e.x‖ ≤ (exp Wind.hLog)⁻¹
  small : ‖(Ladder.sheet r.b r.w.c).cap 0 (e'.x - e.x, δ)‖ < 1

lemma Port.shift (e e' : r.Port) (θ δ t) :
    e.pt t θ + (0, e'.x - e.x, δ) = e'.pt t (θ + δ) := by
  simp [pt]

variable (r) {t : 𝓡} {y : r.Point}

section

lemma label (e : r.Port) : e.x ∈ r.b.W := r.rig.space ▸ e.site

lemma sheet (e : r.Port) (ht : t ∈ r.w.c.dom) (θ) :
    e.pt t θ ∈ (Ladder.sheet r.b r.w.c).dom :=
  ⟨ht, r.label e, trivial⟩

private lemma port_tube (y : r.Point) (s) : ((tube y).path s).port = y.port := rfl

lemma along {T} (hT : T ∈ r.R.tubes) (s) :
    (T.path s).port = (T.path T.o).port := by
  obtain ⟨y, rfl⟩ := hT
  exact (r.port_tube y s).trans (r.port_tube y _).symm

open Classical in
def basePath (e : r.Port) (t : 𝓡) : r.Point :=
  if ht : t ∈ r.w.c.dom
  then basePoint e.mem (e.here ht 0)
  else basePoint e.mem (e.here r.rig.anchor 0)

lemma amp_base (e : r.Port) (ht : t ∈ r.w.c.dom) (θ a) :
    r.amp a e.ξ (e.pt t θ) = r.R.eval (r.basePath e t) θ a := by
  rw [basePath, dite_eq_left ht]
  exact r.amp_eq e.mem (e.here ht θ) a

/-- Evaluation on real time paths (“pegs”). -/
def base : Base r.R r.Port where
  I := r.w.c.dom
  interval := r.rig.ord
  path := r.basePath
  ext ha := r.amp_ext (sites fun e t ht θ => by rw [r.amp_base e ht, r.amp_base e ht, ha e t ht])
  ni e := by
    intro g hg
    let a := pack g hg
    exact ((r.reg a e.mem).ni.comp
      (NearlyInternalOn.id.fst.prod ((NearlyInternalOn.const e.x).prod NearlyInternalOn.id.snd))
      (fun q hq => e.here hq.1 q.2)).congr fun q hq =>
      ((r.amp_base e hq.1 q.2 a).trans (eval_pack hg ..)).symm

variable {a b : r.R.A} {θ η : Ang KP}

lemma clock_open : IsOpen r.w.c.dom := r.rig.clock.openRep.isOpen

/-- Rates on the cabin base can be read as rates on the real side. -/
lemma amp_rate (d : r.base.Rate a b) : r.Deriv (r.amp a) (r.amp b) := by
  refine sites fun e t ht θ => ?_
  rw [r.amp_base e ht θ b]
  have db : HasDerivAt (fun s => r.amp a e.ξ (e.pt s θ)) (r.base.ev e t θ b) t :=
    ((d e θ t ht).congr_of_mem (fun _ hs => r.amp_base e hs θ a) ht).hasDerivAt
      (r.clock_open.mem_nhds ht)
  exact (((r.isAmp a).filed e.mem).hasDerivAt r.ok (e.here ht θ)).unique db

lemma tests : r.base.TestsMoves :=
  fun _ _ d => r.moves (r.amp_rate d)

/-! ## Continuation criteria -/

lemma port_path (e : r.Port) (t) : (r.basePath e t).port = e := by
  unfold basePath; split <;> rfl

lemma ray {s} (y : r.Point) (hs : s ∈ MovingDomain.slit) : y.t + s * y.v ∈ r.w.c.dom :=
  (y.read_mem 0 hs).1

lemma read {s} (hs : s ∈ MovingDomain.slit) :
    r.amp a y.ξ (y.read θ s) =
      r.R.eval (r.basePath y.port (y.t + s * y.v)) θ a :=
  r.amp_base y.port (r.ray y hs) θ a

/-- Transfer a fixed-angle identity from one peg to one disk point. -/
lemma lift (ha : ∀ t ∈ r.w.c.dom,
    r.R.eval (r.basePath y.port t) θ a = r.R.eval (r.basePath y.port t) η b) :
    r.R.eval y θ a = r.R.eval y η b := by
  rw [r.eval, r.eval]
  exact (r.fare b y η).carc_congr
    (fun _ hs => by simp only [r.read hs, ha _ (r.ray y hs)]) y.disk

lemma fixed {v : 𝓒} (ha : ∀ t ∈ r.w.c.dom, r.R.eval (r.basePath y.port t) θ a = v) :
    r.R.eval y θ a = v :=
  (r.lift (η := θ) (b := algebraMap _ _ v) (fun t ht => by rw [ha _ ht]; simp)).trans (by simp)

lemma static_vec {A : Vec r.R.A} {V}
    (ha : ∀ t ∈ r.w.c.dom, r.R.ve (r.basePath y.port t) θ A = V) :
    r.R.ve y θ A = V :=
  funext fun i => r.fixed fun _ ht => congrFun (ha _ ht) i

lemma static_mat {A : Principal.Mat r.R.A} {V}
    (ha : ∀ t ∈ r.w.c.dom, r.R.me (r.basePath y.port t) θ A = V) :
    r.R.me y θ A = V :=
  Matrix.ext fun i j => r.fixed fun _ ht => congrArg (· i j) (ha _ ht)

/-- Transfer price from real-time arcs at this port. -/
lemma arc_bound {A : Principal.Mat r.R.A} {M : Pt KP → AsymptoticMatrix3} {B}
    (ha : ∀ t ∈ r.w.c.dom, r.R.me (r.basePath y.port t) θ A = cMat (M (y.port.pt t θ)))
    (hf : Fare (fun s => M (y.read θ s)) B) :
    ‖r.R.me y θ A‖ ≤ B := by
  rw [Matrix.norm_le_iff hf.nonneg]
  intro i j
  rw [me_apply, r.eval]
  refine LineExtensionBound.norm_carc (LineExtensionBound.congr
    ((hf.entry i j).clm_of (algebraMapCLM 𝓡 𝓒) (by simp))
    (fun s hs => ?_)) y.disk
  exact (r.read hs).trans (congrArg (· i j) (ha _ (r.ray y hs)))

/-! ## Membership criteria -/

/-- Spatial variations criterion for amplitude formation (on real pegs). -/
def Varies (R : 𝓒 → 𝓒 → Prop) (a : r.R.A) :=
  ∀ ⦃e e' : r.Port⦄ ⦃δ⦄, Near e e' δ → ∀ t ∈ r.w.c.dom, ∀ θ,
    R (r.R.eval (r.basePath e t) θ a)
      (r.R.eval (r.basePath e' t) (θ + δ) a)

private lemma variations {R} (g : r.Varies R a) :
    ∀ ξ ∈ r.I, ∀ p ∈ r.w.sky, ∀ v, ‖r.Ledger.cap p.1 v‖ < 1 →
      R (r.amp a ξ p) (r.amp a ξ (p + (0, v))) := by
  refine sites fun e t ht θ v hv => ?_
  have close : ‖e.x + v.1 - e.x‖ ≤ (exp Wind.hLog)⁻¹ := by
    rw [add_sub_cancel_left]
    exact (Wind.Rigged.lower_h (w := r.w) (t := t) r.tall_ge).trans
      (mul_le_of_le_one_right (by positivity) hv.le)
  let e' : r.Port := ⟨e.ξ, _, e.mem, r.rig.move e.site close⟩
  have eq : e'.x - e.x = v.1 := add_sub_cancel_left ..
  have near : Near e e' v.2 := ⟨rfl, close, by
    rw [eq]
    exact (Wind.cap_mono (t := t) (le_max_left ..)).trans_lt hv⟩
  have point := e.shift e' θ v.2 t
  rw [eq, Prod.mk.eta] at point
  rw [point, r.amp_base e ht, r.amp_base e' ht]
  exact g near t ht θ

lemma reciprocal {m} (hm : 0 < m) (low : ∀ y θ, m ≤ ‖r.R.eval y θ a‖)
    (hv : r.Varies (fun x y => ‖y‖ ≤ ‖x‖) a) :
    Packet.Reciprocal a :=
  r.recip a m hm low (r.variations hv)

lemma spark (d : r.base.Rate a b)
    (hv : r.Varies (fun x y => ‖y - x‖ ≤ 1) a) (small : ‖b‖ < 1) :
    ∃ u, r.base.Spark a u := by
  obtain ⟨u, price, eq⟩ := r.wave a b (r.amp_rate d) (r.variations hv) small
  refine ⟨u, price, fun e t ht θ => ?_⟩
  have q := eq _ e.mem _ (e.here ht θ)
  rw [r.amp_base e ht, r.amp_base e ht] at q
  exact q

end

/-!
## Symbolizing real data

Read symbols on the real base; the extension is forced. For data already
on the vertical ledger this is immediate (given periodicity and gates).
For the leading ladder:

* spatial rates and the angle rule from its representation in the apron;
* temporal arc prices at that ledger directly from sector control of the
  frame;
* hence ledger membership for frame, and thus also its derivative.
-/

/-- Angle slope in slot units. -/
def slope (i : KP) (x : AsymptoticVector3) :=
  r.b.ell (r.b.slot i).castSucc • r.b.grad i x

abbrev l := ladder r.frame.F

variable {v : Site}

open Classical in
@[no_expose]
def write (g : 𝓡 → Pt KP → 𝓒) : r.R.A :=
  if a : r.IsAmp g then a.pack else 0

lemma read_write {g} (hg : r.IsAmp g) (e : r.Port) (ht : t ∈ r.w.c.dom) (θ) :
    r.R.eval (r.basePath e t) θ (r.write g) = g e.ξ (e.pt t θ) := by
  rw [← r.amp_base e ht, write, dite_eq_left hg]
  exact hg.amp_pack e.mem (e.here ht θ)

abbrev Tagged (r : Problem) {Y : Type} (g : Pt KP → Y) :=
  r.b.Tag (r.w.c.dom ×ˢ r.w.W) g

private lemma write_static {g : Pt KP → 𝓡} (tag : Tagged r g)
    (file : MovingDomain.HasLineExtensionBound r.Ledger g) : r.IsAmp (fun _ p => (↑(g p) : 𝓒)) := by
  have f := file.clm (algebraMapCLM 𝓡 𝓒)
  refine {
    ni := f.ni.comp NearlyInternalOn.id.snd (fun _ h => h.2)
    ledger := ⟨_, fun _ _ => f.loan⟩
    cycle := ?_
    gate := ?_ }
  · rintro _ _ ⟨t, x, θ⟩ hp k
    simp only [Prod.mk_add_mk, add_zero, tag.loops t x ⟨hp.1, hp.2.1⟩]
  · rintro _ _ ⟨t, x, θ⟩ hp a ha
    rw [r.rig.gates] at ha
    obtain ⟨i, hi⟩ := mem_iUnion.mp ha
    simp only [Prod.mk_add_mk, add_zero, tag.gate t x ⟨hp.1, hp.2.1⟩ θ i a hi]

def writeV (G : Pt KP → AsymptoticVector3) : Vec r.R.A :=
  fun i => r.write (fun _ p => G p i)

def writeM (F : Pt KP → AsymptoticMatrix3) : Principal.Mat r.R.A :=
  of fun i => r.writeV (fun p => F p i)

lemma readV {G} (tag : Tagged r G) (file : MovingDomain.HasLineExtensionBound r.Ledger G)
    (e : r.Port) (ht : t ∈ r.w.c.dom) (θ) :
    r.R.ve (r.basePath e t) θ (r.writeV G) = cVec (G (e.pt t θ)) :=
  funext fun i => r.read_write
    (r.write_static (tag.map (· i)) (file.loan.apply i).filed) e ht θ

lemma readM {F} (tag : Tagged r F) (file : MovingDomain.HasLineExtensionBound r.Ledger F)
    (e : r.Port) (ht : t ∈ r.w.c.dom) (θ) :
    r.R.me (r.basePath e t) θ (r.writeM F) = cMat (F (e.pt t θ)) :=
  Matrix.ext fun i j => congrFun (r.readV (tag.map (· i)) (file.loan.row i).filed e ht θ) j

/-! ## Filing through apron rates -/

lemma site : r.w.W = r.world.W := r.rig.space.trans r.fits.W.symm

lemma sky : r.w.sky ⊆ r.world.S :=
  fun _ hp => ⟨r.times hp.1, r.site ▸ hp.2⟩

private lemma cap_world (hv : ‖r.Ledger.cap t v‖ ≤ 1) : ‖r.world.cap v‖ ≤ 1 := by
  have low : ‖(r.w.ledger Wind.cut).cap t v‖ ≤ 1 :=
    (Wind.cap_mono (le_max_left ..)).trans hv
  rw [Wind.cap_le_iff zero_le_one] at low
  rw [World.cap, Prod.norm_def, max_le_iff]
  constructor
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    simp only [Pi.mul_apply, norm_mul]
    exact le_trans (mul_le_mul_of_nonneg_right (r.rates i) (norm_nonneg _)) (low.1 i)
  · rw [r.fits.angles, r.rig.surface.da]
    change ‖cpowN Wind.aLog • v.2‖ ≤ 1
    rw [norm_smul, norm_cpowN]
    exact low.2

private lemma sliceMap (t : 𝓡) (z) :
    PositiveOrderJetBound {v | ‖r.Ledger.cap t v‖ ≤ 1} (fun x => (t, x)) z r.world.dirs :=
  PositiveOrderJetBound.prod
    (.const (Q := {u | ‖u‖ ≤ exp (-r.world.bt)}) t (by simp [Real.exp_nonneg]))
    (.id (P' := {v | ‖r.world.cap v‖ ≤ 1}) (by simp [World.cap]) (fun _ => r.cap_world))

lemma file {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y]
    [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀] [FiniteDimensional 𝓡 Y] {g : Pt KP → Y} {A : ℝ}
    (hg : r.world.Nice g) (nn : 0 ≤ A) (pay : MovingDomain.Timely r.Ledger g A) :
    MovingDomain.HasLineExtensionBound r.Ledger g := by
  obtain ⟨C, jet⟩ := hg.jet
  refine (LineExtensionBound.of_slice r.ok nn
    (hg.reg.ni.mono r.sky) (fun t ht => ?_) pay).filed
  refine (LineExtensionBound.slice_of_cjet r.ok ht (le_max_left 0 C)
    (hg.reg.comp ((RegularOn.const _).prod .id) (fun _ hz => r.sky hz)) ?_).filed
  exact fun z hz => ((jet _ (r.sky hz)).comp (r.sliceMap t z)).mono (le_max_right ..)

/-! ## Frame symbols -/

open Ladder

/-- Leading frame. -/
def F (n) := r.writeM (fun p => (r.l n p).1)

/-- Leading speed. -/
def D (n) := r.writeM (dirDerivWithin univ (1, 0) (fun p => (r.l n p).1))

/-- Price for the tallest column. -/
abbrev height : ℝ := exp (2.1 * par.B 360)

lemma frame_speed (n) {p} (hp : p ∈ r.w.sky) :
    dirDerivWithin univ (1, 0) (fun p => (r.l n p).1) p = (r.l n p).2 :=
  r.steps.speed n p (r.sky hp)

lemma nice (n) : r.world.Nice (fun p => (r.l n p).1) :=
  r.fits.world.nice_mat _

lemma tagF (n) : Tagged r (fun p => (r.l n p).1) where
  loops t x p θ k := by
    simpa only [SymbolAlgebra.ea, Prod.mk_add_mk, add_zero] using
      (r.nice n).loops k (t, x, θ) (r.sky ⟨p.1, p.2, trivial⟩)
  gate t x p θ i a ha := by
    ext j k
    exact ((r.steps.pref n).1 j k).2 (t, x, θ) (r.sky ⟨p.1, p.2, trivial⟩) i a ha

lemma tagD (n) : Tagged r (dirDerivWithin univ (1, 0) (fun p => (r.l n p).1)) :=
  (r.tagF n).cd r.kit.ok
    (r.clock_open.prod (r.site.symm ▸ r.fits.world.open_W))
    (fun _ hp => ⟨trivial, r.rig.space ▸ hp.2⟩) _

omit par [Separated par] in
private lemma sector_price {F : 𝓡 → AsymptoticMatrix3} {a A} (s : Geo.Sector F a) (hp : a ≤ 1)
    (hd : (F 0).det = 1) (price : ‖F 0‖ ≤ A) : Fare F A := by
  have rel := (s.relative hp).matMul ((LineExtensionBound.const _ _).mono price)
  rw [one_mul] at rel
  exact rel.congr fun _ _ => by
    simp only [Matrix.mul_assoc, nonsing_inv_mul _ (hd ▸ isUnit_one), Matrix.mul_one]

lemma fileF (n) : MovingDomain.HasLineExtensionBound r.Ledger (fun p => (r.l n p).1) := by
  refine r.file (A := height) (r.nice n) (Real.exp_nonneg _) ?_
  intro p hp v hv
  have hp' : p ∈ (Ladder.sheet r.b r.w.c).dom := ⟨hp.1, r.rig.space ▸ hp.2.1, trivial⟩
  obtain ⟨a, ha, s⟩ := (r.grade.node n).sector p hp' v hv
  refine sector_price s ha.le ?_ ?_
  · simpa using r.grade.det n p hp'
  · simpa using ((r.grade.node n).columns p hp').2

lemma readF (n) (e : r.Port) (ht : t ∈ r.w.c.dom) (θ) :
    r.R.me (r.basePath e t) θ (r.F n) = cMat (r.l n (e.pt t θ)).1 :=
  r.readM (r.tagF n) (r.fileF n) e ht θ

lemma readD (n) (e : r.Port) (ht : t ∈ r.w.c.dom) (θ) :
    r.R.me (r.basePath e t) θ (r.D n) = cMat (r.l n (e.pt t θ)).2 := by
  rw [← r.frame_speed n (e.here ht θ)]
  exact r.readM (r.tagD n) ((r.fileF n).cd r.ok.sheet _) e ht θ

/-! ## Slope and carrier symbols -/

lemma apron_wave (i) {p} (hp : p ∈ r.world.S) :
    SymbolAlgebra.A.vec (r.world.here p) ((r.b.score r.world 1).wave i) = r.slope i p.2.1 :=
  r.fits.wave_one i hp

lemma size_slope (i) {x} (hx : x ∈ r.w.W) : ‖r.slope i x‖ ≤ pr 291 := by
  have b := (r.kit.grad i x (r.rig.space ▸ hx)).norm
  rw [Problem.slope, norm_smul]
  rw [mul_comm]
  exact (le_div_iff₀ (norm_pos_iff.mpr (r.kit.ok.ell _).ne')).mp b

def k (i) := r.writeV (fun p => r.slope i p.2.1)

lemma read_k (i) (e : r.Port) (ht : t ∈ r.w.c.dom) (θ) :
    r.R.ve (r.basePath e t) θ (r.k i) = cVec (r.slope i e.x) := by
  refine r.readV (G := fun p => r.slope i p.2.1)
    (Banner.Tag.base (fun p => r.slope i p.2)) ?_ e ht θ
  exact r.file ((r.fits.world.nice_vec _).congr r.fits.world
    (fun _ hp => (r.apron_wave i hp).symm))
    (Real.exp_nonneg _)
      (fun _ hp _ _ => (LineExtensionBound.const _ _).mono (r.size_slope i hp.2.1))

/-- Carrier covector (vertically short waves). -/
def ζ : Vec r.R.A := fun i => r.write (fun ξ _ => (↑(ξ * asymptoticUnitVec 2 i) : 𝓒))

lemma read_ζ (e : r.Port) (ht : t ∈ r.w.c.dom) (θ) :
    r.R.ve (r.basePath e t) θ r.ζ = cVec (e.ξ • asymptoticUnitVec 2) := by
  refine funext fun i => r.read_write (g := fun ξ _ => (↑(ξ * asymptoticUnitVec 2 i) : 𝓒)) ?_ e ht θ
  refine ⟨(NearlyInternalOn.id.fst.mul (.const _)).clm (algebraMapCLM 𝓡 𝓒), ?_,
    fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩
  refine ⟨exp (r.h + 0.001 * par.B 360) * ‖asymptoticUnitVec 2 i‖,
    fun ξ hξ => (LineExtensionBound.const _ _).mono ?_⟩
  simpa using mul_le_mul_of_nonneg_right (r.high.range _ hξ).2 (norm_nonneg (asymptoticUnitVec 2 i))

lemma eval_k (i) (y : r.Point) (θ) : r.R.ve y θ (r.k i) = cVec (r.slope i y.x) :=
  r.static_vec fun _ ht => r.read_k i y.port ht θ

lemma eval_ζ (y : r.Point) (θ) : r.R.ve y θ r.ζ = cVec (y.ξ • asymptoticUnitVec 2) :=
  r.static_vec fun _ ht => r.read_ζ y.port ht θ

/-! ### No vertical rates needed -/

lemma amp_k (i) :
    ∀ ξ ∈ r.I, ∀ p ∈ r.w.sky, ∀ j,
      r.amp (r.k i j) ξ p = r.slope i p.2.1 j :=
  sites fun e _ ht θ j => (r.amp_base e ht θ _).trans (congrFun (r.read_k i e ht θ) j)

lemma amp_ζ :
    ∀ ξ ∈ r.I, ∀ p ∈ r.w.sky, ∀ j,
      r.amp (r.ζ j) ξ p = (↑(ξ * asymptoticUnitVec 2 j) : 𝓒) :=
  sites fun e _ ht θ j => (r.amp_base e ht θ _).trans (congrFun (r.read_ζ e ht θ) j)

open Polar in
lemma flat (i x) (s : 𝓡) : r.slope i (x + s • asymptoticUnitVec 2) = r.slope i x := by
  have u (j : Fin 3) (hj : j ≠ 2) : asymptoticUnitVec 2 j = 0 := by simp [asymptoticUnitVec, hj]
  simp [Problem.slope, r.rig.surface.grad, Plan.grad, cov, dφ, rad, dr, Polar.D, O2.spin,
    hor_asymptoticUnitVec_two, u]

open scoped Topology in
private lemma quiet_of {a : r.R.A} (g : 𝓡 → AsymptoticVector3 → 𝓒)
    (eq : ∀ ξ ∈ r.I, ∀ p ∈ r.w.sky, r.amp a ξ p = g ξ p.2.1)
    (flat : ∀ ξ x (s : 𝓡), g ξ (x + s • asymptoticUnitVec 2) = g ξ x) :
    r.dx 2 a = 0 := by
  refine r.amp_ext fun ξ hξ p hp => ?_
  rw [dx, r.amp_spatial hξ hp, r.amp_eq hξ hp (0 : r.R.A), map_zero]
  let v : Pt KP := (0, asymptoticUnitVec 2, 0)
  have cts : ContinuousAt (fun s : 𝓡 => p + s • v) 0 := by fun_prop
  have n := r.rig.sky_open.mem_nhds (show p + (0 : 𝓡) • v ∈ r.w.sky by simpa)
  exact (hasDerivAt_dirDerivWithin_line (r.regAt _ hξ hp).diff v).unique
    ((hasDerivAt_const _ (g ξ p.2.1)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (cts n) fun s hs => (eq ξ hξ _ hs).trans (flat ξ _ s)))

lemma quiet (j) : r.dx 2 (r.ζ j) = 0 ∧ ∀ i, r.dx 2 (r.k i j) = 0 :=
  ⟨r.quiet_of (fun ξ _ => (↑(ξ * asymptoticUnitVec 2 j) : 𝓒))
      (fun _ hξ _ hp => r.amp_ζ _ hξ _ hp j) (fun _ _ _ => rfl),
    fun i => r.quiet_of (fun _ x => r.slope i x j) (fun _ hξ _ hp => r.amp_k i _ hξ _ hp j)
      (fun _ _ _ => by rw [r.flat])⟩

end Problem
end PressureFeedback.Vertical.Band

end

end OAI.MathematicalPhysics.NavierStokes
