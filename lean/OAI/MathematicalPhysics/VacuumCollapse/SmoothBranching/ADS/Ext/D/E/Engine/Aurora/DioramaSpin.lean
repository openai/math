module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.DioramaBackdrop
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Weave
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Iso.Axial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Establishing the vignette and its windows

We leverage the algebra lemmas (Oils) by pairing up inputs
related by the scalar transformation.

Also prove equivariance through cell slides/rotations; here
we'll need that we can use the **same** slide in the plate
for all the points visited by a rail kernel.

Then combine all the cell lenses into a global vignette (in
particular with the focused, rotation-compatible exposure,
and launched frames on the appropriate faces). And collect the
needed properties of the corresponding windows.

For ADS bchirp, breact, dann.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Place
open scoped Matrix Classical

variable [Request] [Design] [Forecast] [Zoom]
variable {b : Book} {j : Jar b} {m : Menu}
open Axis Rotate

/-! ## Pixel algebra -/

section
omit [Request] [Design] [Forecast]

namespace PixelSpin

private theorem map_smul (φ : Map) (x : KC) (m : KM) :
    (x • m).map φ.scalar = φ.scalar x • m.map φ.scalar :=
  Matrix.ext fun i j => map_mul φ.scalar x (m i j)

private theorem cancel (φ : Map) (x : KM) : φ.iso.mcᵀ * (φ.iso.mc * x) = x := by
  rw [← mul_assoc, φ.iso.orth_mc, one_mul]

variable {φ : Map} {ε : KC} {p r : Pixel KC}

section
variable (s : PixelSpin φ ε p r)
include s

theorem Y (y) : r.Y (φ.mat y) = (p.Y y).map φ.scalar := by
  rw [Pixel.Y, Pixel.Y, φ.mat_apply, Iso.mat, s.scale, s.jac, Matrix.transpose_mul,
    map_smul, Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map]
  simp only [mul_assoc, cancel]

theorem load (y) : r.load (φ.mat y) = (p.load y).map φ.scalar := by
  rw [Pixel.load, Pixel.load, φ.mat_apply, Iso.mat, s.factor, s.ijac, Matrix.transpose_mul,
    Matrix.transpose_transpose, map_smul, Matrix.map_mul, Matrix.map_mul,
    Matrix.transpose_map]
  simp only [mul_assoc, cancel]

theorem back {x y : KM} (hy : y = x.map φ.scalar) : r.back y = φ.mat (p.back x) := by
  rw [hy, Pixel.back, Pixel.back, φ.mat_smul, φ.mat_apply, Iso.mat,
    s.iscale, s.ijac, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map]
  simp only [mul_assoc]

end

private def rel (φ : Map) (f : Bool → KC) : Prop :=
  f true = φ.scalar (f false)

private theorem oils (φ : Map) : Oils (rel φ) where
  const q := by simp [rel]
  add h g := by unfold rel at *; simp only [map_add, h, g]
  mul h g := by unfold rel at *; simp only [map_mul, h, g]

omit [Zoom] in
private def duo {A : Type} (x y : A) : Bool → A := fun t => bif t then y else x

private theorem scalar {x y} (hy : y = φ.scalar x) : rel φ (duo x y) := hy

private theorem mat {x y : KM} (hy : y = x.map φ.scalar) :
    Matwise (rel φ) (duo x y) := by subst y; exact fun _ _ => rfl

private theorem vec {ι : Type} (x : ι → KC) : Vecwise (rel φ) (duo x (φ.scalar ∘ x)) :=
  fun _ => rfl

private theorem unmat {x : Bool → KM} (hx : Matwise (rel φ) x) :
    x true = (x false).map φ.scalar :=
  Matrix.ext fun i j => hx i j

private theorem unvec {ι : Type} {x : Bool → ι → KC} (hx : Vecwise (rel φ) x) :
    x true = φ.scalar ∘ x false :=
  funext fun i => hx i

variable (s : PixelSpin φ ε p r)
include s

private theorem proj (h : ε * ε = 1) : SW.proj r.p r.v =
    SW.proj (φ.scalar ∘ p.p) (φ.scalar ∘ p.v) := by
  rw [s.p', s.v, SW.proj, SW.proj, Matrix.smul_vecMulVec, Matrix.vecMulVec_smul,
    smul_smul, h, one_smul]

theorem slice (h : ε * ε = 1) (y) : r.slice (φ.mat y) = φ.mat (p.slice y) := by
  apply s.back
  rw [SW.cut, s.proj h]
  exact unmat <| (oils φ).cut (vec p.p) (vec p.v) (mat (s.Y y))

theorem invert (h : ε * ε = 1) (y) : r.invert (φ.mat y) = φ.mat (p.invert y) := by
  rw [Pixel.invert, Pixel.invert, s.n2, φ.mat_smul]
  congr 1
  apply s.back
  simp only [SW.virtual, SW.virtualTop, SW.test, SW.cut, s.proj h]
  exact unmat <| (oils φ).virtual (mat s.m) (vec p.p) (vec p.v) (scalar s.iq) (mat (s.load y))

theorem comp (h : ε = 1) (y) : r.comp (φ.mat y) = φ.mat (p.comp y) := by
  rw [Pixel.comp, Pixel.comp, s.n2, φ.mat_smul]
  congr 1
  apply s.back
  rw [s.p', s.v, h, one_smul, one_smul]
  exact unmat <| (oils φ).complement (mat s.m) (vec p.p) (vec p.v) (mat (s.load y))

private theorem tt (i) : Matwise (rel φ) (fun x => duo p.h r.h x i) :=
  fun j k => mat (s.h i) j k

theorem label (y) : r.label (φ.mat y) = φ.scalar ∘ p.label y := by
  have eq := unvec <| (oils φ).readTT (mat s.u) s.tt (mat (s.Y y))
  simp only [duo, Bool.cond_true, Bool.cond_false] at eq
  rw [Pixel.label, Pixel.label, s.iamp, eq]
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, map_mul]

theorem emit (t) : r.emit (φ.scalar ∘ t) = φ.mat (p.emit t) :=
  s.back <| unmat <| (oils φ).matSMul (scalar s.amp) ((oils φ).writeTT s.tt (vec t))

theorem make (h : ε = 1) (y) : r.make (φ.mat y) = φ.scalar ∘ p.make y := by
  funext i
  let o := oils φ
  have n := s.n1
  rw [h, one_mul] at n
  exact o.mul (o.mul (o.mul (o.mul (o.mul (scalar n) o.half) o.half)
    (scalar s.iamp)) (scalar s.b)) (o.pair (mat (s.h i)) (mat (s.load y)))

end PixelSpin

end

/-! ## Rotating a cell -/

open Anchor T.Glide

/-- Optionally flip a code (or entire ticket). -/
def mirror {A : Type} [Neg A] (φ : Map) (x : A) := bif φ.star then -x else x

/-- Slide realizing the rotation on a whole cell. -/
structure Waltz (j : Jar b) (c : j.a.Cell) (φ : Map) (u v : K) : Prop where
  screen {q} : q ∈ Glass.patch →
    j.a.screen c (slide u v q) = φ.iso.pos (j.a.screen c q)
  jac {q} : q ∈ Glass.patch →
    (plate j c).jac (slide u v q) = φ.iso.m * (plate j c).jac q
  det : φ.iso.m.det = 1

omit [Request] [Design] [Forecast] in
private theorem det_az (z : K) : (Iso.azMat z).det = 1 := by
  rw [← add_halves z, Iso.azMat_add, Matrix.det_mul]
  have h := congrArg Matrix.det (Iso.az 0 (z/2)).orth'
  rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h

namespace Backdrop.Good
variable [Size] [Socket]
variable {a : Backdrop j} (h : a.Good)
include h

theorem waltz [Pane.Factory] (c : j.a.Cell) (φ : Map) (hφ : ∃ t z, φ.iso = .az t z) :
    ∃ u v, Waltz j c φ u v := by
  obtain ⟨t, z, eq⟩ := hφ
  let t' := t / b.ann.red / b.ann.pocketUnit
  let z' := z * 3 / b.ann.pocketUnit
  obtain ⟨u, v, e⟩ := h.geo.atlas.translate c t' z'
  have k := h.optics.plate c
  have step := (k.lit.slide_eq 0 u v).symm.trans (e _)
  rw [slide, slide] at step
  have step := add_left_cancel step
  have st : (plate j c).time u v = t := by
    unfold Pane.Plate.time
    have s := congrFun step 0
    rw [Matrix.cons_val_zero, Matrix.cons_val_zero] at s
    rw [s]
    change t' * b.ann.pocketUnit * b.ann.red = t
    unfold t'
    rw [div_mul_cancel₀ _ h.tariff.unit_low.ne_zero, div_mul_cancel₀ _ h.tariff.red.ne_zero]
  have sz : (plate j c).angle u v = z := by
    unfold Pane.Plate.angle
    have s := congrFun step 1
    simp only [Matrix.cons_val] at s
    rw [s]
    change z' * b.ann.pocketUnit / 3 = z
    unfold z'
    rw [div_mul_cancel₀ _ h.tariff.unit_low.ne_zero, mul_div_cancel_right₀ _ (by norm_num)]
  have d := Pane.Factory.plate k
  refine ⟨u, v, ⟨?_, ?_, ?_⟩⟩
  · intro q hq
    rw [eq, Iso.pos_az_eq, ← st, ← sz]
    exact d.slide hq u v
  · intro q hq
    rw [d.jac_slide hq, sz, eq, Iso.m_az, Iso.azMat_eq_rotM]
  · rw [eq]
    exact det_az z

end Backdrop.Good

section
omit [Request] [Design] [Forecast]
variable (φ : Map)

theorem mirror_ne {A : Type} [AddGroup A] {x : A} (hx : x ≠ 0) : mirror φ x ≠ 0 := by
  unfold mirror
  cases φ.star <;> simp [hx]

theorem mirror_fst {A B : Type} [Neg A] [Neg B] (x : A × B) :
    (mirror φ x).1 = mirror φ x.1 := by unfold mirror; cases φ.star <;> rfl

theorem mirror_snd {A B : Type} [Neg A] [Neg B] (x : A × B) :
    (mirror φ x).2 = mirror φ x.2 := by unfold mirror; cases φ.star <;> rfl

theorem slide_patch (u v : K) {q} (hq : q ∈ Glass.patch) :
    slide u v q ∈ Glass.patch :=
  ⟨by simpa [slide] using hq.1, by simpa [slide] using hq.2⟩
end

variable {c : j.a.Cell} {φ : Map} {u v : K}

theorem mirror_point [Wire] (φ : Map) (e : Code m K) :
    (mirror φ e).point = e.point := by
  unfold mirror
  cases φ.star
  · rfl
  · exact Wire.law.point_neg e

theorem mirror_single [Wire] (φ : Map) (e : Code m K) :
    (mirror φ e).Single ↔ e.Single := by
  unfold mirror
  cases φ.star
  · rfl
  · exact Wire.law.single_neg e

theorem Anchor.mirror (φ : Map) {e job} (w : Anchor j c job e) :
    Anchor j c job (mirror φ e) := by
  obtain ⟨ne, s, hs, d, y, t⟩ := w
  refine ⟨mirror_ne φ ne, s, hs, d, Aurora.mirror φ y, ?_⟩
  unfold Aurora.mirror
  cases φ.star
  · exact t
  · exact t.neg

theorem slide_intercept (r q u v) :
    j.a.intercept c r (slide u v q) = j.a.intercept c r q := by
  simp [Atlas.intercept, slide]

theorem tel_neg (y q) : j.a.tel c (-y) q = -j.a.tel c y q := by simp [Atlas.tel]

theorem receipt_neg [Wire] (e : Code m K) : receipt (-e) = -receipt e := by
  simp only [receipt, Wire.law.single_neg, Wire.law.point_neg, Wire.law.phrase_neg]
  split
  · simp
  · rfl

theorem onRail_neg [Wire] (l : Ticket m) : OnRail (-l) ↔ OnRail l := by
  simp [OnRail, Wire.law.single_neg, receipt_neg]

theorem echoG_neg [Wire] (l : Ticket m) : echoG (-l) = -echoG l := by
  simp [echoG, receipt_neg]
  abel

theorem mirror_onRail [Wire] (φ : Map) (l : Ticket m) : OnRail (mirror φ l) ↔ OnRail l := by
  unfold mirror
  cases φ.star
  · rfl
  · exact onRail_neg _

theorem bell_neg (y q) : j.a.bell c (-y) q = -j.a.bell c y q := by
  rw [Atlas.bell, Atlas.bell, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro r _
  have h (x y z : K) : ![-x, 0, -y, -z] = -![x, 0, y, z] := by simp
  simp only [Pi.neg_apply, Atlas.graver, Atlas.weight, neg_dotProduct, h,
    mul_neg, neg_smul, smul_neg, neg_add]

def posture (φ : Map) (e : Code m K) : KC :=
  if e.Single then 1 else bif φ.star then -1 else 1

theorem posture_sq (φ : Map) (e : Code m K) : posture φ e * posture φ e = 1 := by
  unfold posture
  cases φ.star <;> split <;> simp

namespace Backdrop.Good
variable [Size] [Socket]
variable {a : Backdrop j} (h : a.Good)
include h

theorem spin {e job} (w : Waltz j c φ u v) (he : Anchor j c job e) {q} (hq : q ∈ Glass.patch) :
    PixelSpin φ (posture φ e) (a.lens.pixel c e q)
      (a.lens.pixel c (mirror φ e) (slide u v q)) :=
  (h.optics.appears he).spin hq u v φ (w.jac hq) w.det

theorem strand_mirror (w : Waltz j c φ u v) (e) {q} (hq : q ∈ Glass.patch) :
    strand j c (mirror φ e) (slide u v q) = φ.iso.m *ᵥ mirror φ (strand j c e q) := by
  unfold strand pitch
  rw [mirror_fst, w.jac hq, h.bells.slide_bell, Matrix.transpose_mul, Matrix.mul_inv_rev,
    Matrix.inv_eq_right_inv φ.iso.orth, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul]
  unfold mirror
  cases φ.star
  · rfl
  · simp only [Bool.cond_true, bell_neg, Matrix.mulVec_neg, smul_neg]

private theorem port_eq (c : j.a.Cell) (q u v) :
    (j.a.lensAt c).port (slide u v q) 2 = (j.a.lensAt c).port q 2 ∧
    (j.a.lensAt c).port (slide u v q) 3 = (j.a.lensAt c).port q 3 := by
  have p := (h.optics.plate c).lit.slide_eq q u v
  simp only [plate] at p
  rw [p]
  simp [slide]

theorem stalls_slide (u v) {q} (hq : q ∈ j.a.Stalls c) :
    slide u v q ∈ j.a.Stalls c := by
  obtain ⟨e, f⟩ := h.port_eq c q u v
  exact ⟨slide_patch _ _ hq.1, ⟨by rw [f]; exact hq.2.ap, by rw [e]; exact hq.2.depth,
    by rw [e]; exact hq.2.floor⟩⟩

theorem level_slide (u v) {q} (hq : q ∈ j.a.Stalls c) :
    b.ann.level (j.a.screen c (slide u v q)) = b.ann.level (j.a.screen c q) := by
  let g := h.geo.aperture
  rw [Atlas.screen, Atlas.screen, g.level (g.shutter (h.stalls_slide u v hq).2),
    g.level (g.shutter hq.2)]
  exact (h.port_eq c q u v).1

private theorem seats_slide (u v) {q} (hq : q ∈ j.a.Seats c) :
    slide u v q ∈ j.a.Seats c :=
  ⟨h.stalls_slide _ _ hq.1, by simpa [slide] using hq.2⟩

theorem seats_mirror [Wire] (φ : Map) (u v) {e q} (hq : q ∈ seats j c e) :
    slide u v q ∈ seats j c (mirror φ e) := by
  rw [seats, mirror_point]
  simp only [mirror_single]
  rw [seats] at hq
  by_cases s : e.Single <;> simp only [s, ↓reduceIte] at hq ⊢
  · exact ⟨h.seats_slide _ _ hq.1, by rw [slide_intercept]; exact hq.2⟩
  · exact h.seats_slide _ _ hq

theorem entry_slide {s : Show j} {d e job y q} (t : s.Entry d c job e y)
    (p : j.Point c d q) (φ : Map) (u v) :
    ∃ d', s.Entry d' c job (mirror φ e) (mirror φ y) ∧ j.Point c d' (slide u v q) := by
  let d' := j.ring d.1 (d.2.1 + j.yaw d.1 d.2.2) (j.a.screen c (slide u v q))
  have p' : j.Point c d' (slide u v q) := ⟨h.stalls_slide _ _ p.stalls, rfl⟩
  have beat : j.beat d' = j.beat d := by simp [d', Jar.ring, Jar.beat]
  have l := h.geo.seating.seated p'
  have t' : s.Entry d' c job e y := by
    refine ⟨⟨l.lit, ⟨t.slot.works, t.slot.booked, l.shutter, l.window,
      by rw [beat]; exact t.slot.pulse⟩⟩, ⟨t.witness.visible, t.witness.budget, ?_⟩, t.wire⟩
    intro r hr
    have f := t.witness.hit hr
    refine ⟨f.job, f.allows, ?_⟩
    rw [Program.OnRay, l.intercept, slide_intercept, ← (h.geo.seating.seated p).intercept]
    exact f.onRay
  refine ⟨d', ?_, p'⟩
  unfold mirror
  cases φ.star
  · exact t'
  · exact t'.neg

end Backdrop.Good

/-! ## A vignette by descent

Use the gradient read off the pixel's inverse Jacobian. This gives
joint lifting and regularity in broad poses directly from those of
pixels.

Scale by mask for descent; it is one at all the desired points.
-/

open Weather Vignette

namespace Backdrop

section
omit [Request] [Design] [Forecast]

def black : Pixel KC := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def dimmer (t : KC) (p : Pixel KC) : Pixel KC where
  jac := t • p.jac
  ijac := t • p.ijac
  scale := t * p.scale
  iscale := t * p.iscale
  m := t • p.m
  u := t • p.u
  p := t • p.p
  v := t • p.v
  iq := t * p.iq
  h := t • p.h
  amp := t * p.amp
  iamp := t * p.iamp
  b := t * p.b
  factor := t * p.factor
  n1 := t * p.n1
  n2 := t * p.n2

private theorem black_eq {r} (hr : PixelEntry r) : r black = 0 := by cases hr <;> rfl

private theorem dimmer_eq {r} (hr : PixelEntry r) (t p) :
    r (dimmer t p) = t * r p := by cases hr <;> rfl

private theorem dimmer_one (p) : dimmer 1 p = p := by simp [dimmer]

def colors (p : Pixel KC) (x : KV 4) := (2 * K.pi)⁻¹ • ((p.ijac.map KC.re)ᵀ *ᵥ x)

private theorem lift_colors {A R : Type} [Reps A R] {U : Set A}
    {p : A → Pixel KC} {x : A → KV 4}
    (hp : Pixelwise p (fun g => LiftsOn g U)) (hx : LiftsOn x U) :
    LiftsOn (fun z => colors (p z) (x z)) U := by
  unfold colors
  refine (LiftsOn.const _).smul (LiftsOn.mulVec (.matrix fun i j => ?_) hx)
  exact (hp.ijac j i).re

private theorem arc_colors {p : K → Pixel KC} {x : K → KV 4}
    (hp : Pixelwise p Arc) (hx : Arc x) :
    Arc (fun z => colors (p z) (x z)) := by
  unfold colors
  apply (Arc.const _).smul
  intro i
  unfold Matrix.mulVec dotProduct
  exact Arc.sum fun j _ => (hp.ijac j i).re.mul (hx.apply j)

end

variable (a : Backdrop j)

def vista (X : KV 4) (e) :=
  j.patch X e black (fun c q => dimmer (a.f c q) (a.lens.pixel c e q))

def glint (X : KV 4) (e) :=
  j.patch X e 0 (fun c q => a.f c q • j.a.bell c e.1 q)

def vignette : Vignette j where
  view := a.vista
  grad X e := colors (a.vista X e) (a.glint X e)
  coin X e := j.patch X e 0 (fun c q => a.f c q * j.a.coin c e.point e.phrase)

namespace Good

variable [Size] [Socket] {a} (h : a.Good)
include h

abbrev grid (b : Book) := {e : Code b.page K | CartInt e}

/-- Lifting some formulas in the cell frame (with code parameter). -/
private theorem lift_grid {B R : Type} [Zero B] [Reps B R]
    {F : Code b.page K → j.a.Cell → KV 4 → B}
    (support : ∀ e c q, a.f c q = 0 → F e c q = 0)
    (deck : ∀ e, CartInt e → ∀ c, ∀ q ∈ Glass.patch, ∀ q' ∈ Glass.patch,
      j.a.screen c q = j.a.screen c q' → a.f c q = a.f c q' → F e c q = F e c q')
    (lift : LiftsOn (fun z => F z.1 z.2.1 z.2.2) (Domain j (grid b) id)) :
    LiftsOn (fun z : KV 4 × Code b.page K => j.patch z.1 z.2 0 (F z.2)) {z | CartInt z.2} := by
  have t := h.lift_patch (U := grid b) (F := F) LiftsOn.id (fun _ hx => hx)
    (fun _ _ _ _ _ pq n => support _ _ _ (h.zero_f pq n))
    (fun e he _ c q u => h.locator.patch_eq u (fun v pv eq =>
      deck e he c q u.patch v pv eq (h.deck u.patch pv eq).1))
    lift
  exact t.comp (LiftsOn.id.snd.pair LiftsOn.id.fst) fun _ hx => ⟨hx, trivial⟩

theorem lift_vista :
    Pixelwise (Function.uncurry a.vista) (fun g => LiftsOn g {z | CartInt z.2}) := by
  apply Pixelwise.of_entry
  intro r hr
  simp only [Function.uncurry, vista, Jar.Locator.patch_map, black_eq hr, dimmer_eq hr]
  apply h.lift_grid (F := fun e c q => a.f c q * r (a.lens.pixel c e q))
  · intro _ _ _ n; simp [n]
  · intro _ he _ _ pq _ pv eq n; rw [n, h.optics.deck he pq pv eq]
  · have z : LiftsOn id (Domain j (grid b) id) := LiftsOn.id
    exact (h.lift_f z.snd.fst z.snd.snd (fun _ hx => hx.2.2)).ofK.mul
      ((h.lift_pixel z.snd.fst z.snd.snd (fun _ hx => hx.2.2) z.fst (fun _ hx => hx.1)).entry hr)

private theorem bell_deck {c q w} (pq : q ∈ Glass.patch) (pw : w ∈ Glass.patch)
    (eq : j.a.screen c q = j.a.screen c w) (y) :
    j.a.bell c y q = j.a.bell c y w := by
  obtain ⟨_, _, rfl, _⟩ := h.geo.atlas.same_screen pq pw eq
  exact (h.bells.slide_bell ..).symm

theorem lift_glint : LiftsOn (Function.uncurry a.glint) {z | CartInt z.2} := by
  apply h.lift_grid (F := fun e c q => a.f c q • j.a.bell c e.1 q)
  · intro _ _ _ n; simp [n]
  · intro _ _ _ _ pq _ pv eq n; rw [n, h.bell_deck pq pv eq]
  · have z : LiftsOn id (Domain j (grid b) id) := LiftsOn.id
    exact (h.lift_f z.snd.fst z.snd.snd (fun _ hx => hx.2.2)).smul
      ((z.snd.fst.pair (z.fst.fst.pair z.snd.snd)).post h.bells.bell)

theorem lift_coin [Wire] : LiftsOn (Function.uncurry a.vignette.coin) {z | CartInt z.2} := by
  apply h.lift_grid (F := fun e c q => a.f c q * j.a.coin c e.point e.phrase)
  · intro _ _ _ n; simp [n]
  · intro _ _ _ _ _ _ _ _ n; rw [n]
  · have z : LiftsOn id (Domain j (grid b) id) := LiftsOn.id
    exact (h.lift_f z.snd.fst z.snd.snd (fun _ hx => hx.2.2)).mul
      ((z.snd.fst.pair ((Wire.law.lifts_point.comp z.fst (fun _ hx => hx.1)).pair
        (Wire.law.lifts_phrase.comp z.fst (fun _ hx => hx.1)))).post h.view.coin)

theorem lift_grad : LiftsOn (Function.uncurry a.vignette.grad) {z | CartInt z.2} := by
  have v := h.lift_vista
  have g := h.lift_glint
  unfold Function.uncurry at v g ⊢
  simp only [vignette]
  exact lift_colors v g

variable {e : Code b.page K} {job : Job b.page} {c : j.a.Cell} {q : KV 4}

theorem view_eq (u : Anchor j c job e) (hq : q ∈ j.a.Seats c) :
    a.vignette.view (j.a.screen c q) e = a.lens.pixel c e q := by
  change a.vista .. = _
  rw [vista, h.locator.patch_eq ⟨h.stamp u, hq.1.1, rfl⟩, h.mask.one hq]
  · simp [dimmer_one]
  · intro w hw eq
    rw [(h.deck hq.1.1 hw eq).1, h.optics.deck (h.lattice u) hq.1.1 hw eq]

theorem glint_eq (u : Anchor j c job e) (hq : q ∈ j.a.Seats c) :
    a.glint (j.a.screen c q) e = j.a.bell c e.1 q := by
  rw [glint, h.locator.patch_eq ⟨h.stamp u, hq.1.1, rfl⟩, h.mask.one hq, one_smul]
  intro w hw eq
  rw [(h.deck hq.1.1 hw eq).1, h.bell_deck hq.1.1 hw eq]

theorem coin_eq (u : Anchor j c job e) (hq : q ∈ j.a.Seats c) :
    a.vignette.coin (j.a.screen c q) e = j.a.coin c e.point e.phrase := by
  simp only [vignette]
  rw [h.locator.patch_eq ⟨h.stamp u, hq.1.1, rfl⟩, h.mask.one hq, one_mul]
  intro w hw eq
  rw [(h.deck hq.1.1 hw eq).1]

omit h [Request] [Design] [Forecast] [Size] [Socket] in
private theorem re_cm_inv (M : KMat 4 4) (hn : M.det ≠ 0) :
    ((Pane.cm M)⁻¹).map KC.re = M⁻¹ := by
  let c : KMat 4 4 →+* KM := (algebraMap K KC).mapMatrix
  have eq : (Pane.cm M)⁻¹ = Pane.cm (M⁻¹) := by
    change (c M)⁻¹ = c (M⁻¹)
    apply Matrix.inv_eq_right_inv
    rw [← map_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn), map_one]
  rw [eq]
  exact Matrix.ext fun i j => KC.ofK_re _

theorem ijac [Pane.Factory] (u : Anchor j c job e) (hq : q ∈ Glass.patch) :
    (a.lens.pixel c e q).ijac.map KC.re = ((plate j c).jac q)⁻¹ := by
  let l : Ticket b.page := (e, 0)
  let k := h.optics.plate c
  have x := h.appears u
  rw [x.pixel l rfl hq]
  change ((((plate j c).window (a.box.scene c l)).jac q)⁻¹).map _ = _
  rw [(Pane.Factory.ticket k (x.ready l rfl)).jac]
  exact re_cm_inv _ ((Pane.Factory.plate k).det hq)

private theorem colors_eq [Pane.Factory] (u : Anchor j c job e) (hq : q ∈ Glass.patch) :
    colors (a.lens.pixel c e q) (j.a.bell c e.1 q) = strand j c e q := by
  rw [colors, h.ijac u hq, Matrix.transpose_nonsing_inv]
  rfl

theorem grad_eq [Pane.Factory] (u : Anchor j c job e) (hq : q ∈ j.a.Seats c) :
    a.vignette.grad (j.a.screen c q) e = strand j c e q := by
  have t := h.view_eq u hq
  simp only [vignette] at t ⊢
  rw [t, h.glint_eq u hq, h.colors_eq u hq.1.1]

variable {s : Show j} {d : SeatPoint} {y : Slate b.page K}

theorem raw [Pane.Factory] (hs : s.Sound) (u : s.Entry d c job e y) (ne : e ≠ 0)
    (pq : j.Point c d q) :
    a.vignette.grad d.2.2 e = strand j c e q := by
  rw [← pq.screen]
  exact h.grad_eq (anchor hs u ne) (base (h.sits hs u ne pq))

omit h [Size] [Socket] in
theorem vue (a : Backdrop j) (hs : s.Sound) (u : s.Entry d c job e y) (ne : e ≠ 0) :
    a.vignette.lightbox.vue d.2.2 e :=
  ⟨ne, s, hs, d, c, job, y, u, rfl⟩

theorem focus [Pane.Factory] : a.vignette.Focus where
  grad _ hs _ _ _ _ _ _ u ne pq := h.raw hs u ne pq
  rotate φ hφ X e hv := by
    obtain ⟨ne, s, hs, d, c, job, y, t, rfl⟩ := hv
    obtain ⟨u, v, w⟩ := h.waltz c φ hφ
    obtain ⟨q, p⟩ := h.active_point t.toActive
    obtain ⟨d', t', p'⟩ := h.entry_slide t p φ u v
    have pEq := w.screen p.stalls.1
    rw [p'.screen, p.screen] at pEq
    rw [← pEq]
    have ne' := mirror_ne φ ne
    exact ⟨vue a hs t' ne',
      (h.raw hs t' ne' p').trans ((h.strand_mirror w e p.stalls.1).trans
        (by rw [h.raw hs t ne p]; rfl))⟩
  exposure := {
    lifts := h.lift_grad.mono fun _ hx => hx.2
    view := by rintro _ _ ⟨_, _, _, _, _, _, _, t, rfl⟩; exact t.lit
    box := by
      rintro p e hp ⟨ne, s, hs, d, c, job, y, t, ed⟩
      have u := anchor hs t ne
      constructor
      · intro r hr mr
        obtain ⟨d', q, v, V⟩ := h.dust_entry hs t hp ed.symm hr mr
        have pv := h.pixel_arc le_rfl u v
        have bv := h.bells.hol_bell c ((Arc.const e.1).pair v.arc) fun _ _ => trivial
        simp only [Function.uncurry] at bv
        exact (arc_colors pv bv).congr fun x hx => by
          simp only [lightbox]
          rw [h.colors_eq u (v.point hx).stalls.1]
          rw [← (V x hx).2, h.raw hs (V x hx).1 ne (v.point hx)]
      · obtain ⟨z, hz, f⟩ := (h.appears u).focus
        refine ⟨z, hz, fun p' hp' => ?_⟩
        obtain ⟨d', q, v, V⟩ := h.dust_entry hs t hp ed.symm (.const p') (fun _ _ => hp')
        obtain ⟨t', eq⟩ := V 0 zero_mem_delta
        have pq := v.point zero_mem_delta
        rw [← eq]
        refine ⟨vue a hs t' ne, ?_⟩
        change Focused _ _ (a.vignette.grad _ _) _
        rw [h.raw hs t' ne pq]
        exact f hs t' pq
  }

/-! ### Visible frames -/
variable {k : Stem j.a}

theorem read (hs : s.Sound) (u : s.Speaks d k) : Show.Read (j := j) k :=
  (h.fan.grammar hs).read u

theorem stem (hs : s.Sound) (u : s.Speaks d k) : Anchor j k.c k.job k.code :=
  anchor hs u.entry (h.read hs u).ne

theorem stands_stem (hs : s.Sound) (u : s.Speaks d k) (pq : j.Point k.c d q) :
    q ∈ j.a.rowSeats k.c k.r := h.stands hs u.active u.hit pq

theorem frame (hs : s.Sound) (u : s.Speaks d k) (pq : j.Point k.c d q) :
    a.vignette.view d.2.2 k.code = a.lens.pixel k.c k.code q := by
  rw [← pq.screen]
  exact h.view_eq (h.stem hs u) (h.stands_stem hs u pq).1

theorem faces_lattice {z} (hz : z ∈ faces j) : CartInt z.2 := by
  obtain ⟨_, hs, _, _, u, _, eq⟩ := hz
  rw [← eq]; exact h.lattice (h.stem hs u)

theorem price_view :
    Pixelwise (Function.uncurry a.vignette.view) (Raw.PriceOn (faces j) (-10^3*b.d)) := by
  apply Pixelwise.of_entry
  rintro r hr ⟨X, e⟩ ⟨s, hs, d, k, u, rfl, rfl⟩
  obtain ⟨q, p⟩ := h.active_point u.active
  change Price _ (r (a.vignette.view d.2.2 k.code))
  rw [h.frame hs u p]
  exact ((h.appears (h.stem hs u)).price.entry hr) _ p.stalls.1

theorem pose (hs : s.Sound) {w : Widths} (hw : w.Moderate b s.x)
    (le : b.blank ≤ w.time) {d q}
    (v : j.Track w s.x k.c d q) (u : s.Speaks (d 0) k) :
    Pixelwise (fun t => a.vignette.view (d t).2.2 k.code) Arc := by
  have g := h.stem hs u
  have x := h.pixel_arc ((dust_le _).trans le) g v
  have z := zero_mem_delta
  refine .of_entry fun r hr => (x.entry hr).congr fun t ht => ?_
  have seats := (h.geo.weather.tracking hw v).seats z ht (h.stands_stem hs u (v.point z)).1
  rw [← (v.point ht).screen, h.view_eq g seats]

theorem emitters [Pane.Factory] : a.vignette.Emitters where
  lift := h.lift_vista
  price := h.price_view
  rotate := by
    rintro φ hφ X e ⟨s, hs, d, k, t, rfl, rfl⟩ z
    obtain ⟨u, v, w⟩ := h.waltz k.c φ hφ
    obtain ⟨q, p⟩ := h.active_point t.active
    have g := h.stem hs t
    have seats := h.seats_slide u v (h.stands_stem hs t p).1
    rw [h.frame hs t p, ← p.screen, ← w.screen p.stalls.1, ← mirror,
      h.view_eq (g.mirror φ) seats]
    exact (h.spin w g p.stalls.1).emit z

/-! ### Paying the coin -/

theorem toll_price (early : j.a.ClearTone c y) : Price (-j.wide) (j.a.toll c y) := by
  have bd : Price (-b.i 21) (j.a.base⁻¹ • j.a.bell c y 0) := by
    have p := early.bell (q := 0) ⟨.zero, .zero⟩
    have p := (p.mono (show -b.i 21 ≤ 0.1*b.d by eprice [b.yr.pos])).add early.blade
    rwa [sub_add_cancel] at p
  have bd := h.tariff.base.price.smul bd
  rw [smul_smul, mul_inv_cancel₀ h.tariff.base.ne_zero, one_smul] at bd
  let g := j.a.lensAt c
  have lamp := (h.optics.plate c).lamp
  have pt : ExactPrice (b.d/5) j.a.lamp.τ := lamp.price
  have p := (bd.apply 0).add (((pt.pow 3).price.mul (bd.apply 1)).mono
    (by push_cast; linarith only [h.d_pos]))
  rw [← h.bells.toll, Touch.Chart.frequency, mul_assoc, mul_assoc] at p
  have pf : Low 0 (g.tc.frame 1 1) := by
    have d : |g.tc.frame 1 1 - 1| ≤ 1/100 := by
      simpa [g, plate] using (h.optics.plate c).lit.fair.frame 1 1
    have z := (ExactPrice.one (A := K)).low.div (Price.ofNat 2) (by norm_num)
    rw [sub_zero] at z
    apply z.of_abs_le
    rw [abs_of_pos (by norm_num : (0:K) < 1/2)]
    exact (by linarith only [(abs_le.mp d).1] : 1/2 ≤ g.tc.frame 1 1).trans (le_abs_self _)
  have pl := (h.tariff.unit_low.div (Price.ofNat 3) (by norm_num)).mul
    (pf.mul (pt.pow 13).low)
  have z := p.div pl
  rw [mul_div_cancel_right₀ _ pl.ne_zero] at z
  rw [h.width]
  have sm : 10^8*b.w < b.d := lamp.small
  apply z.mono
  eprice [b.yr.pos, sm]

theorem entry_toll (hs : s.Sound) (u : s.Entry d c job e y) :
    IntK (j.a.toll c y / b.mz) ∧ Price (-j.wide) (j.a.toll c y) := by
  have owned : y.Owned job := fun _ nr => (u.witness.hit nr).job
  have r := h.receipt u.slot.works
  exact ⟨(r.ticket owned).toll (fun r i => (u.witness.budget r i).int),
    h.toll_price (r.clear owned (((h.fan.grammar hs).price u).1.mono (by eprice [b.yr.pos])))⟩

theorem coinage [Wire] : a.vignette.Coinage where
  zero X := by
    simp only [vignette, Jar.patch]
    split
    · rename_i p
      exact (p.choose_spec.stamp.ne rfl).elim
    · rfl
  lift := h.lift_coin.mono fun z hw => hw.elim h.faces_lattice
    (fun eq => show CartInt z.2 from eq.symm ▸ CartInt.zero)
  speaks := by
    intro s hs d k u
    obtain ⟨q, pq⟩ := h.active_point u.active
    have r := h.read hs u
    rw [← pq.screen, h.coin_eq (h.stem hs u) (h.stands_stem hs u pq).1, r.point, r.phrase]
    refine ⟨rfl, ?_⟩
    have eq : j.a.toll k.c k.page = j.a.coin k.c k.r k.x := by
      unfold Atlas.toll Stem.page
      rw [Finset.sum_eq_single k.r]
      · simp [Ray.put, u.visible.eq]
      · intro r _ ne; simp [Ray.put, ne, Atlas.coin]
      · simp
    rw [← eq]; exact h.entry_toll hs u.entry

/-! ### Completing the vignette -/

theorem visible [Wire] : a.vignette.Visible where
  toCoinage := h.coinage
  entries := .of_entry fun _ hr =>
    ⟨(h.lift_vista.entry hr).mono (fun _ => h.faces_lattice),
     fun _ hx => (h.price_view.entry hr _ hx).mono (by rw [h.width]; eprice [b.yr.pos])⟩
  arc := by
    intro s hs d k v u
    obtain ⟨_, w⟩ := h.track_entry hs (day_moderate hs) v zero_mem_delta u.entry
    exact h.pose hs (day_moderate hs) (day_blank hs) w u

theorem valid [Wire] : a.box.Valid a.vignette where
  schedule := h.optics.schedule
  taper := h.optics.taper
  fee := by rw [box, h.optics.fee]; eprice [b.yr.pos]
  plate := h.optics.plate
  proper := by
    intro c job l u
    have t := h.appears u
    exact ⟨t.ready l rfl, t.speed l rfl,
      fun _ _ hv => (h.view_eq u (base hv)).trans (t.pixel l rfl (base hv).1.1)⟩
  seats := by intro s hs d c job e y q u ne pq; exact h.sits hs u ne pq
  visible := h.visible

/-! ## Window domains

All the faces themselves and their complements afford germs. For
perturbations of the face at a spacetime point (not yet read as
perturbations of a boosted coordinate), lift a track through it,
using a freely chosen pulse.
-/

theorem wide (u : Anchor j c job e) (hq : q ∈ seats j c e) : disc 0 q ⊆ seats j c e := by
  unfold seats at *
  split
  · rename_i t
    rw [ite_eq_left t] at hq
    exact fun _ hw => h.geo.layout.wide _ (h.ray u t) hq (mem_disc.mp hw)
  · rename_i t
    rw [ite_eq_right t] at hq
    exact fun _ hw => h.geo.layout.seats hq (mem_disc.mp hw)

theorem pocket {U} (hu : b.PocketWide U) (hq : q ∈ j.a.Stalls c)
    (hx : j.a.screen c q ∈ U) {w} (hw : w ∈ disc 0 q) : j.a.screen c w ∈ U :=
  let z := h.geo.layout.neighbors hq (mem_disc.mp hw)
  hu hq.2 z.1.2 hx z.2.2 z.2.1

theorem broad (u : Anchor j c job e) (hq : q ∈ seats j c e)
    {X} (hx : High (102*b.d) (X - j.a.screen c q)) : X ∈ face j e := by
  obtain ⟨s, hs, _⟩ := u.2
  have hd := h.d_pos
  let Y := j.a.screen c q
  let d := j.ring 0 (j.a.pulse c job) Y
  have p : j.Point c d q := ⟨(base hq).1, rfl⟩
  have beat : High 0 (j.beat d - j.a.pulse c job) := by
    have z : High 0 (j.a.pulse c job - j.a.pulse c job) := by rw [sub_self]; exact .zero
    simpa only [d, Jar.beat, Jar.ring, sub_add_cancel, h.geo.atlas.dial z]
  let f : K → SeatPoint := fun t => (d.1, d.2.1, Y + (t/b.δ) • (X-Y))
  have f₀ : f 0 = d := by
    simp only [f, zero_div, zero_smul, add_zero]; rfl
  have endpt : (f b.δ).2.2 = X := by simp [f, h.tariff.δ.ne_zero]
  have pose : s.ZoomPose s.day f := by
    apply (h.prelude.glitter hs).pose (h.geo.seating.seated p).lit
    · simp only [f, div_eq_mul_inv]
      exact (Arc.const _).pair ((Arc.const _).pair ((Arc.const _).add
        ((Arc.id.mul (.const _)).smul (.const _))))
    · intro t ht
      have r := (((show High 0 t from ht).price.div h.tariff.δ.low).smul hx.price).high
        (show 100*b.d < 0 - b.d + 102*b.d by linarith only [hd])
      apply mem_disc.mpr
      change High _ (d.1-d.1, d.2.1-d.2.1, Y+_-Y)
      rw [sub_self, sub_self, add_sub_cancel_left]
      exact High.pair .zero (.pair .zero r)
  rw [← f₀] at p beat
  have m := day_moderate hs
  obtain ⟨g, tr, hg⟩ := h.geo.weather.pose m pose zero_mem_delta p beat
  have tδ : b.δ ∈ delta := h.tariff.δ.price.high hd
  refine ⟨c, job, u, _, ?_, (tr.point tδ).screen.trans endpt⟩
  rw [← hg] at hq
  have t := h.geo.weather.tracking m tr
  by_cases he : e.Single
  · rw [seats, ite_eq_left he] at hq ⊢
    exact t.rowSeats _ (h.ray u he) zero_mem_delta tδ hq
  · rw [seats, ite_eq_right he] at hq ⊢
    exact t.seats zero_mem_delta tδ hq

theorem off_face (e) {X} (hx : X ∉ face j e) : NearZ X (face j e)ᶜ := by
  use 102*b.d
  rintro _ h1 ⟨_, _, u, q, hq, rfl⟩
  exact hx (h.broad u hq (by simpa only [neg_sub] using (mem_disc.mp h1).neg))

variable {l : Ticket b.page}

theorem set_up (u : Anchor j c job l.1) : (plate j c).Ready (a.box.scene c l) :=
  (h.appears u).ready l rfl

theorem ticket [Pane.Factory] (u : Anchor j c job l.1) :
    (plate j c).Ticket (a.box.scene c l) :=
  Pane.Factory.ticket (h.optics.plate c) (h.set_up u)

theorem good [Pane.Factory] (u : Anchor j c job l.1) : (a.box.window c l).Good :=
  (h.ticket u).good

theorem rail (u : Anchor j c job l.1) :
    let w := a.box.window c l
    w.secular = true → ∀ z ∈ w.S, ∀ r, w.rail z = some r → r.Good w.fee w.S z :=
  (h.set_up u).rail

theorem closed (u : Anchor j c job l.1) :
    (a.box.window c l).Closed (a.box.window c l).S :=
  fun hs z hz r hr _ hm =>
    let v := h.rail u hs z hz r hr
    v.maps (v.samples_subset hm)

theorem display [Wire] [Pane.Factory] : Display a.lens a.vignette :=
  ⟨h.locator, h.prelude, h.fan, h.optics, h.valid, h.focus, h.off_face,
    fun _ _ _ u _ hv => h.wide u hv, fun _ _ _ u => h.closed u⟩

omit h [Size] [Socket] in
theorem seats_row (t : e.Single) : seats j c e = j.a.rowSeats c e.point := by
  rw [seats, ite_eq_left t]

omit h [Size] [Socket] in
theorem window_row (t : l.1.Single) :
    (a.box.window c l).S = j.a.rowSeats c l.1.point :=
  seats_row t

omit h [Size] [Socket] in
theorem rail_eq :
    (a.box.window c l).rail q =
      if OnRail l then some (a.box.schedule.rail c l.1.point q) else none := rfl

omit h [Size] [Socket] in
theorem onRail {r} (t : (a.box.window c l).rail q = some r) :
    OnRail l ∧ r = a.box.schedule.rail c l.1.point q := by
  rw [rail_eq] at t
  split at t
  · exact ⟨‹_›, (Option.some.inj t).symm⟩
  · cases t

variable {U : Set (KV 4)}

theorem closed_on (u : Anchor j c job l.1) (hu : ∀ ⦃X Y⦄, b.Step X Y → X ∈ U → Y ∈ U) :
    let w := a.box.window c l
    w.Closed (w.S ∩ w.chart ⁻¹' U) := by
  intro w sec q hq r hr t ht
  refine ⟨h.closed u sec _ hq.1 _ hr ht, ?_⟩
  obtain ⟨⟨s, _⟩, rfl⟩ := onRail hr
  have hw := hq.1
  change q ∈ (a.box.window c l).S at hw
  rw [window_row s] at hw
  refine hu (h.span_errand (h.ray u s) hw (s := t) ?_).2.step hq.2
  rcases ht with h|h
  · left; rw [Set.uIcc_comm]; exact h.1
  · right; rw [Set.uIcc_comm]; exact h.1

theorem wide_on (u : Anchor j c job e) (hu : b.PocketWide U) (q)
    (hq : q ∈ seats j c e ∩ j.a.screen c ⁻¹' U) :
    disc 0 q ⊆ seats j c e ∩ j.a.screen c ⁻¹' U :=
  fun _ hx => ⟨h.wide u hq.1 hx, h.pocket hu (base hq.1).1 hq.2 hx⟩

theorem window_wide (u : Anchor j c job l.1) (hu : b.PocketWide U) :
    let w := a.box.window c l
    w.Wide (w.S ∩ w.chart ⁻¹' U) :=
  fun q hq _ hx => h.wide_on u hu q hq
    (mem_disc.mpr ((mem_disc.mp hx).mono (h.set_up u).rate))

/-! ## Quantitative fit -/

theorem gain : ∃ r > 0, ∀ c l, r ≤ (a.box.window c l).fee := by
  refine ⟨min (b.i 32) (petalFee b), lt_min (by eprice [b.yr.pos]) (by eprice [b.yr.pos]), ?_⟩
  intro c l
  change _ ≤ if l.1.Single ∧ ¬ OnRail l then a.lens.box.petal else b.i 32
  rw [h.optics.fee]
  split
  · exact min_le_right ..
  · exact min_le_left ..

theorem budget (u : Anchor j c job l.1) :
    let w := a.box.window c l
    w.speed ≤ priceTag b ∧ w.target + 100*b.d ≤ priceTag b := by
  intro w
  have t : w.speed - reach b ≤ b.i 22 := (abs_le.mp ((h.appears u).speed l rfl)).2
  have t' : reach b + b.i 22 ≤ priceTag b := by eprice [b.yr.pos]
  refine ⟨by linarith only [t, t'], ?_⟩
  have r : 0 ≤ w.rate := (h.set_up u).rate
  have s : (if w.secular then 2*w.rate else w.rate) + w.slack ≤ w.speed :=
    (h.set_up u).speed
  have t₁ : reach b + b.i 22 + 100*b.d ≤ priceTag b := by eprice [b.yr.pos]
  have t₂ : 2*(reach b + b.i 22) + 100*b.d ≤ priceTag b := by eprice [b.yr.pos]
  rw [Window.target]
  split
  · rw [ite_eq_left ‹_›] at s; linarith only [s, t, t₂, r]
  · rw [ite_eq_right ‹_›] at s; linarith only [s, t, t₁, r]

section
variable [Pane.Factory]

theorem bounds (u : Anchor j c job l.1) : (a.box.window c l).Bounds (priceTag b) :=
  (h.ticket u).bounds (h.budget u).1 (show 100*b.d ≤ priceTag b by eprice [b.yr.pos])

theorem fits (u : Anchor j c job l.1) {g} (hg : Trust b g) :
    (a.box.window c l).Fits b.lam g := by
  obtain ⟨r, hr, gg⟩ := hg
  have useAt (q) (hq : q ∈ seats j c l.1) :=
    gg (j.a.screen c q) ⟨_, (base hq).1.2, rfl⟩
  let w := a.box.window c l
  have bud : w.target + 2*r + 100*b.d ≤ priceTag b + 2*r := by
    rw [add_right_comm]
    exact add_le_add_left (h.budget u).2 _
  refine (h.ticket u).fits ?_ hr (fun q hq => (useAt q hq).1) (fun q hq => (useAt q hq).2.mono bud)
  change Price (-2*w.rate - w.fee) ((b.lam : KC) / ↑(((plate j c).unit^2)⁻¹ : K))
  have unit : Price (1.9*b.d) (plate j c).unit := (Pane.Factory.plate (h.optics.plate c)).unit
  rw [KC.ofK_inv, div_inv_eq_mul]
  refine (h.ready.lam.ofK.mul (unit.pow 2).ofK).mono ?_
  have f := h.good u
  have sm : 10^8*b.w < b.d := (h.optics.plate c).lamp.small
  push_cast
  linarith only [show 0 < w.fee from f.fee, show 0 ≤ w.rate from f.rate, h.d_pos, sm]

end

theorem window_pixel (u : Anchor j c job l.1) (hq : q ∈ Glass.patch) :
    (a.box.window c l).pixel q = a.lens.pixel c l.1 q :=
  ((h.appears u).pixel _ rfl hq).symm

omit h [Size] [Socket] in
theorem twin_set [Wire] {l' : Ticket b.page} (el : l'.1 = -l.1) :
    (a.box.window c l).S = (a.box.window c l').S := by
  change seats j c _ = seats j c _
  simp only [seats, el, Wire.law.single_neg, Wire.law.point_neg]

omit h [Size] [Socket] in
theorem neg (u : Anchor j c job e) : Anchor j c job (-e) :=
  u.mirror ⟨.ident, true⟩

theorem twin (u : Anchor j c job l.1) {l' : Ticket b.page} (el : l'.1 = -l.1)
    (hq : q ∈ Glass.patch) :
    ∃ z : KC, (a.box.window c l).v q = z • star ((a.box.window c l').v q) := by
  have u' : Anchor j c job l'.1 := el.symm ▸ neg u
  let φ : Map := ⟨.ident, true⟩
  have sl : slide 0 0 q = q := by
    funext i
    fin_cases i <;> simp [slide]
  have t := (h.appears u').spin hq 0 0 φ (by rw [sl]; exact (one_mul _).symm) (Matrix.det_one)
  rw [sl, show (bif φ.star then -l'.1 else l'.1) = l.1 by simp [φ, el]] at t
  use posture φ l'.1
  change ((a.box.window c l).pixel q).v =
    posture φ l'.1 • star ((a.box.window c l').pixel q).v
  rw [h.window_pixel u hq, h.window_pixel u' hq, t.v]
  have eq (x : Fin 4 → KC) : φ.scalar ∘ x = star x := by
    funext i
    rw [Function.comp_apply, φ.scalar_apply]
    rfl
  rw [eq]
  rfl

end Good
end Backdrop

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora
