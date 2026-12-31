module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldBasic
public import OAI.Analysis.AsymptoticField.Integral
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import OAI.Analysis.AsymptoticField.Param
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Sweeping fields (including convolutions and definite integrals)

The common pattern is integration over a fixed interval after a
possibly weighted coordinate change. We need joint near-internality,
but the parameter need not be differentiable or have a frequency cap.
We integrate pointwise: *not* a Bochner integral in the field space!
Uniform boundedness and tile structure yield regularity plus
differentiation under the integral via `regularOn_intervalIntegral_cjet`.

Also the primitive along a bounded coordinate, via segment sweeps.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.TrigonometricField

open Analysis.AsymptoticField Set
open scoped FastPack

variable [Scale] {X Y : Type} {X₀ Y₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

/-- Data for an integral operator between two fields' spaces. -/
structure Sweep (a : Tile X) (b : Tile Y) (l r : 𝓡) where
  pos : Y → 𝓡 → X
  weight : Y → 𝓡 → 𝓒
  mem : ∀ y ∈ b.dom, ∀ t ∈ uIcc l r, pos y t ∈ a.dom
  le_one : ∀ y ∈ b.dom, ∀ t ∈ uIcc l r, ‖weight y t‖ ≤ 1
  ni_pos : NearlyInternalOn (Function.uncurry pos) (b.dom ×ˢ uIcc l r)
  ni_weight : NearlyInternalOn (Function.uncurry weight) (b.dom ×ˢ uIcc l r)
  fits : ∀ t ∈ uIcc l r, ∀ f : TrigonometricField a, b.Fits (fun y => weight y t * f (pos y t))

variable {a : Tile X} {b : Tile Y} {l r : 𝓡}

namespace Sweep

variable (s : Sweep a b l r) (f : TrigonometricField a) {t : 𝓡} {y : Y} {A : ℝ}

/-- Integrand as a field. -/
@[no_expose] def atom (t : 𝓡) : TrigonometricField b :=
  build b (fun y => s.weight y t * f (s.pos y t))

theorem atom_apply (ht : t ∈ uIcc l r) (hy : y ∈ b.dom) :
    s.atom f t y = s.weight y t * f (s.pos y t) :=
  build_apply (s.fits t ht f) hy

private theorem ni_raw :
    NearlyInternalOn (fun p => s.weight p.1 p.2 * f (s.pos p.1 p.2)) (b.dom ×ˢ uIcc l r) := by
  let := a.model
  exact s.ni_weight.mul (f.reg.ni.comp s.ni_pos (fun _ h => s.mem _ h.1 _ h.2))

theorem ni (hy : y ∈ b.dom) :
    NearlyInternalOn (fun t => s.weight y t * f (s.pos y t)) (uIcc l r) :=
  (s.ni_raw f).comp ((NearlyInternalOn.const y).prod .id) (fun _ h => ⟨hy, h⟩)

private theorem ni_atom :
    NearlyInternalOn (fun p => s.atom f p.2 p.1) (b.dom ×ˢ uIcc l r) :=
  (s.ni_raw f).congr fun _ h => s.atom_apply f h.2 h.1

private theorem raw_bound (ht : t ∈ uIcc l r) (hy : y ∈ b.dom) :
    ‖s.weight y t * f (s.pos y t)‖ ≤ ‖f (s.pos y t)‖ :=
  (norm_mul ..).trans_le (mul_le_of_le_one_left (norm_nonneg _) (s.le_one _ hy _ ht))

private theorem jet_atom (t) (ht : t ∈ uIcc l r) (y) (hy : y ∈ b.dom) :
    JetBound b.cap (s.atom f t) y ‖f‖ :=
  ((s.atom f t).jet hy).mono (norm_le fun _ hz => by
    rw [s.atom_apply f ht hz]
    exact (s.raw_bound f ht hz).trans (f.norm_apply_le _))

private def mix : TrigonometricField b where
  toFun y := intervalIntegral l r (fun t => s.atom f t y)
  valid := by
    let := b.model
    let := b.finite
    obtain ⟨hr, hj, _⟩ := regularOn_intervalIntegral_cjet (s.ni_atom f) (fun _ _ => (s.atom ..).reg)
      b.cap_mem b.thick (s.jet_atom f)
    exact ⟨hr, _, hj⟩
  clipped y := by simp

private theorem mix_apply (hy : y ∈ b.dom) :
    s.mix f y = intervalIntegral l r (fun t => s.weight y t * f (s.pos y t)) :=
  intervalIntegral_congr (fun _ ht => s.atom_apply f ht hy)

private theorem mix_bound (hy : y ∈ b.dom) (h : ∀ t ∈ uIcc l r, ‖f (s.pos y t)‖ ≤ A) :
    ‖s.mix f y‖ ≤ ‖r - l‖ * A := by
  rw [s.mix_apply f hy]
  exact norm_intervalIntegral_le (s.ni f hy) (fun _ ht => (s.raw_bound f ht hy).trans (h _ ht))

private theorem mix_norm : ‖s.mix f‖ ≤ ‖r - l‖ * ‖f‖ :=
  norm_le fun _ hy => s.mix_bound f hy (fun _ _ => f.norm_apply_le _)

/-- Weighted pullback integrated over the sweep interval. -/
@[no_expose] def run : TrigonometricField a →L[𝓒] TrigonometricField b :=
  LinearMap.mkContinuous
    { toFun := s.mix
      map_add' := fun f g => ext fun _ hy => by
        simp only [add_apply, s.mix_apply _ hy, mul_add]
        exact intervalIntegral_add (s.ni f hy) (s.ni g hy)
      map_smul' := fun z f => ext fun _ hy => by
        simp only [RingHom.id_apply, smul_apply, s.mix_apply _ hy, mul_smul_comm]
        exact intervalIntegral_const_mul (s.ni f hy) z }
    _ s.mix_norm

theorem run_apply (hy : y ∈ b.dom) :
    s.run f y = intervalIntegral l r (fun t => s.weight y t * f (s.pos y t)) :=
  s.mix_apply f hy

theorem bound (hy : y ∈ b.dom) (h : ∀ t ∈ uIcc l r, ‖f (s.pos y t)‖ ≤ A) :
    ‖s.run f y‖ ≤ ‖r - l‖ * A :=
  s.mix_bound f hy h

theorem norm_run_le : ‖s.run f‖ ≤ ‖r - l‖ * ‖f‖ := s.mix_norm f

theorem pds_run (vs) (hy : y ∈ b.dom) :
    pds vs (s.run f) y = intervalIntegral l r (fun t => pds vs (s.atom f t) y) := by
  let := b.model
  let := b.finite
  simp only [pds_apply _ _ hy]
  exact (regularOn_intervalIntegral_cjet (s.ni_atom f) (fun _ _ => (s.atom ..).reg)
    b.cap_mem b.thick (s.jet_atom f)).2.2 y hy vs

theorem norm_pds_run_le (vs) (hy : y ∈ b.dom)
    (h : ∀ t ∈ uIcc l r, ‖pds vs (s.atom f t) y‖ ≤ A) :
    ‖pds vs (s.run f) y‖ ≤ ‖r - l‖ * A := by
  let := b.model
  rw [s.pds_run f vs hy]
  refine norm_intervalIntegral_le ?_ h
  simp only [pds_apply _ _ hy]
  have joint := (s.ni_atom f).cds_cjet (fun _ _ => (s.atom ..).reg) b.isOpen b.cap_mem b.thick
    (s.jet_atom f) vs
  exact (joint.comp ((NearlyInternalOn.const y).prod .id) (S := uIcc l r) (fun _ ht => ⟨hy, ht⟩) :)

theorem pd_run_comm (v w)
    (h : ∀ t ∈ uIcc l r, pd v (s.atom f t) = s.atom (pd w f) t) :
    pd v (s.run f) = s.run (pd w f) := by
  ext y hy
  exact (s.pds_run f [v] hy).trans (intervalIntegral_congr (fun _ ht => congrArg (· y) (h _ ht)))

theorem run_star_of (s' : Sweep a b l r) (hp : s.pos = s'.pos)
    (h : ∀ y ∈ b.dom, ∀ t ∈ uIcc l r, star (s.weight y t) = s'.weight y t) :
    s'.run (star f) = star (s.run f) := by
  ext y hy
  rw [star_apply, s'.run_apply _ hy, s.run_apply f hy]
  refine Eq.trans ?_ (intervalIntegral_clm (s.ni f hy) (starL' 𝓡).toContinuousLinearMap)
  exact intervalIntegral_congr (fun t ht => by
    change _ = star (_ * _)
    rw [star_apply, star_mul', hp, h _ hy _ ht])

theorem run_star (h : ∀ y ∈ b.dom, ∀ t ∈ uIcc l r, star (s.weight y t) = s.weight y t) :
    s.run (star f) = star (s.run f) :=
  s.run_star_of f s rfl h

variable (φ : Y → 𝓡 → X)
  (hm : ∀ t ∈ uIcc l r, b.Maps a (fun y => φ y t))
  (hn : NearlyInternalOn (Function.uncurry φ) (b.dom ×ˢ uIcc l r))

/-- Unweighted pullback sweep. -/
def pull : Sweep a b l r where
  pos := φ
  weight _ _ := 1
  mem _ hy _ ht := (hm _ ht).mapsTo hy
  le_one _ _ _ _ := norm_one.le
  ni_pos := hn
  ni_weight := .const 1
  fits _ ht f := by simpa using f.fits.comp (hm _ ht)

theorem atom_pull (ht : t ∈ uIcc l r) :
    (pull φ hm hn).atom f t = TrigonometricField.pull (hm _ ht) f :=
  ext fun _ hy => by rw [atom_apply _ f ht hy, pull_apply _ f hy]; exact one_mul _

theorem run_pull (hy : y ∈ b.dom) :
    (pull φ hm hn).run f y = intervalIntegral l r (fun t => f (φ y t)) := by
  simpa only [pull, one_mul] using (pull φ hm hn).run_apply f hy

end Sweep

/-! ## Translation sweeps -/

/-- Integrate from zero to `hi`, translating by `shift`, with
a weight of norm at most one. -/
structure Convolution (a : Tile X) where
  hi : 𝓡
  shift : 𝓡 → X
  weight : 𝓡 → 𝓒
  mem {t} : t ∈ uIcc 0 hi → ∀ ⦃x⦄, x ∈ a.dom → x + shift t ∈ a.dom
  ni_shift : NearlyInternalOn shift (uIcc 0 hi)
  ni_weight : NearlyInternalOn weight (uIcc 0 hi)
  le_on : ∀ t ∈ uIcc 0 hi, ‖weight t‖ ≤ 1

namespace Convolution
variable (c : Convolution a)

theorem maps {t} (ht : t ∈ uIcc 0 c.hi) : a.Maps a (fun x => x + c.shift t) :=
  .affine (.id ..) _ (c.mem ht) (fun _ => id)

def sweep : Sweep a a 0 c.hi where
  pos x t := x + c.shift t
  weight _ t := c.weight t
  mem _ hx _ ht := c.mem ht hx
  le_one _ _ := c.le_on
  ni_pos := by
    let := a.model
    exact NearlyInternalOn.id.fst.add (c.ni_shift.comp NearlyInternalOn.id.snd (fun _ h => h.2))
  ni_weight := c.ni_weight.comp NearlyInternalOn.id.snd (fun _ h => h.2)
  fits _ ht f := (f.fits.comp (c.maps ht)).smul (c.weight _)

def run : TrigonometricField a →L[𝓒] TrigonometricField a := c.sweep.run

theorem run_apply (f) {x} (hx : x ∈ a.dom) :
    c.run f x = intervalIntegral 0 c.hi (fun t => c.weight t * f (x + c.shift t)) :=
  c.sweep.run_apply f hx

theorem bound (f : TrigonometricField a) {x} (hx : x ∈ a.dom) {A}
    (h : ∀ t ∈ uIcc 0 c.hi, ‖f (x + c.shift t)‖ ≤ A) : ‖c.run f x‖ ≤ ‖c.hi‖ * A := by
  simpa only [run, sub_zero] using c.sweep.bound f hx h

theorem norm_run_le (f) : ‖c.run f‖ ≤ ‖c.hi‖ * ‖f‖ := by
  simpa only [run, sub_zero] using c.sweep.norm_run_le f

theorem pd_run (v f) : pd v (c.run f) = c.run (pd v f) := by
  refine c.sweep.pd_run_comm f v v (fun t ht => ?_)
  have ha (g) : c.sweep.atom g t = c.weight t • pull (c.maps ht) g := by
    ext x hx
    rw [c.sweep.atom_apply g ht hx, smul_apply, pull_apply _ g hx]
    rfl
  rw [ha, ha, map_smul, pd_pull _ _ _ v (fun _ _ => by simp [dirDerivWithin])]

theorem run_star (f) (hw : ∀ t ∈ uIcc 0 c.hi, star (c.weight t) = c.weight t) :
    c.run (star f) = star (c.run f) :=
  c.sweep.run_star f (fun _ _ => hw)

end Convolution

/-! ## Integrating in the last variable -/

variable {c : Tile 𝓡} (hz : uIcc l r ⊆ c.dom)

private def stripeSweep : Sweep (a.prod c) a l r :=
  Sweep.pull (fun x t => (x, t)) (fun _ ht => .prodMk .id (.const (hz ht))) NearlyInternalOn.id

/-- Definite integral along a stripe in the tile. -/
@[no_expose] def stripe : TrigonometricField (a.prod c) →L[𝓒] TrigonometricField a :=
  (stripeSweep hz).run

theorem stripe_apply (f : TrigonometricField (a.prod c)) {x} (hx : x ∈ a.dom) :
    stripe hz f x = intervalIntegral l r (fun t => f (x, t)) := by
  erw [stripe, stripeSweep, Sweep.run_pull _ _ _ _ hx]

theorem norm_stripe_le (f : TrigonometricField (a.prod c)) :
    ‖stripe hz f‖ ≤ ‖r - l‖ * ‖f‖ :=
  (stripeSweep hz).norm_run_le f

theorem stripe_star (f : TrigonometricField (a.prod c)) : stripe hz (star f) = star (stripe hz f) :=
  (stripeSweep hz).run_star f (fun _ _ _ _ => star_one _)

theorem pd_stripe (v) (f : TrigonometricField (a.prod c)) :
    pd v (stripe hz f) = stripe hz (pd (v, 0) f) := by
  refine (stripeSweep hz).pd_run_comm f v _ (fun t ht => ?_)
  have e (g : TrigonometricField (a.prod c)) : (stripeSweep hz).atom g t = slice t g := by
    ext x hx
    rw [Sweep.atom_apply _ g ht hx, slice_apply g (hz ht) hx]
    exact one_mul _
  rw [e, e, pd_slice]

theorem stripe_pd (f : TrigonometricField (a.prod c)) :
    stripe hz (pd (0, 1) f) = slice r f - slice l f := by
  let := (a.prod c).model
  ext x hx
  rw [stripe_apply _ _ hx, sub_apply, slice_apply f (hz right_mem_uIcc) hx,
    slice_apply f (hz left_mem_uIcc) hx]
  exact intervalIntegral_eq_sub
    (f.reg.ni.comp ((NearlyInternalOn.const x).prod .id) (fun _ h => ⟨hx, hz h⟩))
    (fun t h => (f.along ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t))
      ⟨hx, hz h⟩).hasDerivWithinAt)

/-- To compare fields on a product, compare at each slice. -/
theorem ext_slice {f g : TrigonometricField (a.prod b)}
    (h : ∀ y ∈ b.dom, slice y f = slice y g) : f = g :=
  ext fun (x, y) k => by rw [← slice_apply _ k.2 k.1, ← slice_apply g k.2 k.1, h y k.2]

theorem slice_mul (y) (f g : TrigonometricField (a.prod b)) :
    slice y (f * g) = slice y f * slice y g :=
  pull_mul _ _ _

end HarmonicTransfer.TrigonometricField

/-! ## Primitives and product axes -/

namespace HarmonicTransfer

open Analysis.AsymptoticField Set Filter Topology
open scoped FastPack

variable [Scale] {X : Type} {X₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X] {a : Tile X}

/-- A coordinate on a tile that can be varied freely in a bounded interval.
`cap` requires contractions along this coordinate to preserve the set of cap directions. -/
structure Axis (a : Tile X) where
  coord : X →L[𝓡] 𝓡
  dir : X
  span : Set 𝓡
  coord_dir : coord dir = 1
  ordConnected : span.OrdConnected
  bounded : ∃ R, ∀ t ∈ span, ‖t‖ ≤ R
  coord_mem : ∀ ⦃x⦄, x ∈ a.dom → coord x ∈ span
  dom : ∀ ⦃x⦄, x ∈ a.dom → ∀ ⦃t⦄, t ∈ span → x + (t - coord x) • dir ∈ a.dom
  cap : ∀ ⦃v⦄, v ∈ a.cap → ∀ ⦃t⦄, ‖t‖ ≤ 1 → v + (t * coord v - coord v) • dir ∈ a.cap

namespace Axis

attribute [simp] coord_dir

variable (r : Axis a)

def set (x : X) (t : 𝓡) : X :=
  x + (t - r.coord x) • r.dir

@[simp] theorem coord_set (x t) : r.coord (r.set x t) = t := by simp [set]
@[simp] theorem set_coord (x) : r.set x (r.coord x) = x := by simp [set]
@[simp] theorem set_set (x s t) : r.set (r.set x s) t = r.set x t := by
  rw [set, coord_set, set, set, add_assoc, ← add_smul]
  congr 2
  abel

theorem set_mem {x t} (hx : x ∈ a.dom) (ht : t ∈ r.span) : r.set x t ∈ a.dom :=
  r.dom hx ht

theorem nonempty : r.span.Nonempty := by
  obtain ⟨x, hx⟩ := a.nonempty
  exact ⟨_, r.coord_mem hx⟩

theorem isOpen : IsOpen r.span := by
  rw [isOpen_iff_mem_nhds]
  intro t ht
  obtain ⟨x, hx⟩ := a.nonempty
  have h : Continuous (r.set x) := by unfold set; fun_prop
  filter_upwards [(h.tendsto t) (a.isOpen.mem_nhds (r.set_mem hx ht))] with u hu
  simpa using r.coord_mem hu

@[simps]
def base (d : Tile 𝓡) (ho : d.dom.OrdConnected) (hb : ∃ R, ∀ t ∈ d.dom, ‖t‖ ≤ R)
    (hc : ∀ v ∈ d.cap, ∀ t, ‖t‖ ≤ 1 → t * v ∈ d.cap) : Axis d where
  coord := .id _ _
  dir := 1
  span := d.dom
  coord_dir := rfl
  ordConnected := ho
  bounded := hb
  coord_mem _ h := h
  dom _ _ _ h := by simpa using h
  cap _ hv _ ht := by simpa using hc _ hv _ ht

section
variable {Y : Type} {Y₀ : ℕ → Type}
  [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

@[simps]
def left (b : Tile Y) : Axis (a.prod b) where
  coord := r.coord.comp (.fst _ _ _)
  dir := (r.dir, 0)
  span := r.span
  coord_dir := r.coord_dir
  ordConnected := r.ordConnected
  bounded := r.bounded
  coord_mem _ hx := r.coord_mem hx.1
  dom _ hx _ ht := ⟨r.dom hx.1 ht, by simpa using hx.2⟩
  cap _ hv _ ht := ⟨r.cap hv.1 ht, by simpa using hv.2⟩

@[simps]
def right (b : Tile Y) : Axis (b.prod a) where
  coord := r.coord.comp (.snd _ _ _)
  dir := (0, r.dir)
  span := r.span
  coord_dir := r.coord_dir
  ordConnected := r.ordConnected
  bounded := r.bounded
  coord_mem _ hx := r.coord_mem hx.2
  dom _ hx _ ht := ⟨by simpa using hx.1, r.dom hx.2 ht⟩
  cap _ hv _ ht := ⟨by simpa using hv.1, r.cap hv.2 ht⟩

@[simp] theorem base_set (d : Tile 𝓡) (ho hb hc x t) : (base d ho hb hc).set x t = t := by
  simp [set]

@[simp] theorem left_set (b : Tile Y) (x t) :
    (r.left b).set x t = (r.set x.1 t, x.2) := by
  ext <;> simp [set]

@[simp] theorem right_set (b : Tile Y) (x t) :
    (r.right b).set x t = (x.1, r.set x.2 t) := by
  ext <;> simp [set]

end

open TrigonometricField

variable {s t : 𝓡}

/-- Affine maps interpolate a frozen slice and identity. -/
def slide (s t : 𝓡) (x : X) : X :=
  r.set x (s + t * (r.coord x - s))

def slideD (t : 𝓡) : X →L[𝓡] X :=
  ContinuousLinearMap.id _ _ + (t • r.coord - r.coord).smulRight r.dir

theorem slide_eq (s t : 𝓡) :
    r.slide s t = fun x => r.slideD t x + (s - t * s) • r.dir := by
  funext x
  change x + _ = x + (t * r.coord x - r.coord x) • r.dir + _
  rw [add_assoc, ← add_smul]
  congr 2
  ring

theorem maps_slide (hs : s ∈ r.span) (ht : t ∈ uIcc 0 1) :
    a.Maps a (r.slide s t) := by
  have hi : t ∈ Icc 0 1 := by simpa using ht
  have hm : MapsTo (r.slide s t) a.dom a.dom := fun _ hx =>
    r.set_mem hx (r.ordConnected.convex.add_smul_sub_mem hs (r.coord_mem hx) hi)
  rw [slide_eq] at hm ⊢
  exact .affine _ _ hm (fun _ hv => r.cap hv ((norm_mono hi.1 hi.2).trans norm_one.le))

theorem slide_zero (s) : r.slide s 0 = fun x => r.set x s := by
  funext; simp [slide]

theorem maps_set (hs : s ∈ r.span) : a.Maps a (fun x => r.set x s) := by
  rw [← slide_zero]
  exact r.maps_slide hs left_mem_uIcc

theorem fits_coord : a.Fits (fun x => (r.coord x : 𝓒)) := by
  let := a.model
  let := a.finite
  obtain ⟨R, hR⟩ := r.bounded
  refine ⟨(RegularOn.id.clm r.coord).ofReal, R, fun x hx => ?_⟩
  have hm : MapsTo r.coord a.cap {u | ‖u‖ ≤ R} := by
    intro v hv
    have hxv := a.step hx hv (t := 1) (by simp)
    rw [one_smul] at hxv
    simpa using um_sub (hR _ (r.coord_mem hxv)) (hR _ (r.coord_mem hx))
  exact (((PositiveOrderJetBound.id a.zero_mem_cap (subset_refl _)).clm r.coord hm).cjet
    (hR _ (r.coord_mem hx))).ofReal

def field : TrigonometricField a := of _ r.fits_coord

theorem field_apply {x} (hx : x ∈ a.dom) : r.field x = r.coord x := of_apply _ _ hx

theorem ni_set (f : TrigonometricField a) {x} (hx : x ∈ a.dom) :
    NearlyInternalOn (fun t => f (r.set x t)) r.span := by
  let := a.model
  exact f.reg.ni.comp (.add (.const x) (.smul (.sub .id (.const _)) (.const _)))
    (fun _ ht => r.set_mem hx ht)

theorem hasDerivAt_set (f : TrigonometricField a) {x} (hx : x ∈ a.dom) (ht : t ∈ r.span) :
    HasDerivAt (fun s => f (r.set x s)) (pd r.dir f (r.set x t)) t := by
  have hd : HasDerivAt (r.set x) r.dir t := by
    have h := (((hasDerivAt_id' t).sub_const (r.coord x)).smul_const r.dir).const_add x
    rw [one_smul] at h
    exact h
  exact f.along hd (r.set_mem hx ht)

/-! ## The segment average -/

theorem reg_slide_pos (s) :
    RegularOn (fun p => r.slide s p.2 p.1) (a.dom ×ˢ uIcc 0 1) := by
  let := a.model
  let := a.finite
  unfold slide set
  fun_prop

theorem reg_slide (hs : s ∈ r.span) (g : TrigonometricField a) :
    RegularOn (fun p => g (r.slide s p.2 p.1)) (a.dom ×ˢ uIcc 0 1) := by
  let := a.model
  exact g.reg.comp (r.reg_slide_pos s) (fun _ h => (r.maps_slide hs h.2).mapsTo h.1)

theorem dirDerivWithin_slide (s t v x) : dirDerivWithin univ v (r.slide s t) x = r.slideD t v := by
  rw [slide_eq, dirDerivWithin, fderivWithin_univ, ((r.slideD t).hasFDerivAt.add_const _).fderiv]

/-- Sweep from the slice at `s` to the current coordinate. Its `run` is
a smooth version of the primitive divided by the segment length. -/
def segment (hs : s ∈ r.span) : Sweep a a 0 1 :=
  Sweep.pull (fun x t => r.slide s t x) (fun _ => r.maps_slide hs) (by
    let := a.model
    exact (r.reg_slide_pos s).ni)

theorem average_apply (hs : s ∈ r.span) (f) {x} (hx : x ∈ a.dom) :
    (r.segment hs).run f x = intervalIntegral 0 1 (fun t => f (r.slide s t x)) := by
  rw [segment, Sweep.run_pull _ _ _ _ hx]

theorem pd_average_perp (hs : s ∈ r.span) (f : TrigonometricField a) {v} (hv : r.coord v = 0) :
    pd v ((r.segment hs).run f) = (r.segment hs).run (pd v f) := by
  apply Sweep.pd_run_comm
  intro t ht
  simp only [segment, Sweep.atom_pull _ _ _ _ ht]
  exact pd_pull _ _ _ _ (fun _ _ => by simp [dirDerivWithin_slide, slideD, hv])

/-! ## The primitive -/

theorem ni_raw (hs : s ∈ r.span) (f : TrigonometricField a) {x} (hx : x ∈ a.dom) :
    NearlyInternalOn (fun t => f (r.set x t)) (uIcc s (r.coord x)) :=
  (r.ni_set f hx).mono (r.ordConnected.uIcc_subset hs (r.coord_mem hx))

open Classical in
/-- Primitive from a fixed slice. Constructed as length times average,
so we only have to integrate fields over *fixed* limits. -/
@[no_expose] def prim (s : 𝓡) : TrigonometricField a →L[𝓒] TrigonometricField a :=
  if hs : s ∈ r.span then (r.field - TrigonometricField.const s) • (r.segment hs).run else 0

theorem prim_length (hs : s ∈ r.span) (f) {x} (hx : x ∈ a.dom) :
    r.prim s f x = (r.coord x - s) • (r.segment hs).run f x := by
  rw [prim, dite_eq_left hs, _root_.smul_apply, smul_eq_mul, TrigonometricField.mul_apply,
    TrigonometricField.sub_apply, r.field_apply hx, const_apply, ← map_sub, Algebra.smul_def]

theorem prim_apply (hs : s ∈ r.span) (f : TrigonometricField a) {x} (hx : x ∈ a.dom) :
    r.prim s f x = intervalIntegral s (r.coord x) (fun t => f (r.set x t)) := by
  rw [intervalIntegral_unit (r.ni_raw hs f hx), r.prim_length hs f hx, r.average_apply hs f hx]
  rfl

theorem norm_prim_le (hs : s ∈ r.span) (f : TrigonometricField a) {R : ℝ}
    (hR : ∀ t ∈ r.span, ‖t - s‖ ≤ R) : ‖r.prim s f‖ ≤ R * ‖f‖ := by
  refine norm_le fun x hx => ?_
  rw [r.prim_apply hs f hx]
  exact (norm_intervalIntegral_le (r.ni_raw hs f hx) (fun _ _ => f.norm_apply_le _)).trans
    (mul_le_mul_of_nonneg_right (hR _ (r.coord_mem hx)) (norm_nonneg _))

theorem pd_prim (hs : s ∈ r.span) (f : TrigonometricField a) : pd r.dir (r.prim s f) = f := by
  ext x hx
  have ht := r.coord_mem hx
  have h := r.hasDerivAt_set (r.prim s f) hx ht
  have h' := (hasDerivWithinAt_intervalIntegral r.ordConnected (r.ni_set f hx) hs ht).hasDerivAt
    (r.isOpen.mem_nhds ht)
  have he : (fun t => r.prim s f (r.set x t)) =ᶠ[𝓝 (r.coord x)]
      fun t => intervalIntegral s t (fun u => f (r.set x u)) := by
    filter_upwards [r.isOpen.mem_nhds ht] with t ht'
    simp only [r.prim_apply hs f (r.set_mem hx ht'), coord_set, set_set]
  simpa using h.unique (h'.congr_of_eventuallyEq he)

theorem prim_pd (hs : s ∈ r.span) (f : TrigonometricField a) :
    r.prim s (pd r.dir f) = f - pull (r.maps_set hs) f := by
  ext x hx
  rw [r.prim_apply hs _ hx, TrigonometricField.sub_apply, pull_apply _ _ hx]
  have hk := r.ordConnected.uIcc_subset hs (r.coord_mem hx)
  rw [intervalIntegral_eq_sub ((r.ni_set f hx).mono hk)
    (fun _ ht => (r.hasDerivAt_set f hx (hk ht)).hasDerivWithinAt)]
  rw [set_coord]

theorem pull_prim (hs : s ∈ r.span) (f : TrigonometricField a) :
    pull (r.maps_set hs) (r.prim s f) = 0 := by
  ext x hx
  rw [pull_apply _ _ hx, r.prim_apply hs _ (r.set_mem hx hs)]
  simp

theorem pd_pull_perp (hs : s ∈ r.span) (f : TrigonometricField a) {v : X} (hv : r.coord v = 0) :
    pd v (pull (r.maps_set hs) f) = pull (r.maps_set hs) (pd v f) := by
  apply pd_pull
  intro x _
  rw [← slide_zero, dirDerivWithin_slide]
  simp [slideD, hv]

theorem pd_prim_perp (hs : s ∈ r.span) (f : TrigonometricField a) {v : X} (hv : r.coord v = 0) :
    pd v (r.prim s f) = r.prim s (pd v f) := by
  have h := r.prim_pd hs (pd v (r.prim s f))
  rw [pd_comm r.dir v, r.pd_prim hs, ← r.pd_pull_perp hs _ hv,
    r.pull_prim hs, map_zero, sub_zero] at h
  exact h.symm

theorem prim_star (hs : s ∈ r.span) (f : TrigonometricField a) :
    r.prim s (star f) = star (r.prim s f) := by
  have h := r.prim_pd hs (star (r.prim s f))
  rw [pd_star, r.pd_prim hs, pull_star, r.pull_prim hs, star_zero, sub_zero] at h
  exact h

end Axis
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
