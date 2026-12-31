module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.KHullTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Ark.Echo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Join.Sight
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair

/-!
# Peel for a grammar with sharp widths

Exit of axial reduction (ADS `dann`, F D exit). We do a **second**
peel, auxiliary to the actual one: a nearby output would suffice
for the precision short of the erosion boundary. On the positive
side, this lets us take incidence completely seriously: we can use
the smaller grammar where we know how to rule out collisions, and
cut away where we don't require precision.

Here are our abstract criteria for this auxiliary peel. In
particular they let us select the narrow range giving the best
angular width, while working relative to a very simple reference
metric (which helps support grammar-preserving composition).
For why the implicit substitution itself can be done preserving
the grammar (and then, the nonlinear canonical map), see `Echo`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Ark

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Plate Prize ZoomCalc Campaign.Join Engine
open scoped Matrix

variable [Zoom]

/-! ## Estimates through a nominal shell -/

/-- Slope of nominal quadric. -/
def riseAt (g : BedFn K) (z : Pt K) : K :=
  2 * ((g z.1)⁻¹ *ᵥ ktx (-N g z) z.2) 0

/-- Momentum around the nominal shell. -/
def aloft (g : BedFn K) (z : Pt K) (κ : K) : Full K :=
  hang z (-N g z + κ)

section
variable {w r : ℝ} {g : BedFn K} {H : FullFn K} {z : Pt K} {κ : K}

theorem aloft_zero : aloft g z 0 = Plate.shell (N g) z := by
  rw [aloft, add_zero]; rfl

theorem price_hang_sub {t s : K} (h : Price r (t-s)) :
    Price r (hang z t - hang z s) := by
  change Price r (z.1-z.1, ktx t z.2 - ktx s z.2)
  rw [← ktx_sub, sub_self, sub_self]
  exact ⟨Price.zero,h.ktx .zero⟩

theorem aloft_mem (hk : Price (6*w) κ) (hw : 0 < w) :
    aloft g z κ ∈ disc w (Plate.shell (N g) z) :=
  (price_hang_sub (z := z) (t := -N g z + κ) (s := -N g z) (by
    rwa [add_sub_cancel_left])).high (by linarith only [hw])

theorem full_mem {x y : Full K} (hx : x ∈ fullBand) (hw : 0 ≤ w) (hy : y ∈ disc w x) :
    y ∈ fullBand := by
  change ExactPrice 0 y.2
  simpa only [add_sub_cancel] using
    (show ExactPrice 0 x.2 from hx).add (show High 0 (y.2-x.2) from
      (mem_disc.mp hy).snd.mono hw)

theorem price_of_disc_zero (hk : κ ∈ disc w 0) : Price w κ := by
  simpa only [sub_zero] using (mem_disc.mp hk).price

theorem hol_aloft {G : FullFn K} (h : Hol G (disc w (Plate.shell (N g) z))) (hw : 0 < w) :
    Hol (fun u => G (aloft g z u)) (disc (6*w) 0) :=
  fun _ arc maps => h ((Arc.const z.1).pair
    (((Arc.const (-N g z)).add arc).ktx (.const z.2)))
    (fun _ ht => aloft_mem (price_of_disc_zero (maps ht)) hw)

variable [Silo.Warden.LowTheory]

theorem exact_rise (h : Healthy (g z.1)) (hz : z ∈ band) :
    ExactPrice 0 (riseAt g z) := by
  have p : ExactPrice 0 (2 : K) := by
    rw [← map_ofNat K.real]
    exact .real (by norm_num)
  simpa only [add_zero, riseAt, N] using p.mul (h.root_transverse_exact hz)

variable [Silo.Foyer.FrameTheory] [ArcTheory]

/-- Vertical linearization about the nominal shell. -/
theorem up_estimate (h : Frame w r g H) (hz : z ∈ band) (hk : Price (6*w) κ) :
    Price (7*w) (κ - (riseAt g z)⁻¹ * H (aloft g z κ)) := by
  have hn := (h.exact_N hz).price.neg
  let a := Plate.shell (N g) z
  let b := aloft g z κ
  have m : a ∈ fullBand := hang_band hz hn
  have e : b - a = κ • ((0, Pi.single 0 1) : Full K) := by
    refine Prod.ext ?_ ?_
    · change z.1 - z.1 = κ • (0 : K4)
      rw [smul_zero, sub_self]


    · change ktx _ _ - ktx _ _ = κ • Pi.single 0 1
      rw [← ktx_sub, add_sub_cancel_left, sub_self]
      funext j; cases j using Fin.cases <;> simp
  have hol := h.hol a m
  have t := hol.price_sub_difZ_disc
    (fun _ hy => h.price_H (full_mem m h.width_pos.le hy))
    (aloft_mem hk h.width_pos)
    (q := 6*w) (price_hang_sub (by rwa [add_sub_cancel_left]))
  rw [e, (hol.at_disc mem_disc_self).difZ_dir_smul, smul_eq_mul] at t
  have s : Price w (dτ H a - riseAt g z) := Silo.Foyer.FrameTheory.slope h hz hn
  have adj := hk.mul s
  rw [mul_sub, show 6*w+w = 7*w by ring] at adj
  have p0 := (h.at_N hz).mono (show 7*w ≤ r by linarith only [h.width_pos,h.pay])
  have u := ((t.mono (by linarith only [h.width_pos])).sub_trans adj).add p0
  change Price _ (H b - H a - κ * riseAt g z + H a) at u
  rw [sub_add_eq_add_sub, sub_add_cancel, mul_comm κ] at u
  have exact := exact_rise (h.healthy _) hz
  simpa only [mul_sub, inv_mul_cancel_left₀ exact.ne_zero, neg_zero, zero_add] using
    exact.inv.price.mul u.sub_symm

end

/-! ## The ordinary peel input -/

/-- Peel data including a reference metric. -/
structure Rigging where
  g : BedFn K
  H : K → FullFn K
  G : K → FullFn K

def Rigging.gen (m : Rigging) : Family K :=
  generator (fun _ => N m.g) m.H m.G

/-- Width `w`, reference error price `r`, peel generator price `p`. -/
structure SetUp (w r p : ℝ) (m : Rigging) : Prop where
  width : 0 < w
  pay : 100*w ≤ r
  high : w ≤ p
  healthy (x) : Healthy (m.g x)
  body : UniformZ w m.g
  H_hol (x) : x ∈ strip4 → Hol (Function.uncurry m.H) (disc w x)
  H_lifts : LiftsOn (Function.uncurry m.H) strip4
  H_dil (s) : Price 0 s → Dil 2 (m.H s)
  H_price (s) : Price 0 s → ∀ x ∈ fullBand, Price r (m.H s x - quadForm (m.g x.1) x.2)

  G_hol (x) : x ∈ strip4 → Hol (Function.uncurry m.G) (disc w x)
  G_lifts : LiftsOn (Function.uncurry m.G) strip4
  G_dil (s) : Price 0 s → Dil 1 (m.G s)
  G_price (s) : Price 0 s → ∀ x ∈ fullBand, Price p (m.G s x)

namespace SetUp
variable {w r p : ℝ} {m : Rigging} {s : K} {z : Pt K}
variable (h : SetUp w r p m)
include h

theorem lens (hs : Price 0 s) : Lens w r m.g (m.H s) where
  width_pos := h.width
  pay := h.pay
  healthy := h.healthy
  body := h.body
  hol x hx := (h.H_hol (s,x) ⟨hs,hx⟩).comp (.pair (.const s) .id)
    (fun _ hy => by rw [disc_prod]; exact ⟨mem_disc_self,hy⟩)
  lifts := h.H_lifts.comp (.pair (.const s) .id) (fun _ hx => ⟨hs,hx⟩)
  price := h.H_price _ hs
  dil := h.H_dil _ hs

theorem hol_G (hs : Price 0 s) {x} (hx : x ∈ fullBand) :
    Hol (m.G s) (disc w x) :=
  (h.G_hol (s,x) ⟨hs,hx⟩).comp (.pair (.const s) .id)
    (fun _ hy => by rw [disc_prod]; exact ⟨mem_disc_self,hy⟩)

variable [Silo.Warden.LowTheory] [Silo.Foyer.FrameTheory]

theorem peels : Peels w p (fun _ => N m.g) m.H m.G := by
  have j := (h.lens Price.zero).toFrame.film.joint_N
  exact {
    shell := fun _ hs => (h.lens hs).toFrame.shell
    hol_N := fun _ hx => j.hol _ hx.2
    lifts_N := j.lifts.mono (fun _ hx => hx.2)
    hol_H := h.H_hol
    hol_J := h.G_hol
    lifts_H := h.H_lifts
    lifts_J := h.G_lifts
    price := h.G_price
    euler_H := fun _ hs => (h.H_dil _ hs).central
    euler_J := fun _ hs _ hx => by simpa using (h.G_dil _ hs).euler hx }

variable [PeelTheory]

theorem reduced : Reduced w p (fun _ => N m.g) m.H m.G := Plate.reduced h.peels

theorem stream : Stream (100*w) p m.gen := h.reduced.stream_generator

theorem gen_eq (hs : Price 0 s) (hz : z ∈ band) :
    m.gen s z = m.G s (Plate.shell (read m.g (m.H s)) z) :=
  h.reduced.on_band hs hz

variable [ShellTheory]

theorem gen_zero (hs : Price 0 s) (hz : z ∈ band)
    (hv : ∀ ξ, ExactPrice 0 ξ → m.G s (z.1, ξ) = 0) : m.gen s z = 0 := by
  rw [h.gen_eq hs hz]
  exact hv _ ((h.lens hs).band_read hz)

/-- The generator transfers errors through the peel's evaluation
on the graph. -/
theorem compare [ArcTheory] {w' r' p' e : ℝ} {n : Rigging}
    (h' : SetUp w' r' p' n)
    (hs : Price 0 s) (hz : z ∈ band)
    (base : High 0 (m.g z.1 - n.g z.1))
    (H : ∀ ξ, ExactPrice 0 ξ → Price e (m.H s (z.1,ξ) - n.H s (z.1,ξ)))
    (G : ∀ ξ, ExactPrice 0 ξ → Price e (m.G s (z.1,ξ) - n.G s (z.1,ξ))) :
    Price e (m.gen s z - n.gen s z) := by
  let x := Plate.shell (read m.g (m.H s)) z
  let y := Plate.shell (read n.g (n.H s)) z
  have hx : x ∈ fullBand := (h.lens hs).band_read hz
  have hy : y ∈ fullBand := (h'.lens hs).band_read hz
  rw [h.gen_eq hs hz, h'.gen_eq hs hz]
  refine Price.sub_trans (b := m.G s y) ?_ (G _ hy)
  rcases le_or_gt e w with small | big
  · exact ((h.G_price _ hs _ hx).sub (h.G_price _ hs _ hy)).mono (small.trans h.high)
  have price : Price e (x-y) := by
    apply price_hang_sub
    rw [neg_sub_neg]
    exact ((h'.lens hs).compare_base (h.lens hs) hz base H).sub_symm
  exact ((h.hol_G hs hy).price_sub_disc
    (fun _ hu => h.G_price _ hs _ (full_mem hy h.width.le hu))
    (price.high big) mem_disc_self price).mono (by linarith only [h.high])

end SetUp

/-! ## Piloting through a grammar

Work with a whole family (varying sky and clock). Even if we only
want to describe spectra in a small chamber, we insist on
worldwide regularity and solvability of our implicit equations.

We formulate exactly what extra testing is needed on the masks
and on the equations (`Sound`).
-/

variable {i : Type} [Finite i]

/-- Two masks, the first used to cut off the generator and the second
for the implicit equation itself. -/
structure Sail (i : Type) where
  gear : Air → Clock i → Rigging
  inner : Fn K
  outer : Fn K

namespace Sail
variable (s : Sail i)

/-- Generator to use. -/
def source : Tune i :=
  fun a θ t z => s.inner z * (s.gear a θ).gen t z

/-- Reading of the Hamiltonian, masked, at a nominal shell offset. -/
def signals (κ : K) : Tune i :=
  fun a θ t z =>
    let m := s.gear a θ
    s.outer z * ((riseAt m.g z)⁻¹ * m.H t (aloft m.g z κ))

/-- Reading of the generator, masked. -/
def waves (κ : K) : Tune i :=
  fun a θ t z =>
    let m := s.gear a θ
    s.inner z * m.G t (aloft m.g z κ)

/-- Actual offset. -/
def step : Tune i :=
  fun a θ t z =>
    let m := s.gear a θ
    N m.g z - read m.g (m.H t) z

end Sail

section
variable [Silo.Warden.LowTheory]

theorem arc_rise [ArcTheory] {g : K → BedFn K} {z : K → Pt K}
    (h : ∀ t ∈ delta, Healthy (g t (z t).1)) (hz : ∀ t ∈ delta, z t ∈ band)
    (a : Arc (fun t => g t (z t).1)) (b : Arc (fun t => (z t).2)) :
    Arc (fun t => (riseAt (g t) (z t))⁻¹) := by
  have p t ht := exact_rise (h t ht) (hz t ht)
  refine Arc.inv ?_ (fun t ht => (p t ht).price) (p _ zero_mem_delta).low
  have A := a.matrix_invZ (fun t ht => by simpa using (h t ht).price.detZ) (h 0 zero_mem_delta).det_low
  exact (Arc.const _).mul ((A.mulVecZ ((a.opticRoot b h hz).neg.ktx b)).apply _)

variable {X R : Type} [Reps X R] {s : Set X}

omit [Silo.Warden.LowTheory] in
private theorem lifts_ktx {τ : X → K} {p : X → KV 3}
    (a : LiftsOn τ s) (b : LiftsOn p s) : LiftsOn (fun x => ktx (τ x) (p x)) s := by
  refine .pi fun j => ?_
  cases j using Fin.cases with
  | zero => simpa using a
  | succ j => simpa using b.apply j

variable {g : X → BedFn K} {z : X → Pt K} (h : ∀ x ∈ s, Healthy (g x (z x).1))
  (a : LiftsOn (fun x => g x (z x).1) s)
include h a

theorem lifts_N (b : LiftsOn (fun x => (z x).2) s) : LiftsOn (fun x => N (g x) (z x)) s :=
  ⟨fun t => OpticK.rootR (a.model t) (b.model t),
    fun _ hx _ ht => (h _ hx).reads_root (a.models hx ht) (b.models hx ht)⟩

theorem lifts_aloft (b : LiftsOn z s)
    {k : X → K} (c : LiftsOn k s) : LiftsOn (fun x => aloft (g x) (z x) (k x)) s :=
  b.fst.pair (lifts_ktx ((lifts_N h a b.snd).neg.add c) b.snd)

theorem lifts_rise (b : LiftsOn (fun x => (z x).2) s) (hz : ∀ x ∈ s, z x ∈ band) :
    LiftsOn (fun x => (riseAt (g x) (z x))⁻¹) s := by
  refine LiftsOn.inv ?_ (fun x hx => (exact_rise (h x hx) (hz x hx)).ne_zero)
  have A : LiftsOn (fun x => (g x (z x).1)⁻¹) s :=
    ⟨fun t => (a.model t)⁻¹, fun _ hx _ ht => (a.models hx ht).inv_mat (h _ hx).det_neg.ne⟩
  exact (LiftsOn.const _).mul ((A.mulVec (lifts_ktx (lifts_N h a b).neg b)).apply _)

end

/-- Test with fixed vertical offset (no hypothesis testing
at the actual, variable energy). -/
structure FixedCheck (r : Reed i) (f : Tune i) : Prop where
  echo {s p} : Price 0 s → ExactPrice 0 p →
    r.echo.In (fun y => f y.1 y.2.1 s (y.2.2, p))
  hol (a θ x) {s p} : Price 0 s → ExactPrice 0 p →
    Hol (fun q => f a θ s (x, q)) (disc r.d p)

abbrev FullLot (i : Type) := Air × Clock i × K × Full K
def fullScope : Set (FullLot i) := {z | z.2.2 ∈ strip4}

/-- Regularity requirements on the auxiliary peel and masks. -/
structure Sound (e : Reed i) (w r p : ℝ) (s : Sail i) : Prop where
  ready (a θ) : SetUp w r p (s.gear a θ)
  inner : Regular0 w s.inner
  outer : LiftsOn s.outer band
  small : Paid 0 s.inner
  bounded : Paid 0 s.outer
  one (z) : z ∈ band → s.inner z ≠ 0 → s.outer z = 1
  base : Lifts (fun y : Air × Clock i × K4 => (s.gear y.1 y.2.1).g y.2.2)
  H : LiftsOn (fun y => (s.gear y.1 y.2.1).H y.2.2.1 y.2.2.2) fullScope
  G : LiftsOn (fun y => (s.gear y.1 y.2.1).G y.2.2.1 y.2.2.2) fullScope

  checks (κ) : Price (6*w) κ → FixedCheck e (s.signals κ) ∧ FixedCheck e (s.waves κ)

theorem FixedCheck.recipe {e : Reed i} {w p : ℝ} {F : K → Tune i}
    (check : ∀ κ ∈ disc w 0, FixedCheck e (F κ))
    (lifts : LiftsOn (fun y => (F y.1).play y.2) (disc w 0 ×ˢ scope))
    (hol : ∀ y ∈ scope, Hol (fun κ => (F κ).play y) (disc w 0))
    (paid : ∀ κ ∈ disc w 0, ∀ y ∈ scope, Price p ((F κ).play y)) : Recipe e w p F where
  each := by
    intro κ hk
    refine ⟨?_, lifts.comp (.pair (.const κ) .id) (fun _ hy => ⟨hk,hy⟩),
      (check κ hk).echo, (check κ hk).hol⟩
    exact fun a θ t ht z hz => paid κ hk (a,θ,t,z) ⟨ht,hz⟩
  lifts := lifts
  hol a θ t z ht hz := hol (a,θ,t,z) ⟨ht,hz⟩

namespace Sound
variable {e : Reed i} {w r p : ℝ} {s : Sail i}
variable (h : Sound e w r p s)
include h

theorem width : 0 < w := (h.ready 0 0).width

theorem stream [Silo.Warden.LowTheory] [Silo.Foyer.FrameTheory] [PeelTheory]
    (a θ) : Stream (100*w) p (s.source a θ) := by
  have k := (h.ready a θ).stream
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht z hz c hc
    unfold Sail.source
    rw [h.inner.conic hz hc, k.conic t ht hz hc, mul_left_comm]

  · exact fun x hx => ((h.inner.hol _ hx.2).comp (.snd .id)
      (fun _ hy => disc_anti (by linarith only [h.width] : w ≤ 100*w) hy.snd)).mul (k.hol x hx)
  · exact (h.inner.lifts.comp (.snd .id) (fun _ hx => hx.2)).mul k.lifts
  · intro t ht z hz
    simpa only [Sail.source, zero_add] using (h.small z hz).mul (k.paid _ ht _ hz)

variable [Silo.Warden.LowTheory]
  {z : Pt K} {κ : K}

theorem nominal (a θ) (hz : z ∈ band) :
    Plate.shell (N (s.gear a θ).g) z ∈ fullBand :=
  hang_band hz (((h.ready a θ).lens Price.zero).exact_N hz).price.neg

theorem aloft (a θ) (hz : z ∈ band) (hk : κ ∈ disc (6*w) 0) :
    Ark.aloft (s.gear a θ).g z κ ∈ fullBand :=
  full_mem (h.nominal a θ hz) h.width.le (aloft_mem (price_of_disc_zero hk) h.width)

private theorem joint :
    LiftsOn (fun y => (s.signals y.1).play y.2) (disc (6*w) 0 ×ˢ scope) ∧
    LiftsOn (fun y => (s.waves y.1).play y.2) (disc (6*w) 0 ×ˢ scope) := by
  let d : Set (K × Lot i) := disc (6*w) 0 ×ˢ scope
  let g (y : K × Lot i) := (s.gear y.2.1 y.2.2.1).g
  let z (y : K × Lot i) := y.2.2.2.2
  let u (y : K × Lot i) : FullLot i :=
    (y.2.1, y.2.2.1, y.2.2.2.1, Ark.aloft (g y) (z y) y.1)

  have a := LiftsOn.id (U := d)
  have b : LiftsOn z d := a.snd.snd.snd.snd
  have hz : Set.MapsTo z d band := fun _ hy => hy.2.2
  have health y (_ : y ∈ d) : Healthy (g y (z y).1) := (h.ready _ _).healthy _
  have c : LiftsOn (fun y => g y (z y).1) d :=
    h.base.comp (a.snd.fst.pair (a.snd.snd.fst.pair b.fst)) (fun _ _ => trivial)
  have l : LiftsOn u d := a.snd.fst.pair (a.snd.snd.fst.pair
    (a.snd.snd.snd.fst.pair (lifts_aloft health c b a.fst)))
  have m : Set.MapsTo u d fullScope := fun _ hy =>
    ⟨hy.2.1,h.aloft _ _ (hz hy) hy.1⟩
  exact ⟨(h.outer.comp b hz).mul ((lifts_rise health c b.snd (fun _ hy => hz hy)).mul
    (h.H.comp l m)), (h.inner.lifts.comp b hz).mul (h.G.comp l m)⟩

theorem waves : Recipe e (6*w) p s.waves := by
  refine FixedCheck.recipe (fun κ hk => (h.checks _ (price_of_disc_zero hk)).2)
    h.joint.2 ?_ ?_
  · rintro ⟨a,θ,t,z⟩ ⟨ht,hz⟩
    exact (Hol.const (s.inner z)).mul (hol_aloft
      ((h.ready a θ).hol_G ht (h.nominal _ _ hz)) h.width)
  · rintro κ hk ⟨a,θ,t,z⟩ ⟨ht,hz⟩
    simpa only [Tune.play,Sail.waves,zero_add] using
      (h.small z hz).mul ((h.ready a θ).G_price t ht _ (h.aloft _ _ hz hk))

variable [Silo.Foyer.FrameTheory] [ArcTheory]

private theorem ideal {y} (hy : y ∈ scope) (hk : Price (6*w) κ) :
    Price (7*w) (s.outer y.2.2.2 * κ - (s.signals κ).play y) := by
  obtain ⟨a,θ,t,z⟩ := y
  simpa only [mul_sub,Tune.play,Sail.signals,zero_add] using
    (h.bounded z hy.2).mul (up_estimate ((h.ready a θ).lens hy.1).toFrame hy.2 hk)

theorem signals : Recipe e (6*w) (6*w) s.signals := by
  refine FixedCheck.recipe (fun κ hk => (h.checks _ (price_of_disc_zero hk)).1)
    h.joint.1 ?_ ?_
  · rintro ⟨a,θ,t,z⟩ ⟨ht,hz⟩
    exact (Hol.const (s.outer z)).mul ((Hol.const _).mul
      (hol_aloft (((h.ready a θ).lens ht).hol _ (h.nominal _ _ hz)) h.width))
  · intro κ hk y hy
    have k := price_of_disc_zero hk
    have a := (h.bounded y.2.2.2 hy.2).mul k
    rw [zero_add] at a
    simpa only [sub_sub_cancel] using
      a.sub ((h.ideal hy k).mono (by linarith only [h.width]))

omit h [ArcTheory] [Silo.Foyer.FrameTheory] [Silo.Warden.LowTheory] [Finite i] in
theorem step (a θ t z) :
    Ark.aloft (s.gear a θ).g z (s.step a θ t z) =
    Plate.shell (read (s.gear a θ).g ((s.gear a θ).H t)) z := by
  rw [Ark.aloft,Sail.step,← add_sub_assoc,neg_add_cancel,zero_sub]
  rfl

variable [ShellTheory]

/-- Masked implicit evaluation, with good region the inner mask. -/
theorem key : Key e (6*w) (7*w) p {y | s.inner y.2.2.2 ≠ 0}
    s.signals s.waves s.step := by
  refine ⟨by linarith only [h.width], ?_, h.signals, h.waves, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a,θ,t,z⟩ ⟨ht,hz⟩
    exact (((h.ready a θ).lens ht).price_read hz).sub_symm.mono
      (by linarith only [(h.ready a θ).pay,h.width])
  · intro y hy
    simpa using (h.ideal hy Price.zero).neg
  · rintro ⟨a,θ,t,z⟩ ⟨ht,hz⟩ _
    simp only [Tune.play, Sail.signals, step, ((h.ready a θ).lens ht).zero hz, mul_zero]
  · intro y hy ok κ hk
    simpa only [h.one _ hy.2 ok, one_mul] using h.ideal hy (price_of_disc_zero hk)
  · intro y _ bad κ _
    have q : s.inner y.2.2.2 = 0 := not_ne_iff.mp bad
    simp only [Tune.play, Sail.waves, q, zero_mul]

variable [PeelTheory]

/-- The fully evaluated generator inherits the sharp width
and the grammar. -/
theorem acoustic : Acoustic e p s.source := by
  refine .approx fun q => ⟨_, h.key.acoustic, fun a θ t ht z hz => ?_⟩
  simp only [Pi.sub_apply,eval,Sail.waves,step,Sail.source,
    (h.ready a θ).gen_eq ht hz,sub_self]
  exact Price.zero

theorem process {u m : ℝ}
    (wide : 100*w ≤ u) (narrow : e.w ≤ u)
    (small : 100*u ≤ p) (high : 2*u < m) (paid : m ≤ p - 10*u) :
    Process e u m p s.source := by
  have k := h.acoustic
  refine ⟨narrow, small, paid, high, fun a θ => (h.stream a θ).mono wide le_rfl,
    ?_, k.lifts, k.echo, k.hol⟩
  exact fun a θ _ ht => (k.paid a θ ht).mono (by linarith only [wide,h.width,paid])

end Sound

/-! ## Sharp checks from the optical grammar

The moving real Hamiltonians will be built using linear combinations
and clock averages of a family of complex optical expressions. We
give specific criteria for tracking the sharp checks through the
grammar (`Tint`) and through these operations on the output. It is
here that the frequency grammar with *fixed* momentum is converted
to a useful condition on the nominal shell.
-/

open Raw

/-- Scan near a nominal momentum (possibly depending on position and sky).
Not varying with clock or shutter. -/
structure Scan where
  shift : Air → Pt K → KV 4
  weight : Air → Pt K → K

namespace Scan
variable (s : Scan)

def cast (f : Air → OP i) (p : KV 3) (y : Site i) : KC :=
  s.weight y.1 (y.2.2,p) • f y.1 (y.2.1,y.2.2,s.shift y.1 (y.2.2,p))

/-- Sharp test on complex coefficients. -/
structure Heard (e : Reed i) (f : Air → OP i) : Prop where
  echo {p} : ExactPrice 0 p → e.echo.room (s.cast f p)
  sharp {p} (y) : ExactPrice 0 p → Hol (fun q => s.cast f q y) (disc e.d p)

/-- Criterion: atom test, plus the Ether probes needed when the
mask is active somewhere in the narrow disc. -/
structure Clear (e : Reed i) (Ω : Avg.Port) (A : Ether) : Prop where
  sees (a x) {p} : ExactPrice 0 p → (x,s.shift a (x,p)) ∈ Ω
  bounded (a x) {p} : ExactPrice 0 p → Price 0 (s.weight a (x,p))

  lifts_shift : LiftsOn (Function.uncurry s.shift) (Set.univ ×ˢ band)
  lifts_weight : LiftsOn (Function.uncurry s.weight) (Set.univ ×ˢ band)
  hol_shift (a x) {p} : ExactPrice 0 p → Hol (fun q => s.shift a (x,q)) (disc e.d p)
  hol_weight (a x) {p} : ExactPrice 0 p → Hol (fun q => s.weight a (x,q)) (disc e.d p)
  atom {c} : A c → ∀ {p}, ExactPrice 0 p → e.echo.room (s.cast (fun a => inert (c a)) p)
  probe {c} : A c → ∀ a x {p}, ExactPrice 0 p → s.weight a (x,p) ≠ 0 →
    Hol (fun q => c a (x,s.shift a (x,q))) (disc e.d p)

variable {s} {e : Reed i} {f g : Air → OP i}

namespace Heard

theorem zero : s.Heard e 0 := by
  have h : s.cast (i := i) 0 = 0 := by funext p y; simp [cast]
  refine ⟨?_,?_⟩ <;> rw [h]
  · exact fun _ => e.echo.stable.zero
  · exact fun _ _ => .const 0

theorem add (a : s.Heard e f) (b : s.Heard e g) : s.Heard e (f+g) := by
  have h : s.cast (f+g) = s.cast f + s.cast g := by
    funext p y; simp only [cast, Pi.add_apply, smul_add]
  refine ⟨?_,?_⟩ <;> rw [h]
  · exact fun {p} hp => e.echo.stable.add
      (f := fun _ => s.cast f p) (g := fun _ => s.cast g p) (a.echo hp) (b.echo hp)
  · exact fun y hp => (a.sharp y hp).add (b.sharp y hp)

theorem smul (c : K) (a : s.Heard e f) : s.Heard e (c • f) := by
  have h : s.cast (c • f) = (c : KC) • s.cast f := by
    funext p y
    simp only [cast, Pi.smul_apply]
    rw [smul_comm _ c]
    exact KC.smul_def _ _
  refine ⟨?_,?_⟩ <;> rw [h]
  · exact fun {p} hp => e.echo.stable.smul (c : KC) (f := fun _ => s.cast f p) (a.echo hp)
  · exact fun y hp => (Hol.const (c : KC)).mul (a.sharp y hp)

theorem sub (a : s.Heard e f) (b : s.Heard e g) : s.Heard e (f-g) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using a.add (b.smul (-1))

theorem sum (n : ℕ) {f : ℕ → Air → OP i} (h : ∀ j, s.Heard e (f j)) :
    s.Heard e (∑ j ∈ Finset.range n, f j) := by
  induction n with
  | zero => simpa using zero (s := s) (e := e)
  | succ n ih => rw [Finset.sum_range_succ]; exact ih.add (h n)

/-- Closure under the clock mean. The multiplying factor in
the test is clock independent. -/
theorem mean [IntegrationTheory] [GenericAPI.BoundTheory]
    (a : s.Heard e f) (b : ∀ l, e.echo.room l →
      e.echo.room (fun y => Clock.mean (fun z => l (y.1,z)) y.2.2)) :
    s.Heard e (fun u => inert (Clock.mean (f u))) := by
  have h : s.cast (i := i) (fun u => inert (Clock.mean (f u))) =
      fun p y => ∫ᶻ t, s.cast f p (y.1,t,y.2.2) ∂unitZ := by

    funext p y
    simp only [cast, inert, Clock.mean]
    rw [integralZ_smul]
  refine ⟨?_,?_⟩ <;> rw [h]
  · exact fun hp => b _ (a.echo hp)
  · intro p y hp γ arc maps
    refine arc_integralZ_finite (fun _ _ => a.sharp _ hp arc maps) (fun _ ht => ?_)
    have ok := Acoustic.exact_momentum (r := e) hp (maps ht)
    have k := e.echo.stable.lifts (f := fun _ => s.cast f _) (a.echo ok) ()
    exact k.comp ((LiftsOn.const y.1).pair (LiftsOn.id.pair (.const y.2.2))) (fun _ _ => trivial)

end Heard

namespace Clear
variable [HullTheory] {Ω : Avg.Port} {A : Ether}
variable (h : s.Clear e Ω A)
include h

/-- Grammar-membership test passes through the tint hull. -/
private theorem echoHull
    (hf : Hull (color View.site View.angle A e.echo.room).unit
      (fun _ v => f v.1 v.2)) {p} (hp : ExactPrice 0 p) :
    e.echo.room (s.cast f p) := by
  let w (y : Site i) : KC := s.weight y.1 (y.2.2,p)
  let u (y : Site i) : View i := (y.1,y.2.1,y.2.2,s.shift y.1 (y.2.2,p))
  have aw : Lifts w := (h.lifts_weight.comp
    (LiftsOn.id.fst.pair (LiftsOn.id.snd.snd.pair (.const p)))
    (fun _ _ => ⟨trivial,hp⟩)).ofK
  have au : Lifts u := LiftsOn.id.fst.pair (LiftsOn.id.snd.fst.pair
    (LiftsOn.id.snd.snd.pair (h.lifts_shift.comp
      (LiftsOn.id.fst.pair (LiftsOn.id.snd.snd.pair (.const p)))
      (fun _ _ => ⟨trivial,hp⟩))))


  unfold cast
  simp only [KC.smul_def]
  refine hf.mapElim e.echo.stable ((Hull.normal_mul (g := fun _ : Unit => w)
    (fun _ => aw)).seq (Hull.normal_pull id (fun _ => au))) ?_
  rintro g ⟨c,l,hc,hl,r⟩ -
  change e.echo.room (fun y => w y * g () (u y))
  rw [r]
  convert e.echo.mul (h.atom hc hp) hl using 1
  funext y
  rw [← mul_assoc]
  simp only [cast, Pi.mul_apply, KC.smul_def]
  rfl

/-- The grammar test for an angular probe. -/
private theorem probeHull
    (hf : Hull (color View.site View.angle A e.echo.room).unit
      (fun _ v => f v.1 v.2))
    (y : Site i) {p} (hp : ExactPrice 0 p) :
    Hol (fun q => s.cast f q y) (disc e.d p) := by
  by_cases b : ∀ q ∈ disc e.d p, s.weight y.1 (y.2.2,q) = 0
  · refine (Hol.const (0:KC)).congr (fun _ hq => ?_)
    rw [cast, b _ hq, zero_smul]
  push Not at b
  obtain ⟨q,hq,hq'⟩ := b
  have hz := Acoustic.exact_momentum hp hq
  refine (h.hol_weight y.1 y.2.2 hp).smul ?_
  intro γ arc maps
  let u (t) : View i := (y.1,y.2.1,y.2.2,s.shift y.1 (y.2.2,γ t))
  have a : Arc u := (.pair (.const _) (.pair (.const _) (.pair (.const _)
    (h.hol_shift y.1 y.2.2 hp arc maps))))


  refine (hf.elim (Hull.stable_arc () a) ?_).2
  rintro g ⟨c,l,hc,-,r⟩ hg
  refine ⟨hg,?_⟩
  rw [r]
  exact ((h.probe hc _ _ hz hq') arc
    (fun _ ht => disc_subset (mem_disc.mpr (mem_disc.mp hq).sub_symm) (maps ht))).mul (.const (l y))

private theorem approx (hf : Engine.Tint Ω A e.echo.room (fun v => f v.1 v.2)) (r : ℝ) :
    ∃ g, s.Heard e g ∧ ∀ p, ExactPrice 0 p → ∀ y, Price r (s.cast g p y - s.cast f p y) := by
  obtain ⟨g,hg,b⟩ := hf.approx r
  let G : Air → OP i := fun a t => g () (a,t)
  refine ⟨G, ⟨fun hp => h.echoHull hg hp, fun y hp => h.probeHull hg y hp⟩,
    fun p hp y => ?_⟩
  rw [cast, cast, ← smul_sub]
  simpa only [zero_add,G,Pi.sub_apply] using
    (h.bounded y.1 y.2.2 hp).smul ((b () (x := (y.1,y.2.1,y.2.2,s.shift y.1 (y.2.2,p)))
      (h.sees _ _ hp)).sub_symm)

open Filter

theorem heard [ArcTheory] (hf : Engine.Tint Ω A e.echo.room (fun v => f v.1 v.2)) :
    s.Heard e f := by
  choose g hg b using h.approx hf
  refine ⟨?_, ?_⟩
  · intro p hp
    exact e.echo.stable.approx (f := fun _ => s.cast f p)
      (fun _ r _ => ⟨fun _ => s.cast (g r) p,(hg _).echo hp,fun _ _ _ _ => b _ _ hp _⟩)

  · intro p y hp γ arc maps
    refine arc_of_limZ (l := atTop) (.of_forall fun r => (hg r).sharp y hp arc maps)
      (fun t ht r => (eventually_ge_atTop r).mono fun q hq => ?_)
    exact (b q _ (Acoustic.exact_momentum hp (maps ht)) y).mono hq

end Clear

/-- From a complex test to the real criterion when the value is real. -/
theorem fixedCheck {F : K → Air → OP i} {g : Tune i}
    (h : ∀ t, Price 0 t → s.Heard e (F t))
    (eqn : ∀ t, Price 0 t → ∀ p, ExactPrice 0 p → ∀ y,
      KC.ofK (g y.1 y.2.1 t (y.2.2,p)) = s.cast (F t) p y) :
    FixedCheck e g where
  echo := by
    intro t p ht hp
    unfold Echo.In
    simp only [eqn t ht p hp]
    exact (h t ht).echo hp
  hol a θ x t p ht hp := by
    have k : Hol (fun q => (s.cast (F t) q (a,θ,x)).re) (disc e.d p) :=
      fun _ arc maps => ((h t ht).sharp (a,θ,x) hp arc maps).re
    refine k.congr fun q hq => ?_
    beta_reduce
    rw [← eqn t ht _ (Acoustic.exact_momentum hp hq)]
    exact KC.ofK_re _

end Scan

/-- Two scans: with the inner mask (`tails = false`) and with
outer mask and slope (`tails = true`). -/
def Sail.scan (s : Sail i) (g : Air → BedFn K) (tails : Bool) (κ : K) : Scan where
  shift a z := (aloft (g a) z κ).2
  weight a z := if tails then s.outer z * (riseAt (g a) z)⁻¹ else s.inner z

/-- Criteria for the scans on a given angular ether space. -/
structure Radar (e : Reed i) (Ω : Avg.Port) (A : Ether) (w : ℝ)
    (s : Sail i) (g : Air → BedFn K) : Prop where
  positive : 0 < w
  subset : fullBand ⊆ Ω
  health (a x) : Healthy (g a x)
  base : Lifts (Function.uncurry g)
  inner : Regular0 w s.inner
  outer : LiftsOn s.outer band
  small : Paid 0 s.inner
  bounded : Paid 0 s.outer
  one (z) : z ∈ band → s.inner z ≠ 0 → s.outer z = 1
  hol_inner (x) {p} : ExactPrice 0 p → Hol (fun q => s.inner (x,q)) (disc e.d p)
  hol_outer (x) {p} : ExactPrice 0 p → Hol (fun q => s.outer (x,q)) (disc e.d p)

  test {c κ} : A c → Price (6*w) κ → ∀ p, ExactPrice 0 p → ∀ t,
    e.echo.room ((s.scan g t κ).cast (fun a => inert (c a)) p)
  probe {c κ} : A c → Price (6*w) κ → ∀ a x p, ExactPrice 0 p → s.outer (x,p) ≠ 0 →
    Hol (fun q => c a (aloft (g a) (x,q) κ)) (disc e.d p)

namespace Radar
variable {e : Reed i} {Ω : Avg.Port} {A : Ether} {w : ℝ}
    {s : Sail i} {g : Air → BedFn K}
variable (h : Radar e Ω A w s g)
include h
variable [Silo.Warden.LowTheory]

theorem sees {z κ} (hz : z ∈ band) (hk : Price (6*w) κ) (a) :
    aloft (g a) z κ ∈ fullBand :=
  full_mem (hang_band hz ((h.health a z.1).root_exact hz).price.neg)
    h.positive.le (aloft_mem hk h.positive)

variable [ArcTheory]

theorem clear (t) {κ} (hk : Price (6*w) κ) :
    (s.scan g t κ).Clear e Ω A := by
  let D := Set.univ (α := Air) ×ˢ band
  have hl : LiftsOn (fun z => g z.1 z.2.1) D :=
    h.base.comp (LiftsOn.id.fst.pair LiftsOn.id.snd.fst) (fun _ _ => trivial)
  refine ⟨fun a x p hp => h.subset (h.sees (z := (x,p)) hp hk a), ?_, ?_, ?_, ?_, ?_,
    fun hc _ hp => h.test hc hk _ hp t, ?_⟩

  · intro a x p hp
    cases t
    · exact h.small _ hp
    · have b := exact_rise (z := (x,p)) (g := g a) (h.health a x) hp
      have d := (h.bounded (x,p) hp).mul b.inv.price
      rw [neg_zero,add_zero] at d
      exact d
  · exact (lifts_aloft (g := fun z : Air × Pt K => g z.1)
      (z := Prod.snd) (fun _ _ => h.health _ _) hl (.snd .id) (.const κ)).snd
  · cases t
    · exact h.inner.lifts.comp (.snd .id) (fun _ hz => hz.2)
    · exact (h.outer.comp (.snd .id) (fun _ hz => hz.2)).mul
        (lifts_rise (g := fun z : Air × Pt K => g z.1)
          (z := Prod.snd) (fun _ _ => h.health _ _) hl
          (.snd (.snd .id)) (fun _ hz => hz.2))
  · intro a x p hp γ arc maps
    exact (((Arc.opticRoot (.const (g a x)) arc
      (fun _ _ => h.health a x) (fun _ ht => Acoustic.exact_momentum hp (maps ht))).neg.add
      (.const κ))).ktx arc
  · intro a x p hp
    cases t
    · exact h.hol_inner _ hp
    · exact (h.hol_outer _ hp).mul (fun {γ} arc maps =>
        arc_rise (z := fun t => (x,γ t)) (g := fun _ => g a)
          (fun _ _ => h.health _ _) (fun _ ht => Acoustic.exact_momentum hp (maps ht))
          (.const (g a x)) arc)

  · intro c hc a x p hp hn
    refine h.probe hc hk a x p hp ?_
    cases t
    · rw [h.one (x,p) hp hn]; exact one_ne_zero
    · change s.outer (x,p) * _ ≠ 0 at hn
      exact left_ne_zero_of_mul hn

end Radar

/-- How to check the criteria on an engine output.
Here we request the ordinary peel properties, lifts, reality,
and the grammar/ether angular bounds independently. -/
structure SetSail (e : Reed i) (Ω : Avg.Port) (A : Ether) (w r p : ℝ)
    (s : Sail i) (g : Air → BedFn K) (m : Output i) : Prop where
  radar : Radar e Ω A w s g
  base (a θ) : (s.gear a θ).g = g a
  ready (a θ) : SetUp w r p (s.gear a θ)
  H : LiftsOn (fun y => (s.gear y.1 y.2.1).H y.2.2.1 y.2.2.2) fullScope
  G : LiftsOn (fun y => (s.gear y.1 y.2.1).G y.2.2.1 y.2.2.2) fullScope
  ham (a θ) {t z} : Price 0 t → z ∈ fullBand →
    KC.ofK ((s.gear a θ).H t z) = (m.pass a).ham (m.H a) t (θ,z)
  gen (a θ) {t z} : Price 0 t → z ∈ fullBand →
    KC.ofK ((s.gear a θ).G t z) = (m.pass a).gen t (θ,z)
  cap : ∃ n, ∀ a, (m.pass a).cap = n
  mean (l) : e.echo.room l → e.echo.room (fun y => Clock.mean (fun z => l (y.1,z)) y.2.2)

  tintH : Engine.Tint Ω A e.echo.room (Function.uncurry m.H)
  tintG (ℓ) : Engine.Tint Ω A e.echo.room (Function.uncurry (m.G ℓ))
  tintV (ℓ) : Engine.Tint Ω A e.echo.room (fun y => m.V ℓ y.1 y.2.2)

namespace SetSail
variable {e : Reed i} {Ω : Avg.Port} {A : Ether} {w r p : ℝ}
    {s : Sail i} {g : Air → BedFn K} {m : Output i} {κ : K}
variable (h : SetSail e Ω A w r p s g m)
  [ArcTheory] [Silo.Warden.LowTheory] [HullTheory]
include h

theorem waves (hk : Price (6*w) κ) :
    FixedCheck e (s.waves κ) := by
  refine Scan.fixedCheck (s := s.scan g false κ)
    (F := fun t a => (m.pass a).gen t) ?_ ?_
  · intro t _
    obtain ⟨n,c⟩ := h.cap
    have eqn : (fun a => (m.pass a).gen t) = ∑ j ∈ Finset.range n, t^j • m.G j := by
      funext a
      simp only [Finset.sum_apply, Avg.Passage.gen, c, Pi.smul_apply, Output.G]
    rw [eqn]
    exact .sum _ fun j => .smul _ ((h.radar.clear _ hk).heard (h.tintG j))

  · rintro t ht q hq ⟨a,θ,x⟩
    have b := h.radar.sees (z := (x,q)) hq hk a
    simp only [Sail.waves, h.base, KC.ofK_mul]
    rw [h.gen _ _ ht b, Scan.cast, KC.smul_def]
    rfl

variable [IntegrationTheory] [GenericAPI.BoundTheory]

theorem signals (hk : Price (6*w) κ) :
    FixedCheck e (s.signals κ) := by
  refine Scan.fixedCheck (s := s.scan g true κ)
    (F := fun t a => (m.pass a).ham (m.H a) t) ?_ ?_
  · intro t _
    obtain ⟨n,c⟩ := h.cap
    let M : Air → OP i := fun a => inert (Clock.mean (m.H a))
    let V (j) : Air → OP i := fun a => inert (m.V j a)
    have eqn : (fun a => (m.pass a).ham (m.H a) t) =
        M + (1-t) • (m.H - M) + ∑ j ∈ Finset.range n, t^(j+1) • V j := by
      funext a y
      simp only [Avg.Passage.ham, Clock.osc, Pi.add_apply, Pi.smul_apply,
        Avg.Passage.addend, inert, Finset.sum_apply, c]
      rfl
    rw [eqn]
    have k := h.radar.clear true hk
    have a := k.heard (f := m.H) h.tintH
    have b := a.mean h.mean
    exact (b.add ((a.sub b).smul _)).add (.sum _ fun j =>
      (k.heard (f := V j) (h.tintV j)).smul _)

  · rintro t ht q hq ⟨a,θ,x⟩
    have b := h.radar.sees (z := (x,q)) hq hk a
    simp only [Sail.signals, h.base]
    rw [← mul_assoc, KC.ofK_mul, h.ham _ _ ht b, Scan.cast, KC.smul_def]
    rfl

theorem sound : Sound e w r p s where
  ready := h.ready
  inner := h.radar.inner
  outer := h.radar.outer
  small := h.radar.small
  bounded := h.radar.bounded
  one := h.radar.one
  base := by
    simp only [h.base]
    exact h.radar.base.comp (LiftsOn.id.fst.pair LiftsOn.id.snd.snd) (fun _ _ => trivial)
  H := h.H
  G := h.G
  checks _ hk := ⟨h.signals hk,h.waves hk⟩

end SetSail

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Ark
