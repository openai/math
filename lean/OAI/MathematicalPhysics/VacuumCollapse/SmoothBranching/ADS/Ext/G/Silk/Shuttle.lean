module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Silk.Stand
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KS2.CommonEmptyPeterKRev
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The projection for almost transverse-traceless data

We construct `shuttle`, with its algebraic (same-time, shift, etc.) and
regularity properties. In particular it has to act on *all* tensors
linearly and commuting with time translation, even though we'll study
its accuracy only on regular inputs.

The angular operations are spectral projectors and Laplace pseudoinverses
with resonance at 0 or 1, and one angular
derivative (for curl). We also need the construction to lift in families
and extend (“grow”) off the sphere as fields with radial cutoff.

The construction is slicewise. At each body time we read off the fields
a (energy) and V (momentum) on that sphere; b is the angular divergence
of JV, where J is the quarter turn. The two potentials are the bi-Laplace-like
inverses applied respectively to a and b. Charges use the monopole
of a and dipole of b at time zero.

All angular ops admit linear extension to arbitrary inputs (using choice,
once, purely on the sphere); this matters when cutting and translating
fields that may be far from regular elsewhere.

The second part ("Repair of almost-TT fields — balance estimates")
proves accuracy via elliptic estimates and ODEs for the low modes,
giving the contract `Weave`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Silk

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

section

open ZoomCalc Matrix
open Set AxK Drums
variable [Zoom]

/-! ## Operators on pages (time-indexed functions on the sphere) -/

abbrev Leaflet := KS2 → K
abbrev Page := K → Leaflet
abbrev Reel := Leaflet →ₗ[K] Leaflet

/-- Time sets containing the corresponding open disks. -/
structure Wide (p : ℝ) (T : Set K) : Prop where
  width : 0 ≤ p
  thick : ∀ t ∈ T, disc p t ⊆ T

abbrev cylinder (T : Set K) : Set (K × KS2) := T ×ˢ univ

abbrev Film (p : ℝ) (T : Set K) (f : Page) :=
  RegularZ p (Function.uncurry f) (cylinder T)

theorem Film.at_time {p T f} (h : Film p T f) {t} (ht : t ∈ T) : RegularZ p (f t) univ :=
  h.right (fun _ _ => ⟨ht,trivial⟩)

theorem Wide.tube {p T} (w : Wide p T) : kThick p (cylinder T) ⊆ cylinder T :=
  fun _ ⟨x,hx,g⟩ => by
    rw [kBall_prod] at g
    exact ⟨w.thick _ hx.1 g.1,trivial⟩

namespace Reel

/-- All reels preserve regularity; d = 0 or 1 counts derivatives. -/
structure Good (R : Leaflet → Leaflet) (d : ℝ) : Prop where
  film {p T f} : Wide p T → Film p T f → Film p T (fun t => R (f t))
  lift {I B : Type} [Reps I B] {p} {T : Set I} {g : I → Leaflet} :
    0 ≤ p → (∀ t ∈ T, RegularZ p (g t) univ) →
    LiftsOn (Function.uncurry g) (T ×ˢ univ) →
    LiftsOn (fun z => R (g z.1) z.2) (T ×ˢ univ)
  price {p q} {g : Leaflet} : 0 ≤ p → RegularZ p g univ → Price q g → Price (q-d*p) (R g)

theorem Good.congr {r r' d} (h : Good r d)
    (e : ∀ g, SmoothZ g univ → r g = r' g) :
    Good r' d where
  film w hf := (h.film w hf).congr
    (fun _ hz => congrFun (e _ (hf.at_time (w.tube hz).1).smoothZ) _)
  lift hp hf hl := (h.lift hp hf hl).congr
    (fun _ hz => congrFun (e _ (hf _ hz.1).smoothZ) _)
  price hp hf hq := e _ hf.smoothZ ▸ h.price hp hf hq

structure Linear (r : Leaflet → Leaflet) : Prop where
  add {f g} : SmoothZ f univ → SmoothZ g univ → r (f+g) = r f + r g
  smul {f} : SmoothZ f univ → ∀ c : K, r (c • f) = c • r f

def smooth : Submodule K Leaflet where
  carrier := {f | SmoothZ f univ}
  zero_mem' := .const _
  add_mem' := SmoothZ.add
  smul_mem' c _ hf := (SmoothZ.const c).smul hf

variable {r : Leaflet → Leaflet}

theorem Linear.extend (h : Linear r) :
    ∃ R : Reel, ∀ f, SmoothZ f univ → R f = r f :=
  let l : smooth →ₗ[K] Leaflet :=
    ⟨⟨fun f => r f, fun f g => h.add f.property g.property⟩, fun c f => h.smul f.property c⟩
  let ⟨R,g⟩ := l.exists_extend
  ⟨R,fun f hf => DFunLike.congr_fun g ⟨f,hf⟩⟩

open Classical in
def extend (r : Leaflet → Leaflet) : Reel :=
  if h : Linear r then h.extend.choose else 0

theorem extend_eq (h : Linear r) {f} (hf : SmoothZ f univ) :
    extend r f = r f := by
  rw [extend, dite_eq_left h]
  exact h.extend.choose_spec _ hf

theorem good_extend {d} (h : Linear r) (g : Good r d) : Good (extend r) d :=
  g.congr (fun _ hf => (extend_eq h hf).symm)

def project (l : ℕ) : Reel := extend (KS2.project l)
def invLap (l : ℕ) : Reel := extend (KS2.rev l)
def rot (i : Fin 3) : Reel := extend (kRderiv i)

variable {f : Leaflet}

section
variable [KS2.SphereTheory] (l : ℕ)

private theorem linear_rev : Linear (KS2.rev l) :=
  ⟨(KS2.SphereTheory.revOn l K).add, (KS2.SphereTheory.revOn l K).smul⟩

theorem inv_eq (hf : SmoothZ f univ) : invLap l f = KS2.rev l f :=
  extend_eq (linear_rev l) hf

theorem inv_good : Good (invLap l) 0 :=
  let h := KS2.SphereTheory.revOn l K
  good_extend (linear_rev l)
    { film := fun w hf => h.regular_param w.width hf
      lift := fun _ hf hl => h.liftsOn hl hf
      price := fun _ hf g => by simpa using h.price hf.smoothZ g }

end

section
variable [KS2.Peter] (l : ℕ)

private theorem linear_project : Linear (KS2.project l) :=
  let h := KS2.Peter.forTarget K
  ⟨fun hf hg => h.project_add hf.liftsOn hg.liftsOn _, fun hf => h.project_smul hf.liftsOn _⟩

theorem proj_eq (hf : SmoothZ f univ) : project l f = KS2.project l f :=
  extend_eq (linear_project l) hf

theorem proj_good : Good (project l) 0 := by
  have h := KS2.Peter.forTarget K
  apply good_extend (linear_project l)
  constructor
  · intro p T f w hf
    exact h.regular_project_param (f:=f) w.width ((Price.natCast l).mono (neg_nonpos.mpr w.width)) hf
  · intro I B _ p T g _ _ hl
    have inner : LiftsOn (fun z : I × KS2 => (z.1, (l:K), z.2)) (T ×ˢ univ) :=
      .pair (.fst .id) (.pair (.const _) (.snd .id))
    have h₁ := (h.liftsOn_project_param (f:=g) hl).comp inner
      (fun _ hz => ⟨hz.1, IntK.natCast _, trivial⟩)
    exact h₁
  · intro p q g _ hf hq
    rw [zero_mul]
    exact h.price_project le_rfl ((Price.natCast l).mono (by simp)) hf.liftsOn hq

end

section
variable [ArcTheory] [KmanTheory] (i : Fin 3)

private theorem linear_rot : Linear (kRderiv i) where
  add hf hg := by
    obtain ⟨_, f⟩ := hf
    obtain ⟨_, g⟩ := hg
    exact funext fun x =>
      (((f.hol x trivial).has_kRderiv i).add ((g.hol x trivial).has_kRderiv i)).difZ
  smul hf c := by
    obtain ⟨_, f⟩ := hf
    exact funext fun x => (((f.hol x trivial).has_kRderiv i).const_smul c).difZ

theorem rot_eq (hf : SmoothZ f univ) : rot i f = kRderiv i f :=
  extend_eq (linear_rot i) hf

theorem rot_good : Good (rot i) 1 := by
  apply good_extend (linear_rot i)
  constructor
  · intro p T f w hf
    exact hf.op_snd (kRderiv i) w.width
  · intro I B _ p T g hp hf hl
    exact LiftOp.liftsOn hp
      (fun _ _ h _ _ => ⟨h.1,trivial⟩) (fun _ _ h => (hf _ h.1).hol _ trivial) hl
  · intro p q g hp hf hq x
    simpa only [Nat.cast_one] using WidthOp.price (D:=kRderiv i) hp
      (hf.hol x trivial) (fun _ _ => hq _) x mem_kBall

end

end Reel

/-! ## Sampling at the wall; extension from it -/

abbrev radius : K := K.pi/2

@[expose] def place (t : K) (x : KS2) : KV 4 :=
  ktx t (radius • x.val)

def north (x : KV 4) : KS2 :=
  KSph.toSph (ksp x)

theorem time_place (t x) : place t x 0 = t := rfl

theorem radius_pos : 0 < radius := half_pos K.pi_pos

theorem radius_price : Price 0 radius := by
  simpa only [radius, K.pi, map_div₀, map_ofNat] using Price.real (Real.pi/2)

theorem rad (x) : srad x = krad (ksp x) :=
  (sq_eq_sq₀ (K.sqrt_nonneg _) (krad_nonneg _)).mp ((sq_radius _).trans (krad_sq _).symm)

theorem rad_place (t x) : srad (place t x) = radius := by
  rw [srad, place, ksp_ktx, smul_dotProduct, dotProduct_smul, x.property]
  simpa [sq] using K.sqrt_sq radius_pos.le

theorem place_zero (t x) : z (place t x) = 0 := sub_eq_zero.mpr (rad_place t x).symm

theorem sdir_place (t x) : sdir (place t x) = x.val := by
  rw [sdir, rad_place, place, ksp_ktx, inv_smul_smul₀ radius_pos.ne']

theorem scale_north (x) : srad x • (north x).val = ksp x := by
  rw [rad]; exact KSph.krad_smul_toSph _

theorem north_place (t x) : north (place t x) = x :=
  Subtype.ext <| smul_right_injective _ radius_pos.ne' (by
    have h := scale_north (place t x)
    rw [rad_place, place, ksp_ktx] at h
    exact h)

theorem place_north {x} (hx : z x = 0) : place (x 0) (north x) = x := by
  have h : radius = srad x := sub_eq_zero.mp hx
  rw [place, h, scale_north]
  simp

variable {p q : ℝ} {T : Set K} {x y : KV 4}

theorem place_mem {t} (ht : t ∈ T) (x) : place t x ∈ wall T := ⟨place_zero ..,ht⟩

theorem place_maps (z : K × KS2) :
    MapsTo (Function.uncurry place) (kBall p z) (disc p (place z.1 z.2)) := by
  intro w hw
  obtain ⟨a,b⟩ := mem_kBall_prod.mp hw
  change High p (w.1-z.1) at a
  have h : High p (radius • w.2.val - radius • z.2.val) := by
    rw [← smul_sub]
    simpa only [zero_add] using radius_price.smul_high
      (show High p (w.2.val-z.2.val) from b)
  change High p (place w.1 w.2 - place z.1 z.2)
  refine high_pi_iff.mpr fun i => ?_
  induction i using Fin.cases with
  | zero => exact a
  | succ j =>
    simp only [Pi.sub_apply, place, ktx_succ]
    exact h.apply j

theorem place_hol [KmanTheory] : Hol (Function.uncurry place) univ := by
  apply hol_pi_iff.mpr
  intro i; induction i using Fin.cases
  · exact .fst .id
  · simp only [Function.uncurry, place, ktx_succ]
    exact ((Hol.const _).smul
      ((tightZ_ksph_val 2).hol_univ.comp (.snd .id) (mapsTo_univ _ _))).apply _

theorem place_lifts [KmanTheory] : Lifts (Function.uncurry place) := by
  apply LiftsOn.pi
  intro i; induction i using Fin.cases
  · exact .fst .id
  · simp only [Function.uncurry, place, ktx_succ]
    exact ((LiftsOn.const _).smul
      ((tightZ_ksph_val 2).lifts_univ.comp (.snd .id) (mapsTo_univ _ _))).apply _

theorem sample_film [KmanTheory] (w : Wide p T) {f : KV 4 → K}
    (l : LiftsOn f (wall T)) (h : ∀ x ∈ wall T, Hol f (disc p x)) :
    Film p T (fun t y => f (place t y)) :=
  ⟨l.comp (place_lifts.mono (subset_univ _)) (fun _ g => place_mem (w.tube g).1 _),
    fun z hz => (h _ (place_mem hz.1 _)).comp (place_hol.mono (subset_univ _)) (place_maps z)⟩

def cut (r : K) : K := K.smoothTransition (4 * (r - 1)) * K.smoothTransition (4 * (2 - r))

theorem cut_radius : cut radius = 1 := by
  have lo : (3:K) < K.pi := by simpa [K.pi, map_ofNat] using K.real_strictMono Real.pi_gt_three
  have hi : K.pi < 7 / 2 := by
    have h : Real.pi < 7 / 2 := lt_trans Real.pi_lt_d2 (by norm_num)
    simpa [K.pi, map_ofNat] using K.real_strictMono h
  unfold radius cut
  rw [K.smoothTransition.one_of_one_le (by linarith),
    K.smoothTransition.one_of_one_le (by linarith), mul_one]

theorem cut_off {r} (hr : r ∉ Icc 1 2) : cut r = 0 := by
  simp only [cut, mul_eq_zero]
  by_cases h : r < 1
  · exact .inl (K.smoothTransition.zero_of_nonpos (by linarith))
  have h' : 2 < r := lt_of_not_ge fun g => hr ⟨not_lt.mp h,g⟩
  exact .inr (K.smoothTransition.zero_of_nonpos (by linarith))

theorem cut_price (r) : Price 0 (cut r) :=
  ((Price.smoothTransition _).mul (Price.smoothTransition _)).mono (by simp)

theorem cut_lifts : Lifts cut :=
  (((LiftsOn.const _).mul (LiftsOn.id.sub (.const _))).smoothTransition).mul
    (((LiftsOn.const _).mul ((LiftsOn.const _).sub LiftsOn.id)).smoothTransition)

theorem cut_hol [ElemTheory] (r) : Hol cut (disc 0 r) := by
  have h₁ : Hol (fun r => (4:K) * (r - 1)) (disc 0 r) :=
    (Hol.const _).mul (Hol.id.sub (.const _))
  have h₂ : Hol (fun r => (4:K) * (2 - r)) (disc 0 r) :=
    (Hol.const _).mul ((Hol.const _).sub Hol.id)
  refine ((hol_smoothTransition (4*(r-1))).comp h₁ ?_).mul
    ((hol_smoothTransition (4*(2-r))).comp h₂ ?_)
  · intro y hy
    have h := (Price.ofNat (A:=K) 4).mul_high (mem_disc.mp hy)
    simpa [mem_disc, ← mul_sub] using h
  · intro y hy
    have h := (Price.ofNat (A:=K) 4).mul_high (mem_disc.mp hy).sub_symm
    simpa [mem_disc, ← mul_sub] using h

/-- Radial extension. -/
@[expose] def grow : Page →ₗ[K] (KV 4 → K) where
  toFun f x := cut (srad x) * f (x 0) (north x)
  map_add' _ _ := funext (fun _ => mul_add ..)
  map_smul' _ _ := funext (fun _ => mul_left_comm ..)

theorem grow_eq (f x) : grow f x = cut (srad x) * f (x 0) (north x) := rfl

theorem grow_place (f t x) : grow f (place t x) = f t x := by
  rw [grow_eq, north_place, rad_place, time_place, cut_radius, one_mul]

theorem grow_off (f) (h : srad x ∉ Icc 1 2) : grow f x = 0 := by
  rw [grow_eq, cut_off h, zero_mul]

theorem grow_price {f : Page} (h : Price q (f (x 0))) : Price q (grow f x) :=
  ((cut_price _).mul (h _)).mono (by simp)

theorem hol_sp : Hol (ksp : KV 4 → KV 3) univ :=
  hol_pi_iff.mpr (fun _ => Hol.id.apply _)

theorem lift_sp : Lifts (ksp : KV 4 → KV 3) :=
  .pi (fun _ => LiftsOn.id.apply _)

theorem sp_map (x : KV 4) : MapsTo ksp (disc p x) (disc p (ksp x)) :=
  fun _ hy => mem_disc.mpr (high_pi_iff.mpr (fun _ => (mem_disc.mp hy).apply _))

theorem plain_sp [KmanTheory] (h : srad x ∈ Icc 1 2) : ExactPrice 0 (ksp x) := by
  have e : ExactPrice 0 (srad x) :=
    ⟨(Price.ofNat 2).of_le (zero_le_one.trans h.1) h.2,
      fun ⟨q,g,b⟩ => ExactPrice.one.low ⟨q,g,b.of_le zero_le_one h.1⟩⟩
  simpa only [zero_add, scale_north] using e.smul (exactPrice_ksph_val (north x))

theorem grow_hol [KmanTheory] [ElemTheory] (w : Wide p T)
    {f} (h : Film p T f) (hx : x 0 ∈ T) : Hol (grow f) (disc p x) := by
  by_cases e : ∃ y ∈ disc p x, srad y ∈ Icc 1 2
  swap
  · exact (Hol.const 0).congr (fun y hy => (grow_off f (fun g => e ⟨y,hy,g⟩)).symm)
  obtain ⟨y,hy,hr⟩ := e
  have ht := w.thick _ hx (mem_disc.mpr ((mem_disc.mp hy).apply 0))
  have s := plain_sp hr
  have sp := hol_sp.mono (subset_univ (disc p y))
  have R := tightZ_krad 3
  have N := tightZ_toSph 2
  rw [← disc_eq hy]
  simp only [show grow f = _ from funext (grow_eq f), rad]
  refine ((cut_hol _).comp (((R.regularZ w.width).hol _ s).comp sp (sp_map y))
    (fun _ hz => disc_anti w.width (R.mapsTo w.width _ s (sp_map _ hz)))).mul ?_
  exact (h.hol (y 0,north y) ⟨ht,trivial⟩).comp
    ((Hol.id.apply 0).pair (((N.regularZ w.width).hol _ s).comp sp (sp_map y)))
    (fun _ g => mem_kBall_prod.mpr ⟨(mem_disc.mp g).apply _, N.mapsTo w.width _ s (sp_map _ g)⟩)

variable {I J : Type} [Reps I J]

abbrev window (T : I → Set K) := {v : I × K | v.2 ∈ T v.1}
abbrev Joint (T : I → Set K) (f : I → Page) :=
  LiftsOn (fun z : (I × K) × KS2 => f z.1.1 z.1.2 z.2) (window T ×ˢ univ)

theorem grow_joint [KmanTheory] {T} {f : I → Page} (h : Joint T f) :
    LiftsOn (fun z : I × KV 4 => grow (f z.1) z.2) {z | z.2 0 ∈ T z.1} := by
  let D := {z : I × KV 4 | z.2 0 ∈ T z.1}
  have s {D : Set (I × KV 4)} : LiftsOn (fun z => ksp z.2) D :=
    lift_sp.comp (.snd .id) (mapsTo_univ _ _)
  have r {D : Set (I × KV 4)} : LiftsOn (fun z => srad z.2) D := by
    simp only [rad]
    exact (lifts_krad 3).comp s (mapsTo_univ _ _)
  refine LiftsOn.glue₂ (.lt r (.const 1)) (.lt (.const 0) r)
    (fun _ _ => or_iff_not_imp_left.mpr (fun g => lt_of_lt_of_le zero_lt_one (not_lt.mp g))) ?_ ?_
  · exact (LiftsOn.const 0).congr (fun _ hz => (grow_off _ (fun g => hz.2.not_ge g.1)).symm)
  · let U := {z ∈ D | 0 < srad z.2}
    have n : LiftsOn (fun z => north z.2) U :=
      liftsOn_toSph.comp s (by
        intro z hz g
        have e := sq_radius z.2
        dsimp at g
        rw [g, zero_dotProduct] at e
        exact hz.2.ne' (sq_eq_zero_iff.mp e))
    have F := h.comp (.pair (.pair (.fst .id) ((LiftsOn.snd .id).apply 0)) n)
      (fun _ hz => ⟨hz.1,trivial⟩)
    exact (cut_lifts.comp r (mapsTo_univ _ _)).mul F

theorem grow_lift [KmanTheory] {f} (h : Film p T f) :
    LiftsOn (grow f) {x | x 0 ∈ T} := by
  have u : LiftsOn (fun z : (K × K) × KS2 => (z.1.2,z.2))
      (window (fun _ : K => T) ×ˢ univ) :=
    .pair (.snd (.fst .id)) (.snd .id)
  have j := h.liftsOn.comp u (fun _ g => ⟨g.1,trivial⟩)
  have g := grow_joint (f:=fun _ : K => f) j
  have b : LiftsOn (fun x : KV 4 => ((0:K),x)) {x | x 0 ∈ T} := .pair (.const _) .id
  have e := g.comp b (fun _ g => g)
  exact e

/-! ## Sampling the input and composing the operators -/

abbrev Signal := KV 4 → Sq 4 K
abbrev Route := Signal →ₗ[K] Page

namespace Route

/-- Read the tensor on two letters. -/
def slot (d : Drum K) (a b : Letter) (τ : Signal) (x : KV 4) : K :=
  a.dir d x ⬝ᵥ ((τ x) *ᵥ b.dir d x)

theorem slot_angle (d i j τ x) :
    slot d (.angle i) (.angle j) τ x = angular x (τ x) i j := by
  rw [angular, Matrix.mul_assoc]
  rfl

structure Good (F : Route) (r : ℝ) : Prop where
  same {t τ σ} : (wall {t}).EqOn τ σ → F τ t = F σ t
  shift τ t s : F τ (t+s) = F (fun y => τ (shiftT s y)) t
  film {p T τ} : Ready p T τ → Film p T (F τ)
  joint {C B : Type} [Reps C B] {p} {T : C → Set K} {τ : C → Signal} :
    (∀ i, Ready p (T i) (τ i)) →
    LiftsOn (Function.uncurry τ) {v | v.2 ∈ wall (T v.1)} →
      Joint T (fun i => F (τ i))
  price {p T τ t q} : Ready p T τ → t ∈ T → (∀ y ∈ wall {t}, Price q (τ y)) → Price (q-r*p) (F τ t)

def read (d : Drum K) (a b : Letter) : Route where
  toFun τ t x := slot d a b τ (place t x)
  map_add' _ _ := by
    funext t x; simp only [slot, Pi.add_apply, add_mulVec, dotProduct_add]
  map_smul' _ _ := by
    funext t x
    simp only [slot, Pi.smul_apply, smul_mulVec, dotProduct_smul]
    rfl

section
variable [FrameTheory] {d : Drum K} (hd : d.Framed) (a b : Letter)
include hd

theorem slot_hol {τ : Signal} (hx : x ∈ Around) (hp : 0 ≤ p)
    (h : Hol τ (disc p x)) :
    Hol (slot d a b τ) (disc p x) :=
  have f := ((a.velvet hd).hol hx).mono (disc_anti hp)
  have g := ((b.velvet hd).hol hx).mono (disc_anti hp)
  by
    unfold slot dotProduct mulVec
    refine Hol.sum (fun i _ => (f.apply i).mul (.sum (fun j _ => ?_)))
    exact ((Hol.apply h i).apply j).mul (g.apply j)

theorem slot_lift {U : Set I} {τ : I → Signal} {y : I → KV 4}
    (l : LiftsOn y U) (hy : MapsTo y U Around)
    (h : LiftsOn (fun i => τ i (y i)) U) :
    LiftsOn (fun i => slot d a b (τ i) (y i)) U :=
  have f := (a.velvet hd).lift.comp l hy
  have g := (b.velvet hd).lift.comp l hy
  have v := h.mulVec g
  by
    simp only [slot, dotProduct]
    exact .sum (fun i _ => (f.apply i).mul (v.apply i))

theorem slot_price {τ : Signal} (hx : x ∈ Around) (h : Price q (τ x)) :
    Price q (slot d a b τ x) :=
  have v := h.mulVec ((b.velvet hd).price hx)
  by
    simp only [slot, dotProduct]
    refine Price.sum (fun i _ => ?_)
    exact (((a.velvet hd).price hx i).mul (v i)).mono (by simp)

theorem read_good [KmanTheory] : Good (read d a b) 0 where
  same {t τ σ} h := funext fun x => by
    change slot _ _ _ τ _ = slot _ _ _ σ _
    rw [slot, slot, h (place_mem (mem_singleton t) x)]
  shift τ t s := funext fun x => by
    have e : place (t+s) x = shiftT s (place t x) := by simp [place,shiftT]
    change slot _ _ _ τ _ = slot d a b (fun y => τ (shiftT s y)) (place t x)
    rw [slot, slot, e, a.dir_shift, b.dir_shift]
  film {p T τ} h :=
    have l : LiftsOn (slot d a b τ) (wall T) :=
      slot_lift hd a b (τ:=fun _ => τ) .id (fun _ hx => around_of_wall hx.1) h.lifts
    sample_film ⟨h.width,h.thick⟩ l
      (fun _ hx => slot_hol hd a b (around_of_wall hx.1) h.width (h.hol _ hx))
  price _ _ h x :=
    (slot_price hd a b (around_of_wall (place_zero ..))
      (h _ (place_mem (mem_singleton _) x))).mono (by simp)
  joint {C B} _ {_ T τ} _ h := by
    let U := window T ×ˢ (univ : Set KS2)
    let y := fun z : (C × K) × KS2 => place z.1.2 z.2
    have A : LiftsOn (fun z => (z.1.2, z.2)) U := .pair (.snd (.fst .id)) (.snd .id)
    have Y : LiftsOn y U := place_lifts.comp A (mapsTo_univ _ _)
    have M : MapsTo y U Around := fun _ _ => around_of_wall (place_zero ..)
    have h₁ := h.comp (.pair (.fst (.fst .id)) Y) (fun _ hz => place_mem hz.1 _)
    exact slot_lift hd a b (τ:=fun z : (C × K) × KS2 => τ z.1.1) Y M h₁

end

variable {r s : ℝ} {F G : Route}

theorem Good.add (h : Good F r) (g : Good G r) : Good (F + G) r where
  same a := congrArg₂ (· + ·) (h.same a) (g.same a)
  shift τ t s := congrArg₂ (· + ·) (h.shift τ t s) (g.shift τ t s)
  film a := (h.film a).add (g.film a)
  joint a l := (h.joint a l).add (g.joint a l)
  price a b c x := (h.price a b c x).add (g.price a b c x)

theorem Good.neg (h : Good F r) : Good (-F) r where
  same a := congrArg Neg.neg (h.same a)
  shift τ t s := congrArg Neg.neg (h.shift τ t s)
  film a := (h.film a).neg
  joint a l := (h.joint a l).neg
  price a b c x := (h.price a b c x).neg

def thenDo (F : Route) (R : Reel) : Route where
  toFun τ t := R (F τ t)
  map_add' τ σ := funext fun t => by rw [map_add, Pi.add_apply, map_add]; rfl
  map_smul' x τ := funext fun t => by rw [map_smul, Pi.smul_apply, map_smul]; rfl

theorem Good.thenDo (h : Good F r) {R : Reel} (g : Reel.Good R s) :
    Good (F.thenDo R) (r+s) where
  same a := congrArg R (h.same a)
  shift τ t s := congrArg R (h.shift τ t s)
  film a := g.film ⟨a.width,a.thick⟩ (h.film a)
  price a b c := (g.price a.width ((h.film a).at_time b) (h.price a b c)).mono (by rw [add_mul]; linarith)
  joint {C B} _ {p T τ} a l := by
    cases isEmpty_or_nonempty C
    · exact (LiftsOn.const (0:K)).congr (fun z => isEmptyElim z.1.1)
    rename_i e
    exact g.lift (g:=fun z : C × K => F (τ z.1) z.2) (T:=window T) (a e.some).width
      (fun _ hz => (h.film (a _)).at_time hz) (h.joint a l)

open Reel

variable (d : Drum K)

def mass : Route := read d .time .time
def flux (i : Fin 3) : Route := read d (.angle i) .time
def curl : Route := -∑ i, (flux d i).thenDo (rot i)
def voltage : Route := ((mass d).thenDo (invLap 1)).thenDo (invLap 0)
def magnet : Route := ((curl d).thenDo (invLap 1)).thenDo (invLap 0)
def charge : Route := (mass d).thenDo (project 0)
def moment : Route := (curl d).thenDo (project 1)

theorem curl_eq (τ t) : curl d τ t = -∑ i, rot i (flux d i τ t) := by
  rw [curl, LinearMap.neg_apply, Pi.neg_apply, LinearMap.sum_apply, Finset.sum_apply]
  rfl

variable [FrameTheory] [KmanTheory] {d} (hd : d.Framed)
include hd

theorem mass_good : Good (mass d) 0 := read_good hd _ _
theorem flux_good (i) : Good (flux d i) 0 := read_good hd _ _

theorem voltage_good [KS2.SphereTheory] : Good (voltage d) 0 := by
  simpa only [voltage, add_zero] using ((mass_good hd).thenDo (inv_good 1)).thenDo (inv_good 0)

theorem charge_good [KS2.Peter] : Good (charge d) 0 := by
  simpa only [charge, add_zero] using (mass_good hd).thenDo (proj_good 0)

variable [ArcTheory]

theorem curl_good : Good (curl d) 1 := by
  have h i := (flux_good hd i).thenDo (rot_good i)
  simp only [zero_add] at h
  rw [curl, Fin.sum_univ_three]
  exact (((h _).add (h _)).add (h _)).neg

theorem magnet_good [KS2.SphereTheory] : Good (magnet d) 1 := by
  simpa only [magnet, add_zero] using ((curl_good hd).thenDo (inv_good 1)).thenDo (inv_good 0)

theorem moment_good [KS2.Peter] : Good (moment d) 1 := by
  simpa only [moment, add_zero] using (curl_good hd).thenDo (proj_good 1)

end Route

def axisPt (i : Fin 3) : KS2 := ⟨Pi.single i 1, by simp⟩

open Route

@[expose] def shuttle (d : Drum K) : Shuttle where
  pot :=
    { toFun := fun τ x => ((grow (voltage d τ) x, grow (magnet d τ) x), 0)
      map_add' := fun _ _ => by
        funext x
        simp only [map_add, Pi.add_apply]
        exact Prod.ext rfl (add_zero _).symm
      map_smul' := fun _ _ => by
        funext x
        simp only [map_smul, Pi.smul_apply]
        exact Prod.ext rfl (smul_zero _).symm }
  charge :=
    { toFun := fun τ => (charge d τ 0 (axisPt 0), fun i => (2:K)⁻¹ * moment d τ 0 (axisPt i))
      map_add' := fun _ _ => by
        simp only [map_add, Pi.add_apply, mul_add]; rfl
      map_smul' := fun _ _ => by
        simp only [map_smul, Pi.smul_apply]
        exact Prod.ext rfl (funext fun i => mul_left_comm ..) }

namespace ShuttleFacts

variable (d : Drum K) {τ σ : Signal}

theorem pot_eq (τ x) :
    (shuttle d).pot τ x = ((grow (voltage d τ) x, grow (magnet d τ) x), 0) := rfl

theorem charge_eq (τ) :
    (shuttle d).charge τ =
      (charge d τ 0 (axisPt 0), fun i => (2:K)⁻¹ * moment d τ 0 (axisPt i)) := rfl

theorem support (τ x) (h : srad x ∉ Icc 1 2) : (shuttle d).pot τ x = 0 := by
  rw [pot_eq, grow_off _ h, grow_off _ h]; rfl

theorem inv_two : Price 0 ((2:K)⁻¹) := Price.one.of_abs_le (by norm_num)

variable [FrameTheory] [KmanTheory] [ArcTheory] {d} (hd : d.Framed)
include hd

section
variable [KS2.SphereTheory]

theorem sameTime (x) (e : (wall {x 0}).EqOn τ σ) :
    (shuttle d).pot τ x = (shuttle d).pot σ x := by
  simp only [pot_eq, grow_eq, (voltage_good hd).same e, (magnet_good hd).same e]

theorem shift (τ t x) :
    (shuttle d).pot τ (shiftT t x) = (shuttle d).pot (fun y => τ (shiftT t y)) x := by
  simp only [pot_eq, grow_eq, srad, north, shiftT, ksp_ktx, ktx_zero]
  rw [(voltage_good hd).shift, (magnet_good hd).shift]; rfl

theorem hol [ElemTheory] (h : Ready p T τ) (hx : x 0 ∈ T) :
    Hol ((shuttle d).pot τ) (disc p x) :=
  have w : Wide p T := ⟨h.width, h.thick⟩
  ((grow_hol w ((voltage_good hd).film h) hx).pair
    (grow_hol w ((magnet_good hd).film h) hx)).pair (.const _)

theorem price (h : Ready p T τ) (hx : x 0 ∈ T) (g : ∀ y ∈ wall {x 0}, Price q (τ y)) :
    Price (q-p) ((shuttle d).pot τ x) := by
  have a := (voltage_good hd).price h hx g
  have b := (magnet_good hd).price h hx g
  rw [one_mul] at b
  rw [pot_eq]
  exact ⟨⟨grow_price (a.mono (by linarith [h.width])), grow_price b⟩, .zero⟩

end

section
variable [KS2.Peter]

theorem sameZero (e : (wall {0}).EqOn τ σ) :
    (shuttle d).charge τ = (shuttle d).charge σ := by
  simp only [charge_eq, (charge_good hd).same e, (moment_good hd).same e]

theorem charge_price (h : Ready p T τ) (hx : 0 ∈ T) (g : ∀ y ∈ wall {0}, Price q (τ y)) :
    Price (q-p) ((shuttle d).charge τ) := by
  have a := (charge_good hd).price h hx g
  have b := (moment_good hd).price h hx g
  rw [charge_eq]
  exact ⟨(a _).mono (by linarith [h.width]), fun i => (inv_two.mul (b _)).mono (by simp)⟩

end

omit [FrameTheory] [KmanTheory] [ArcTheory] hd in
theorem lift_zero {T : I → Set K} {f : I → Page} (h : Joint T f) (x) :
    LiftsOn (fun i => f i 0 x) {i | 0 ∈ T i} := by
  have m : LiftsOn (fun i => ((i,(0:K)),x)) {i | 0 ∈ T i} :=
    .pair (.pair .id (.const _)) (.const _)
  have a := h.comp m (fun _ hz => ⟨hz,trivial⟩)
  exact a

theorem lifts_joint [KS2.SphereTheory] [KS2.Peter] {T : I → Set K} {τ : I → Signal}
    (h : ∀ i, Ready p (T i) (τ i))
    (l : LiftsOn (Function.uncurry τ) {v | v.2 ∈ wall (T v.1)}) :
    LiftsOn (fun v : I × KV 4 => (shuttle d).pot (τ v.1) v.2) {v | v.2 0 ∈ T v.1} ∧
      LiftsOn (fun i => (shuttle d).charge (τ i)) {i | 0 ∈ T i} := by
  have a := grow_joint ((voltage_good hd).joint h l)
  have b := grow_joint ((magnet_good hd).joint h l)
  refine ⟨(a.pair b).pair (.const _), ?_⟩
  simp only [charge_eq]
  have m := lift_zero ((charge_good hd).joint h l)
  have n := lift_zero ((moment_good hd).joint h l)
  exact (m _).pair (.pi (fun _ => (LiftsOn.const _).mul (n _)))

end ShuttleFacts

/-! ## Sphere slices of a Stand

Here we lay the bridge between the raw construction and the intrinsic
calculus. We have full sphere slices at times in some T. Each element of
the Stand algebra is then intrinsically a film; angular operators give
endomorphisms of the algebra as a vector space.
-/

namespace Stand

def region {d : Drum K} (hd : d.Framed) (w : Wide p T) : Stand where
  d := d
  framed := hd
  S := wall T
  around _ h := around_of_wall h.1
  p := p
  width := w.width
  thick hx hy g := ⟨g.trans hx.1, w.thick _ hx.2 ((mem_disc.mp hy).apply 0)⟩
  lifting := True

structure Full (s : Stand) (T : Set K) : Prop where
  surface : s.S = wall T
  wide : Wide s.p T
  lifting : s.lifting

theorem region_full {d : Drum K} (hd : d.Framed) (w : Wide p T) :
    (region hd w).Full T := ⟨rfl,w,trivial⟩

namespace Full

variable {s : Stand} (w : s.Full T) {t : K}
include w

theorem mem (x : s.S) : x.val ∈ wall T := w.surface ▸ x.property

theorem seat [FrameTheory] (x : s.S) : Seat s.d x := Seat.of_wall s.framed (w.mem x).1

def atPt (ht : t ∈ T) (n : KS2) : s.S := ⟨place t n,w.surface.symm ▸ place_mem ht _⟩

def slice (ht : t ∈ T) : s.R →ₐ[K] Leaflet where
  toFun a n := ev (w.atPt ht n) a
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

theorem at_all {P : s.S → Prop} (h : ∀ t (ht : t ∈ T) n, P (w.atPt ht n)) (x) : P x :=
  have e : w.atPt (w.mem x).2 (north x) = x := Subtype.ext (place_north (w.mem x).1)
  e ▸ h _ (w.mem x).2 (north x)

theorem slice_ext {a b : s.R} (h : ∀ t (ht : t ∈ T), w.slice ht a = w.slice ht b) : a = b :=
  ext (w.at_all (fun t ht n => congrFun (h t ht) n))

variable [KmanTheory]

theorem film (a : s.R) :
    ∃ f : Page, Film s.p T f ∧ ∀ t (ht : t ∈ T), w.slice ht a = f t := by
  obtain ⟨f,h⟩ := exists_show a
  refine ⟨_,sample_film w.wide (f:=f) ?_ ?_,fun t ht => funext fun n => (h.eval (w.atPt ht n)).symm⟩
  · rw [← w.surface]
    exact h.good.lifts w.lifting
  · rw [← w.surface]
    exact fun _ hx => h.hol hx

theorem smooth (ht : t ∈ T) (a) : RegularZ s.p (w.slice ht a) univ := by
  obtain ⟨_,h,e⟩ := w.film a
  rw [e t ht]
  exact h.at_time ht

variable [ElemTheory]

theorem good_grow {f} (h : Film s.p T f) : s.Good (grow f) :=
  ⟨fun {x} hx => grow_hol w.wide h (w.mem ⟨x,hx⟩).2, fun _ =>
    (grow_lift h).mono (fun x hx => (w.mem ⟨x,hx⟩).2)⟩

theorem shows_grow {f} (h : Film s.p T f) {a : s.R}
    (e : ∀ t (ht : t ∈ T), w.slice ht a = f t) :
    Shows (grow f) a :=
  ⟨(w.good_grow h).hol,w.at_all (fun t ht n => (grow_place f t n).trans (congrFun (e t ht).symm n))⟩

theorem act_exists {R : Reel} {d} (h : Reel.Good R d) :
    ∃ L : s.R →ₗ[K] s.R, ∀ t (ht : t ∈ T) a, w.slice ht (L a) = R (w.slice ht a) := by
  have e (a) : ∃ b, ∀ t (ht : t ∈ T), w.slice ht b = R (w.slice ht a) := by
    obtain ⟨f,g,k⟩ := w.film a
    refine ⟨(w.good_grow (h.film w.wide g)).pack, fun t ht => ?_⟩
    rw [k t ht]
    exact funext fun n => grow_place (fun t => R (f t)) t n
  choose L g using e
  refine ⟨⟨⟨L,fun _ _ => ?_⟩,fun c a => ?_⟩, fun t ht a => g a t ht⟩
  · exact w.slice_ext (fun _ ht => by rw [map_add, g, g, g, map_add, map_add])
  · change L (c • a) = c • L a
    exact w.slice_ext (fun _ ht => by rw [map_smul, g, g, map_smul, map_smul])

open Classical in
def act (R : Reel) : s.R →ₗ[K] s.R :=
  if h : ∃ L : s.R →ₗ[K] s.R, ∀ t (ht : t ∈ T) a, w.slice ht (L a) = R (w.slice ht a)
    then h.choose else 0

def P (l : ℕ) := w.act (Reel.project l)
def V (l : ℕ) := w.act (Reel.invLap l)

def potential (a) := w.V 0 (w.V 1 a)

theorem slice_act {R : Reel} {d} (h : Reel.Good R d) (ht : t ∈ T) (a) :
    w.slice ht (w.act R a) = R (w.slice ht a) := by
  rw [act, dite_eq_left (w.act_exists h)]
  exact (w.act_exists h).choose_spec ..

theorem slice_P [KS2.Peter] (ht : t ∈ T) (l a) :
    w.slice ht (w.P l a) = KS2.project l (w.slice ht a) :=
  (w.slice_act (Reel.proj_good l) ht a).trans (Reel.proj_eq _ (w.smooth ht a).smoothZ)

theorem slice_V [KS2.SphereTheory] (ht : t ∈ T) (l a) :
    w.slice ht (w.V l a) = KS2.rev l (w.slice ht a) :=
  (w.slice_act (Reel.inv_good l) ht a).trans (Reel.inv_eq _ (w.smooth ht a).smoothZ)

end Full

/-! ## Angular differentiation on the slices -/

variable [KmanTheory] [ArcTheory]

omit [KmanTheory] [ArcTheory] in
private theorem sq_dif (x v : KV 3) :
    HasDifZ (fun y => krad y ^ 2) x v (2*(x ⬝ᵥ v)) := by
  have h (i : Fin 3) : HasDifZ (fun y => y i * y i) x v (2 * (x i * v i)) :=
    have hi : HasDifZ (fun y => y i) x v (v i) := HasDifZ.id.apply i
    (hi.mul hi).congr_value (by ring)
  simp only [krad_sq, dotProduct, Finset.mul_sum]
  exact HasDifZ.sum (fun i _ => h i)

theorem sphere_dif {n : KS2} {v} (h : n.val ⬝ᵥ v = 0) :
    HasDifZ (fun a => (KSph.toSph a).val) n.val v v := by
  have hn := exactPrice_ksph_val n
  have h₁ : HolAt krad n.val :=
    ⟨_,((tightZ_krad 3).regularZ le_rfl).hol _ hn⟩
  have hp := (tightZ_ksph_val 2).hol_univ.comp
    (((tightZ_toSph 2).regularZ le_rfl).hol _ hn) (mapsTo_univ ..)
  have h₂ : HolAt (fun a => (KSph.toSph a).val) n.val := ⟨_,hp⟩
  have g : HasDifZ krad n.val v 0 := by
    have e := ((h₁.hasDifZ v).pow 2).uniq (sq_dif _ _)
    rw [KSph.krad_val,h] at e
    exact (h₁.hasDifZ v).congr_value (by simpa using e)
  have l := g.smul (h₂.hasDifZ v)
  simp only [KSph.krad_smul_toSph, KSph.krad_val, zero_smul, zero_add, one_smul] at l
  exact (h₂.hasDifZ v).congr_value (l.uniq HasDifZ.id)

variable [FrameTheory]

theorem place_dif (t) {n : KS2} {v} (h : n.val ⬝ᵥ v = 0) :
    HasDifZ (fun a => place t (KSph.toSph a)) n.val v
      (∑ i, v i • Wall.tangent (place t n) i) := by
  let p := Silk.pole (around_of_wall (place_zero t n))
  have e : ∑ i, v i • p.Q i = v := by
    change v ᵥ* p.Q = v
    rw [← mulVec_transpose, p.QT]
    exact Pole.Tan.proj (by change sdir (place t n) ⬝ᵥ v = 0; rw [sdir_place]; exact h)
  apply hasDifZ_pi_iff.mpr
  intro i
  simp only [Wall.tangent, Finset.sum_apply, Pi.smul_apply, rad_place]
  induction i using Fin.cases with
  | zero =>
    simp only [ktx_zero, smul_zero, Finset.sum_const_zero]
    exact .const _
  | succ j =>
    simp only [ktx_succ]
    refine (((sphere_dif h).const_smul radius).apply j).congr_value ?_
    simp only [Pi.smul_apply, smul_comm _ radius, ← Finset.smul_sum]
    have g := congrArg (fun v : Vec K => radius • v j) e.symm
    simp only [Finset.sum_apply, Pi.smul_apply] at g
    exact g

theorem rot_place {t n} {f : KV 4 → K} (hf : HolAt f (place t n)) (i) :
    Wall.starGrad f (place t n) i = kRderiv i (fun y => f (place t y)) n := by
  have e : kRframe i n = crossProduct (Pi.single i 1) n.val := by
    rw [cross_apply]; funext j; fin_cases j <;> rfl
  have a : n.val ⬝ᵥ kRframe i n = 0 := by rw [e]; exact dot_cross_self ..
  have h₁ : HolAt f (place t (KSph.toSph n.val)) := by simpa [KSph.toSph_val_self]
  have g := ((place_dif t a).comp h₁).difZ
  rw [KSph.toSph_val_self] at g
  rw [Wall.starGrad, sdir_place, kRderiv, g]
  change _ = hf.difZLinear _
  simp only [map_sum, map_smul]
  change _ = kRframe i n ⬝ᵥ Wall.grad f (place t n)
  rw [e, dotProduct_comm, triple_product_permutation]
  simp

variable [TransferTheory] [FilterTheory]

theorem Full.slice_rot {s : Stand} (w : s.Full T) {t} (ht : t ∈ T) (a i) :
    w.slice ht (s.cyl.star (s.cyl.grad a) i) = kRderiv i (w.slice ht a) := by
  obtain ⟨f,h⟩ := exists_show a
  have e : w.slice ht a = fun n => f (place t n) := funext fun n => (h.eval (w.atPt ht n)).symm
  rw [e]
  exact funext fun n =>
    ((h.grad.star i).eval (w.atPt ht n)).symm.trans (rot_place (h.at_x (w.atPt ht n)) _)

end Stand

namespace Cyl

variable {A : Type} [CommRing A] [Algebra K A] (c : Cyl A)

theorem div_star {u} (h : c.Tan u) :
    c.div (c.star u) = -∑ i, c.star (c.grad (u i)) i := by
  rw [← cov_trace, cov_star c h, cov, c.JT, Matrix.mul_neg, Matrix.mul_assoc,
    c.QJ, trace_neg, trace_mul_comm]
  rfl

theorem div_rot {u} (h : c.Tan u) :
    c.div u = ∑ i, c.star (c.grad (c.star u i)) i := by
  rw [← neg_inj, ← div_star c (c.star_tan u), star_star c h, map_neg]

end Cyl

omit [Zoom] in
theorem Pole.Plane.col {A : Type} [CommRing A] {p : Pole A} {M} (h : p.Plane M) (i) :
    p.Tan (M.col i) := by
  simpa using h.tan (Pi.single i 1)

namespace Stand.Full

variable [FrameTheory] [ArcTheory] [KmanTheory] [TransferTheory] [FilterTheory]
variable {s : Stand} (w : s.Full T) {t : K}

theorem slice_lap (ht : t ∈ T) (a) :
    w.slice ht (s.cyl.lap a) = KS2.lap (w.slice ht a) := by
  rw [Cyl.lap_eq, Cyl.div_rot s.cyl (s.cyl.grad_tan _)]
  simp only [map_sum, w.slice_rot, KS2.lap]

/-! ## Spectral identities

Now we identify the low-mode obstructions in scalar and tensor calculus.
We mainly need:
* `dot_P`: projectors commute with displayed time, just from eigenspace
  and image splitting with respect to lap minus eigenvalue.
* `potential_eq`: our inverse recovers every mode but the low ones.
* `kill_double`: a trace-free tensor can't source the dipole by double
  divergence. For this we identify dipole coefficients as means; divergence
  averages to zero by writing it in terms of rotations.
-/

variable [ElemTheory] [KS2.Peter]

def eig (l : ℕ) : K := -(l:K)*(l+1)

theorem P_lap (l a) : w.P l (s.cyl.lap a) = eig l • w.P l a := by
  refine w.slice_ext (fun _ ht => ?_)
  rw [map_smul, w.slice_P, w.slice_P, w.slice_lap]
  exact (KS2.Peter.forTarget K).project_eigen (w.smooth ht a).smoothZ _

omit [FrameTheory] [ArcTheory] [TransferTheory] [FilterTheory] in
theorem degree (ht : t ∈ T) (l : ℕ) (a) : KS2.HasDegree l (w.slice ht (w.P l a)) := by
  rw [w.slice_P]
  exact (KS2.Peter.forTarget K).project_deg (w.smooth ht a).liftsOn _

theorem lap_P (l a) : s.cyl.lap (w.P l a) = eig l • w.P l a := by
  have hl : (l:K) ∈ KS2.labels := ⟨by positivity, IntK.natCast _⟩
  refine w.slice_ext (fun _ ht => ?_)
  rw [map_smul, w.slice_lap]
  exact (((KS2.Peter.forTarget K).deg_iff hl).mp (w.degree ht l a)).2

variable [KS2.SphereTheory]

theorem split (l a) :
    a = s.cyl.lap (w.V l a) - eig l • w.V l a + w.P l a := by
  rw [← sub_eq_iff_eq_add]
  refine w.slice_ext (fun _ ht => ?_)
  rw [map_sub, map_sub, map_smul, w.slice_lap, w.slice_P, w.slice_V, eig, neg_mul, neg_smul,
    sub_neg_eq_add]
  exact ((KS2.SphereTheory.revOn l K).lap_rev (w.smooth ht a).smoothZ).symm

theorem split' (l a) :
    a = w.V l (s.cyl.lap a - eig l • a) + w.P l a := by
  rw [← sub_eq_iff_eq_add]
  refine w.slice_ext (fun _ ht => ?_)
  rw [map_sub, w.slice_V, map_sub, map_smul, w.slice_lap, w.slice_P, eig, neg_mul, neg_smul,
    sub_neg_eq_add]
  exact ((KS2.SphereTheory.revOn l K).rev_lap (w.smooth ht a).smoothZ).symm

theorem P_comm (L : s.R →ₗ[K] s.R) (h : ∀ a, L (s.cyl.lap a) = s.cyl.lap (L a)) (l a) :
    w.P l (L a) = L (w.P l a) := by
  calc
    _ = w.P l (L (w.P l a)) := by
      conv_lhs => rw [w.split l a]
      rw [map_add, map_sub, map_smul, h, map_add, map_sub, map_smul, w.P_lap, sub_self, zero_add]
    _ = _ := by
      have e := w.split' l (L (w.P l a))
      rw [← h, w.lap_P, map_smul, sub_self, map_zero, zero_add] at e
      exact e.symm

theorem split₀ (a) : a = w.V 0 (s.cyl.lap a) + w.P 0 a := by
  simpa [eig] using w.split' 0 a

theorem dot_P (l a) : s.cyl.dot (w.P l a) = w.P l (s.cyl.dot a) :=
  (w.P_comm _ s.cyl.dot_lap l a).symm

omit [FrameTheory] [ArcTheory] [TransferTheory] [FilterTheory] [KS2.SphereTheory] in
theorem P₀P₁ (a) : w.P 0 (w.P 1 a) = 0 := by
  refine w.slice_ext (fun _ ht => ?_)
  rw [map_zero, w.slice_P, (KS2.Peter.forTarget K).project_of_deg (w.degree ht _ _)]
  simp

theorem lap_V₀ (a) : s.cyl.lap (w.V 0 a) = a - w.P 0 a := by
  simpa [eig] using (sub_eq_iff_eq_add.mpr (w.split 0 a)).symm

theorem potential_eq (a) :
    -s.cyl.lap (s.cyl.helm (w.potential a)) = a - w.P 1 a - w.P 0 a := by
  have c b : s.cyl.lap (w.V 0 b) = w.V 0 (s.cyl.lap b) := by
    rw [w.lap_V₀, sub_eq_iff_eq_add.mpr (w.split₀ b)]
  have g : s.cyl.lap (w.V 1 a) + (2:K) • w.V 1 a = a - w.P 1 a := by
    have e := (sub_eq_iff_eq_add.mpr (w.split 1 a)).symm
    rw [show eig 1 = -2 by norm_num [eig], neg_smul, sub_neg_eq_add] at e
    exact e
  rw [← map_neg, potential, Cyl.helm, c, neg_sub, sub_neg_eq_add, add_comm, ← map_smul, ← map_add,
    g, w.lap_V₀, map_sub, w.P₀P₁, sub_zero]
omit [KS2.SphereTheory]

omit [FrameTheory] [ArcTheory] [TransferTheory] [FilterTheory] in
theorem P₀_slice {t} (ht : t ∈ T) (a) : ∃ b, w.slice ht (w.P 0 a) = fun _ => b :=
  (KS2.Peter.forTarget K).deg_zero.mp (by simpa only [Nat.cast_zero] using w.degree ht 0 a)

theorem P₀_rot (a i) : w.P 0 (s.cyl.star (s.cyl.grad a) i) = 0 := by
  refine w.slice_ext (fun _ ht => ?_)
  rw [map_zero, w.slice_P, w.slice_rot,
    ← (KS2.Peter.forTarget K).kRderiv_project (w.smooth ht a).smoothZ, ← w.slice_P]
  obtain ⟨b,e⟩ := w.P₀_slice ht a
  rw [e]
  funext n
  exact (HasDifZ.const b).difZ

theorem P₀_div {u} (h : s.cyl.Tan u) : w.P 0 (s.cyl.div u) = 0 := by
  rw [s.cyl.div_rot h, map_sum]
  simp [w.P₀_rot]

theorem P₀_mean {u} (h : s.cyl.Tan u) (i) :
    w.P 0 (u i) = -w.P 0 (s.cyl.n i * s.cyl.div u) := by
  have ht : s.cyl.Tan (s.cyl.n i • u) := by rw [Pole.Tan, dotProduct_smul, h, smul_zero]
  have e := w.P₀_div ht
  have d : s.cyl.Q i ⬝ᵥ u = u i := congrFun h.proj i
  rw [Cyl.div_mul, map_add, Cyl.grad_n, d] at e
  exact eq_neg_of_add_eq_zero_right e

omit [FrameTheory] [ArcTheory] [TransferTheory] [FilterTheory] in
theorem P₁_repr {t} (ht : t ∈ T) (a) (n : KS2) :
    w.slice ht (w.P 1 a) n =
      n.val ⬝ᵥ fun i => w.slice ht (w.P 1 a) (axisPt i) := by
  obtain ⟨v,e⟩ := (KS2.Peter.forTarget K).deg_one.mp (by simpa only [Nat.cast_one] using w.degree ht 1 a)
  change w.slice ht (w.P 1 a) = fun x => x.val ⬝ᵥ v at e
  simp [e, axisPt]

omit [KmanTheory] [ElemTheory] [KS2.Peter] in
theorem slice_n {t} (ht : t ∈ T) (n) (i) : w.slice ht (s.cyl.n i) n = n.val i :=
  ((s.n_show i).eval (w.atPt ht n)).symm.trans (congrFun (sdir_place t n) i)

theorem P₁_moment {t} (ht : t ∈ T) (a i) :
    w.slice ht (w.P 1 a) (axisPt i) =
      3 * w.slice ht (w.P 0 (s.cyl.n i * a)) (axisPt i) := by
  suffices e : w.slice ht (w.P 1 a) (axisPt i) =
      w.slice ht (w.P 0 ((3:K) • (s.cyl.n i * a))) (axisPt i) by
    rw [e, map_smul, map_smul]; rfl
  rw [w.slice_P, w.slice_P, map_smul, map_mul, KS2.project, KS2.project]
  refine congrArg _ (funext fun y => ?_)
  simp only [KS2.kernel, Nat.cast_zero, Nat.cast_one, Pi.smul_apply, Pi.mul_apply, w.slice_n]
  rw [show (axisPt i).val ⬝ᵥ y.val = y.val i by simp [axisPt],
    KS2.Peter.legendre_zero _ (KSph.abs_le_one y i),
    KS2.Peter.legendre_linear _ (KSph.abs_le_one y i)]
  simp only [smul_eq_mul]
  ring

theorem kill_double {M} (h : s.cyl.STF M) :
    w.P 1 (s.cyl.div (s.cyl.delta M)) = 0 := by
  have e i := w.P₀_mean (s.cyl.delta_tan h) i
  simp only [Cyl.delta_eq, w.P₀_div (h.col _)] at e
  refine w.slice_ext (fun t ht => ?_)
  have m i := neg_eq_zero.mp (e i).symm
  funext n
  rw [w.P₁_repr]
  simp [w.P₁_moment, m]

end Stand.Full

end

/-!
# Repair of almost-TT fields — balance estimates

On any full wall cylinder, prescribe central charges, pass energy and curl
through the angular pseudoinverses, and apply the differential synthesis
(`soft`). This gives an exact TT field; we estimate the difference from the
input.

For high modes we have angular elliptic recovery from energy and curl.
For low modes we propagate along cylinder time: charges (energy monopole
and curl dipole) are approximately constant; energy dipole and momentum
divergence dipole approximately satisfy the harmonic oscillator.

All estimates are in prices (no need to norm a large function space).

For comparison with the two situations in the target API:
* On a slab quiet at some time, take zero central charges. At that time
  smallness passes to angular derivatives and all the initial conditions
  are small.
* On a symmetric loop, use the central charges of the projection.
  This sets the differences in energy monopole and curl dipole to
  exactly zero at body time zero. The same holds at all integer (in K)
  multiples of the period by periodicity and the beat condition on
  the drum. And there's no energy dipole, by antipodal symmetry.

All of this is about the decoded fields on the cylinder. Returning to
an ambient tensor, we also have its small trace error. In the end the
cost is covered by ten derivatives and the duration, as needed
(`good`, `weave`).
-/

section

open ZoomCalc Matrix

open Set AxK Drums
variable [Zoom]

namespace Stand
variable {s : Stand} {q : ℝ}

instance : Prices s.R where
  price q a := ∀ x, Price q (ev x a)
  mono h e x := (h x).mono e
  close h x := .close (fun _ e => h _ e x)

instance : PriceGroup s.R where
  zero _ := Price.zero
  add h g x := (h x).add (g x)
  neg h x := (h x).neg
  sep h := ext (fun x => PriceGroup.sep (fun q => h q x))

instance : PriceMul s.R := ⟨fun h g x => (h x).mul (g x)⟩
instance : PriceSMul K s.R := ⟨fun h g x => h.smul (g x)⟩
instance : PriceOne s.R := ⟨fun _ => Price.one⟩

theorem price_valV {u : Vec s.R} (h : Price q u) (x) : Price q (valV x u) := fun i => h i x

theorem price_valM {W : Mat s.R} (h : Price q W) (x) : Price q (valM x W) := fun i j => h i j x

theorem price_hat {u : Vec s.R} (h : Price q u) : Price q (hat u) := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact Price.zero
  · exact (h 2).neg
  · exact h 1
  · exact h 2
  · exact Price.zero
  · exact (h 0).neg
  · exact (h 1).neg
  · exact h 0
  · exact Price.zero

variable [FrameTheory] [ArcTheory] [TransferTheory] [FilterTheory]

theorem price_n (s : Stand) : Price 0 s.cyl.n := by
  intro i x
  change Price _ (ev x (s.n i))
  rw [← (s.n_show i).eval]
  exact FrameTheory.velvet.direction.price (s.around x.property) i

theorem price_J (s : Stand) : Price 0 s.cyl.J := price_hat s.price_n

theorem price_Q (s : Stand) : Price 0 s.cyl.Q := by
  intro i j x
  rw [← (s.showQ i j).eval]
  exact FrameTheory.velvet.roundQ.price (s.around x.property) i j

theorem price_B (s : Stand) : Price 0 s.cyl.B := by
  have hr : Price 0 (rotGen : Mat K) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      first | exact Price.zero | exact Price.one | exact Price.one.neg
  have hb : Price 0 (rateB s.d) :=
    (s.framed.rate_inv.smul (s.framed.spin.smul hr)).mono (by simp)
  exact fun i j _ => hb i j

theorem price_der {a : s.R} (h : Price q a) (l : Letter) :
    Price (q-s.p) (s.der l a) := by
  obtain ⟨f,t⟩ := exists_show a
  intro x
  rw [← (t.der l).eval]
  refine l.price s.framed (s.around x.property) s.width (t.hol x.property) (fun y hy e => ?_)
  rw [show y = (⟨y,s.thick x.property hy e⟩ : s.S).val from rfl, t.eval]
  exact h _

theorem price_star {u} (h : Price q u) : Price q (s.cyl.star u) :=
  (s.price_J.mulVec h).mono (by simp)

theorem price_grad {a} (h : Price q a) : Price (q-s.p) (s.cyl.grad a) :=
  fun i => price_der h (.angle i)

theorem price_div {u} (h : Price q u) : Price (q-s.p) (s.cyl.div u) := by
  rw [Cyl.div_eq]
  exact .sum (fun i _ => price_der (h i) (.angle i))

theorem price_dot {a} (h : Price q a) : Price (q-s.p) (s.cyl.dot a) :=
  price_der h .time

theorem price_dotV {u} (h : Price q u) : Price (q-s.p) (s.cyl.dotV u) :=
  .add (fun i => price_der (h i) .time) ((s.price_B.mulVec h).mono (by linarith [s.width]))

/-! ## The almost-TT equations -/

local notation "half" => (2 : K)⁻¹

structure Approx (q : ℝ) (y : Facet s.R) : Prop where
  tan : s.cyl.Tan y.2.1
  stf : s.cyl.STF y.2.2
  energy : Price q (s.cyl.dot y.1 - s.cyl.div y.2.1)
  momentum : Price q (s.cyl.dotV y.2.1 - (s.cyl.delta y.2.2 + half • s.cyl.grad y.1))

def magnetic (y : Facet s.R) := s.cyl.div (s.cyl.star y.2.1)

variable {y : Facet s.R}

theorem Approx.sub (h : Approx q y) {t} (g : s.cyl.TT t) : Approx q (y-t) := by
  constructor
  · rw [Pole.Tan, Prod.snd_sub, Prod.fst_sub, dotProduct_sub, h.tan, g.tan, sub_zero]
  · rw [Pole.stf_iff, Prod.snd_sub, Prod.snd_sub, map_sub, h.stf.tf_fix, g.stf.tf_fix]
  · simpa [g.energy] using h.energy
  · simp only [Prod.fst_sub, Prod.snd_sub, map_sub, g.momentum, s.cyl.divM_eq g.stf,
      smul_sub, sub_add_sub_comm, sub_sub_sub_cancel_right]
    exact h.momentum

theorem Approx.mono (h : Approx q y) {r} (e : r ≤ q) : Approx r y :=
  ⟨h.tan, h.stf, h.energy.mono e, h.momentum.mono e⟩

namespace Full
variable {T : Set K} (w : s.Full T) {t : K}

section
omit [FrameTheory] [ArcTheory] [TransferTheory] [FilterTheory]

theorem price_slice (ht : t ∈ T) {a} (h : Price q a) : Price q (w.slice ht a) :=
  fun n => h (w.atPt ht n)

theorem price_all {a} (h : ∀ t (ht : t ∈ T), Price q (w.slice ht a)) : Price q a :=
  w.at_all (fun t ht n => h t ht n)

variable [KmanTheory] [ElemTheory]

theorem price_slice_P [KS2.Peter] (l) (ht : t ∈ T) {a} (h : Price q (w.slice ht a)) :
    Price q (w.slice ht (w.P l a)) := by
  rw [P, w.slice_act (Reel.proj_good l)]
  simpa using (Reel.proj_good l).price s.width (w.smooth ht _) h

theorem price_P [KS2.Peter] (l) {a} (h : Price q a) : Price q (w.P l a) :=
  w.price_all (fun _ ht => w.price_slice_P _ ht (w.price_slice ht h))

theorem price_V [KS2.SphereTheory] (l) {a} (h : Price q a) : Price q (w.V l a) := by
  apply w.price_all
  intro t ht
  rw [V, w.slice_act (Reel.inv_good l)]
  simpa using (Reel.inv_good l).price s.width (w.smooth ht _) (w.price_slice ht h)

end

variable [KmanTheory] [ElemTheory]
variable [KS2.Peter] [KS2.SphereTheory]
include w

/-! ## High mode recovery

The Hodge-type estimates amount to scalar sphere pseudoinverses.
For a tangent vector, divergence and rotated divergence control
the componentwise Laplacian *and the mean* (the `P₀_mean` identity).
For an STF field, just use this for each column, since divergence
commutes with the quarter turn.

Thus control of energy and curl of an approximately TT field gives
full control: first recover the vector field, then the STF field.
-/

theorem recover_vec {u} (h : s.cyl.Tan u)
    (a : Price q (s.cyl.div u)) (b : Price q (s.cyl.div (s.cyl.star u))) :
    Price (q-s.p) u := by
  have z := s.width
  have hL : Price (q-s.p) (s.cyl.lapV u) := by
    rw [s.cyl.lapV_eq h, two_smul]
    have h₁ : Price (q-s.p) (s.cyl.div u • s.cyl.n) := (a.smul s.price_n).mono (by linarith)
    exact ((price_grad a).sub (price_star (price_grad b))).sub (h₁.add h₁)
  intro i
  rw [w.split₀ (u i), w.P₀_mean h i]
  exact (w.price_V _ (hL i)).add ((w.price_P _ ((s.price_n i).mul a)).neg.mono (by linarith))

theorem recover_stf {M} (h : s.cyl.STF M) (a : Price q (s.cyl.delta M)) :
    Price (q-s.p) M := by
  have b : Price q (s.cyl.delta (s.cyl.J * M)) := by
    rw [s.cyl.delta_rotated h]; exact price_star a
  exact fun i j => w.recover_vec (h.col j) (a j) (b j) i

theorem recover (h : Approx q y) (a : Price q y.1) (b : Price q (magnetic y)) :
    Price (q-4*s.p) y := by
  have z := s.width
  have d : Price (q-s.p) (s.cyl.div y.2.1) := by
    simpa only [sub_sub_cancel] using
      (price_dot a).sub (h.energy.mono (by linarith))
  have v := w.recover_vec h.tan d (b.mono (by linarith))
  refine ⟨a.mono (by linarith), v.mono (by linarith), ?_⟩
  have m := price_dotV v
  have g := ShuttleFacts.inv_two.smul (price_grad a)
  have e := (m.sub (h.momentum.mono (by linarith))).sub (g.mono (by linarith))
  rw [sub_sub_cancel, add_sub_cancel_right] at e
  exact (w.recover_stf h.stf e).mono (by linarith)

/-! ## The repaired TT field -/

def repair (k : Charges K) (y : Facet s.R) :=
  s.core k + s.cyl.soft (w.potential y.1) (w.potential (magnetic y))

omit [KmanTheory] [KS2.Peter] [KS2.SphereTheory] in
theorem repair_tt (k y) : s.cyl.TT (w.repair k y) :=
  (s.core_tt k).add (s.cyl.soft_tt ..)

def massGap (k : Charges K) (y : Facet s.R) := w.P 0 y.1 - s.C k.1
def spinGap (k : Charges K) (y : Facet s.R) := w.P 1 (magnetic y) - magnetic (s.core k)
def dipole (y : Facet s.R) := w.P 1 y.1
def flux (y : Facet s.R) := w.P 1 (s.cyl.div y.2.1)

theorem repair_price (h : Approx q y) {k}
    (e : Price q (w.massGap k y)) (b : Price q (w.spinGap k y)) (f : Price q (w.dipole y)) :
    Price (q-4*s.p) (y - w.repair k y) := by
  apply w.recover (h.sub (w.repair_tt _ _))
  · have : (y - w.repair k y).1 = w.massGap k y + w.dipole y := by
      change y.1 - (s.C k.1 + -s.cyl.lap (s.cyl.helm (w.potential y.1))) = _
      rw [w.potential_eq, massGap, dipole]
      abel
    rw [this]
    exact e.add f
  · have : magnetic (y - w.repair k y) = w.spinGap k y := by
      have d : w.P 0 (magnetic y) = 0 := w.P₀_div (s.cyl.star_tan _)
      rw [magnetic, repair, Prod.snd_sub, Prod.fst_sub, Prod.snd_add, Prod.fst_add,
        map_sub, map_add, map_sub, map_add, Cyl.soft_magnetic, w.potential_eq, d, sub_zero]
      unfold spinGap magnetic
      abel
    rw [this]
    exact b

/-! ## Evolution of low modes -/

theorem mass_bound (h : Approx q y) (k) :
    Price q (s.cyl.dot (w.massGap k y)) := by
  rw [massGap, map_sub, (s.anchor k.1 k.2).dot_e, sub_zero, w.dot_P]
  have g := w.price_P 0 h.energy
  rwa [map_sub, w.P₀_div h.tan, sub_zero] at g

theorem spin_bound (h : Approx q y) (k) :
    Price (q-s.p) (s.cyl.dot (w.spinGap k y)) := by
  have e : s.cyl.dot (magnetic (s.core k)) = 0 := by
    change s.cyl.dot (s.cyl.div (s.cyl.star (s.cyl.star (s.spin k.2)))) = _
    rw [Cyl.dot_div, Cyl.dot_star, Cyl.dot_star, (s.anchor k.1 k.2).dot_j]
    simp
  rw [spinGap, map_sub, e, sub_zero, w.dot_P, magnetic, Cyl.dot_div, Cyl.dot_star]
  have g := w.price_P 1 (price_div (price_star h.momentum))
  rw [map_sub, map_add, map_smul, map_sub, map_add, map_smul, Cyl.div_curl,
    smul_zero, add_zero, map_sub, ← s.cyl.delta_rotated h.stf, w.kill_double h.stf.rotated,
    sub_zero] at g
  exact g

theorem dipole_bound (h : Approx q y) :
    Price q (s.cyl.dot (w.dipole y) - w.flux y) := by
  rw [dipole, w.dot_P, flux, ← map_sub]
  exact w.price_P _ h.energy

theorem flux_bound (h : Approx q y) :
    Price (q-s.p) (s.cyl.dot (w.flux y) + w.dipole y) := by
  rw [flux, w.dot_P, dipole, Cyl.dot_div]
  have g := w.price_P 1 (price_div h.momentum)
  rw [map_sub, map_add, map_smul, map_sub, map_add, map_smul,
    w.kill_double h.stf, zero_add, ← Cyl.lap_eq, w.P_lap, smul_smul,
    show half * eig 1 = -1 by norm_num [eig], neg_one_smul, sub_neg_eq_add] at g
  exact g

end Full
end Stand
/-! ## Following the cylinder clock

A path for fixed endpoint. Along the path use the mean value theorem
on K, so we need liftability. For an oscillator pair we apply the
adjoint rotation first.
-/

section
open Rigid

def spinYaw (d : Drum K) (t₁ u : K) : Mat K := yaw3 (-(d.spin * (u-t₁)))

def path (d : Drum K) (t₁ : K) (n : KS2) (u : K) : KV 4 :=
  u • dt + boostSpace (spinYaw d t₁ u *ᵥ (radius • n.val))

variable (d : Drum K) (t : K) (n : KS2)

def pathPt (u : K) : KS2 := ⟨spinYaw d t u *ᵥ n.val, by
  have e : spinYaw d t u * (spinYaw d t u)ᵀ = 1 := yaw3_mul_transpose _
  rw [dot_mv, mulVec_mulVec, mul_eq_one_comm.mp e, one_mulVec]
  exact n.property⟩

theorem place_eq (u : K) (x : KS2) :
    place u x = u • dt + boostSpace (radius • x.val) := by
  refine funext (Fin.cases ?_ ?_) <;> simp [place, boostSpace, dt]
  intro i
  right
  fin_cases i <;> rfl

theorem path_place (u : K) : path d t n u = place u (pathPt d t n u) := by
  rw [path, mulVec_smul, place_eq]
  rfl

theorem path_end : path d t n t = place t n := by
  simp [path, spinYaw, yaw_zero, place_eq]

def meridian (t u : K) := place (u-t) (axisPt 0)

theorem meridian_mem (u) : meridian t u ∈ Around := around_of_wall (place_zero ..)

theorem meridian_lift (U) : LiftsOn (meridian t) U := by
  unfold meridian
  simp_rw [place_eq]
  exact ((LiftsOn.id.sub (.const t)).smul (.const _)).add (.const _)

variable [ElemTheory] {d} (hd : d.Framed)

include hd
theorem path_lift (U) : LiftsOn (path d t n) U := by
  have h : LiftsOn (spinYaw d t) U := by
    rw [show spinYaw d t = fun u => unwind d (meridian t u) by
          funext u; rw [spinYaw, unwind, meridian, time_place]]
    exact (cheap_unwind hd).lift.comp (meridian_lift t U) (fun _ _ => meridian_mem ..)
  unfold path
  exact (LiftsOn.id.smul (.const dt)).add ((h.mulVec (.const (radius • n.val))).linear boostSpace)

variable [ArcTheory]

theorem spinYaw_dif (u) :
    HasDifZ (spinYaw d t) u 1 (-(d.turn * spinYaw d t u)) := by
  have h : HasDifZ (meridian t) u 1 dt := by
    unfold meridian
    simp_rw [place_eq]
    exact ((((HasDifZ.id.sub (.const t)).smul (.const _)).add (.const _))).congr_value (by simp)
  refine (h.comp (show HolAt (unwind d) _ from
    ⟨_,(cheap_unwind hd).hol (meridian_mem ..)⟩)).congr_value ?_
  rw [(unwind_dif d _ _).difZ, show dt 0 = 1 from rfl, neg_one_smul]
  rfl

theorem path_dif (u) :
    HasDifZ (path d t n) u 1 (d.rate • Wall.tick d (path d t n u)) := by
  let j := radius • n.val
  let L : Mat K →ₗ[K] Vec K :=
    ⟨⟨fun A => A *ᵥ j, fun _ _ => add_mulVec ..⟩, fun t m => smul_mulVec t m j⟩
  refine ((HasDifZ.id.smul (.const dt)).add
    (((spinYaw_dif t hd u).linear L).linear boostSpace)).congr_value ?_
  rw [show ∀ M, L M = M *ᵥ (radius • n.val) from fun _ => rfl]
  rw [tick_decomp, smul_sub, smul_smul, mul_inv_cancel₀ hd.ne, path_place]
  simp only [one_smul, smul_zero, add_zero, place, ksp_ktx, pathPt,
    neg_mulVec, map_neg]
  rw [← mulVec_mulVec, mulVec_smul (spinYaw d t u), rateB, smul_mulVec, map_smul,
    smul_smul, mul_inv_cancel₀ hd.ne, one_smul, sub_eq_add_neg]

end

theorem traverse [IntegrationTheory] {T : Set K} {q L : ℝ} {f : K → K}
    (hf : LiftsOn f T) (hd : ∀ u ∈ T, ∃ v, HasDifZ f u 1 v ∧ Price q v)
    {t₀ t₁} (hT : uIcc t₀ t₁ ⊆ T) (hL : Price (-L) (t₁ - t₀))
    (start : Price (q-L) (f t₀)) : Price (q-L) (f t₁) := by
  choose! g dg pg using hd
  have step {a b} (lt : a < b) (e : Icc a b ⊆ T) (l : Price (-L) (b-a)) :
      Price (q-L) (f b - f a) := by
    have m : Ioo a b ⊆ T := Ioo_subset_Icc_self.trans e
    obtain ⟨u,h,eq⟩ := mean_valueZ lt (hf.mono e) (fun u hu => dg u (m hu))
    rw [eq, sub_eq_add_neg q]
    exact (pg u (m h)).mul l
  rcases lt_trichotomy t₀ t₁ with h|rfl|h
  · simpa using (step h (Icc_subset_uIcc.trans hT) hL).add start
  · exact start
  · rw [uIcc_comm] at hT
    simpa using start.sub (step h (Icc_subset_uIcc.trans hT) (by simpa using hL.neg))

namespace Stand.Full
variable {s : Stand} {T : Set K} (w : s.Full T)
variable {q L : ℝ} [FrameTheory] [ArcTheory] [TransferTheory] [FilterTheory] [ElemTheory]

theorem follow (t n) (a : s.R) :
    ∃ f : K → K, LiftsOn f T ∧
      (∀ u (hu : u ∈ T), f u = w.slice hu a (pathPt s.d t n u)) ∧
      (∀ u (hu : u ∈ T), HasDifZ f u 1
        (s.d.rate * w.slice hu (s.cyl.dot a) (pathPt s.d t n u))) := by
  obtain ⟨f,h⟩ := exists_show a
  have m : MapsTo (path s.d t n) T s.S := by
    intro u hu
    rw [w.surface, path_place]
    exact place_mem hu _
  refine ⟨_,(h.good.lifts w.lifting).comp (path_lift _ _ s.framed _) m, fun u hu => ?_, fun u hu => ?_⟩
  · rw [path_place]
    exact h.eval (w.atPt hu _)
  · have g := h.at_x ⟨_,m hu⟩
    change HolAt f (path _ _ _ u) at g
    refine ((path_dif t n s.framed u).comp g).congr_value ?_
    rw [g.difZ_dir_smul, path_place]
    exact congrArg (s.d.rate * ·) (h.dot.eval (w.atPt hu _))

structure Run (T : Set K) (L : ℝ) (a t : K) : Prop where
  length : 0 ≤ L
  stays : uIcc a t ⊆ T
  duration : Price (-L) (t-a)

omit [FrameTheory] [ArcTheory] [TransferTheory] [FilterTheory] [ElemTheory] in
theorem pathPt_end (t n) : pathPt s.d t n t = n := by
  apply Subtype.ext
  simp [pathPt, spinYaw, yaw_zero]

variable [IntegrationTheory] {a t : K}

theorem propagate {F : s.R} (r : Run T L a t) {ha : a ∈ T} {ht : t ∈ T}
    (h : Price q (s.cyl.dot F)) (start : Price q (w.slice ha F)) :
    Price (q-L) (w.slice ht F) := by
  intro n
  obtain ⟨f,l,e,d⟩ := w.follow t n F
  have fin : f t = w.slice ht F n := by rw [e _ ht, pathPt_end]
  rw [← fin]
  refine traverse l (fun u hu => ⟨_,d u hu,?_⟩) r.stays r.duration ?_
  · exact (s.framed.rate.mul (w.price_slice hu h _)).mono (by simp)
  · rw [e _ ha]; exact (start _).mono (by linarith [r.length])

theorem oscillate {F G : s.R} (r : Run T L a t) {ha : a ∈ T} {ht : t ∈ T}
    (h : Price q (s.cyl.dot F - G)) (j : Price q (s.cyl.dot G + F))
    (F₀ : Price q (w.slice ha F)) (G₀ : Price q (w.slice ha G)) :
    Price (q-L) (w.slice ht F) := by
  intro n
  obtain ⟨f,lf,ef,df⟩ := w.follow t n F
  obtain ⟨g,lg,eg,dg⟩ := w.follow t n G
  let θ := fun u => s.d.rate * (t-u)
  have lθ : LiftsOn θ T := (LiftsOn.const s.d.rate).mul ((LiftsOn.const t).sub .id)
  let b := fun u => K.cos (θ u) * f u + K.sin (θ u) * g u
  have fin : b t = w.slice ht F n := by simp [b, θ, ef _ ht, pathPt_end]
  have l : LiftsOn b T := (lθ.cos.mul lf).add (lθ.sin.mul lg)
  rw [← fin]
  refine traverse l (fun u hu => ?_) r.stays r.duration ?_
  · let x := pathPt s.d t n u
    have d : HasDifZ θ u 1 (-s.d.rate) :=
      ((HasDifZ.const s.d.rate).mul ((HasDifZ.const t).sub (HasDifZ.id (x := u) (v := 1)))).congr_value
        (by simp)
    refine ⟨_, ?_, (s.framed.rate.mul (((Price.cos (θ u)).mul (w.price_slice hu h x)).add
      ((Price.sin (θ u)).mul (w.price_slice hu j x)))).mono (by simp)⟩
    refine ((((ElemTheory.dif_cos d).mul (df u hu)).add
      ((ElemTheory.dif_sin d).mul (dg u hu)))).congr_value ?_
    rw [map_sub, map_add, Pi.sub_apply, Pi.add_apply, ef _ hu, eg _ hu]
    unfold x
    ring
  · unfold b
    rw [ef _ ha, eg _ ha]
    exact (((Price.cos (θ a)).mul (F₀ (pathPt s.d t n a))).add
      ((Price.sin (θ a)).mul (G₀ (pathPt s.d t n a)))).mono (by linarith only [r.length])

/-- Balance quantities to initialize at a single slice. -/
structure Start (q : ℝ) (k : Charges K) (y : Facet s.R) {a} (ha : a ∈ T) : Prop where
  mass : Price q (w.slice ha (w.massGap k y))
  spin : Price q (w.slice ha (w.spinGap k y))
  dipole : w.dipole y = 0 ∨
    Price q (w.slice ha (w.dipole y)) ∧ Price q (w.slice ha (w.flux y))

theorem balance [KmanTheory] [KS2.Peter] [KS2.SphereTheory]
    {k : Charges K} {y : Facet s.R}
    (h : Approx q y) (hL : 0 ≤ L)
    (start : ∀ t ∈ T, ∃ a, ∃ ha : a ∈ T, Run T L a t ∧ w.Start (q-s.p) k y ha) :
    Price (q-s.p-L-4*s.p) (y - w.repair k y) := by
  have e := s.width
  apply w.repair_price (h.mono (by linarith))
  all_goals
    apply w.price_all
    intro t ht
    obtain ⟨a,ha,r,g⟩ := start t ht
  · exact w.propagate r ((w.mass_bound h k).mono (by linarith)) g.mass
  · exact w.propagate r (w.spin_bound h k) g.spin
  · rcases g.dipole with e|⟨f,j⟩
    · rw [e, map_zero]
      exact Price.zero
    · exact w.oscillate r ((w.dipole_bound h).mono (by linarith)) (w.flux_bound h) f j

end Stand.Full

/-! ## Decoding the approximately TT tensor -/

namespace Stand
variable {s : Stand} {T : Set K} {q : ℝ} {τ : Signal}

/-- Admissible tensor, decoded in the cylinder coframe. -/
structure Data (s : Stand) (T : Set K) (q : ℝ) (τ : Signal) where
  w : s.Full T
  ready : Ready s.p T τ
  nearly : Nearly s.d q T τ
  a : s.R
  v : Vec s.R
  H : Mat s.R
  ev_a (x : s.S) : ev x a = energy s.d x (τ x)
  ev_v (x : s.S) : valV x v = mixed s.d x (τ x)
  ev_H (x : s.S) : valM x H = angular x (τ x)

theorem decode [FrameTheory] (w : s.Full T) (h : Ready s.p T τ) (n : Nearly s.d q T τ) :
    Nonempty (Data s T q τ) := by
  have g a b : s.Good (Route.slot s.d a b τ) :=
    ⟨fun hx => Route.slot_hol s.framed a b (s.around hx) s.width (h.hol _ (w.mem ⟨_,hx⟩)),
      fun _ => Route.slot_lift s.framed a b (τ := fun _ => τ) .id s.around
        (h.lifts.mono (le_of_eq w.surface))⟩
  refine ⟨⟨w,h,n,(g .time .time).pack,fun i => (g (.angle i) .time).pack,
    of (fun i j => (g (.angle i) (.angle j)).pack), fun _ => rfl, fun _ => rfl, ?_⟩⟩
  exact fun _ => Matrix.ext fun i j => Route.slot_angle ..

theorem mat_ext {W N : Mat s.R} (h : ∀ x, valM x W = valM x N) : W = N :=
  Matrix.ext fun i j => ext fun x => congrArg (fun M => M i j) (h x)

namespace Data
variable (d : Data s T q τ)
include d

theorem symmetry (x : s.S) : (τ x)ᵀ = τ x := d.nearly.symm _ (d.w.mem x)

theorem hol (x : s.S) : HolAt τ x.val := ⟨_,d.ready.hol _ (d.w.mem x)⟩

theorem symm : d.Hᵀ = d.H := by
  refine mat_ext (fun x => ?_)
  change (valM x d.H)ᵀ = _
  rw [d.ev_H, angular, transpose_mul, transpose_mul, transpose_transpose, d.symmetry, Matrix.mul_assoc]

variable [FrameTheory] [ArcTheory] [TransferTheory] [FilterTheory]

theorem packed : Packed τ d.a d.v d.H where
  eval x := by
    rw [d.ev_a, d.ev_v, d.ev_H]
    exact (d.w.seat x).unpack (d.symmetry x) (d.nearly.tangent _ (d.w.mem x))
  tan := ext fun x => by
    have e : valV x s.cyl.n = sdir x := funext fun i => ((s.n_show i).eval x).symm
    rw [val_dot, e, d.ev_v, map_zero]
    exact (d.w.seat x).mixed_tan _
  plane :=
    ⟨mat_ext fun x => by
      rw [val_mul, valQ, d.ev_H]
      exact ((d.w.seat x).angular_plane _).left,
     mat_ext fun x => by
      rw [val_mul, valQ, d.ev_H]
      exact ((d.w.seat x).angular_plane _).right⟩

theorem trace : Price q (d.H.trace - d.a) := by
  rw [sub_eq_neg_add]
  intro x
  rw [← d.packed.trace (d.w.mem x).1]
  exact d.nearly.trace _ (d.w.mem x)

theorem energy_price : Price q (s.cyl.dot d.a - s.cyl.div d.v) := by
  intro x
  rw [← neg_sub, map_neg, ← d.packed.energy (d.w.mem x).1 (d.hol x)]
  have e := (Letter.time.velvet s.framed).price (s.around x.property)
  have g := d.nearly.div _ (d.w.mem x)
  unfold dotProduct
  exact .neg (.sum fun i _ => ((e i).mul (g i)).mono (by simp))

theorem momentum_price : Price q (s.cyl.dotV d.v - s.cyl.divM d.H) := by
  rw [← neg_sub]
  apply Price.neg
  intro i x
  have e : Price 0 (Drum.angularBasis x) := FrameTheory.velvet.tangent.price (s.around x.property)
  have g := e.mulVec (d.nearly.div _ (d.w.mem x))
  rw [zero_add, d.packed.momentum (d.w.mem x).1 (d.hol x)] at g
  exact g i

def y : Facet s.R := (d.a, d.v, s.cyl.tf d.H)

theorem fill : s.cyl.fill d.H.trace d.y.2.2 = d.H :=
  s.cyl.fill_of_plane d.packed.plane d.symm

theorem approx : Approx (q-s.p) d.y := by
  have z : q-s.p ≤ q := sub_le_self _ s.width
  have h : s.cyl.STF d.y.2.2 := s.cyl.stf_tf _
  refine ⟨d.packed.tan,h,d.energy_price.mono z,?_⟩
  have m := d.momentum_price.mono z
  rw [← d.fill, Cyl.div_fill, s.cyl.divM_eq h] at m
  have g := ShuttleFacts.inv_two.smul (price_grad d.trace)
  rw [zero_add, map_sub, smul_sub] at g
  have e := m.add g
  rw [← sub_sub, sub_add_sub_cancel, sub_sub] at e
  exact e

variable [KmanTheory] {t : K}

omit [KmanTheory] in
theorem slice_a (ht : t ∈ T) : d.w.slice ht d.y.1 = Route.mass s.d τ t :=
  funext fun n => d.ev_a (d.w.atPt ht n)

omit [KmanTheory] in
theorem slice_v (ht : t ∈ T) (i) : d.w.slice ht (d.y.2.1 i) = Route.flux s.d i τ t :=
  funext fun n => congrFun (d.ev_v (d.w.atPt ht n)) i

theorem slice_b (ht : t ∈ T) : d.w.slice ht (magnetic d.y) = Route.curl s.d τ t := by
  rw [magnetic, s.cyl.div_star d.approx.tan, map_neg, map_sum, Route.curl_eq]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [d.w.slice_rot, ← d.slice_v ht, Reel.rot_eq _ (d.w.smooth ht _).smoothZ]

variable [ElemTheory]

theorem monopole [KS2.Peter] (ht : t ∈ T) :
    d.w.slice ht (d.w.P 0 d.y.1) = Route.charge s.d τ t := by
  rw [Full.P, d.w.slice_act (Reel.proj_good _), d.slice_a]
  rfl

theorem moment [KS2.Peter] (ht : t ∈ T) :
    d.w.slice ht (d.w.P 1 (magnetic d.y)) = Route.moment s.d τ t := by
  rw [Full.P, d.w.slice_act (Reel.proj_good _), d.slice_b]
  rfl

theorem shows [KS2.SphereTheory] (k) :
    ShowsFacet (Wall.make s.d k ((shuttle s.d).pot τ)) (d.w.repair k d.y) := by
  rw [Full.repair, ← add_zero (s.core _ + _), ← s.cyl.hard_zero]
  refine s.shows_make _ ?_ ?_ ShowsM.zero
  · refine d.w.shows_grow ((Route.voltage_good s.framed).film d.ready) (fun t ht => ?_)
    rw [Full.potential, Full.V, Full.V, d.w.slice_act (Reel.inv_good _),
      d.w.slice_act (Reel.inv_good _), d.slice_a]
    rfl
  · refine d.w.shows_grow ((Route.magnet_good s.framed).film d.ready) (fun t ht => ?_)
    rw [Full.potential, Full.V, Full.V, d.w.slice_act (Reel.inv_good _),
      d.w.slice_act (Reel.inv_good _), d.slice_b]
    rfl

end Data
end Stand

theorem energy_rigid [FrameTheory] (d : Drum K) (R : Rigid) (x) (σ) :
    energy d (R.φ x) σ = energy d x (R.cloth σ) := by
  rw [energy, energy, (FrameTheory.rigid d R x).tick_eq,
    show R.cloth σ = R.mat4ᵀ * σ * R.mat4 by rfl, ← mulVec_mulVec, ← mulVec_mulVec,
    dot_mv _ R.mat4ᵀ, transpose_transpose]

theorem insert_sub (t L a v H b u M) :
    insertTensor t L a v H - insertTensor t L b u M =
      insertTensor t L (a-b) (v-u) (H-M) := by
  simp only [insertTensor, sub_smul, mulVec_sub, vecMulVec_sub, sub_vecMulVec,
    Matrix.mul_sub, Matrix.sub_mul]
  abel

theorem price_dy {q r} {u v : KV 4} (h : Price q u) (g : Price r v) :
    Price (q+r) (vecMulVec u v) := fun i j => (h i).mul (g j)

theorem price_insert {t L a v H q} (ht : Price 0 t) (hl : Price 0 L)
    (ha : Price q a) (hv : Price q v) (hh : Price q H) :
    Price q (insertTensor t L a v H) := by
  have g : Price 0 Lᵀ := fun i j => hl j i
  have m := g.mulVec hv
  exact ((((ha.smul (price_dy ht ht)).mono (by simp)).add
    ((price_dy ht m).mono (by simp))).add ((price_dy m ht).mono (by simp))).add
    (((g.matMul hh).matMul hl).mono (by simp))

namespace Stand.Data
open Full

variable {s : Stand} {T : Set K} {q L : ℝ} {τ : Signal}

theorem price_dtime (s : Stand) : Price 0 s.d.dtime := by
  intro i
  fin_cases i
  · exact s.framed.rate
  all_goals exact Price.zero

variable [FrameTheory] [ArcTheory] [TransferTheory] [FilterTheory]

variable (d : Data s T q τ)
include d

theorem compare {g : Facet s.R} {r} (e : r ≤ q) (h : Price r (d.y-g)) (x : s.S) :
    Price r (s.encode g x - τ x) := by
  have a : Price r (d.y.1-g.1) := h.1
  have m : Price r (d.H.trace-g.1) := by
    simpa [y] using (d.trace.mono e).add a
  have v : Price r (d.v-g.2.1) := h.2.1
  have b : Price r (d.y.2.2-g.2.2) := h.2.2
  have w : Price r (d.H-s.cyl.fill g.1 g.2.2) := by
    rw [← d.fill, Cyl.fill, Cyl.fill, add_sub_add_comm, ← smul_sub, ← sub_smul]
    exact b.add ((ShuttleFacts.inv_two.smul (m.smul s.price_Q)).mono (by simp))
  rw [← neg_sub, d.packed.eval, encode, insert_sub]
  exact (price_insert (price_dtime s)
    ((FrameTheory.framed s.framed).dangle.price (s.around x.property))
    (a x) (price_valV v x) (price_valM w x)).neg

variable [KmanTheory] [ElemTheory] [KS2.Peter]

theorem estimate [IntegrationTheory] [KS2.SphereTheory] (k)
    (hL : 0 ≤ L)
    (start : ∀ t ∈ T, ∃ a, ∃ ha : a ∈ T,
      Run T L a t ∧ d.w.Start (q-s.p-s.p) k d.y ha) :
    ∀ x ∈ wall T, Price (q-10*s.p-L) (Wall.stress s.d k ((shuttle s.d).pot τ) x - τ x) := by
  rw [← d.w.surface]
  suffices h : ∀ x : s.S, Price (q-10*s.p-L) (Wall.stress s.d k ((shuttle s.d).pot τ) x - τ x)
    from fun x hx => h ⟨x,hx⟩
  intro x
  have e := s.width
  rw [Wall.stress, (d.shows k).encode_eq]
  exact d.compare (by linarith) ((d.w.balance d.approx hL start).mono (by linarith)) x

/-! ## Initialization on a slab -/

variable {t : K}

omit d [ElemTheory] [KS2.Peter] in
theorem price_slice_div (w : s.Full T) (ht : t ∈ T)
    {u} (hu : s.cyl.Tan u) (h : ∀ i, Price q (w.slice ht (u i))) :
    Price (q-s.p) (w.slice ht (s.cyl.div u)) := by
  rw [s.cyl.div_rot hu, map_sum]
  refine Price.sum (fun i _ => ?_)
  have v : Price q (w.slice ht (s.cyl.star u i)) := by
    intro n
    change Price _ (valV _ (s.cyl.J *ᵥ u) i)
    rw [val_mv]
    exact (((price_valM s.price_J (w.atPt ht n)).mulVec
      (show Price q (valV _ u) from fun j => h j n)).mono (by simp)) i
  rw [w.slice_rot, ← Reel.rot_eq _ (w.smooth ht _).smoothZ]
  simpa using (Reel.rot_good i).price s.width (w.smooth ht _) v

-- Core spin gap is transparent pointwise; also used for loops.

omit d [KmanTheory] [KS2.Peter] in
theorem core_magnetic (w : s.Full T) (ht : t ∈ T) (k) (n : KS2) :
    w.slice ht (magnetic (s.core k)) n =
      2 * (n.val ⬝ᵥ (unwind s.d (place t n) *ᵥ k.2)) := by
  rw [magnetic, core, (s.anchor k.1 k.2).magnetic]
  change ev (w.atPt ht n) (2 * (s.cyl.n ⬝ᵥ s.spin k.2)) = _
  have e : valV (w.atPt ht n) s.cyl.n = n.val := funext (w.slice_n ht n)
  rw [map_mul, map_ofNat, val_dot, e, ← (s.show_spin _).eval]
  rfl

theorem slab_start (ht : t ∈ T) (h : ∀ x ∈ wall {t}, Price q (τ x)) :
    d.w.Start (q-s.p-s.p) 0 d.y ht := by
  have a : Price q (d.w.slice ht d.y.1) := by
    rw [d.slice_a]
    simpa using (Route.mass_good s.framed).price d.ready ht h
  have v i : Price q (d.w.slice ht (d.y.2.1 i)) := by
    rw [d.slice_v]
    simpa using (Route.flux_good s.framed i).price d.ready ht h
  have e := s.width
  constructor
  · rw [massGap, Prod.fst_zero, map_zero, sub_zero]
    exact (d.w.price_slice_P 0 ht a).mono (by linarith)
  · have z : d.w.slice ht (magnetic (s.core 0)) = 0 :=
      funext fun n => by rw [core_magnetic d.w]; simp
    rw [spinGap, map_sub, z, sub_zero, d.moment]
    exact ((Route.moment_good s.framed).price d.ready ht h).mono (by linarith)
  · exact .inr ⟨(d.w.price_slice_P 1 ht a).mono (by linarith),
      (d.w.price_slice_P 1 ht (price_slice_div d.w ht d.approx.tan v)).mono (by linarith)⟩

/-! ## Initialization on a loop -/

open Rigid

def antipode (n : KS2) : KS2 := ⟨-n.val, by rw [dotProduct_neg, neg_dotProduct, n.property, neg_neg]⟩

omit d [FrameTheory] [ArcTheory] [TransferTheory] [FilterTheory]
  [KmanTheory] [ElemTheory] [KS2.Peter] in
theorem place_antipode (t n) : place t (antipode n) = parity.φ (place t n) := by
  simp [φ, Rigid.parity, neg_mulVec, place, antipode]

omit [KmanTheory] [ElemTheory] [KS2.Peter] in
theorem even_energy
    (h : ∀ x, z x = 0 → parity.cloth (τ (parity.φ x)) = τ x)
    (ht : t ∈ T) :
    (d.w.slice ht d.y.1) ∘ antipode = d.w.slice ht d.y.1 := by
  rw [d.slice_a]
  funext n
  let x := place t n
  change energy s.d (place t (antipode n)) (τ (place t (antipode n))) = energy s.d x (τ x)
  rw [place_antipode, energy_rigid, h _ (place_zero ..)]

theorem no_dipole
    (h : ∀ x, z x = 0 → parity.cloth (τ (parity.φ x)) = τ x) : d.w.dipole d.y = 0 := by
  refine d.w.slice_ext (fun t ht => ?_)
  have g : Lifts (d.w.slice ht d.y.1) := (d.w.smooth ht _).lifts.mono subset_kThick
  have e := (KS2.Peter.forTarget K).project_orthogonal (-1) antipode g (by simp)
    (by intro n; simp [antipode, neg_mulVec]) ((1 : ℕ) : K)
  rw [d.even_energy h ht, ← d.w.slice_P] at e
  funext n
  have a := congrFun e n
  rw [Function.comp_apply, d.w.P₁_repr ht _ (antipode n)] at a
  rw [show (antipode n).val = -n.val from rfl, neg_dotProduct, ← d.w.P₁_repr ht _ n] at a
  rw [map_zero, Pi.zero_apply, dipole]
  exact neg_eq_self.mp a.symm

theorem loop_start (ht : t ∈ T) (hb : Beat s.d t)
    (period : ∀ x, z x = 0 → τ (shiftT t x) = τ x)
    (sym : ∀ x, z x = 0 → parity.cloth (τ (parity.φ x)) = τ x) :
    d.w.Start (q-s.p-s.p) ((shuttle s.d).charge τ) d.y ht := by
  let k := (shuttle s.d).charge τ
  have same {F r} (h : Route.Good F r) : F τ t = F τ 0 := by
    rw [← zero_add t, h.shift]
    exact h.same (fun x hx => period x hx.1)
  have a : k.1 = d.w.slice ht (d.w.P 0 d.y.1) (axisPt 0) := by
    rw [d.monopole, same (Route.charge_good s.framed)]
    rfl
  have b : (2 : K) • k.2 =
      fun i => d.w.slice ht (d.w.P 1 (magnetic d.y)) (axisPt i) := by
    rw [d.moment, same (Route.moment_good s.framed)]
    funext i
    change 2 * ((2:K)⁻¹ * _) = _
    rw [mul_inv_cancel_left₀ two_ne_zero]
  have e : d.w.slice ht (d.w.massGap k d.y) = 0 := by
    rw [massGap, map_sub, sub_eq_zero]
    obtain ⟨_,g⟩ := d.w.P₀_slice ht d.y.1
    funext n
    change _ = k.1
    rw [a, g]
  have m : d.w.slice ht (d.w.spinGap k d.y) = 0 := by
    rw [spinGap, map_sub, sub_eq_zero]
    funext n
    have g : unwind s.d (place t n) = 1 := by
      rw [show place t n = shiftT t (place 0 n) by simp [place, shiftT],
        unwind_shift hb, unwind, time_place, mul_zero, neg_zero, yaw_zero]
    rw [core_magnetic d.w, g, one_mulVec, ← smul_eq_mul, ← dotProduct_smul,
      b, ← d.w.P₁_repr ht _ n]
  change d.w.Start _ k _ _
  exact ⟨by rw [e]; exact Price.zero,
    by rw [m]; exact Price.zero,
    Or.inl (d.no_dipole sym)⟩

end Stand.Data

/-! ## The two projection results -/

theorem nearby {P : K} {L} (hp : 0 < P) (l : Price (-L) P) (t : K) :
    ∃ m, IntK m ∧ Price (-L) (t - m*P) := by
  obtain ⟨m,h,a,b⟩ := IntK.exists_floor (t/P)
  rw [le_div_iff₀ hp] at a
  rw [div_lt_iff₀ hp, add_mul, one_mul] at b
  refine ⟨m,h,l.of_abs_le ?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr a), abs_of_pos hp, sub_le_iff_le_add']
  exact b.le

theorem beat_mul {d P} (h : Beat d P) {m} (g : IntK m) : Beat d (m*P) := by
  rw [Beat, mul_left_comm, mul_div_assoc]
  exact g.mul h

theorem Ready.wide {p T τ} (h : Ready p T τ) : Wide p T := ⟨h.width,h.thick⟩

variable [FrameTheory] [ArcTheory] [TransferTheory] [FilterTheory]
  [KmanTheory] [ElemTheory] [KS2.Peter] [KS2.SphereTheory] [IntegrationTheory]

theorem good {d : Drum K} (hd : d.Framed) : (shuttle d).Good d where
  framed := hd
  support := ShuttleFacts.support d
  soft _ _ := rfl
  sameTime := ShuttleFacts.sameTime hd
  sameZero := ShuttleFacts.sameZero hd
  shift := ShuttleFacts.shift hd
  hol h _ := ShuttleFacts.hol hd h
  price h _ := ShuttleFacts.price hd h
  charge_price := ShuttleFacts.charge_price hd
  lifts_family h _ := ShuttleFacts.lifts_joint hd h
  slab hf hq hL ht hI l start := by
    obtain ⟨f⟩ := Stand.decode (Stand.region_full hd hf.wide) hf hq
    exact f.estimate 0 hL (fun t h =>
      ⟨_,ht,⟨hL,hI _ h,l _ h⟩,f.slab_start ht start⟩)
  loop {p q τ L P} hf hq hL hp hb l period sym x hx := by
    obtain ⟨f⟩ := Stand.decode (Stand.region_full hd hf.wide) hf hq
    refine f.estimate ((shuttle d).charge τ) hL (fun t _ => ?_) x ⟨hx,trivial⟩
    obtain ⟨m,h,g⟩ := nearby hp l t
    exact ⟨m*P,trivial,⟨hL,subset_univ _,g⟩,
      f.loop_start _ (beat_mul hb h) (period m h) sym⟩

end

open ZoomCalc Drums

theorem weave [FrameTheory] [ArcTheory] [TransferTheory] [FilterTheory]
    [KmanTheory] [ElemTheory] [KS2.Peter] [KS2.SphereTheory] [IntegrationTheory] :
    Weave where
  project hd := ⟨_,good hd⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Silk.weave

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Silk
