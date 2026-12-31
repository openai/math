module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Furnace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Shape
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.BandSlowBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.ElasticBlitRail

/-!
# Partial Fourier array and scan tests

In the axial reduction (ADS dann), study the era-axis fields at fixed
angle. Fourier transform in **all but one** of the clocks; the distinguished
angle clock keeps its position coordinate. At a fixed point including this
angle, we get an array of slots indexed by a joint label:

* E code (for hard digits),
* G score.

We test fields for regularity by scanning this array: moving the point,
shearing the label, and correcting phases.

`Canvas` keeps track of spectral support and different scan tests.
`Gate` adds axialization etc. `Brush` singles out the E transform,
leaving G clocks untouched. These criteria are used for stable classes
of fields evolving during the era.

This file defines the criteria and proves some elementary facts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Raw

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

section
variable [Zoom] {A B : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

open ZoomCalc.Cart in
private theorem reindex_of {e : A → B} (h : Function.Bijective e)
    (he : ∀ i, ∃ j, ∀ x, coord (e x) i = coord x j) :
    Reindex e := by
  classical
  choose σ hσ using he
  suffices hs : Function.Bijective σ from ⟨Equiv.ofBijective σ hs, fun x i => hσ i x⟩
  constructor
  · intro i j h'
    obtain ⟨x, hx⟩ := h.2 (Cart.unit i)
    have : coord (e x) i = coord (e x) j := by rw [hσ, hσ, h']
    by_contra! hji
    rw [hx, coord_unit, Pi.single_eq_same, Pi.single_eq_of_ne hji.symm] at this
    exact one_ne_zero this
  · intro j
    by_contra! hn
    have he' : Cart.unit j = (0 : A) := by
      apply h.1
      apply coord.injective
      funext i
      rw [hσ, hσ, coord_unit, Pi.single_eq_of_ne (hn i), map_zero, Pi.zero_apply]
    have := congrArg (fun x => coord x j) he'
    rw [coord_unit, Pi.single_eq_same, map_zero, Pi.zero_apply] at this
    exact one_ne_zero this

open ZoomCalc.Cart in
private theorem pair_of {e : A → B} (h : Reindex e) (x y : A) :
    pairZ (e x) (e y) = pairZ x y := by
  obtain ⟨σ, hσ⟩ := h
  let := Fintype.ofFinite (Index A)
  let := Fintype.ofFinite (Index B)
  simp only [pairZ_eq, hσ]
  exact σ.sum_comp (fun i => coord x i * coord y i)

end

section
variable [Zoom] [Request] [Design] [Forecast] [Size] [Place.Socket] {m : Menu}

/-! `open scoped ArrayFast` enables instance search shortcuts for
some large Cartesian spaces. Also try raising the local priority of
`AddCommGroup.toAddCommMonoid`. -/
namespace ArrayFast

@[reducible] scoped instance : AddCommGroup (Place.Code m ℝ) := inferInstance
@[reducible] scoped instance : Module ℝ (Place.Code m ℝ) := inferInstance
@[reducible] scoped instance : AddCommGroup (Place.Code m K) := inferInstance
@[reducible] scoped instance : Module K (Place.Code m K) := inferInstance
@[reducible] scoped instance : Prices (Place.Code m K) := inferInstance
@[reducible] scoped instance : Arcs (Place.Code m K) := inferInstance
@[reducible] scoped instance : Cart (Place.Code m K) := inferInstance
@[reducible] scoped instance : Reps (Place.Code m K) (Place.Code m ℝ) := inferInstance
@[reducible] scoped instance : RepsCart (Place.Code m K) (Place.Code m ℝ) := inferInstance

@[reducible] scoped instance : AddCommGroup (G.Head.Score m ℝ) := inferInstance
@[reducible] scoped instance : Module ℝ (G.Head.Score m ℝ) := inferInstance
@[reducible] scoped instance : AddCommGroup (G.Head.Score m K) := inferInstance
@[reducible] scoped instance : Module K (G.Head.Score m K) := inferInstance
@[reducible] scoped instance : Prices (G.Head.Score m K) := inferInstance
@[reducible] scoped instance : Arcs (G.Head.Score m K) := inferInstance
@[reducible] scoped instance : Cart (G.Head.Score m K) := inferInstance
@[reducible] scoped instance : Reps (G.Head.Score m K) (G.Head.Score m ℝ) := inferInstance
@[reducible] scoped instance : RepsCart (G.Head.Score m K) (G.Head.Score m ℝ) := inferInstance

end ArrayFast

open scoped ArrayFast

abbrev Spool (m : Menu) := Clock (Fin (G.dim m))
abbrev Label (m : Menu) := Place.Code m K × G.Head.Score m K
abbrev PixelSite := Air × K × K4
abbrev Film (m : Menu) := Site (Fin (G.dim m)) → KC
abbrev Tray (m : Menu) := PixelSite → Label m → KC

/-! ## Packing the clock coordinates -/

def enc (e : Place.Code m K) (g : G.Head.Score m K) (η : K) : Spool m :=
  fun i => Sum.elim g.write (Option.elim · η (Place.Code.pack e)) ((G.dial m).symm i)

def eh (k : Spool m) : Place.Code m K :=
  Place.Code.pack.symm fun b => k (G.dial m (.inr (some b)))

def gh (k : Spool m) := G.Head.Score.readDial k

def chi (k : Spool m) := k (G.dial m (.inr none))

section
variable (e : Place.Code m K) (g : G.Head.Score m K) (η : K) (k : Spool m)

theorem enc_left (q) :
    enc e g η (G.dial m (.inl q)) = g.write q := by
  rw [enc, Equiv.symm_apply_apply]
  rfl

theorem enc_some (b) :
    enc e g η (G.dial m (.inr (some b))) = Place.Code.pack e b := by
  rw [enc, Equiv.symm_apply_apply]
  rfl

@[simp] theorem eh_enc : eh (enc e g η) = e := by
  simp only [eh, enc_some, Equiv.symm_apply_apply]

@[simp] theorem gh_enc : gh (enc e g η) = g := by
  simp only [gh, G.Head.Score.readDial, enc_left, G.Head.Score.read_write]

@[simp] theorem chi_enc : chi (enc e g η) = η := by
  rw [chi, enc, Equiv.symm_apply_apply]
  rfl

theorem enc_none : enc e g η (G.dial m (.inr none)) = η := chi_enc ..

@[simp] theorem enc_decode : enc (eh k) (gh k) (chi k) = k := by
  funext i
  obtain ⟨q | (_|b), rfl⟩ := (G.dial m).surjective i
  · rw [enc_left, gh, G.Head.Score.readDial, G.Head.Score.write_read]
  · exact enc_none ..
  · rw [enc_some, eh, Equiv.apply_symm_apply]

def unpack : Spool m ≃ₗ[K] Label m × K where
  toFun k := ((eh k, gh k), chi k)
  invFun z := enc z.1.1 z.1.2 z.2
  left_inv := enc_decode
  right_inv z := by
    exact Prod.ext (Prod.ext (eh_enc ..) (gh_enc ..)) (chi_enc ..)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pack : (Label m × K) ≃ₗ[K] Spool m := unpack.symm

theorem unpack_reindex : Cart.Reindex (unpack (m := m)) := by
  refine reindex_of unpack.bijective ?_
  rintro (((⟨_, _, _⟩|⟨_, _, _⟩)|⟨_, ((⟨_, _, _⟩|⟨_, _, _⟩)|_)⟩)|_) <;>
    exact ⟨⟨_, ()⟩, fun _ => rfl⟩

theorem unpack_apply : unpack k = ((eh k, gh k), chi k) := rfl
theorem pack_apply (p : Label m × K) : pack p = enc p.1.1 p.1.2 p.2 := rfl
theorem pack_reindex : Cart.Reindex (pack (m := m)) := unpack_reindex.symm

theorem pairZ_pack (p q : Label m × K) :
    pairZ (pack p) (pack q) = pairZ p q := pair_of pack_reindex p q

theorem pairZ_enc (e' : Place.Code m K) (g' : G.Head.Score m K) (η' : K) :
    pairZ (enc e g η) (enc e' g' η') =
      pairZ e e' + pairZ g g' + η * η' := by
  simpa only [pack_apply, pairZ_prod, pairZ_k] using
    pairZ_pack ((e, g), η) ((e', g'), η')

theorem enc_add (e' : Place.Code m K) (g' : G.Head.Score m K) (η' : K) :
    enc (e + e') (g + g') (η + η') = enc e g η + enc e' g' η' :=
  pack.map_add ((e, g), η) ((e', g'), η')

theorem enc_sub (e' : Place.Code m K) (g' : G.Head.Score m K) (η' : K) :
    enc (e - e') (g - g') (η - η') = enc e g η - enc e' g' η' :=
  pack.map_sub ((e, g), η) ((e', g'), η')

theorem enc_neg : enc (-e) (-g) (-η) = -enc e g η :=
  pack.map_neg ((e, g), η)

@[simp] theorem enc_zero : enc (m := m) 0 0 0 = 0 := pack.map_zero

theorem enc_smul (a : K) : enc (a • e) (a • g) (a • η) = a • enc e g η :=
  pack.map_smul a ((e, g), η)

@[simp] theorem eh_zero : eh (0 : Spool m) = 0 := rfl
theorem eh_add (j : Spool m) : eh (k + j) = eh k + eh j := rfl
theorem eh_sub (j : Spool m) : eh (k - j) = eh k - eh j := rfl
theorem eh_neg : eh (-k) = -eh k := rfl
theorem eh_smul (a : K) : eh (a • k) = a • eh k := rfl

section
omit [Place.Socket]

@[simp] theorem gh_zero : gh (0 : Spool m) = 0 := rfl
theorem gh_add (j : Spool m) : gh (k + j) = gh k + gh j := rfl
theorem gh_sub (j : Spool m) : gh (k - j) = gh k - gh j := rfl
theorem gh_neg : gh (-k) = -gh k := rfl
theorem gh_smul (a : K) : gh (a • k) = a • gh k := rfl

@[simp] theorem chi_zero : chi (0 : Spool m) = 0 := rfl
theorem chi_add (j : Spool m) : chi (k + j) = chi k + chi j := rfl
theorem chi_sub (j : Spool m) : chi (k - j) = chi k - chi j := rfl
theorem chi_neg : chi (-k) = -chi k := rfl
theorem chi_smul (a : K) : chi (a • k) = a • chi k := rfl

end

variable {e g η k}

theorem cartInt_enc :
    CartInt (enc e g η) ↔ CartInt e ∧ CartInt g ∧ IntK η :=
  pack_reindex.cartInt_iff (x := ((e, g), η)) |>.trans <| by
    rw [cartInt_prod, cartInt_prod, and_assoc, cartInt_k]

theorem cartInt_decode :
    CartInt k ↔ CartInt (eh k) ∧ CartInt (gh k) ∧ IntK (chi k) := by
  rw [← cartInt_enc, enc_decode]

theorem price_enc {p : ℝ} :
    Price p (enc e g η) ↔ Price p e ∧ Price p g ∧ Price p η :=
  pack_reindex.price_iff (x := ((e, g), η)) |>.trans <| by
    rw [price_prod_iff, price_prod_iff, and_assoc]

theorem price_decode {p : ℝ} :
    Price p k ↔ Price p (eh k) ∧ Price p (gh k) ∧ Price p (chi k) := by
  rw [← price_enc, enc_decode]

end

theorem lifts_pack : Lifts (pack (m := m)) := pack_reindex.lifts
theorem lifts_unpack : Lifts (unpack (m := m)) := unpack_reindex.lifts

theorem lifts_eh : Lifts (eh (m := m)) := lifts_unpack.fst.fst
theorem lifts_gh : Lifts (gh (m := m)) := lifts_unpack.fst.snd
theorem lifts_chi : Lifts (chi (m := m)) := lifts_unpack.snd

theorem liftsOn_enc {A R : Type} [Reps A R] {U : Set A}
    {e : A → Place.Code m K} {g : A → G.Head.Score m K} {η : A → K}
    (he : LiftsOn e U) (hg : LiftsOn g U) (hη : LiftsOn η U) :
    LiftsOn (fun x => enc (e x) (g x) (η x)) U :=
  lifts_pack.comp ((he.pair hg).pair hη) fun _ _ => Set.mem_univ _

theorem arc_unpack {k : K → Spool m} (h : Arc k) :
    Arc (fun t => unpack (k t)) := h.linear unpack.toLinearMap

theorem arc_enc {e : K → Place.Code m K} {g : K → G.Head.Score m K} {η : K → K}
    (he : Arc e) (hg : Arc g) (hη : Arc η) :
    Arc (fun t => enc (e t) (g t) (η t)) :=
  ((he.pair hg).pair hη).linear pack.toLinearMap

/-! ## Two views: physical clocks, or Fourier except χ -/

section
variable {B S : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Module KC B] [Reps B S]

/-- Analysis. The point d consists of (sky, angle, spacetime). -/
def seat (f : Site (Fin (G.dim m)) → B) (d : PixelSite) (l : Label m) :=
  fourierCoeffZ (fun z : Label m => f (d.1, enc z.1 z.2 d.2.1, d.2.2)) l

/-- Synthesis, ignoring data off the lattice. -/
def printFilm (s : PixelSite → Label m → B) (p : Site (Fin (G.dim m))) :=
  synthZ (s (p.1, chi p.2.1, p.2.2)) (eh p.2.1, gh p.2.1)

structure Film.Regular (w : ℝ) (f : Site (Fin (G.dim m)) → B) : Prop where
  width : UniformZ w f
  loop (a) (x) : PeriodicZ (fun k => f (a, k, x))

/-- Regularity in the partial-Fourier picture. -/
structure Tray.Regular (w : ℝ) (s : PixelSite → Label m → B) : Prop where
  lift : LiftsOn (Function.uncurry s) {p | CartInt p.2}
  wide {l} : CartInt l → UniformZ w (fun d => s d l)
  loop {l} : CartInt l → ∀ a x, PeriodicZ (fun θ => s (a, θ, x) l)
  price {d l} : CartInt l → s d l ≠ 0 → Price (-w) l

end

/-! ## Moving-slot tests -/

/-- Type of regularity being scanned: on a disc, lattice interval, or many samples. -/
inductive Wash | day | rate (ℓ : ℝ) | car (r : Rail)

def Wash.ok : Wash → (K → KC) → Prop
  | .day => Arc
  | .rate ℓ => Slow ℓ
  | .car r => r.ok

def Wash.set : Wash → Set K
  | .day => delta
  | .rate ℓ => Slow.domain ℓ
  | .car r => r.set

structure Scan (m : Menu) where
  wash : Wash
  path : K → PixelSite
  turn : K → Label m → Label m
  dye : K → Label m → KC

/-- Test for a family of arrays: each moving slot has the right regularity after
phase correction. No assumption of auxiliary regularity in the scan parameter! -/
def Scan.Tunes (s : Scan m) (b : K → Tray m) : Prop :=
  ∀ l, CartInt l → s.wash.ok fun t => s.dye t l * b t (s.path t) (s.turn t l)

structure Scan.Valid (s : Scan m) : Prop where
  rev {t} : t ∈ s.wash.set → ∃ L : Label m ≃ₗ[K] Label m, s.turn t = L
  lat {t} : t ∈ s.wash.set → ∀ l, CartInt (s.turn t l) ↔ CartInt l

/-- Canvas: which slots can occur, which regularity tests are imposed.
`dry` records absence of the angle clock. -/
structure Canvas (m : Menu) where
  w : ℝ
  allow : PixelSite → Label m → Prop
  scans : Set (Scan m)
  dry : Set K4

structure Canvas.Holds (c : Canvas m) (f : Film m) : Prop where
  regular : Film.Regular c.w f
  carries {d l} : CartInt l → seat f d l ≠ 0 → c.allow d l
  tunes {s} : s ∈ c.scans → s.Tunes (fun _ => seat f)
  dry {x} : x ∈ c.dry → ∀ a θ θ' l, CartInt l → seat f (a, θ, x) l = seat f (a, θ', x) l

/-- Criterion for closure under products.
Phase multiplicativity only needs to work for allowed inputs. -/
structure Canvas.Valid (c : Canvas m) : Prop where
  scans {s} : s ∈ c.scans → s.Valid
  zero (d) : c.allow d 0
  add {d l l'} : CartInt l → CartInt l' → c.allow d l → c.allow d l' → c.allow d (l + l')
  dye_zero {s} : s ∈ c.scans → ∀ t ∈ s.wash.set, s.dye t 0 = 1
  dye {s} : s ∈ c.scans → ∀ t ∈ s.wash.set, ∀ {l l'}, CartInt l → CartInt l' →
    c.allow (s.path t) (s.turn t l) → c.allow (s.path t) (s.turn t l') →
      s.dye t (l + l') = s.dye t l * s.dye t l'

/-- Sampling the same label at a different position. -/
structure Hop (m : Menu) where
  back : PixelSite → Label m → PixelSite
  mul : Tray m

def Hop.run (h : Hop m) (f : Tray m) : Tray m :=
  fun d l => h.mul d l * f (h.back d l) l

/-- Compatibility criterion for a hop. To get tuning through `s`, reduce
to tuning through a (possibly different) scan from an available set of scans,
with a correction factor already regular. Required to work only on allowed slots. -/
def Hop.Safe (h : Hop m) (r : PixelSite → Label m → Prop)
    (s : Scan m) (scans : Set (Scan m)) : Prop :=
  ∀ l, CartInt l →
    ∃ s' ∈ scans, s'.wash = s.wash ∧ ∃ c, s.wash.ok c ∧
      ∀ t ∈ s.wash.set, ∀ f : Tray m,
        (∀ d l', CartInt l' → f d l' ≠ 0 → r d l') →
        s.dye t l * h.run f (s.path t) (s.turn t l) =
          c t * (s'.dye t l * f (s'.path t) (s'.turn t l))

end

open scoped ArrayFast

/-! ## Different scan scales -/

variable [Zoom]

namespace Wash.ok

variable {w : Wash} {f g : K → KC}

theorem congr (h : w.ok f) (he : Set.EqOn f g w.set) : w.ok g := by
  cases w with
  | day => exact Arc.congr h he
  | rate _ => exact Slow.congr h he
  | car r => exact Trolley.congr h he

theorem const (a : KC) : w.ok (fun _ => a) := by
  cases w with
  | day => exact Arc.const a
  | rate _ => exact Slow.const a
  | car r => exact Trolley.const a

theorem add (hf : w.ok f) (hg : w.ok g) : w.ok (fun t => f t + g t) := by
  cases w with
  | day => exact Arc.add hf hg
  | rate _ => exact Slow.add hf hg
  | car r => exact Trolley.add hf hg

theorem neg (hf : w.ok f) : w.ok (fun t => -f t) := by
  cases w with
  | day => exact Arc.neg hf
  | rate _ => exact Slow.neg hf
  | car r => exact Trolley.neg hf

theorem sub (hf : w.ok f) (hg : w.ok g) : w.ok (fun t => f t - g t) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem mul (hf : w.ok f) (hg : w.ok g) : w.ok (fun t => f t * g t) := by
  cases w with
  | day => exact Arc.mul hf hg
  | rate _ => exact Slow.mul hf hg
  | car r => exact Rail.ok.mul (r := r) hf hg

open scoped ComplexConjugate in
theorem conj' (hf : w.ok f) : w.ok (fun t => conj (f t)) := by
  cases w with
  | day => exact Arc.linear hf (starLinearEquiv K (A := KC)).toLinearMap
  | rate _ => exact Slow.«conj» hf
  | car r => exact Trolley.«conj» hf

theorem sum {ι : Type} {s : Finset ι} {F : ι → K → KC}
    (h : ∀ i ∈ s, w.ok (F i)) : w.ok (fun t => ∑ i ∈ s, F i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const _
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).add
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

variable [RailTheory] [ArcTheory]

theorem lim {a : ℕ → K → KC} (h : ∀ n, w.ok (a n))
    (hc : ∀ t ∈ w.set, Convs (fun n => a n t) (f t)) : w.ok f := by
  cases w with
  | day => exact arc_of_convs h hc
  | rate _ => exact slow_of_convs h hc
  | car r => exact RailTheory.limit (r := r) h hc

variable [GenericTheory] [IntegrationTheory]
  {A R : Type} [Reps A R] {μ : MeasureZ A} {F : K → A → KC}

theorem integral_finite [μ.Finite]
    (h : ∀ x ∈ μ.set, w.ok (fun t => F t x))
    (hi : ∀ t ∈ w.set, LiftsOn (F t) μ.set) :
    w.ok (fun t => integralZ μ (F t)) := by
  cases w with
  | day => exact arc_integralZ_finite h hi
  | rate _ => exact slow_integralZ_finite h hi
  | car r => exact Rail.ok.integral_finite (r := r) h hi

theorem integral [μ.Local] [μ.Exhaust]
    (h : ∀ x ∈ μ.set, w.ok (fun t => F t x))
    (hi : ∀ t ∈ w.set, IntegrableZ (F t) μ) :
    w.ok (fun t => integralZ μ (F t)) := by
  cases w with
  | day => exact arc_integralZ h hi
  | rate _ => exact slow_integralZ h hi
  | car r => exact RailTheory.integral (r := r) h hi

end Wash.ok

variable [Request] [Design] [Forecast] {m : Menu}

namespace Scan

variable {s : Scan m} {t : K}

theorem Valid.turn_zero (h : s.Valid) (ht : t ∈ s.wash.set) :
    s.turn t 0 = 0 := by
  obtain ⟨L, e⟩ := h.rev ht
  rw [e]
  exact L.map_zero

theorem Valid.turn_add (h : s.Valid) (ht : t ∈ s.wash.set) (i j) :
    s.turn t (i + j) = s.turn t i + s.turn t j := by
  obtain ⟨L, e⟩ := h.rev ht
  rw [e]
  exact L.map_add _ _

theorem Valid.turn_sub (h : s.Valid) (ht : t ∈ s.wash.set) (i j) :
    s.turn t (i - j) = s.turn t i - s.turn t j := by
  obtain ⟨L, e⟩ := h.rev ht
  rw [e]
  exact L.map_sub _ _

theorem Valid.turn_neg (h : s.Valid) (ht : t ∈ s.wash.set) (i) :
    s.turn t (-i) = - s.turn t i := by
  obtain ⟨L, e⟩ := h.rev ht
  rw [e]
  exact L.map_neg _

namespace Tunes

variable {f g : K → Tray m}

theorem congr (hf : s.Tunes f) (hs : s.Valid)
    (he : ∀ t ∈ s.wash.set, ∀ j, CartInt j → f t (s.path t) j = g t (s.path t) j) :
    s.Tunes g := fun j hj =>
  (hf j hj).congr fun t ht => by dsimp only; rw [he t ht _ ((hs.lat ht j).mpr hj)]

theorem zero : s.Tunes (fun _ => 0) := by
  intro j hj
  simp only [Pi.zero_apply, mul_zero]
  exact .const _

theorem add (hf : s.Tunes f) (hg : s.Tunes g) : s.Tunes (fun t => f t + g t) := by
  intro j hj
  simpa only [Pi.add_apply, mul_add] using (hf j hj).add (hg j hj)

theorem neg (hf : s.Tunes f) : s.Tunes (fun t => -f t) := by
  intro j hj
  simpa only [Pi.neg_apply, mul_neg] using (hf j hj).neg

theorem sub (hf : s.Tunes f) (hg : s.Tunes g) : s.Tunes (fun t => f t - g t) := by
  intro j hj
  simpa only [Pi.sub_apply, mul_sub] using (hf j hj).sub (hg j hj)

theorem smul (hf : s.Tunes f) {a : K → KC} (ha : s.wash.ok a) :
    s.Tunes (fun t => a t • f t) := by
  intro j hj
  refine (ha.mul (hf j hj)).congr ?_
  exact fun t _ => mul_left_comm ..

theorem sum {ι : Type} {u : Finset ι} {f : ι → K → Tray m}
    (h : ∀ i ∈ u, s.Tunes (f i)) :
    s.Tunes (fun t => ∑ i ∈ u, f i t) := by
  intro j hj
  simp only [Finset.sum_apply, Finset.mul_sum]
  exact Wash.ok.sum (fun i hi => h i hi j hj)

theorem lim [RailTheory] [ArcTheory] {a : ℕ → K → Tray m} (h : ∀ n, s.Tunes (a n))
    (hc : ∀ t ∈ s.wash.set, ∀ j, CartInt j →
      Convs (fun n => a n t (s.path t) (s.turn t j)) (f t (s.path t) (s.turn t j))) :
    s.Tunes f := by
  intro j hj
  refine Wash.ok.lim (fun n => h n j hj) ?_
  intro t ht p
  obtain ⟨q, hq⟩ := exists_price (s.dye t j)
  filter_upwards [hc t ht j hj (p - q)] with n hn
  rw [← mul_sub]
  exact (hq.mul hn).mono (by linarith)

theorem integral_finite [RailTheory] [ArcTheory] [GenericTheory] [IntegrationTheory]
    {A R : Type} [Reps A R] {μ : MeasureZ A} [μ.Finite] {a : A → K → Tray m} (h : ∀ i ∈ μ.set, s.Tunes (a i))
    (hi : ∀ t ∈ s.wash.set, ∀ j, CartInt j → LiftsOn (fun i => a i t (s.path t) (s.turn t j)) μ.set) :
    s.Tunes (fun t d j => ∫ᶻ i, a i t d j ∂μ) := by
  intro j hj
  have h' := Wash.ok.integral_finite (μ := μ) (fun i hx => h i hx j hj)
    (fun t ht => (LiftsOn.const _).mul (hi t ht j hj))
  refine h'.congr ?_
  exact fun t _ => (map_integralZ _ _ (LinearMap.mul K KC (s.dye t j))).symm

end Tunes
end Scan

theorem Hop.Safe.tunes {h : Hop m} {r : PixelSite → Label m → Prop}
    {s : Scan m} {scans} (hs : h.Safe r s scans)
    {f : K → Tray m}
    (support : ∀ t ∈ s.wash.set, ∀ d j, CartInt j → f t d j ≠ 0 → r d j)
    (ht : ∀ s' ∈ scans, s'.wash = s.wash → s'.Tunes f) :
    s.Tunes (fun t => h.run (f t)) := by
  intro j hj
  obtain ⟨s', hs', he, c, hc, h⟩ := hs j hj
  have a := ht s' hs' he j hj
  rw [he] at a
  exact (hc.mul a).congr fun t ht => (h t ht (f t) (support t ht)).symm

/-! ## Linearity -/

variable [Size] [Place.Socket]

variable {B C : Type}
variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B] [Module KC B]

section
variable (f g : Site (Fin (G.dim m)) → B)
variable (s t : PixelSite → Label m → B)

@[simp] theorem seat_zero : seat (0 : Site (Fin (G.dim m)) → B) = 0 :=
  funext fun _ => funext (fourierCoeffZ_zero)

@[simp] theorem printFilm_zero : printFilm (0 : PixelSite → Label m → B) = 0 :=
  funext fun _ => synthZ_zero _

theorem seat_add : seat (f + g) = seat f + seat g :=
  funext fun _ => funext fun _ => fourierCoeffZ_add _ _ _

theorem printFilm_add : printFilm (s + t) = printFilm s + printFilm t :=
  funext fun _ => synthZ_add _ _ _

theorem seat_sub : seat (f - g) = seat f - seat g :=
  funext fun _ => funext fun _ => fourierCoeffZ_sub _ _ _

theorem printFilm_sub : printFilm (s - t) = printFilm s - printFilm t :=
  funext fun _ => synthZ_sub _ _ _

theorem seat_neg : seat (-f) = -seat f :=
  funext fun _ => funext fun _ => fourierCoeffZ_neg _ _

theorem printFilm_neg : printFilm (-s) = -printFilm s :=
  funext fun _ => synthZ_neg _ _

variable [IsScalarTower K KC B]

theorem seat_smul (a : KC) : seat (a • f) = a • seat f :=
  funext fun _ => funext fun _ => fourierCoeffZ_smul _ _ _

theorem printFilm_smul (a : KC) : printFilm (a • s) = a • printFilm s :=
  funext fun _ => synthZ_smul _ _ _

theorem seat_smul_k (a : K) : seat (a • f) = a • seat f :=
  funext fun _ => funext fun _ => fourierCoeffZ_smul_k _ _ _

theorem printFilm_smul_k (a : K) : printFilm (a • s) = a • printFilm s :=
  funext fun _ => synthZ_smul_k _ _ _

def seatLinear :
    (Site (Fin (G.dim m)) → B) →ₗ[KC] (PixelSite → Label m → B) where
  toFun := seat
  map_add' := seat_add
  map_smul' a f := seat_smul f a

def printFilmLinear :
    (PixelSite → Label m → B) →ₗ[KC] (Site (Fin (G.dim m)) → B) where
  toFun := printFilm
  map_add' := printFilm_add
  map_smul' a s := printFilm_smul s a

theorem seat_sum {ι : Type} (u : Finset ι) (F : ι → Site (Fin (G.dim m)) → B) :
    seat (∑ i ∈ u, F i) = ∑ i ∈ u, seat (F i) :=
  map_sum (seatLinear (m := m) (B := B)) F u

theorem printFilm_sum {ι : Type} (u : Finset ι) (s : ι → PixelSite → Label m → B) :
    printFilm (∑ i ∈ u, s i) = ∑ i ∈ u, printFilm (s i) :=
  map_sum (printFilmLinear (m := m) (B := B)) s u

variable [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
  [Module KC C] [IsScalarTower K KC C]

theorem map_seat (L : B →ₗ[KC] C) (d j) :
    L (seat f d j) = seat (fun p => L (f p)) d j := map_fourierCoeffZ ..

theorem map_printFilm (L : B →ₗ[KC] C) (p) :
    L (printFilm s p) = printFilm (fun d j => L (s d j)) p := map_synthZ ..

end

theorem seat_entry (f : Site (Fin (G.dim m)) → KM) (d l i j) :
    seat f d l i j = seat (fun p => f p i j) d l :=
  map_seat f (Matrix.entryLinearMap KC KC i j) d l

theorem printFilm_entry (s : PixelSite → Label m → KM) (p i j) :
    printFilm s p i j = printFilm (fun d l => s d l i j) p :=
  map_printFilm s (Matrix.entryLinearMap KC KC i j) p

theorem printFilm_congr {s t : PixelSite → Label m → B}
    (h : ∀ d l, CartInt l → s d l = t d l) :
    printFilm s = printFilm t :=
  funext fun _ => congrFun (synthZ_congr (h _)) _

theorem printFilm_enc (s : PixelSite → Label m → B) (a e g θ x) :
    printFilm s (a, enc e g θ, x) = synthZ (s (a, θ, x)) (e, g) := by
  simp only [printFilm, chi_enc, eh_enc, gh_enc]

/-! ## Auxiliary tests -/

/-- Gate: secondary support conditions, axialization, and off-region conditions. -/
structure Gate (m : Menu) where
  ok : PixelSite → Label m → Prop
  axis : PixelSite → Prop
  weight : K → PixelSite → Label m → KC
  quiet : Set K4

def PixelSite.shift (d : PixelSite) (c : K) : PixelSite :=
  (d.1 + Pi.single 1 c, d.2)

structure Gate.Holds (g : Gate m) (f : Film m) : Prop where
  ok {d l} : CartInt l → seat f d l ≠ 0 → g.ok d l
  axis {d l} : CartInt l → g.axis d →
    ∀ c : K, seat f (d.shift c) l = g.weight c d l * seat f d l
  quiet {x} : x ∈ g.quiet → ∀ a k, f (a, k, x) = f (a, 0, x)

structure Gate.Valid (g : Gate m) (c : Canvas m) : Prop where
  zero (d) : g.ok d 0
  add {d l l'} : CartInt l → CartInt l' → c.allow d l → c.allow d l' →
    g.ok d l → g.ok d l' → g.ok d (l + l')
  weight_zero {d} : g.axis d → ∀ u, g.weight u d 0 = 1
  weight_add {d l l'} : CartInt l → CartInt l' → c.allow d l → c.allow d l' →
    g.ok d l → g.ok d l' → g.axis d →
    ∀ u, g.weight u d (l + l') = g.weight u d l * g.weight u d l'

/-- E slot before transforming G. -/
def slotE (f : Site (Fin (G.dim m)) → B) (d : PixelSite)
    (e : Place.Code m K) (z : G.Head.Score m K) : B :=
  fourierCoeffZ (fun v => f (d.1, enc v z d.2.1, d.2.2)) e

structure Brush (m : Menu) where
  yaw : Air → K4 → K
  fee : PixelSite → Place.Code m K → KC
  good : Space (Site (Fin (G.dim m)))

def Brush.theta (i : Brush m) (a : Air) (ξ : K) (x : K4) := ξ - i.yaw a x

/-- At fixed yaw-adjusted angle and E frequency, a demodulated G field. -/
def Brush.row (i : Brush m) (f : Film m) (e : Place.Code m K) (ξ : K) : Film m :=
  fun p =>
    let d := (p.1, i.theta p.1 ξ p.2.2, p.2.2)
    i.fee d e * slotE f d e (gh p.2.1)

def Brush.Holds (i : Brush m) (f : Film m) : Prop :=
  ∀ e, CartInt e → ∀ ξ, i.good (i.row f e ξ)

/-- Criterion for stability of testing with the brush.
Notice the liftability conditions accounting for winding and slot support. -/
structure Brush.Valid (i : Brush m) (c : Canvas m) : Prop where
  stable : i.good.Stable
  one : i.good 1
  mul {f g} : i.good f → i.good g → i.good (f * g)
  fee_zero (d) : i.fee d 0 = 1
  fee_add {d} {l l' : Label m} : CartInt l → CartInt l' → c.allow d l → c.allow d l' →
    i.fee d (l.1 + l'.1) = i.fee d l.1 * i.fee d l'.1
  price {d l} : CartInt l → c.allow d l → Price 0 (i.fee d l.1)
  yaw : ∃ F : Air × K4 × K → KC, LiftsOn F {p | IntK p.2.2} ∧
    ∀ a x η, IntK η → (η = 0 ∨ x ∉ c.dry) → F (a, x, η) = KC.wave (-η * i.yaw a x)
  toll : ∃ F : PixelSite × Place.Code m K → KC, LiftsOn F {p | CartInt p.2} ∧
    ∀ a ξ x l, CartInt l → c.allow (a, i.theta a ξ x, x) l →
      F ((a, ξ, x), l.1) = i.fee (a, i.theta a ξ x, x) l.1

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine
