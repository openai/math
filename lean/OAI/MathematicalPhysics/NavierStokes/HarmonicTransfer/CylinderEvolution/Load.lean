module

public import OAI.Analysis.AsymptoticField.AnalyticDisc.RestrictedRegularity
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CylinderEvolution.Protocol
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Cubic
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MemoryEstimates
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Relations
import OAI.Analysis.AsymptoticField.AnalyticDisc.Solve

/-!
# A little calculus for the long solver

Package field-wise estimates as *profiles*. We reason on disc families, so
instance-wise estimates come by taking constant discs. Carrying both
estimates and the disc property together pays off especially where one
uses smallness to propagate the latter.

We'll have three kinds of profile: those on layer data (vary even over
sites), profiles on surface quantities (depending just on time and space),
and profiles on the vacuum (also time and space; not height). Here are
their common properties.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.CylinderEvolution
open Analysis.AsymptoticField

variable [Scale]

section

/-- A field algebra equipped with a notion of profiles. A *load* specifies
a profile (`P` indexes its components; we may ignore components outside
the test set).

This class is just for use on the long stage; there will be local instances
on base, layer and air fields. As usual with this style of bundling, the
normed algebra structures are meant to be the standard ones. -/
class Load (A : Type) (P : outParam Type) where
  [ring : NormedCommRing A]
  [normOne : NormOneClass A]
  [algebraR : NormedAlgebra 𝓡 A]
  [algebraC : NormedAlgebra 𝓒 A]
  [tower : IsScalarTower 𝓡 𝓒 A]
  [ultra : IsUltrametricDist A]
  [complete : CompleteSpace A]
  test : P → Prop
  earn : A → (P → ℝ) → Prop
  closed (a) : IsClosed {f | earn f a}
  mono {f a b} : earn f a → (∀ p, test p → a p ≤ b p) → earn f b
  nonneg {f a} : earn f a → ∀ p, test p → 0 ≤ a p
  norm {f a} : earn f (fun _ => a) → ‖f‖ ≤ a
  zero : earn 0 (fun _ => 0)
  one : earn 1 (fun _ => 1)
  add {f g a b} : earn f a → earn g b → earn (f + g) (fun p => max (a p) (b p))
  smul {f a} (x : 𝓡) : earn f a → earn (x • f) (fun p => ‖x‖ * a p)
  mul {f g a b} : earn f a → earn g b → earn (f * g) (fun p => a p * b p)

attribute [reducible] Load.ring Load.algebraR Load.algebraC Load.test Load.earn

attribute [local instance] Load.ring Load.normOne Load.algebraR Load.algebraC
  Load.tower Load.ultra Load.complete

namespace Load
variable {A P : Type} [Load A P]

theorem neg {f : A} {a} (h : earn f a) : earn (-f) a := by
  simpa only [norm_neg, norm_one, one_mul, neg_smul, one_smul] using smul (-1) h

end Load

variable {A P : Type} [Load A P]

/-- One profile bound, uniform on an analytic disc of fields. -/
structure Fit (f : 𝓡 → A) (a : P → ℝ) : Prop where
  disc : Disc f
  earn (z) : ‖z‖ < 1 → Load.earn (f z) a

namespace Fit

variable {f g : 𝓡 → A} {a b : P → ℝ}

theorem mono (hf : Fit f a) (h : ∀ p, Load.test A p → a p ≤ b p) : Fit f b where
  disc := hf.disc
  earn z hz := Load.mono (hf.earn z hz) h

theorem norm (hf : Fit f a) {c : ℝ} (h : ∀ p, Load.test A p → a p ≤ c)
    {z} (hz : ‖z‖ < 1) : ‖f z‖ ≤ c :=
  Load.norm (Load.mono (hf.earn z hz) h)

theorem norm_le {r} (h : Fit f (fun _ => r)) {z} (hz : ‖z‖ < 1) : ‖f z‖ ≤ r :=
  Load.norm (h.earn z hz)

theorem norm_const {r} {x : A} (h : Fit (fun _ => x) (fun _ => r)) : ‖x‖ ≤ r :=
  h.norm_le (z := 0) (by simp)

theorem nonneg (hf : Fit f a) : ∀ p, Load.test A p → 0 ≤ a p :=
  Load.nonneg (hf.earn 0 (by simp))

theorem const {x : A} (hx : Load.earn x a) : Fit (fun _ => x) a where
  disc := .const x
  earn _ _ := hx

theorem zero : Fit (fun _ => (0 : A)) (fun _ => 0) := const Load.zero
theorem one : Fit (fun _ => (1 : A)) (fun _ => 1) := const Load.one

theorem add (hf : Fit f a) (hg : Fit g b) :
    Fit (fun z => f z + g z) (fun p => max (a p) (b p)) where
  disc := hf.disc.add hg.disc
  earn z hz := Load.add (hf.earn z hz) (hg.earn z hz)

theorem add' (h : Fit f a) (k : Fit g a) : Fit (fun z => f z + g z) a :=
  (h.add k).mono fun _ _ => (max_self _).le

theorem neg (hf : Fit f a) : Fit (fun z => -f z) a where
  disc := hf.disc.neg
  earn z hz := Load.neg (hf.earn z hz)

theorem sub (hf : Fit f a) (hg : Fit g b) :
    Fit (fun z => f z - g z) (fun p => max (a p) (b p)) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem sub' (hf : Fit f a) (hg : Fit g a) : Fit (fun z => f z - g z) a :=
  (hf.sub hg).mono fun _ _ => (max_self _).le

theorem mul (hf : Fit f a) (hg : Fit g b) :
    Fit (fun z => f z * g z) (fun p => a p * b p) where
  disc := hf.disc.mul hg.disc
  earn z hz := Load.mul (hf.earn z hz) (hg.earn z hz)

theorem pow (hf : Fit f a) (n : ℕ) :
    Fit (fun z => f z ^ n) (fun p => a p ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using (one (A := A))
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem smul (hf : Fit f a) (x : 𝓡) :
    Fit (fun z => x • f z) (fun p => ‖x‖ * a p) where
  disc := (Disc.const _).smul hf.disc
  earn z hz := Load.smul _ (hf.earn z hz)

theorem congr (hf : Fit f a) (h : ∀ z, ‖z‖ < 1 → f z = g z) : Fit g a where
  disc := hf.disc.congr h
  earn z hz := h z hz ▸ hf.earn z hz

/-- Spell a formula backward. -/
theorem via (h : Fit f a) (e : ∀ z, g z = f z) : Fit g a :=
  h.congr fun z _ => (e z).symm

theorem csmul (hf : Fit f a) (x : 𝓡) :
    Fit (fun z => algebraMap 𝓡 𝓒 x • f z) (fun p => ‖x‖ * a p) :=
  (hf.smul x).congr fun z _ => (algebraMap_smul 𝓒 x (f z)).symm

theorem recip (hf : Fit f a) (n : ℕ) :
    Fit (fun z => ((n + 1 : ℕ) : 𝓒)⁻¹ • f z) a := by
  simpa only [map_inv₀, map_natCast, norm_inv, norm_natCast_col (Nat.succ_ne_zero n),
    inv_one, one_mul] using hf.csmul (((n + 1 : ℕ) : 𝓡))⁻¹

theorem half (hf : Fit f a) : Fit (fun z => (2⁻¹ : 𝓒) • f z) a :=
  hf.recip 1

theorem third (hf : Fit f a) : Fit (fun z => (3⁻¹ : 𝓒) • f z) a :=
  hf.recip 2

/-!
## Preservation of profiles by limits and small roots
-/

open Filter Topology

theorem tendsto {s : ℕ → 𝓡 → A}
    (h : ∀ n, Fit (s n) a) (ht : ∀ z, ‖z‖ < 1 → Tendsto (fun n => s n z) atTop (𝓝 (f z))) :
    Fit f a where
  disc := Disc.of_tendsto (fun n => (h n).disc) ht
  earn z hz := (Load.closed a).mem_of_tendsto (ht z hz)
    (Eventually.of_forall fun n => (h n).earn z hz)

theorem series {s : ℕ → 𝓡 → A}
    (h : ∀ n, Fit (s n) a) (ht : ∀ z, ‖z‖ < 1 → HasSum (fun n => s n z) (f z)) :
    Fit f a := by
  refine tendsto (s := fun n z => ∑ i ∈ Finset.range n, s i z)
    (fun n => ?_) (fun z hz => (ht z hz).tendsto_sum_nat)
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact zero.mono (h 0).nonneg
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    exact ih.add' (h n)

theorem inverse (h : Fit f (fun _ => 1)) (hf : ∀ z, ‖z‖ < 1 → ‖f z - 1‖ < 1) :
    Fit (fun z => Ring.inverse (f z)) (fun _ => 1) :=
  series (fun n => ((one.sub h).pow n).mono (fun _ _ => by simp))
    (fun z hz => hasSum_inverse (hf z hz))

theorem root {j} (hf : Fit f a) (hg : Fit g (fun _ => 1)) (hj : Fit j (fun _ => 1))
    (ha : ∀ p, Load.test A p → a p ≤ 1)
    (h : ∀ z, ‖z‖ < 1 → ‖f z‖ < 1) :
    Fit (fun z => Cub.root (f z) (g z) (j z)) a := by
  refine tendsto (s := fun n z => Cub.approx (f z) (g z) (j z) n)
    (fun n => ?_) (fun z hz => Cub.tendsto (h z hz)
      (Load.norm (hg.earn z hz)) (Load.norm (hj.earn z hz)))
  induction n with
  | zero => exact zero.mono hf.nonneg
  | succ n ih =>
    refine ((hf.add (hg.mul (ih.pow 2))).add (hj.mul (ih.pow 3))).mono (fun p hp => ?_)
    rw [one_mul, one_mul]
    exact max_le (max_le le_rfl (pow_le_of_le_one (hf.nonneg p hp) (ha p hp) (by decide)))
      (pow_le_of_le_one (hf.nonneg p hp) (ha p hp) (by decide))

/-- Pack a unit estimate and the size of the difference from 1. -/
theorem of_delta (h : Fit (fun z => f z - 1) a)
    (ha : ∀ p, Load.test A p → a p ≤ 1) : Fit f (fun _ => 1) :=
  ((h.mono ha).add' one).congr fun _ _ => sub_add_cancel _ _

theorem inverse_sub_one (h : Fit (fun z => f z - 1) a)
    (ha : ∀ p, Load.test A p → a p ≤ 1)
    (hf : ∀ z, ‖z‖ < 1 → ‖f z - 1‖ < 1) :
    Fit (fun z => Ring.inverse (f z) - 1) a := by
  have h' := h.of_delta ha
  refine (((h'.inverse hf).mul h.neg).mono (b := a) (fun _ _ => (one_mul _).le)).congr ?_
  intro z hz
  rw [neg_sub, mul_sub, mul_one, Ring.inverse_mul_cancel _ (near_unit (hf z hz))]

theorem sqrt_sub_one (h : Fit (fun z => f z - 1) a)
    (ha : ∀ p, Load.test A p → a p ≤ 1)
    (hf : ∀ z, ‖z‖ < 1 → ‖f z - 1‖ < 1) :
    Fit (fun z => Cub.sqrt (f z) - 1) a := by
  have u : Fit (fun z => Cub.half * (f z - 1)) a :=
    h.half.congr (fun _ _ => Algebra.smul_def ..)
  have v : Fit (fun _ => (Cub.half : A)) (fun _ => 1) :=
    one.half.congr (fun _ _ => Algebra.algebraMap_eq_smul_one _ |>.symm)
  simp only [Cub.sqrt, add_sub_cancel_left]
  exact u.root v.neg (zero.mono fun _ _ => zero_le_one) ha
    (fun z hz => Cub.half_small (hf z hz))

end Fit

theorem Fit.clm {E F P Q : Type} [Load E P] [Load F Q] {f a b} (hf : Fit f a)
    (l : E →L[𝓒] F) (h : ∀ {x}, Load.earn x a → Load.earn (l x) b) :
    Fit (fun z => l (f z)) b where
  disc := hf.disc.cmap l
  earn z hz := h (hf.earn z hz)

end

/-!
## The three profile types on the long stage
-/

open Memory FiberEquations Filter Topology
open scoped FastPack FastFlight

variable [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props]

namespace FastFlight

section

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X] {d : Tile X}
    (base : X → TZ) (dir : TZ → Set X)

omit [Params] [FarApart] [EmissionCurve.Props] in
theorem zoneClosed (a) : IsClosed {f : Packet d | ZoneBudget base dir f a} := by
  refine isClosed_iff_frequently.mpr (fun f h => ?_)
  have k {s : Set (Packet d)} (hs : IsClosed s) (p : ∀ g, ZoneBudget base dir g a → g ∈ s) : f ∈ s :=
    isClosed_iff_frequently.mp hs f (h.mono p)
  exact {
    real := k (s := {g | star g = g}) (isClosed_eq continuous_star continuous_id) (fun _ h => h.real)
    periodic := k (Packet.isClosed_periodic _ _) (fun _ h => h.periodic)
    pays := fun hx => k (Packet.Pays.isClosed ..) (fun _ h => h.pays hx)
  }

abbrev zoneLoad (h₁ : Set.MapsTo base d.dom whole) (h₂ : Set.SurjOn base d.dom whole) :
    Load (Packet d) TZ where
  test := (· ∈ whole)
  earn := ZoneBudget base dir
  closed := zoneClosed base dir
  mono hf h := ⟨hf.real, hf.periodic, fun u => (hf.pays u).mono (h _ (h₁ u))⟩
  nonneg hf _ h := by
    obtain ⟨_, u, rfl⟩ := h₂ h
    exact (hf.pays u).nonneg
  norm hf := Pack.norm_le fun i => TrigonometricField.norm_le fun _ h => (hf.pays h).norm i
  zero := ⟨star_zero _, .zero, fun h => .zero h⟩
  one := ⟨star_one _, .one, fun h => .one h⟩
  add f g := ⟨IsSelfAdjoint.add f.real g.real, f.periodic.add g.periodic,
    fun h => (f.pays h).add (g.pays h)⟩
  smul x f := ⟨IsSelfAdjoint.smul (star_trivial _) f.real, f.periodic.smul x,
    fun h => (f.pays h).smul_real x⟩
  mul f g := ⟨IsSelfAdjoint.mul f.real g.real, f.periodic.mul g.periodic,
    fun h => (f.pays h).mul (g.pays h)⟩

end

@[reducible] scoped instance : Load Base TZ :=
  zoneLoad (fun x => x) chart.dir (fun _ h => h) (fun x h => ⟨x, h, rfl⟩)

@[reducible] scoped instance : Load Sky TZ :=
  zoneLoad Prod.fst skyDir (fun _ h => h.1) (fun x h => ⟨(x, 0), ⟨h, Column.height_zero⟩, rfl⟩)

variable [Layout] [LayoutBounds]

theorem aboard_closed (a) : IsClosed {f | Aboard whole f a} := by
  refine isClosed_iff_frequently.mpr (fun f h => ?_)
  have k {s} (hs : IsClosed s) (p : ∀ g, Aboard whole g a → g ∈ s) : f ∈ s :=
    isClosed_iff_frequently.mp hs f (h.mono p)
  have c b i : Continuous (fun f : Fleet => f b i) :=
    (continuous_apply _).comp (continuous_apply _)
  exact {
    real := k (s := {g | star g = g}) (isClosed_eq continuous_star continuous_id)
      (fun _ h => h.real)
    periodic := fun b i => k ((Packet.isClosed_periodic _ _).preimage (c b i))
      (fun _ h => h.periodic b i)
    pays := fun v => k ((Packet.Pays.isClosed ..).preimage (c ..)) (fun _ h => h.pays v)
  }

@[reducible] scoped instance : Load Fleet Site where
  test p := p.Valid
  earn := Aboard whole
  closed := aboard_closed
  mono hf h := ⟨hf.real, hf.periodic, fun v => (hf.pays v).mono (h _ v)⟩
  nonneg hf _ h := (hf.pays h).nonneg
  norm hf := (pi_norm_le_iff_of_nonempty _).mpr fun b => (pi_norm_le_iff_of_nonempty _).mpr
    fun i => Pack.norm_le fun l => TrigonometricField.norm_le fun x h =>
      (hf.pays (s := ⟨b, i, x.1.1, x.1.2, x.2⟩) ⟨h.1.1, h⟩).norm l
  zero := ⟨star_zero _, fun _ _ => .zero, fun h => .zero h.2⟩
  one := ⟨star_one _, fun _ _ => .one, fun h => .one h.2⟩
  add f g := ⟨IsSelfAdjoint.add f.real g.real, fun b i => (f.periodic b i).add (g.periodic b i),
    fun h => (f.pays h).add (g.pays h)⟩
  smul x f := ⟨IsSelfAdjoint.smul (star_trivial _) f.real, fun b i => (f.periodic b i).smul x,
    fun h => (f.pays h).smul_real x⟩
  mul f g := ⟨IsSelfAdjoint.mul f.real g.real, fun b i => (f.periodic b i).mul (g.periodic b i),
    fun h => (f.pays h).mul (g.pays h)⟩

end FastFlight

end HarmonicTransfer.CylinderEvolution

end

end OAI.MathematicalPhysics.NavierStokes
