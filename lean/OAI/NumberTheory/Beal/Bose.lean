module

public import OAI.NumberTheory.Beal.Bose.Query
public import OAI.NumberTheory.Beal.Bose.Cost
public import OAI.NumberTheory.Beal.Bose.SeedBasic
public import OAI.NumberTheory.Beal.Profile.LogHaar
public import OAI.NumberTheory.Beal.ProbeCalculus.ReadingLaws
public import Mathlib.MeasureTheory.Measure.Stieltjes

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal

open Cone ProbeCalculus Profile Filter MeasureTheory
open scoped ENNReal Topology

namespace Seed

/-- Upper bound on the entropy fee for the bit revealing the duplicate. -/
@[expose] def bitFee (q : ℕ) : ℝ := (Real.log q + 1) / q

/-- Upper bound for the shortfall when testing a power query on the common seed. -/
@[expose] def loss (p : Nat.Primes) (h b s : ℝ) : ℝ :=
  if p.val < cutoff b then
    boseCost h (q p (cutoff b) * s) + max h 0 * bitFee (q p (cutoff b))
  else
    boseCost h s

end Seed

namespace BoseDist

open scoped Classical

/-- For a convex C¹ function, the Stieltjes function given by its derivative.
We will use this in the height coordinate at score 1. -/
@[expose] def cdf (F : ℝ → ℝ) : StieltjesFunction ℝ :=
  if h : Monotone (deriv F) then h.stieltjesFunction else .const ℝ 0

/-- Change to zoomed frequency, height `x` corresponding to `b / x`. -/
@[expose] def zoom (F : ℝ → ℝ) (b : ℝ) : Measure ℝ :=
  if 0 < b then (cdf F).measure.map (fun x => b / x) else 0

end BoseDist

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}

namespace LocalModel

/-- Radial Bose measure in a sector, at zoom parameter `b`. -/
def μ (L : LocalModel B p) (I : Sector) : ℝ → Measure ℝ :=
  BoseDist.zoom (fun h => L.pot I h 1)

theorem μ_def (L : LocalModel B p) (I : Sector) : L.μ I = BoseDist.zoom (fun h => L.pot I h 1) := by
  rw [μ]

/-- Query laws. -/
structure QueryLaws (L : LocalModel B p) : Prop where
  shift_query {I S a c s} (hs : 0 ≤ s) (d) :
    (L.query I S a c s).shift d = L.query I S (a+d) (c+d) s
  res_query {I J S a c s} (hs : 0 ≤ s) (h : J ≤ I) :
    (L.query I S a c s).res J = L.query J S a c s
  tap_le_query {I S a c s} (hs : 0 ≤ s) :
    Probe.tap a ≤ L.query I S a c s
  query_le_taps {I S a c s} (hs : 0 ≤ s) :
    L.query I S a c s ≤ Probe.tap a ⊔ Probe.tap c
  query_floor {I S a b c s} (hs : 0 ≤ s) (h : ∀ r ∈ I, temp r a ≤ temp r b) :
    L.query I S a c s ⊔ Probe.tap b = L.query I S b c s
  query_mono {I S a c c' s s'} (hs' : 0 ≤ s') (hs : s' ≤ s)
      (h : ∀ r ∈ I, temp r c ≤ temp r c') :
    L.query I S a c s ≤ L.query I S a c' s'
  query_interp {I S a c d s s' t} (hs : 0 ≤ s) (hs' : 0 ≤ s')
      (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    L.query I S a ((1-t) • c + t • d) ((1-t)*s + t*s') ≤
      L.query I S a c s ⊔ L.query I S a d s'
  pull_query_scale {I S a c s k u} (hs : 0 ≤ s)
      (hu : u ∈ L.O) (hk : L.av u = Real.exp (-k)) :
    (L.query I S a c s).pull a (fun i => S.scale (L.red i u)) = L.query I S a c (s+k)
  pull_query_unary_le {I S T a c s} {m n : ℕ} (g : Shape.Unary m n S T) (hs : 0 ≤ s) :
    (L.query I T a c (n*s)).pull a (fun _ => g.f) ≤ L.query I S a c (m*s)
  pull_query_unary {I S T a c s} {m n : ℕ} {g : Shape.Unary m n S T}
      (hg : g.Reflects) (hs : 0 ≤ s) :
    (L.query I T a c (n*s)).pull a (fun _ => g.f) = L.query I S a c (m*s)
  has_query_coord {W : World L.series} {I S a c s x} (hs : 0 ≤ s) :
    W.Has (L.query I S a c s) x ↔
      ∀ d, W.Has (L.ask I a c (S.w d * s)) (fun i z => S.coord (x i z) d)
  has_query_bilin {W : World L.series} {I S T V a c s t x y} (g : Shape.Bilin S T V)
      (hs : 0 ≤ s) (ht : 0 ≤ t) (hx : W.Has (L.query I S a c s) x)
      (hy : W.Has (L.query I T a c t) y) :
    W.Has (L.query I V a c (s+t)) (fun i z => g.f (x i z) (y i z))
  cap_query {I a c s} (S : Shape) [Fintype S.D] (hs : 0 ≤ s) :
    (L.query I S a c s).cap a = ∑ d, (L.ask I a c (S.w d * s)).cap a
  /-- Raw realization using any lifts in the stage subring (floor 0). -/
  realizes_read_ask {I c s u} {X : ι B → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
      {A : ∀ i, Env (X i)} {x : ∀ i, X i → B}
      (hx : ∀ᶠ i in U B, (A i).Typed I (x i) ∧ ∀ z, x i z ∈ L.S i)
      (hu : L.av u = Real.exp (-s)) (hs : 0 ≤ s) :
    ((L.ask I 0 c s).read (fun i z => L.red i (x i z)) : Read L.series A).Realizes
      (fun i => (Leg.power L.lab (fun z => u * x i z)).atSite c)
  /-- Likewise at general floor `a`, including an auxiliary tap on the actual lift at `a`. -/
  realizes_tap_sup_read_ask {I a c s u} {X : ι B → Type} [∀ i, Finite (X i)]
      [∀ i, Nonempty (X i)] {A : ∀ i, Env (X i)} {x : ∀ i, X i → B}
      (hx : ∀ᶠ i in U B, (A i).Typed I (x i) ∧ ∀ z, x i z ∈ L.S i)
      (hu : L.av u = Real.exp (-s)) (hs : 0 ≤ s) :
    (Read.tap a x ⊔ (L.ask I a c s).read (fun i z => L.red i (x i z)) :
      Read L.series A).Realizes
        (fun i => Body.tap L.lab a (x i) + (Leg.power L.lab (fun z => u * x i z)).atSite c)
  /-- Vandermonde rescue for labels with distinct residues. -/
  ub_tap_read_ask {I a c s} {X : ι B → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
      {A : ∀ i, Env (X i)} {Y : Type} [Finite Y]
      {f : ∀ i, X i → Y} (hf : ∀ᶠ i in U B, (A i).Typed I (f i))
      {x : ∀ i, Y → L.R i}
      (hx : ∀ᶠ i in U B, Pairwise (fun y z => L.av (L.lift i (x i y) - L.lift i (x i z)) = 1))
      (hs : 0 ≤ s) :
    (Read.tap c f : Read L.series A).UB
      ((L.ask I a c s).read (fun i z => x i (f i z)))
      (Asymptotic.const (U B) (((Nat.card Y : ℝ) - 1) * s))

/-- Single-lab laws. -/
structure BoseLaws (L : LocalModel B p) : Prop extends QueryLaws L where
  μ_le_logHaar (I b) :
    L.μ I b ≤ logHaar
  μ_Ici_lt_top (I b) {r} (hr : 0 < r) :
    L.μ I b (Set.Ici r) < ∞
  μ_mul (I b) {t} (ht : 0 < t) :
    L.μ I (b*t) = (L.μ I b).map (fun r => t*r)
  μ_split {I J K : Sector} (h : I.Split J K) (b) :
    L.μ I b = L.μ J b + L.μ K b
  μ_partition {I : Sector} {s} (h : I.Partition s) (b) :
    L.μ I b = ∑ J ∈ s, L.μ J b
  integrable_hinge (I b h) {s} (hs : 0 < s) :
    Integrable (fun r => max (h - s / r) 0) (L.μ I b)
  cap_ask (I a h) {s b} (hb : 0 < b) (hs : 0 < s) :
    (L.ask I a (a + up h) (s/b)).cap a =
      Asymptotic.const (U B) (∫ r, max (h - s / r) 0 ∂L.μ I b)
  cap_ask_le (I a h) {s} (hs : 0 < s) :
    (L.ask I a (a + up h) s).cap a ≤ Asymptotic.const (U B) (boseCost h s)
  ask_seed (I h b) {s} {A : Type} [Field A] [CharZero A] [IsAlgClosed A]
      (emb : A →+* B) (hs : 0 < s) :
    (L.ask I 0 (up h) s).cap 0 ≤
      ((L.ask I 0 (up h) s).read (fun i x => L.red i (emb (Seed.value A x))) :
        Read L.series (fun _ => Env.atom I (Seed b))).cost +
          Asymptotic.const (U B) (Seed.loss p h b s)

end LocalModel

/-- Law class: query principles, radial measure and common seed. -/
class Bose : Prop where
  laws {B : Type} [Field B] [CharZero B] {p} (L : LocalModel B p) : L.BoseLaws
  tends_μ {B : Type} [Field B] [CharZero B] {p} {Z : Type} {z : Filter Z} {b}
      (L : Z → LocalModel B p) (I) (hb : Tendsto b z atTop)
      {f : ℝ → ℝ} (hf : Integrable f logHaar) :
    Tendsto (fun i => ∫ r, f r ∂(L i).μ I (b i)) z
      (𝓝 (I.mass * ∫ r, f r ∂logHaar))
  tends_seed_loss {Z : Type} {z : Filter Z} (p h) {b s : Z → ℝ} (hb : Tendsto b z atTop)
      {c} (hc : 0 < c) (hs : ∀ᶠ i in z, c ≤ b i * s i) :
    Tendsto (fun i => Seed.loss p h (b i) (s i)) z (𝓝 0)

theorem LocalModel.bose [Bose] (L : LocalModel B p) : L.BoseLaws := Bose.laws L

end OAI.NumberTheory.Beal
