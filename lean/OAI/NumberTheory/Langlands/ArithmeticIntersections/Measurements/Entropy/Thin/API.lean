module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Thin.Request
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Market.Perturb
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.SaveAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Market.MarketBasic
import OAI.NumberTheory.Langlands.Mean.Mass

/-!
# Horizontal comparison

Support predicate for measurements:N:pf.

Costs are as in the manuscript; see `Request` for the geometry,
heights and deficits part. We prove a threshold form (uniform
bound through positive-mass lower bounds, rather than averages
over such a set).

The statistical budget requirement is given in abstract form
(`../../PF/Market/Perturb`) so this statement doesn't need explicit sensor
specifications or background tensors.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Thin

open Filter MeasureTheory NumberField
open Real (log exp)
open scoped RealInnerProductSpace ENNReal


open PF

/-- Alphabet signal and its records ("wall"). Off the wedge,
record support dominates. Use a wedge including boundaries (within
the open right halfplane) for polyhedral wedges; healthy to
modify it by including bin interiors if necessary. No conditions
on the horizontal axis. The wall sites include 0 (the terminal).
Coordinates centered there throughout. -/
structure Signal (r : Request) (X : Type) where
  A : Type
  [finite : Finite A]
  π : X → A
  y : A → 𝓞 r.P.F
  box : r.P.Box y r.N
  w : Finset Plane
  origin : 0 ∈ w
  off (s : Pole) (x : ℝ) : x ∉ r.wedge s →
    ⟪r.v, s.slice x⟫ ≤ roof w (s.slice x)

attribute [instance] Signal.finite

def Request.depth (r : Request) (q : Plane) : ℝ :=
  if r.a < q.re ∧ q.re < r.b then ⟪r.v, q⟫ else 0

variable {N X I : Type}

/-- Embedding, precomposed with the selected color. -/
def Palette.emb (P : Palette) (B : Samples N) (p : Nat.Primes) (i : B.sample p) :
    P.F →+* Cp p :=
  ((algebraMap (QpBar p) (Cp p)).comp ((B.emb p i).comp P.F.emb)).comp
    P.color.toRingEquiv.toRingHom

namespace Signal

variable {r : Request} (x : Signal r X)

open Classical in
def cost : ℝ :=
  (Tensor.meanWidth (insert r.v x.w) - Tensor.meanWidth x.w) * log (Nat.card x.A)

variable (B : Samples N) (ap : Apt N) [Finite X]

def record (t : ℝ) : B.Pack X :=
  B.record (ap.site (t • r.v)) x.π

def wall (t : ℝ) : B.Pack X :=
  ∏ v ∈ x.w, B.record (ap.site (t • v)) x.π

def test [VerticalSystem] [Nontrivial N] (t : ℝ) : B.Pack X :=
  fun p i =>
    (((B.loc p i).test ap 0 (Reading.arith (r.P.emb B p i) r.q x.y)
      (fun q => t * r.depth q)).pull x.π).val

end Signal

variable [Finite X]

section
variable (B : Samples N) (ap : Apt N) {r : I → Request} (x : ∀ i, Signal (r i) X)

def walls (t : ℝ) : B.Pack X :=
  ∏ᶠ i, (x i).wall B ap t

/-- Auxiliary extension (of all P, including ordinary sensors)
to wall records and further records at displacement v, *without*
branch tests. -/
def extensions (t : ℝ) : B.Pack X :=
  walls B ap x t * ∏ᶠ i, (x i).record B ap t

/-- Configurations with branch tests. -/
def read [VerticalSystem] [Nontrivial N] (P : ℝ → B.Pack X) (t : ℝ) : B.Pack X :=
  P t * ∏ᶠ i, ((x i).wall B ap t * (x i).test B ap t)

/-- Δ covers record increments: the sum of width costs is a
canonical choice, but can also prove directly. -/
def Tolerates (P : ℝ → B.Pack X) (Δ : ℝ) : Prop :=
  (∑ᶠ i, (x i).cost) ≤ Δ ∨
  ∀ t, 0 < t → P t * extensions B ap x t ≤ B.shift (P t * walls B ap x t) (t * Δ : ℝ)

end

variable [VerticalSystem]

/-- Support conclusion, after choosing the packets on the requests. -/
def Support [Nontrivial N] (B : Samples N) (ap : Apt N) (M : PF.Market B)
    (E : Finset Nat.Primes) (r : I → Request) (Y : ∀ i, (r i).idx → Ridge.Report) : Prop :=
  ∀ {X : Type} [Finite X] [Nonempty X] (x : ∀ i, Signal (r i) X)
    (P Q : ℝ → B.Pack X) (Δ fee : ℝ),
    Tolerates B ap x P Δ → M.Link E P Q (extensions B ap x) Δ fee →
    ∀ f : ∀ p, B.sample p → ℝ, (∀ p ∈ E, HasBound (f p)) →
      (∀ p ∈ E, ∀ i, (read B ap x Q 1 p i).price ≤ f p i) →
      ∀ p₀ ∈ E, ∀ z : ℝ, 0 < z → ∀ τ : ℝ,
        0 < (B.mean p₀).mass {i | τ ≤ (read B ap x P z p₀ i).price} →
        (E.card / z) * τ ≤ (∑ p ∈ E, B.mean p (f p)) + fee +
          ∑ᶠ i, (r i).charge E.card (Y i)

variable [Nontrivial N] {B : Samples N}

section
variable (ap : Apt N) (M : PF.Market B) [M.Law]
variable [Finite I] {r : I → Request} (x : ∀ i, Signal (r i) X)

lemma walls_dil : M.Dil (walls B ap x) := by
  let := Fintype.ofFinite I
  unfold walls Signal.wall
  simp only [finprod_eq_prod_of_fintype]
  exact PF.Market.Dil.prod _ (fun _ _ => .prod _ fun _ _ => M.dil_record ..)

lemma extensions_dil : M.Dil (extensions B ap x) := by
  let := Fintype.ofFinite I
  unfold extensions Signal.record
  simp only [finprod_eq_prod_of_fintype]
  exact (walls_dil ap M x).mul (.prod _ fun _ _ => M.dil_record ..)

end

omit [VerticalSystem] in
private lemma conditional {α : Type} (μ : Mean α) {r b : ℝ} (hr : 0 < r)
    {f : α → EReal} (h : ∀ τ : ℝ, 0 < μ.mass {i | τ ≤ f i} → r * τ ≤ b)
    {s : Set α} (hs : 0 < μ.mass s) {g : α → ℝ} (hg : HasBound g)
    (hgf : ∀ i ∈ s, (g i : EReal) ≤ f i) :
    r * (μ (s.indicator g) / μ.mass s) ≤ b := by
  rw [← le_div_iff₀' hr]
  apply le_of_forall_gt_imp_ge_of_dense
  intro τ hτ
  let A := {i | τ ≤ f i}
  have ha : Aᶜ ∈ μ.ae := by
    rw [Mean.mem_ae, μ.mass_compl, sub_eq_self]
    exact le_antisymm (not_lt.mp fun hA => hτ.not_ge ((le_div_iff₀' hr).mpr (h _ hA)))
      (μ.mass_nonneg _)
  rw [div_le_iff₀ hs, ← μ.indicator_const]
  apply μ.mono_ae (hg.indicator _) ((HasBound.const _).indicator _)
  filter_upwards [ha] with i hi
  have hi' : f i < τ := not_le.mp hi
  by_cases hx : i ∈ s
  · simpa [hx] using EReal.coe_le_coe_iff.mp ((hgf i hx).trans hi'.le)
  · simp [hx]

/-- Support also gives the version with bounded prices
(or upper/lower bounds in the appropriate directions) and a
conditional average over a positive-mass set, as in N. -/
lemma Support.average [Nonempty X] {ap : Apt N} {M : PF.Market B} {E : Finset Nat.Primes}
    {r : I → Request} {Y} (h : Support B ap M E r Y)
    (x : ∀ i, Signal (r i) X) {P Q : ℝ → B.Pack X} {Δ fee : ℝ}
    (ht : Tolerates B ap x P Δ) (hl : M.Link E P Q (extensions B ap x) Δ fee)
    {f : ∀ p, B.sample p → ℝ} (hb : ∀ p ∈ E, HasBound (f p))
    (hf : ∀ p ∈ E, ∀ i, (read B ap x Q 1 p i).price ≤ f p i)
    {p} (hp : p ∈ E) {z : ℝ} (hz : 0 < z)
    {s : Set (B.sample p)} (hs : 0 < (B.mean p).mass s)
    {g : B.sample p → ℝ} (hg : HasBound g)
    (hg' : ∀ i ∈ s, (g i : EReal) ≤ (read B ap x P z p i).price) :
    (E.card / z) * (B.mean p (s.indicator g) / (B.mean p).mass s) ≤
      (∑ p ∈ E, B.mean p (f p)) + fee + ∑ᶠ i, (r i).charge E.card (Y i) :=
  conditional _
    (div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_,hp⟩)) hz)
    (h x _ _ _ _ ht hl _ hb hf p hp z hz) hs hg hg'

end Thin

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
