module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.ChartBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.TariffBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.SymbolDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.VertexDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltra

/-!
# Bilinear processes on packets: price hypotheses

Infrastructure for V.D1.5 (also Ri3; vertex prices in Wick estimates
throughout). We organize the price hypotheses so the proof of the
normal form can be shared by many applications.

* `Tariff.Pairs`: the simple price hypothesis: strongest motivation is
  composing Wick tensors. For the two inputs and output, take a tariff
  each (and maps specifying which inputs for each output). Suppose that
  letting any fixed spatial vertex of unit fee act on such collections
  of spatial inputs costs `C`. The same `C` can then be used through the
  normal form, a much more elaborate process.
* `ExchangeAPI`: already, the plain product enjoys this rule, also after
  cylinder/torus transitions.
* `Tariff.PeakPairs`: variant permitting a sup bound instead of a
  Bernstein factor; useful for deterministic bounds.
* `Rate`: a more general pricing for spacetime fields. In the tilt estimate
  this lets us accommodate a weight in time.

Estimates here are all at budget `subpow`. Amounts are tame, so we never
have to compare two negligible things.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open Ultra Micro
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

variable [Freq]
variable {I J K : Hy Type}
variable {p q r A B C : Hy ℝ}

/-! ## Basic pairing hypothesis -/

namespace Tariff

/-- Price hypothesis for three tariffs (inputs `t,u`, output `v`).
`left` and `right` give input labels corresponding to an output label.
Fourier arrays are on the spatial torus. The price `C` can include
e.g. an orientation-dependent Bernstein factor. -/
structure Pairs (p q r : Hy ℝ)
    (t : Tariff subpow I) (u : Tariff subpow J) (v : Tariff subpow K)
    (left : Family (K → I)) (right : Family (K → J)) (C : Hy ℝ) : Prop where
  tame : Tame C
  cost {ι κ σ : Type} [Fintype ι] [Fintype κ] [Fintype σ]
      {x : Family (I → FSeq 3 ι)} {y : Family (J → FSeq 3 κ)}
      {T : Hy (FVertex ι κ σ)} {A B D : Hy ℝ} :
    Tame A → Tame B → Tame D →
    t.Cost x A → u.Cost y B → Fee subpow p q r T D →
    v.Cost (fun k => fire T (x (left k)) (y (right k))) (C * D * A * B)

/-! ## Prices allowing sup estimates -/

/-- Flags testing peaks of capped spatial Fourier arrays. -/
def Flags {ι : Type} (a : Prop) (x : Family (I → FSeq 3 ι)) (A : Hy ℝ) : Prop :=
  a → ∀ i : Family I, Peak subpow (hard capFreq (x i)) A

end Tariff

/-- A vertex reads only frequencies under the distant cap. -/
def CapReads {ι κ σ : Type} (T : Hy (FVertex ι κ σ)) : Prop :=
  Ev (InSupp (portBox capFreq ×ˢ portBox capFreq) T)

namespace Tariff

/-- Pairing hypothesis, allowed to test additionally for a sup estimate
according to flags `a,b`. Used for deterministic bounds. -/
structure PeakPairs (a b : Prop) (p q r : Hy ℝ)
    (t : Tariff subpow I) (u : Tariff subpow J) (v : Tariff subpow K)
    (left : Family (K → I)) (right : Family (K → J)) (C : Hy ℝ) : Prop where
  tame : Tame C
  cost {ι κ σ : Type} [Fintype ι] [Fintype κ] [Fintype σ]
      {x : Family (I → FSeq 3 ι)} {y : Family (J → FSeq 3 κ)}
      {T : Hy (FVertex ι κ σ)} {A B D : Hy ℝ} :
    Tame A → Tame B → Tame D →
    t.Cost x A → u.Cost y B → Flags a x A → Flags b y B →
    CapReads T → Fee subpow p q r T D →
    v.Cost (fun k => fire T (x (left k)) (y (right k))) (C * D * A * B)

theorem Pairs.peakPairs {t : Tariff subpow I} {u : Tariff subpow J} {v : Tariff subpow K}
    {left : Family (K → I)} {right : Family (K → J)}
    (h : Pairs p q r t u v left right C) :
    PeakPairs False False p q r t u v left right C :=
  ⟨h.tame, fun ha hb hd hx hy _ _ _ ht => h.cost ha hb hd hx hy ht⟩

/-- Basic (label by label) tariff: flag a peak on one input,
pay no Bernstein factor. -/
theorem peakPairs_basic {a b : Prop} (h : a ∨ b)
    (left : Family (K → I)) (right : Family (K → J)) :
    PeakPairs a b p q r (basic _ _) (basic _ _) (basic _ _) left right 1 := by
  refine ⟨.one, ?_⟩
  intro ι κ σ _ _ _ x y T A B D hA hB hD hx hy fx fy cap fee
  simp only [one_mul]
  refine cost_basic.mpr ⟨((hD.mul hA).mul hB).nz, fun k => ?_⟩
  suffices OBall subpow 1
      (fire T (hard capFreq (x (left k))) (hard capFreq (y (right k)))) (D*A*B) from
    this.congr (cap.mono fun g => by rw [hard, hard, fire_proj g])
  rcases h with ha|hb
  · apply fee.peak.left (fx ha _)
    simpa only [hard] using ((cost_basic.mp hy).2 (right k)).proj (portBox capFreq)
  · refine fee.peak.right ?_ (fy hb _)
    simpa only [hard] using ((cost_basic.mp hx).2 (left k)).proj (portBox capFreq)

end Tariff

/-! ## More general cost structures -/

/-- Spatial Fourier analysis of spacetime fields. -/
def snapshots (ι : Type) :
    (V 4 → ι → ℂ) →ₗ[ℂ] (ℝ → FSeq 3 ι) :=
  LinearMap.pi fun t => vanalyze ∘ₗ LinearMap.pi (fun x => LinearMap.proj (tx t x))

omit [Freq] in
theorem snapshots_apply {ι : Type} (f : V 4 → ι → ℂ) (t : ℝ) :
    snapshots ι f t = vanalyze (fun x => f (tx t x)) := rfl

attribute [irreducible] snapshots

/-- Price predicate for time families of slice Fourier arrays.
Unlike in a tariff, the times need not be tested individually in order
to price the family. -/
structure Rate (I : Hy Type) where
  Cost {ι : Type} [Fintype ι] (x : Family (I → ℝ → FSeq 3 ι)) (A : Hy ℝ) : Prop

namespace Rate

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Price predicate for spacetime fields. -/
def Field (t : Rate I)
    (f : Family (I → V 4 → ι → ℂ)) (A : Hy ℝ) : Prop :=
  t.Cost (fun i => snapshots ι (f i)) A

/-- Axioms for a rate.

* All costs here are tame.
* Monotonicity and linear operations use the soft budget.
* The negligible threshold is tested at every label and time.
* The last axiom concerns only actual spacetime fields. It says that,
  on bandwidth-bounded regular fields, high-frequency compact symbols of
  size `B` (`x` frequency cost 1 here) have operator norm `B`.
  Use left quantization on the whole spacetime torus.
-/
structure Valid (t : Rate I) : Prop where
  tame {ι : Type} [Fintype ι] {x : Family (I → ℝ → FSeq 3 ι)} {A : Hy ℝ} :
    t.Cost x A → Tame A
  congr {ι : Type} [Fintype ι] {x y : Family (I → ℝ → FSeq 3 ι)} {A : Hy ℝ} :
    t.Cost x A → Ev (x = y) → t.Cost y A
  tiny {ι : Type} [Fintype ι] {x : Family (I → ℝ → FSeq 3 ι)} {A : Hy ℝ} :
    Tame A → (∀ (i : Family I) (s : Hy ℝ), Dust (x i s)) → t.Cost x A
  mono {ι : Type} [Fintype ι] {x : Family (I → ℝ → FSeq 3 ι)} {A B : Hy ℝ} :
    t.Cost x A → Tame B → A ≲ₛ B → t.Cost x B
  smul {ι : Type} [Fintype ι] {x : Family (I → ℝ → FSeq 3 ι)} {A B : Hy ℝ} {c : Hy ℂ} :
    t.Cost x A → Tame B → ‖c‖ ≲ₛ B → t.Cost (c • x) (B*A)
  add {ι : Type} [Fintype ι] {x y : Family (I → ℝ → FSeq 3 ι)} {A : Hy ℝ} :
    t.Cost x A → t.Cost y A → t.Cost (x+y) A
  sum {ι : Type} [Fintype ι] {L : Hy Type} [Testable L]
      {x : Family (L → I → ℝ → FSeq 3 ι)} {s : Family (Finset L)} {A : Hy ℝ} :
    Tame A → (fun [UIdx] => (s.card : ℝ)) ≲ₛ 1 →
    (∀ l : Family L, Ev (l ∈ s) → t.Cost (x l) A) →
    t.Cost (∑ l ∈ s, x l) A
  act_left {ι κ : Type} [Fintype ι] [Fintype κ]
      {f : Family (I → V 4 → ι → ℂ)} {a : Hy (MSym 4 ι κ)} {A B p : Hy ℝ} :
    (∀ i : Family I, Low (Freq.N^10) (f i)) →
    t.Field f A → High p → Tame B → CompactBand p 1 B a →
    t.Field (fun i => act capFreq 0 a (f i)) (B*A)

/-- Additional axiom needed on output: closure under conjugation. -/
def IsReal (t : Rate I) : Prop :=
  ∀ {ι : Type} [Fintype ι] {f : Family (I → V 4 → ι → ℂ)} {A : Hy ℝ},
    (∀ i : Family I, Low (Freq.N^10) (f i)) →
    t.Field f A → t.Field (star f) A

/-- Strong to weak price estimate. -/
def Relax (t u : Rate I) : Prop :=
  ∀ {ι : Type} [Fintype ι] {x : Family (I → ℝ → FSeq 3 ι)} {A : Hy ℝ},
    t.Cost x A → u.Cost x A

/-- Price hypothesis in terms of rates. Unlike `Tariff.Pairs`:
the test vertex can depend on time (but not the label); we only need test
vertices reading frequencies under the distant cap. -/
structure Pairs (p q r : Hy ℝ) (t : Rate I) (u : Rate J) (v : Rate K)
    (left : Family (K → I)) (right : Family (K → J)) (C : Hy ℝ) : Prop where
  tame : Tame C
  cost {ι κ σ : Type} [Fintype ι] [Fintype κ] [Fintype σ]
      {x : Family (I → ℝ → FSeq 3 ι)} {y : Family (J → ℝ → FSeq 3 κ)}
      {T : Hy (ℝ → FVertex ι κ σ)} {A B D : Hy ℝ} :
    Tame D → t.Cost x A → u.Cost y B →
    (∀ s : Hy ℝ, CapReads (T s)) → (∀ s : Hy ℝ, Fee subpow p q r (T s) D) →
    v.Cost (fun k s => fire (T s) (x (left k) s) (y (right k) s)) (C * D * A * B)

/-! ## Convenience lemmas for fields -/

namespace Valid

variable {f g : Family (I → V 4 → ι → ℂ)}
variable {t : Rate I}

theorem field_tame (v : t.Valid) (h : t.Field f A) : Tame A :=
  v.tame h

theorem field_congr (v : t.Valid) (h : t.Field f A) (e : Ev (f = g)) :
    t.Field g A :=
  v.congr h (e.mono fun a => by simp only [a])

theorem field_mono (v : t.Valid) (h : t.Field f A) (hb : Tame B) (le : A ≲ₛ B) :
    t.Field f B :=
  v.mono h hb le

theorem field_smul (v : t.Valid) (h : t.Field f A) (hb : Tame B)
    {c : Hy ℂ} (hc : ‖c‖ ≲ₛ B) : t.Field (c • f) (B*A) := by
  unfold Field
  simp only [Pi.smul_apply, map_smul]
  exact v.smul h hb hc

theorem field_smul₁ (v : t.Valid) (h : t.Field f A)
    {c : Hy ℂ} (hc : ‖c‖ ≲ₛ 1) : t.Field (c • f) A := by
  simpa only [one_mul] using v.field_smul h .one hc

theorem field_add (v : t.Valid) (h : t.Field f A) (h' : t.Field g A) :
    t.Field (f+g) A := by
  unfold Field
  simp only [Pi.add_apply, map_add]
  exact v.add h h'

theorem field_neg (v : t.Valid) (h : t.Field f A) : t.Field (-f) A := by
  simpa only [neg_smul, one_smul] using v.field_smul₁ h (c := -(1:ℂ)) (by simp; exact .refl _)

theorem field_sub (v : t.Valid) (h : t.Field f A) (h' : t.Field g A) :
    t.Field (f-g) A := by
  simp only [sub_eq_add_neg]
  exact v.field_add h (v.field_neg h')

theorem field_sum (v : t.Valid) {L : Hy Type} [Testable L]
    {x : Family (L → I → V 4 → ι → ℂ)} {s : Family (Finset L)}
    (ha : Tame A) (hs : (fun [UIdx] => (s.card : ℝ)) ≲ₛ 1)
    (h : ∀ l : Family L, Ev (l ∈ s) → t.Field (x l) A) :
    t.Field (∑ l ∈ s, x l) A := by
  unfold Field
  refine v.congr (v.sum (x := fun l i => snapshots ι (x l i)) ha hs h) ?_
  exact .of_forall (by intro; funext i; simp only [Finset.sum_apply, map_sum])

end Valid

omit [Freq] in
theorem Relax.field {t u : Rate I} (r : t.Relax u) {f : Family (I → V 4 → ι → ℂ)}
    (h : t.Field f A) : u.Field f A :=
  r h

omit [Freq] in
theorem Relax.refl (t : Rate I) : t.Relax t :=
  fun h => h

end Rate

/-! ## Rates tested on each slice -/

namespace Tariff

/-- Lift a tariff to a rate, optionally testing peaks. -/
def slicedPeak (a : Prop) (t : Tariff subpow I) : Rate I where
  Cost x A := Tame A ∧ ∀ s : Hy ℝ,
    t.Cost (fun i => x i s) A ∧ Flags a (fun i => x i s) A

/-- Lift a tariff to a rate. -/
abbrev sliced := slicedPeak (I := I) False

theorem sliced_cost (t : Tariff subpow I) {ι : Type} [Fintype ι]
    {x : Family (I → ℝ → FSeq 3 ι)} :
    t.sliced.Cost x A ↔ Tame A ∧ ∀ s : Hy ℝ, t.Cost (fun i => x i s) A :=
  ⟨fun h => ⟨h.1, fun s => (h.2 s).1⟩, fun h => ⟨h.1, fun s => ⟨h.2 s, False.elim⟩⟩⟩

theorem sliced_field (t : Tariff subpow I) {ι : Type} [Fintype ι]
    {f : Family (I → V 4 → ι → ℂ)} :
    t.sliced.Field f A ↔ Tame A ∧ t.SliceCost f A := by
  rw [Rate.Field, sliced_cost]
  simp only [snapshots_apply]
  rfl

theorem PeakPairs.sliced {t : Tariff subpow I} {u : Tariff subpow J} {v : Tariff subpow K}
    {a b : Prop} {left : Family (K → I)} {right : Family (K → J)}
    (h : PeakPairs a b p q r t u v left right C) :
    Rate.Pairs p q r (t.slicedPeak a) (u.slicedPeak b) v.sliced left right C := by
  refine ⟨h.tame, ?_⟩
  intro _ _ _ _ _ _ _ _ _ _ _ _ hD hx hy cap fee
  rw [sliced_cost]
  refine ⟨((h.tame.mul hD).mul hx.1).mul hy.1, ?_⟩
  intro s
  exact h.cost hx.1 hy.1 hD (hx.2 s).1 (hy.2 s).1 (hx.2 s).2 (hy.2 s).2 (cap s) (fee s)

theorem Pairs.sliced {t : Tariff subpow I} {u : Tariff subpow J} {v : Tariff subpow K}
    {left : Family (K → I)} {right : Family (K → J)}
    (h : Pairs p q r t u v left right C) :
    Rate.Pairs p q r t.sliced u.sliced v.sliced left right C :=
  h.peakPairs.sliced

end Tariff

/-! ## Tariff product theorem and validity of sliced rates -/

/-- A fixed bilinear map acts on packet fields with the given input
tariffs to produce a packet field with the output tariff.
`BandMix` expresses that the output bandwidth is a valid one for
this product. -/
class ExchangeAPI : Prop where
  bill [Freq] {I J K : Hy Type} [Testable I] [Testable J] [Testable K]
      {t : Tariff subpow I} {u : Tariff subpow J} {v : Tariff subpow K}
      {left : Family (K → I)} {right : Family (K → J)}
      {p q r A B C : Hy ℝ} {a b c : Prop}
      {ι κ σ : Type} [Fintype ι] [Fintype κ] [Fintype σ]
      {f : Family (I → V 4 → ι → ℂ)} {g : Family (J → V 4 → κ → ℂ)}
      (price : Tariff.Pairs p q r t u v left right C)
      (band : BandMix a p b q c r)
      (hf : t.Bill a p f A) (hg : u.Bill b q g B)
      (L : (ι → ℂ) →ₗ[ℂ] (κ → ℂ) →ₗ[ℂ] (σ → ℂ)) :
    v.Bill c r (fun k x => L (f (left k) x) (g (right k) x)) (C*A*B)

  cbill [Freq] [Later] {I J K : Hy Type} [Testable I] [Testable J] [Testable K]
      {t : Tariff subpow I} {u : Tariff subpow J} {v : Tariff subpow K}
      {left : Family (K → I)} {right : Family (K → J)}
      {p q r A B C : Hy ℝ} {a b c : Prop}
      {ι κ σ : Type} [Fintype ι] [Fintype κ] [Fintype σ]
      {f : Family (I → V 4 → ι → ℂ)} {g : Family (J → V 4 → κ → ℂ)}
      (price : Tariff.Pairs p q r t u v left right C)
      (band : BandMix a p b q c r)
      (hf : t.CBill a p f A) (hg : u.CBill b q g B)
      (L : (ι → ℂ) →ₗ[ℂ] (κ → ℂ) →ₗ[ℂ] (σ → ℂ)) :
    v.CBill c r (fun k x => L (f (left k) x) (g (right k) x)) (C*A*B)

  slicedPeak_valid [Freq] {I : Hy Type} [Testable I]
      (t : Tariff subpow I) (a : Prop) :
    (t.slicedPeak a).Valid

  sliced_real [Freq] {I : Hy Type} [Testable I]
      {t : Tariff subpow I} (h : t.IsReal) :
    t.sliced.IsReal

  slicedPeak_field [Freq] {I : Hy Type} [Testable I]
      {t : Tariff subpow I} {a : Prop} {ι : Type} [Fintype ι]
      {f : Family (I → V 4 → ι → ℂ)} {A : Hy ℝ}
      (low : ∀ i : Family I, Low (Freq.N^10) (f i)) :
    (t.slicedPeak a).Field f A ↔
      Tame A ∧ t.SliceCost f A ∧
      (a → ∀ (i : Family I) (x : Hy (V 4)), ‖f i x‖ ≲ₛ A)

namespace Tariff

namespace Pairs
export ExchangeAPI (bill cbill)
end Pairs

export ExchangeAPI (slicedPeak_valid slicedPeak_field)

namespace IsReal
export ExchangeAPI (sliced_real)
end IsReal

theorem sliced_valid [ExchangeAPI] [Testable I] (t : Tariff subpow I) :
    t.sliced.Valid :=
  t.slicedPeak_valid False

end Tariff

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat
