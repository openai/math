module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.HalfPrice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat.ToneBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstHalfPacketAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.BandT -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Core -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat.ToneFourier -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.SobFourierRegT -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tile -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Algebra of packet prices

Prices bundle frequency bands with estimates for labeled fields. We offer
the torus and punctured-space versions in parallel.
For use with finite-dimensional spaces, nonempty parameters and label
types, labels of moderate cardinality (`Few`), upper frequencies nonnegative.
The lower-level `PriceT` lemmas sometimes have weaker requirements.

* `amp`: for white modes, run an inert leg through. Compare `relabel`:
  for deterministic modes, can freely switch inputs and outputs.
* `of_param`: recover deterministic price parameter by parameter
  (in white modes the price requires simultaneous control).
* `clm`: fixed map on field values. `clmField`: map depending on
  spacetime, with zero-frequency packet bound (or more generally
  `clmField_general`); parameter-independent, preserving white modes.
* `raw`: bilinear product with label contraction. Output upper
  frequency max of inputs', lower frequency rule `Lower`. Price
  includes fee from `RawV`. Sharper fee possible with a low output
  spatial projection (`PriceT.vertex_proj`).
* `finsetSum`: sum (pointwise), adds cardinality fee. `sum`: sum
  of fields over subpower cardinality, so no extra fee.
  For `Cost` both give sums of fields.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

open scoped Accelerate FastAdditive

public section
noncomputable section
set_option autoImplicit false

-- Uniform hypotheses (see above); ease of application and API stability.

set_option linter.unusedSectionVars false

open scoped Dominance

open Stat

section
variable {P A B : ℋ Type} [∀ [Cur], Nonempty P] [∀ [Cur], Nonempty A] [∀ [Cur], Nonempty B]

/-- Quantify over the parameters and labels of a price in one go. -/
theorem Stat.array_all {r : ℋ (P → A → B → Prop)}
    (h : ∀ (p : ℋ P) (i : ℋ A) (j : ℋ B), Ev (r p i j)) :
    Ev (∀ p i j, r p i j) := /-impl-/
  Ev.forall_dep.mpr fun p => Ev.forall_dep.mpr fun i => Ev.forall_dep.mpr (h p i)

/-- Extensional equality on price fields (for use with `congr`). -/
theorem Stat.array_ext {E : Type} {f g : ℋ (P → A → B → E)}
    (h : ∀ (p : ℋ P) (i : ℋ A) (j : ℋ B), Ev (f p i j = g p i j)) :
    Ev (f = g) := /-impl-/
  (array_all h).mono fun h => funext fun p => funext fun i => funext (h p i)

end

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {P P' A B A' B' : ℋ Type} [∀ [Cur], Fintype A] [∀ [Cur], Fintype B]
  [∀ [Cur], Fintype A'] [∀ [Cur], Fintype B']
variable {K : Scale} {a b a' b' e e' : ℝ} {m : Mode}
attribute [local instance] Run.curr

-- begin internal

private lemma rss_units {E : Type} [NormedAddCommGroup E] (v : E) :
    rss (fun _ : Unit × Unit => v) = ‖v‖ := by simp [rss]

-- end internal

namespace Stat

/-- Non-white pricing. -/
@[expose] def Mode.Det : Mode → Prop
  | .sup | .slice | .slab => True
  | .pos | .neg => False

/-- A valid binary output lower frequency bound. -/
@[expose] def Lower (lo a b a' b' : ℝ) : Prop :=
  lo ≤ 0 ∨ b < a' ∧ lo ≤ a' ∨ b' < a ∧ lo ≤ a

theorem RawV.det {p q : ℝ} (hm : m.Det) : RawV p q .sup m m 0 := /-impl-/ by
  cases m <;> first | constructor | contradiction

end Stat

/-! ## Torus prices -/

namespace PriceT

variable {f g : ℋ (P → A → B → X 4 → E)}

theorem up (h : PriceT K a b m e f) (he : e ≤ e') : PriceT K a b m e' f := /-impl-/
  ⟨h.band, h.tone.mono he⟩

theorem band_mono (h : PriceT K a b m e f) (ha : a' ≤ a) (hb : b ≤ b') :
    PriceT K a' b' m e f := /-impl-/
  ⟨fun p i j => (h.band p i j).mono ha hb, h.tone⟩

theorem mono (h : PriceT K a b m e f) (ha : a' ≤ a) (hb : b ≤ b') (he : e ≤ e') :
    PriceT K a' b' m e' f := /-impl-/
  (h.band_mono ha hb).up he

theorem congr (h : PriceT K a b m e f) (he : Ev (f = g)) : PriceT K a b m e g := /-impl-/
  ⟨fun p i j => (h.band p i j).congr (he.mono fun h => by rw [h]), h.tone.congr he⟩

theorem close (h : ∀ c > e, PriceT K a b m c f) : PriceT K a b m e f := /-impl-/
  ⟨(h _ (lt_add_one e)).band, .close fun _ he => (h _ he).tone⟩

theorem zero : PriceT K a b m e (fun (_ : P) (_ : A) (_ : B) _ => (0 : E)) := /-impl-/
  ⟨fun _ _ _ => .zero, .zero⟩

theorem add (h : PriceT K a b m e f) (h' : PriceT K a b m e g) :
    PriceT K a b m e (fun p i j x => f p i j x + g p i j x) := /-impl-/
  ⟨fun p i j => (h.band p i j).add (h'.band p i j), h.tone.add h'.tone⟩

theorem neg (h : PriceT K a b m e f) :
    PriceT K a b m e (fun p i j x => -f p i j x) := /-impl-/
  ⟨fun p i j => (h.band p i j).neg, h.tone.negF⟩

theorem sub (h : PriceT K a b m e f) (h' : PriceT K a b m e g) :
    PriceT K a b m e (fun p i j x => f p i j x - g p i j x) := /-impl-/ by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem clm (h : PriceT K a b m e f) (L : E →L[ℝ] F) :
    PriceT K a b m e (fun p i j x => L (f p i j x)) := /-impl-/
  ⟨fun p i j => (h.band p i j).clm L, h.tone.clm L⟩

theorem of_scalar [FiniteDimensional ℝ E]
    (h : ∀ L : E →L[ℝ] ℂ, PriceT K a b m e (fun p i j x => L (f p i j x))) :
    PriceT K a b m e f := /-impl-/
  ⟨fun p i j => .of_scalar fun L => (h L).band p i j, .of_scalar fun L => (h L).tone⟩

theorem smul [FiniteDimensional ℝ E]
    (h : PriceT K a b m e f) {r : ℋ ℝ} (hr : K.Bd e' r) :
    PriceT K a b m (e'+e) (fun p i j x => r • f p i j x) := /-impl-/
  ⟨fun p i j => (h.band p i j).clm_modt (L := r • ContinuousLinearMap.id ℝ E)
    (by dominance only [hr]), h.tone.smul hr⟩

theorem finsetSum {ι : ℋ Type} [∀ [Cur], Nonempty ι]
    {s : ℋ (Finset ι)} {u : ℋ (ι → P → A → B → X 4 → E)}
    (hs : K.Bd e' (Nat.cast (R := ℝ) s.card))
    (h : ∀ i : ℋ ι, Ev (i ∈ s) → PriceT K a b m e (u i)) :
    PriceT K a b m (e'+e) (fun p i j x => ∑ k ∈ s, u k p i j x) := /-impl-/
  ⟨fun p i j => .finsetSum' (f := fun k => u k p i j) hs.modt (fun k hk => (h k hk).band p i j),
    .finsetSum hs fun k hk => (h k hk).tone⟩

theorem reparam (h : PriceT K a b m e f) (q : ℋ (P' → P)) :
    PriceT K a b m e (fun p => f (q p)) := /-impl-/
  ⟨fun p i j => h.band (q p) i j, h.tone.reparam q⟩

theorem reindex (h : PriceT K a b m e f)
    {α : ℋ (A' → A)} {β : ℋ (B' → B)}
    (hα : Ev (Function.Injective α)) (hβ : Ev (Function.Injective β)) :
    PriceT K a b m e (fun p i j => f p (α i) (β j)) := /-impl-/
  ⟨fun p i j => h.band p (α i) (β j), h.tone.reindex hα hβ⟩

theorem amp (h : PriceT K a b m e f) (hm : m = .pos ∨ m = .neg)
    (I : ℋ Type) [∀ [Cur], Fintype I] [∀ [Cur], DecidableEq I] :
    PriceT K a b m e (fun p (i : A × I) (j : B × I) =>
      if i.2 = j.2 then f p i.1 j.1 else 0) := /-impl-/ by
  refine ⟨fun p i j => ?_, h.tone.amp hm I⟩
  by_cases he : Ev (i.2 = j.2)
  · exact (h.band p i.1 j.1).congr (he.mono fun h => (ite_eq_left h).symm)
  · exact Scale.BandT.zero.congr ((Ev.not_iff.mpr he).mono fun h => (ite_eq_right h).symm)

theorem toSlice (h : PriceT K a b .sup e f) : PriceT K a b .slice e f := /-impl-/
  ⟨h.band, h.tone.toSlice⟩

theorem toSlab (h : PriceT K a b .slice e f) : PriceT K a b .slab e f := /-impl-/
  ⟨h.band, h.tone.toSlab⟩

theorem toPos [∀ [Cur], Nonempty P]
    {u : ℋ (P → Unit → B → X 4 → E)}
    (h : PriceT K a b .slice e u) : PriceT K a b .pos e u := /-impl-/
  ⟨h.band, h.tone.toPos⟩

-- begin internal

private lemma band0 (h : PriceT K a b m e f) (p : ℋ P) (i : ℋ A) (j : ℋ B) :
    K.BandT 0 b (f p i j) :=
  (h.band p i j).max_zero.mono (le_max_right ..) le_rfl

-- end internal

section
variable [FiniteDimensional ℝ E]
    [∀ [Cur], Nonempty P] [∀ [Cur], Nonempty A] [∀ [Cur], Nonempty B]

-- In Bernstein and vertex estimates the internal proofs also work
-- for negative upper frequencies (negligible fields). The nonnegativity
-- assumptions match usage and are retained for API stability.

set_option linter.unusedVariables false

/-- Bernstein, slice L² → sup. -/
theorem bern (h : PriceT K a b .slice e f) (hA : Few K A) (hB : Few K B)
    (hb : 0 ≤ b) :
    PriceT K a b .sup (e+1.5*b) f := /-impl-/
  ⟨h.band, .of_scalar fun L =>
    Space.bern hA hB (fun p i j => (h.band0 p i j).clm L) (h.tone.clm L)⟩

/-- White Bernstein: all labels inputs, no output multiplicity. -/
theorem bernPos {u : ℋ (P → A → Unit → X 4 → E)}
    (h : PriceT K a b .pos e u) (hA : Few K A)
    (hb : 0 ≤ b) :
    PriceT K a b .sup (e+1.5*b) u := /-impl-/
  ⟨h.band, .of_scalar fun L =>
    Space.bern_pos hA (fun p i => (h.band0 p i ()).clm L) (h.tone.clm L)⟩

end

section
variable [∀ [Cur], Nonempty P] [∀ [Cur], Nonempty A] [∀ [Cur], Nonempty B]

-- begin internal

private lemma cper_of_band (h : ∀ (p : ℋ P) (i : ℋ A) (j : ℋ B), K.BandT a b (f p i j)) :
    Ev (∀ p i j, Torus.CPer (f p i j)) := by
  refine array_all fun p i j => ?_
  have hr := (h p i j).reg
  exact ((hr.contDiff 0).mono fun h => h.continuous).and hr.per

-- end internal

theorem sup_iff :
    PriceT K a b .sup e f ↔
      (∀ (p : ℋ P) (i : ℋ A) (j : ℋ B), K.BandT a b (f p i j)) ∧
      (∀ (p : ℋ P) (x : ℋ (X 4)),
        K.Bd e (rss fun ij : A × B => f p ij.1 ij.2 x)) := /-impl-/
  ⟨fun h => ⟨h.band, (ToneT.sup_iff.mp h.tone).2⟩,
    fun h => ⟨h.1, ToneT.sup_iff.mpr ⟨cper_of_band h.1, h.2⟩⟩⟩

theorem negl (hA : Few K A) (hB : Few K B)
    (hb : ∀ (p : ℋ P) (i : ℋ A) (j : ℋ B), K.BandT a b (f p i j))
    (h : ∀ (p : ℋ P) (i : ℋ A) (j : ℋ B) (x : ℋ (X 4)), K.Negl (f p i j x)) :
    PriceT K a b m e f := /-impl-/
  ⟨hb, .negl hA hB (cper_of_band hb) h⟩

end

theorem translate (h : PriceT K a b m e f) (y : ℋ (X 4)) :
    PriceT K a b m e (fun p i j x => f p i j (x+y)) := /-impl-/
  ⟨fun p i j => (h.band p i j).translate y, h.tone.translate y⟩

open Torus

/-- Spatial Fourier multiplier with finite palette. -/
@[expose] def spanF (s : Finset (Z 3)) (b : Z 3 → ℂ) (f : X 4 → ℂ) (x : X 4) : ℂ :=
  ∑ j ∈ s, wave (lat j) x.tail * b j * fc (fun y => f (X.cons (x 0) y)) j

/-- Finitely supported spatial Fourier multiplier (with no parameter dependence). -/
theorem spatial_mul (hm : m ≠ .sup)
    {u : ℋ (P → A → B → X 4 → ℂ)} (hu : PriceT K a b m e u)
    (s : ℋ (Finset (Z 3))) {w : ℋ (Z 3 → ℂ)}
    (hw : ∀ k : ℋ (Z 3), Ev (k ∈ s) → K.Bd e' (w k)) :
    PriceT K a b m (e'+e) (fun p i j => spanF s w (u p i j)) := /-impl-/
  ⟨fun p i j => (hu.band p i j).spatial s w (fun k hk => (hw k hk).modt),
    Space.spatial_mul hm hu.tone s hw⟩

variable [∀ [Cur], Nonempty P] [∀ [Cur], Nonempty A] [∀ [Cur], Nonempty B]
    {I : ℋ Type} [∀ [Cur], Nonempty I] [∀ [Cur], Fintype I]
    {n o : Mode} {l lo : ℝ}

-- begin internal

private lemma band_pair [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {u : ℋ (X 4 → E)} {v : ℋ (X 4 → F)}
    (hl : Lower lo a b a' b')
    (hu : K.BandT a b u) (hv : K.BandT a' b' v) (L : E →L[ℝ] F →L[ℝ] G) :
    K.BandT lo (max b b') (fun x => L (u x) (v x)) := by
  rcases hl with h|h|h
  · exact (hu.bilin hv L).mono h le_rfl
  · exact (hv.bilin_low hu h.1 L.flip).mono h.2 (le_max_right ..)
  · exact (hu.bilin_low hv h.1 L).mono h.2 (le_max_left ..)

private lemma band_vertex [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hl : Lower lo a b a' b') (hI : Few K I)
    {u : ℋ (P → I → B → X 4 → E)} {v : ℋ (P → A → I → X 4 → F)}
    (hu : PriceT K a b m e u) (hv : PriceT K a' b' n e' v)
    (L : E →L[ℝ] F →L[ℝ] G) (p : ℋ P) (i : ℋ A) (j : ℋ B) :
    K.BandT lo (max b b') (fun x => ∑ c, L (u p c j x) (v p i c x)) :=
  .finsetSum' hI fun c _ => band_pair hl (hu.band p c j) (hv.band p i c) L

-- end internal

/-- Band of raw product, price after spatial Fourier projection.
The leg `I` passes from second field to first; see `Vertex` for fees. -/
theorem vertex_proj {k : ℝ} (hv : Vertex b b' k m n o l)
    (hl : Lower lo a b a' b')
    (hA : Few K A) (hB : Few K B) (hI : Few K I)
    {u : ℋ (P → I → B → X 4 → ℂ)} {v : ℋ (P → A → I → X 4 → ℂ)}
    (hu : PriceT K a b m e u) (hv' : PriceT K a' b' n e' v)
    {s : ℋ (Finset (Z 3))} (hs : K.Bd (3*k) (Nat.cast (R := ℝ) s.card)) :
    let f : ℋ (P → A → B → X 4 → ℂ) := fun p i j => ∑ c, u p c j * v p i c
    (∀ (p : ℋ P) (i : ℋ A) (j : ℋ B), K.BandT lo (max b b') (f p i j)) ∧
    PriceT K lo (max b b') o (e+e'+l) (fun p i j => spanF s 1 (f p i j)) := /-impl-/ by
  dsimp only
  simp only [Finset.sum_fn, Pi.mul_apply]
  have h := band_vertex hl hI hu hv' (ContinuousLinearMap.mul ℝ ℂ)
  refine ⟨h, fun p i j => (h p i j).spatial s (fun _ => 1) (fun _ _ => by dominance only), ?_⟩
  have h := Space.vertexT hv hA hB hI hu.band0 hv'.band0 hu.tone hv'.tone hs
  unfold Space.projT at h
  unfold spanF
  simpa only [Space.proj_eq, Pi.one_apply, mul_one] using h

end PriceT

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

namespace PriceT

variable {f : ℋ (P → A → B → X 4 → E)}

theorem mul_real (h : PriceT K a b m e f) (r : ℝ) :
    PriceT K a b m e (fun p i j => r • f p i j) := /-impl-/ by
  simpa only [zero_add] using! h.smul (K.const_bd r)

theorem sum {ι : ℋ Type} [∀ [Cur], Nonempty ι]
    {s : ℋ (Finset ι)} {u : ℋ (ι → P → A → B → X 4 → E)}
    (hs : K.Bd 0 (Nat.cast (R := ℝ) s.card))
    (h : ∀ i : ℋ ι, Ev (i ∈ s) → PriceT K a b m e (u i)) :
    PriceT K a b m e (fun p i j => ∑ k ∈ s, u k p i j) := /-impl-/ by
  have hh := finsetSum hs h
  rw [zero_add] at hh
  exact hh.congr (Ev.all (by intro; funext p i j x; simp))

variable [∀ [Cur], Nonempty P] [∀ [Cur], Nonempty A] [∀ [Cur], Nonempty B]

theorem at_param (p : ℋ P) (h : PriceT K a b m e f) :
    PriceT K a b m e (fun (_ : Unit) => f p) := /-impl-/
  h.reparam (fun _ => p)

theorem of_param (hm : m.Det) (h : ∀ p : ℋ P, PriceT K a b m e (fun (_ : Unit) => f p)) :
    PriceT K a b m e f := /-impl-/ by
  have hb (p : ℋ P) := (h p).band ()
  refine ⟨hb, ?_⟩
  have hc := cper_of_band hb
  cases m
  · exact ToneT.sup_iff.mpr ⟨hc, fun p => (ToneT.sup_iff.mp (h p).tone).2 ()⟩
  · exact ToneT.slice_iff.mpr ⟨hc, fun p => (ToneT.slice_iff.mp (h p).tone).2 ()⟩
  · exact ToneT.slab_iff.mpr ⟨hc, fun p => (ToneT.slab_iff.mp (h p).tone).2 ()⟩
  · contradiction
  · contradiction

theorem relabel [∀ [Cur], Nonempty A'] [∀ [Cur], Nonempty B']
    (h : PriceT K a b m e f) (hm : m.Det) (τ : ℋ (A' × B' ≃ A × B)) :
    PriceT K a b m e (fun p i j => f p (τ (i, j)).1 (τ (i, j)).2) := /-impl-/ by
  refine ⟨fun p i j => h.band p (τ (i, j)).1 (τ (i, j)).2, ?_⟩
  have hc : Ev (∀ p i j, Torus.CPer (f p (τ (i, j)).1 (τ (i, j)).2)) :=
    h.tone.cper.mono fun h _ _ _ => h ..
  cases m
  · exact ToneT.sup_iff.mpr ⟨hc, fun p x =>
      ((ToneT.sup_iff.mp h.tone).2 p x).congr (Ev.all (rss_reindex _ τ).symm)⟩
  · exact ToneT.slice_iff.mpr ⟨hc, fun p x =>
      ((ToneT.slice_iff.mp h.tone).2 p x).congr (Ev.all (rss_reindex _ τ).symm)⟩
  · exact ToneT.slab_iff.mpr ⟨hc, fun p =>
      ((ToneT.slab_iff.mp h.tone).2 p).congr (Ev.all (rss_reindex _ τ).symm)⟩
  · contradiction
  · contradiction

theorem swap (h : PriceT K a b m e f) (hm : m.Det) :
    PriceT K a b m e (fun p j i => f p i j) := /-impl-/
  h.relabel hm (Equiv.prodComm _ _)

theorem negl_refreq {m' : Mode} (h : PriceT K a b m e f)
    (hA : Few K A) (hB : Few K B)
    (hn : ∀ (p : ℋ P) (i : ℋ A) (j : ℋ B) (x : ℋ (X 4)), K.Negl (f p i j x)) :
    PriceT K a' b' m' e' f := /-impl-/
  negl hA hB (fun p i j => Scale.BandT.zero.congr_negl (h.band p i j).reg fun x => by
    simpa only [zero_sub] using (hn p i j x).neg) hn

theorem void {m' : Mode} (h : PriceT K a b m e f)
    (hA : Few K A) (hB : Few K B) (hlt : b < a) :
    PriceT K a' b' m' e' f := /-impl-/
  h.negl_refreq hA hB fun p i j => (h.band p i j).negl_of_lt hlt

theorem inter {m' : Mode} (h : PriceT K a b m e f) (h' : PriceT K a' b' m' e' f) :
    PriceT K (max a a') (min b b') m e f := /-impl-/
  ⟨fun p i j => (h.band p i j).inter (h'.band p i j), h.tone⟩

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

theorem clmField_general {lo : ℝ}
    (h : PriceT K a b m e f)
    {L : ℋ (X 4 → E →L[ℝ] F)}
    (hL : PriceT K a' b' .sup e' (fun (_ _ _ : Unit) => L))
    (hl : Lower lo a b a' b') :
    PriceT K lo (max b b') m (e'+e) (fun p i j x => L x (f p i j x)) := /-impl-/ by
  refine ⟨fun p i j => band_pair hl (h.band p i j) (hL.band () () ()) (ContinuousLinearMap.apply ℝ F),
    h.tone.clmField (hL.tone.cper.mono fun h => h () () ()) ?_⟩
  intro x
  have hx := (sup_iff.mp hL).2 () x
  simp only [rss_units] at hx
  dominance only [hx]

theorem clmField (h : PriceT K a b m e f)
    {L : ℋ (X 4 → E →L[ℝ] F)}
    (hL : PriceT K 0 0 .sup e' (fun (_ _ _ : Unit) => L)) :
    PriceT K a b m (e'+e) (fun p i j x => L x (f p i j x)) := /-impl-/ by
  have hl : Lower a a b 0 0 :=
    (le_or_gt a 0).imp_right fun h => .inr ⟨h, le_rfl⟩
  have hg := h.clmField_general hL hl
  by_cases hb : 0 ≤ b
  · simpa only [max_eq_left hb] using hg
  refine ⟨fun p i j => ?_, hg.tone⟩
  have hb' := (not_le.mp hb).trans_le (le_max_right a 0)
  have hn := (h.band p i j).max_zero.negl_of_lt hb'
  have h1 : K.BandT (max a 1) b (f p i j) :=
    Scale.BandT.zero.congr_negl (h.band p i j).reg fun x => by simpa using (hn x).neg
  exact (h1.bilin_low (hL.band () () ()) (zero_lt_one.trans_le (le_max_right a 1))
    (ContinuousLinearMap.apply ℝ F)).mono (le_max_left ..) le_rfl

set_option linter.unusedVariables false in
theorem raw {n o : Mode} {l lo : ℝ}
    {I : ℋ Type} [∀ [Cur], Fintype I] [∀ [Cur], Nonempty I]
    (L : E →L[ℝ] F →L[ℝ] G)
    (hv : RawV b b' m n o l)
    (hi : 0 ≤ b) (hj : 0 ≤ b')
    (hl : Lower lo a b a' b')
    (hA : Few K A) (hB : Few K B) (hI : Few K I)
    {u : ℋ (P → I → B → X 4 → E)} {v : ℋ (P → A → I → X 4 → F)}
    (hu : PriceT K a b m e u) (hv' : PriceT K a' b' n e' v) :
    PriceT K lo (max b b') o (e+e'+l)
      (fun p i j x => ∑ c, L (u p c j x) (v p i c x)) := /-impl-/
  ⟨band_vertex hl hI hu hv' L,
    Space.vertex L hv hA hB hI hu.band0 hv'.band0 hu.tone hv'.tone⟩

end PriceT

/-! ## Punctured-space prices -/

namespace Price

variable [Run]

variable {f g : ℋ (P → A → B → X 4 → E)}

-- begin internal

open DSS Tile
open Torus.Fold (rep)

-- end internal

theorem loc_std (h : Price a b m e f) (s : ℋ ℤ) :
    PriceT N a b m e (fun p i j => DSS.loc DSS.χ s (f p i j)) := /-impl-/
  ⟨fun p i j => (h.packet p i j).band s, h.tone s⟩

theorem of_loc
    (h : ∀ s : ℋ ℤ, PriceT N a b m e (fun p i j => DSS.loc DSS.χ s (f p i j)))
    (he : Ev (∀ p i j, DSS.Per per (f p i j)))
    (hz : Ev (∀ p i j, f p i j 0 = 0)) :
    Price a b m e f := /-impl-/
  ⟨fun p i j => ⟨fun s => (h s).band p i j, he.mono fun h => h p i j, hz.mono fun h => h ..⟩,
    fun s => (h s).tone⟩

theorem up (h : Price a b m e f) (he : e ≤ e') : Price a b m e' f := /-impl-/
  ⟨h.packet, fun s => (h.tone s).mono he⟩

theorem band_mono (h : Price a b m e f) (ha : a' ≤ a) (hb : b ≤ b') :
    Price a' b' m e f := /-impl-/
  ⟨fun p i j => (h.packet p i j).mono ha hb, h.tone⟩

theorem mono (h : Price a b m e f) (ha : a' ≤ a) (hb : b ≤ b') (he : e ≤ e') :
    Price a' b' m e' f := /-impl-/
  (h.band_mono ha hb).up he

theorem congr (h : Price a b m e f) (he : Ev (f = g)) : Price a b m e g := /-impl-/
  ⟨fun p i j => (h.packet p i j).congr (he.mono fun h => by rw [h]),
    fun s => (h.tone s).congr (he.mono fun h => by rw [h])⟩

theorem close (h : ∀ c > e, Price a b m c f) : Price a b m e f := /-impl-/
  ⟨(h _ (lt_add_one e)).packet, fun s => .close fun _ he => (h _ he).tone s⟩

theorem zero : Price a b m e (fun (_ : P) (_ : A) (_ : B) _ => (0 : E)) := /-impl-/ by
  change Price _ _ _ _ (fun (_ : P) (_ : A) (_ : B) => 0)
  refine ⟨fun _ _ _ => .zero_packet, fun s => ?_⟩
  simp only [window_χ.loc_zero]; exact .zero

theorem add (h : Price a b m e f) (h' : Price a b m e g) :
    Price a b m e (fun p i j x => f p i j x + g p i j x) := /-impl-/ by
  change Price _ _ _ _ (fun p i j => f p i j + g p i j)
  refine ⟨fun p i j => (h.packet p i j).add (h'.packet p i j), fun s => ?_⟩
  simp only [window_χ.loc_add]
  exact (h.tone s).add (h'.tone s)

theorem neg (h : Price a b m e f) :
    Price a b m e (fun p i j x => -f p i j x) := /-impl-/ by
  change Price _ _ _ _ (fun p i j => -f p i j)
  refine ⟨fun p i j => (h.packet p i j).neg, fun s => ?_⟩
  simp only [window_χ.loc_neg]
  exact (h.tone s).negF

theorem sub (h : Price a b m e f) (h' : Price a b m e g) :
    Price a b m e (fun p i j x => f p i j x - g p i j x) := /-impl-/ by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem clm (h : Price a b m e f) (L : E →L[ℝ] F) :
    Price a b m e (fun p i j x => L (f p i j x)) := /-impl-/ by
  refine ⟨fun p i j => (h.packet p i j).clm L, fun s => ?_⟩
  simp only [window_χ.loc_clm]; exact (h.tone s).clm L

theorem of_scalar
    (h : ∀ L : E →L[ℝ] ℂ, Price a b m e (fun p i j x => L (f p i j x))) :
    Price a b m e f := /-impl-/
  ⟨fun p i j => .of_scalar fun L => (h L).packet p i j, fun s =>
    .of_scalar fun L => by simpa only [window_χ.loc_clm] using (h L).tone s⟩

theorem smul
    (h : Price a b m e f) {r : ℋ ℝ} (hr : N.Bd e' r) :
    Price a b m (e'+e) (fun p i j x => r • f p i j x) := /-impl-/ by
  change Price _ _ _ _ (fun p i j => r • f p i j)
  refine ⟨fun p i j => (h.packet p i j).smul hr.modt, fun s => ?_⟩
  simp only [window_χ.loc_smul]
  exact (h.tone s).smul hr

theorem finsetSum {ι : ℋ Type} [∀ [Cur], Nonempty ι]
    {s : ℋ (Finset ι)} {u : ℋ (ι → P → A → B → X 4 → E)}
    (hs : N.Bd e' (Nat.cast (R := ℝ) s.card))
    (h : ∀ i : ℋ ι, Ev (i ∈ s) → Price a b m e (u i)) :
    Price a b m (e'+e) (fun p i j x => ∑ k ∈ s, u k p i j x) := /-impl-/ by
  suffices Price a b m (e'+e) (fun p i j => ∑ k ∈ s, u k p i j) from
    this.congr (Ev.all (by intro; funext p i j x; simp))
  refine ⟨fun p i j => Packet.finsetSum (u := fun k => u k p i j) hs.modt
    (fun k hk => (h k hk).packet p i j), fun t => ?_⟩
  refine (ToneT.finsetSum (u := fun k p i j => DSS.loc χ t (u k p i j))
    hs (fun k hk => (h k hk).tone t)).congr (Ev.all ?_)
  intro; funext p i j x
  exact (loc_sum window_χ t s (fun k => u k p i j) x).symm

theorem mul_real (h : Price a b m e f) (r : ℝ) :
    Price a b m e (fun p i j => r • f p i j) := /-impl-/ by
  simpa only [zero_add] using! h.smul (N.const_bd r)

theorem sum {ι : ℋ Type} [∀ [Cur], Nonempty ι]
    {s : ℋ (Finset ι)} {u : ℋ (ι → P → A → B → X 4 → E)}
    (hs : N.Bd 0 (Nat.cast (R := ℝ) s.card))
    (h : ∀ i : ℋ ι, Ev (i ∈ s) → Price a b m e (u i)) :
    Price a b m e (fun p i j => ∑ k ∈ s, u k p i j) := /-impl-/ by
  have hh := finsetSum hs h
  rw [zero_add] at hh
  exact hh.congr (Ev.all (by intro; funext p i j x; simp))

theorem reparam (h : Price a b m e f) (q : ℋ (P' → P)) :
    Price a b m e (fun p => f (q p)) := /-impl-/
  ⟨fun p i j => h.packet (q p) i j, fun s => (h.tone s).reparam q⟩

theorem reindex (h : Price a b m e f)
    {α : ℋ (A' → A)} {β : ℋ (B' → B)}
    (hα : Ev (Function.Injective α)) (hβ : Ev (Function.Injective β)) :
    Price a b m e (fun p i j => f p (α i) (β j)) := /-impl-/
  ⟨fun p i j => h.packet p (α i) (β j), fun s => (h.tone s).reindex hα hβ⟩

theorem amp (h : Price a b m e f) (hm : m = .pos ∨ m = .neg)
    (I : ℋ Type) [∀ [Cur], Fintype I] [∀ [Cur], DecidableEq I] :
    Price a b m e (fun p (i : A × I) (j : B × I) =>
      if i.2 = j.2 then f p i.1 j.1 else 0) := /-impl-/ by
  constructor
  · intro p i j
    by_cases he : Ev (i.2 = j.2)
    · exact (h.packet p i.1 j.1).congr (he.mono fun h => (ite_eq_left h).symm)
    · exact Packet.zero_packet.congr ((Ev.not_iff.mpr he).mono fun h => (ite_eq_right h).symm)
  · intro s
    refine ((h.tone s).amp hm I).congr (Ev.all ?_)
    intro; funext p i j
    split
    · rfl
    · simp only [window_χ.loc_zero]

theorem toSlice (h : Price a b .sup e f) : Price a b .slice e f := /-impl-/
  ⟨h.packet, fun s => (h.tone s).toSlice⟩

theorem toSlab (h : Price a b .slice e f) : Price a b .slab e f := /-impl-/
  ⟨h.packet, fun s => (h.tone s).toSlab⟩

theorem toPos [∀ [Cur], Nonempty P]
    {u : ℋ (P → Unit → B → X 4 → E)}
    (h : Price a b .slice e u) : Price a b .pos e u := /-impl-/
  ⟨h.packet, fun s => (h.tone s).toPos⟩

variable [∀ [Cur], Nonempty P] [∀ [Cur], Nonempty A] [∀ [Cur], Nonempty B]

theorem bern (h : Price a b .slice e f) (hA : Few N A) (hB : Few N B)
    (hb : 0 ≤ b) :
    Price a b .sup (e+1.5*b) f := /-impl-/
  ⟨h.packet, fun s => ((h.loc_std s).bern hA hB hb).tone⟩

theorem bernPos {u : ℋ (P → A → Unit → X 4 → E)}
    (h : Price a b .pos e u) (hA : Few N A)
    (hb : 0 ≤ b) :
    Price a b .sup (e+1.5*b) u := /-impl-/
  ⟨h.packet, fun s => ((h.loc_std s).bernPos hA hb).tone⟩

theorem sup_iff :
    Price a b .sup e f ↔
      (∀ (p : ℋ P) (i : ℋ A) (j : ℋ B), Packet a b (f p i j)) ∧
      (∀ (p : ℋ P) (x : ℋ (X 4)),
        N.Bd e (rss fun ij : A × B => f p ij.1 ij.2 x)) := /-impl-/ by
  constructor
  · intro h
    refine ⟨h.packet, fun p x => ?_⟩
    by_cases hx : Ev (x = 0)
    · have hz : Ev (∀ i j, f p i j 0 = 0) :=
        Ev.forall_dep.mpr fun i => Ev.forall_dep.mpr fun j => (h.packet p i j).zero
      refine (show N.Bd e (0 : ℋ ℝ) from by dominance only).congr ?_
      evt [hz, hx]
      simp [hx, hz, rss]
    obtain ⟨t, ht⟩ := findInner (Ev.not_iff.mpr hx)
    refine ((PriceT.sup_iff.mp (h.loc window_χBig (-t))).2 p (dil t x)).congr ?_
    evt [ht]
    simp only [ht.read, dil_neg]
  · rintro ⟨hb, h⟩
    refine ⟨hb, fun s => ToneT.sup_iff.mpr
      ⟨PriceT.cper_of_band fun p i j => (hb p i j).band s, fun p x => ?_⟩⟩
    simp only [loc_rep window_χ, patch, rss_smul]
    dominance! only [(sym_cut (K := N) window_χ (rep x)).val, h p ((2 : ℝ)^s • rep x)]

theorem negl (hA : Few N A) (hB : Few N B)
    (hb : ∀ (p : ℋ P) (i : ℋ A) (j : ℋ B), Packet a b (f p i j))
    (h : ∀ (p : ℋ P) (i : ℋ A) (j : ℋ B) (x : ℋ (X 4)), N.Negl (f p i j x)) :
    Price a b m e f := /-impl-/ by
  refine ⟨hb, fun s => .negl hA hB
    (PriceT.cper_of_band fun p i j => (hb p i j).band s) (fun p i j x => ?_)⟩
  simp only [loc_rep window_χ, patch]
  dominance! only [(sym_cut (K := N) window_χ (rep x)).val, h p i j ((2 : ℝ)^s • rep x)]

theorem at_param (p : ℋ P) (h : Price a b m e f) :
    Price a b m e (fun (_ : Unit) => f p) := /-impl-/
  h.reparam (fun _ => p)

theorem of_param (hm : m.Det) (h : ∀ p : ℋ P, Price a b m e (fun (_ : Unit) => f p)) :
    Price a b m e f := /-impl-/
  ⟨fun p i j => (h p).packet () i j,
    fun s => (PriceT.of_param hm (fun p => (h p).loc_std s)).tone⟩

theorem relabel [∀ [Cur], Nonempty A'] [∀ [Cur], Nonempty B']
    (h : Price a b m e f) (hm : m.Det) (τ : ℋ (A' × B' ≃ A × B)) :
    Price a b m e (fun p i j => f p (τ (i, j)).1 (τ (i, j)).2) := /-impl-/
  ⟨fun p i j => h.packet p (τ (i, j)).1 (τ (i, j)).2,
    fun s => ((h.loc_std s).relabel hm τ).tone⟩

theorem swap (h : Price a b m e f) (hm : m.Det) :
    Price a b m e (fun p j i => f p i j) := /-impl-/
  h.relabel hm (Equiv.prodComm _ _)

theorem negl_refreq {m' : Mode} (h : Price a b m e f)
    (hA : Few N A) (hB : Few N B)
    (hn : ∀ (p : ℋ P) (i : ℋ A) (j : ℋ B) (x : ℋ (X 4)), N.Negl (f p i j x)) :
    Price a' b' m' e' f := /-impl-/
  negl hA hB (fun p i j =>
    let z := h.packet p i j
    Packet.of_negl z.reg z.echo z.zero (hn p i j)) hn

theorem void {m' : Mode} (h : Price a b m e f)
    (hA : Few N A) (hB : Few N B) (hlt : b < a) :
    Price a' b' m' e' f := /-impl-/
  h.negl_refreq hA hB fun p i j => (h.packet p i j).negl_of_lt hlt

theorem inter {m' : Mode} (h : Price a b m e f) (h' : Price a' b' m' e' f) :
    Price (max a a') (min b b') m e f := /-impl-/
  ⟨fun p i j => (h.packet p i j).inter (h'.packet p i j), h.tone⟩

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

-- begin internal

private lemma clm_field {lo hi : ℝ} (h : Price a b m e f)
    {L : ℋ (X 4 → E →L[ℝ] F)}
    (hL : Cost a' b' .sup e' L)
    (hl : ∀ s : ℋ ℤ, PriceT N lo hi m (e'+e)
      (fun p i j x => DSS.loc χBig s L x (DSS.loc χ s (f p i j) x))) :
    Price lo hi m (e'+e) (fun p i j x => L x (f p i j x)) := by
  apply of_loc
  · intro s
    refine (hl s).congr (Ev.all ?_)
    intro; funext p i j
    exact (loc_bilinear (ContinuousLinearMap.apply ℝ F) s (f p i j) L).symm
  · refine array_all fun p i j => ?_
    evt [(Price.packet hL () () ()).echo, (h.packet p i j).echo] with hL h
    intro x; beta_reduce; rw [hL, h]
  · exact array_all fun p i j =>
      (h.packet p i j).zero.mono fun h => by rw [h, map_zero]

-- end internal

theorem clmField_general {lo : ℝ}
    (h : Price a b m e f)
    {L : ℋ (X 4 → E →L[ℝ] F)}
    (hL : Cost a' b' .sup e' L)
    (hl : Lower lo a b a' b') :
    Price lo (max b b') m (e'+e) (fun p i j x => L x (f p i j x)) := /-impl-/
  clm_field h hL fun s => (h.loc_std s).clmField_general (Price.loc hL window_χBig s) hl

theorem clmField (h : Price a b m e f)
    {L : ℋ (X 4 → E →L[ℝ] F)}
    (hL : Cost 0 0 .sup e' L) :
    Price a b m (e'+e) (fun p i j x => L x (f p i j x)) := /-impl-/
  clm_field h hL fun s => (h.loc_std s).clmField (Price.loc hL window_χBig s)

theorem raw {n o : Mode} {l lo : ℝ}
    {I : ℋ Type} [∀ [Cur], Fintype I] [∀ [Cur], Nonempty I]
    (L : E →L[ℝ] F →L[ℝ] G)
    (hv : RawV b b' m n o l)
    (hi : 0 ≤ b) (hj : 0 ≤ b')
    (hl : Lower lo a b a' b')
    (hA : Few N A) (hB : Few N B) (hI : Few N I)
    {u : ℋ (P → I → B → X 4 → E)} {v : ℋ (P → A → I → X 4 → F)}
    (hu : Price a b m e u) (hv' : Price a' b' n e' v) :
    Price lo (max b b') o (e+e'+l)
      (fun p i j x => ∑ c, L (u p c j x) (v p i c x)) := /-impl-/ by
  apply of_loc
  · intro s
    refine (PriceT.raw L hv hi hj hl hA hB hI (hu.loc_std s) (hv'.loc window_χBig s)).congr
      (Ev.all ?_)
    intro; funext p i j x
    rw [show (fun y => ∑ c, L (u p c j y) (v p i c y)) =
      ∑ c, (fun y => L (u p c j y) (v p i c y)) by funext; simp,
      loc_sum window_χ]
    simp only [loc_bilinear]
  · refine array_all fun p i j => ?_
    have he : Ev (∀ c, DSS.Per per (u p c j) ∧ DSS.Per per (v p i c)) :=
      Ev.forall_dep.mpr fun c => (hu.packet p c j).echo.and (hv'.packet p i c).echo
    evt [he]
    intro x
    exact Finset.sum_congr rfl fun c _ => by rw [(he c).1, (he c).2]
  · refine array_all fun p i j => ?_
    have he : Ev (∀ c, u p c j 0 = 0) := Ev.forall_dep.mpr fun c => (hu.packet p c j).zero
    evt [he]
    simp [he]

end Price

/-! ## Cost (the Unit-label wrappers) -/

namespace Cost

variable [Run] {f g : ℋ (X 4 → E)}

theorem packet (h : Cost a b m e f) : Packet a b f := /-impl-/
  Price.packet h () () ()

theorem family (h : Cost a b m e f) (Q : ℋ Type) :
    Price a b m e (fun (_ : Q) (_ _ : Unit) => f) := /-impl-/
  Price.reparam h (fun _ => ())

theorem up (h : Cost a b m e f) (he : e ≤ e') : Cost a b m e' f := /-impl-/
  Price.up h he

theorem band_mono (h : Cost a b m e f) (ha : a' ≤ a) (hb : b ≤ b') : Cost a' b' m e f := /-impl-/
  Price.band_mono h ha hb

theorem mono (h : Cost a b m e f) (ha : a' ≤ a) (hb : b ≤ b') (he : e ≤ e') :
    Cost a' b' m e' f := /-impl-/
  Price.mono h ha hb he

theorem congr (h : Cost a b m e f) (he : Ev (f = g)) : Cost a b m e g := /-impl-/
  Price.congr h (he.mono fun h => by funext _ _ _; exact h)

theorem close (h : ∀ c > e, Cost a b m c f) : Cost a b m e f := /-impl-/
  Price.close h

theorem zero : Cost a b m e (fun _ => (0 : E)) := /-impl-/
  Price.zero

theorem add (h : Cost a b m e f) (h' : Cost a b m e g) : Cost a b m e (f+g) := /-impl-/
  Price.add h h'

theorem neg (h : Cost a b m e f) : Cost a b m e (-f) := /-impl-/
  Price.neg h

theorem sub (h : Cost a b m e f) (h' : Cost a b m e g) : Cost a b m e (f-g) := /-impl-/
  Price.sub h h'

theorem smul (h : Cost a b m e f) {r : ℋ ℝ} (hr : N.Bd e' r) :
    Cost a b m (e'+e) (r • f) := /-impl-/
  Price.smul h hr

theorem mul_real (h : Cost a b m e f) (r : ℝ) : Cost a b m e (r • f) := /-impl-/
  Price.mul_real h r

theorem toSlice (h : Cost a b .sup e f) : Cost a b .slice e f := /-impl-/
  Price.toSlice h

theorem toSlab (h : Cost a b .slice e f) : Cost a b .slab e f := /-impl-/
  Price.toSlab h

theorem bern (h : Cost a b .slice e f) (hb : 0 ≤ b) :
    Cost a b .sup (e+1.5*b) f := /-impl-/
  Price.bern h (.const _) (.const _) hb

-- begin internal

private lemma bd_norm {z : ℋ E} : N.Bd e ‖z‖ ↔ N.Bd e z := by
  constructor <;> intro h <;> dominance only [h]

-- end internal

theorem sup_iff :
    Cost a b .sup e f ↔ Packet a b f ∧ ∀ x : ℋ (X 4), N.Bd e (f x) := /-impl-/ by
  rw [Cost, Price.sup_iff]
  simp [rss_units, bd_norm]

theorem bd (h : Cost a b .sup e f) (x : ℋ (X 4)) : N.Bd e (f x) := /-impl-/
  (sup_iff.mp h).2 x

open Torus in
theorem slice_iff :
    Cost a b .slice e f ↔ Packet a b f ∧ ∀ (s : ℋ ℤ) (t : ℋ ℝ),
      N.Bd e (mass fun y => DSS.loc DSS.χ s f (X.cons t y)) := /-impl-/ by
  constructor
  · intro h
    refine ⟨h.packet, fun s => ?_⟩
    simpa only [rss_units, bd_norm] using (ToneT.slice_iff.mp (Price.tone h s)).2 ()
  · rintro ⟨hp, h⟩
    refine ⟨fun _ _ _ => hp, fun s => ToneT.slice_iff.mpr
      ⟨PriceT.cper_of_band fun _ _ _ => hp.band s, fun _ => ?_⟩⟩
    simpa only [rss_units, bd_norm] using h s

open Torus in
theorem slab_iff :
    Cost a b .slab e f ↔ Packet a b f ∧ ∀ s : ℋ ℤ,
      N.Bd e (mass (DSS.loc DSS.χ s f)) := /-impl-/ by
  constructor
  · intro h
    refine ⟨h.packet, fun s => ?_⟩
    simpa only [rss_units, bd_norm] using (ToneT.slab_iff.mp (Price.tone h s)).2 ()
  · rintro ⟨hp, h⟩
    refine ⟨fun _ _ _ => hp, fun s => ToneT.slab_iff.mpr
      ⟨PriceT.cper_of_band fun _ _ _ => hp.band s, fun _ => ?_⟩⟩
    simpa only [rss_units, bd_norm] using h s

theorem finsetSum {ι : ℋ Type} [∀ [Cur], Nonempty ι]
    {s : ℋ (Finset ι)} {u : ℋ (ι → X 4 → E)}
    (hs : N.Bd e' (Nat.cast (R := ℝ) s.card))
    (h : ∀ i : ℋ ι, Ev (i ∈ s) → Cost a b m e (u i)) :
    Cost a b m (e'+e) (∑ i ∈ s, u i) := /-impl-/
  (Price.finsetSum (u := fun i _ _ _ => u i) hs h).congr
    (Ev.all (by intro; funext p i j x; simp))

theorem sum {ι : ℋ Type} [∀ [Cur], Nonempty ι]
    {s : ℋ (Finset ι)} {u : ℋ (ι → X 4 → E)}
    (hs : N.Bd 0 (Nat.cast (R := ℝ) s.card))
    (h : ∀ i : ℋ ι, Ev (i ∈ s) → Cost a b m e (u i)) :
    Cost a b m e (∑ i ∈ s, u i) := /-impl-/ by
  simpa only [zero_add] using finsetSum hs h

theorem negl (hp : Packet a b f) (hn : ∀ x : ℋ (X 4), N.Negl (f x)) :
    Cost a' b' m e f := /-impl-/
  Price.negl (.const _) (.const _) (fun _ _ _ => .of_negl hp.reg hp.echo hp.zero hn)
    fun _ _ _ => hn

theorem void {m' : Mode} (h : Cost a b m e f) (hlt : b < a) :
    Cost a' b' m' e' f := /-impl-/
  Price.void h (.const _) (.const _) hlt

theorem inter (h : Cost a b m e f) (h' : Packet a' b' f) :
    Cost (max a a') (min b b') m e f := /-impl-/
  ⟨fun _ _ _ => h.packet.inter h', Price.tone h⟩

theorem clm (h : Cost a b m e f) (L : E →L[ℝ] F) : Cost a b m e (fun x => L (f x)) := /-impl-/
  Price.clm h L

end Cost

variable [Run] [∀ [Cur], Nonempty P]

theorem Price.cost {f : ℋ (P → A → B → X 4 → E)}
    (h : Price a b m e f) (p : ℋ P) (i : ℋ A) (j : ℋ B) :
    Cost a b m e (f p i j) := /-impl-/
  (h.reparam (fun (_ : Unit) => p)).reindex (α := fun _ => i) (β := fun _ => j)
    (Ev.all (fun _ => rfl)) (Ev.all (fun _ => rfl))

theorem Price.of_cost {f : ℋ (P → X 4 → E)}
    (hm : m.Det) (h : ∀ p : ℋ P, Cost a b m e (f p)) :
    Price a b m e (fun p (_ _ : Unit) => f p) := /-impl-/
  Price.of_param hm h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First
