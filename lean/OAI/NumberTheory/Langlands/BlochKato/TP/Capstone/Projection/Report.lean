module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection.Genuine
public import OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry.Yard
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Fretwork

/-!
Reporting projection from raw witnesses.
-/

@[expose] public section

noncomputable section

open Set Filter Function
open scoped NNReal ENNReal
open OAI.NumberTheory.Langlands.BlochKato.TP Studio CMP FIN Palace Marquetry Scale CX

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection

section
variable {E : Point} {u : Ultrafilter ℕ} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
    {T : Point.Transfer (fun _ => E) u s κ}
    {J : Finset ℕ}

private lemma interpret (b : Tube T J) (i) (x : b.Root i) (y : b.Line .wood)
    (h : ∀ᶠ ω in T.env, (b.seat (T.idx ω)).restore i (T.rep x ω) = T.rep y ω i) :
    b.proj .wood i y = b.out i x := by
  unfold Tube.proj Tube.out
  apply T.ext
  filter_upwards [h, T.rep_lin (fun _ => LinearMap.proj i) y,
    T.rep_lin (fun n => (b.seat n).restore i) x] with ω eq l r
  exact l.trans (eq.symm.trans r.symm)

end

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K]
    {A : Stage K} {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]

abbrev slots (T : Zoom A.E) (Y : Yard A p I) (D : ℝ≥0) := tube T p Y.shelf D

variable {T : Zoom A.E} {Y : Yard A p I} {D : ℝ≥0}

def Sensible (f : (slots T Y D).Stamps) : Prop :=
  ∀ n e x y a b c d, (Y.q D).rawTest.Match (height p n) e x y a b c d →
    (x,y) ∈ (f n).edge e

variable {Δ X : Type} [AddCommGroup X] [Module T.target.R X]
    {m : Mooring T.target (Seam K) X}

/-- Projection equations and incidences on a yard. -/
structure Report (g : Link m (slots T Y D) Δ)
    (β : (Δ → X) → Δ → Bool → (slots T Y D).Line .wood) : Prop where
  equation (z j k i) : (slots T Y D).proj .wood i (β z j k) =
    (slots T Y D).out i (g.project i (fun t => m.tag i (z t)) j k)
  respects (f) : Sensible f → g.Respects (Y.b.ribbon K) f

variable {W U : Type} [AddCommGroup W] [Module T.target.R W]
    [AddCommGroup U] [Module T.target.R U]

-- The little equality lemmas here are just for performance of the defeq across `rise`.
private def rising (φ : ∀ i, U →ₗ[T.target.R] Δ → Bool → (slots T Y D).Low i) (i) :
    U →ₗ[T.target.R] Δ → Bool → (slots T Y D).Root i :=
  (LinearMap.piMap fun _ => LinearMap.piMap fun _ => (slots T Y D).rise i) ∘ₗ φ i

private lemma climb (i : ↥Y.J) :
    Arc.vcClimb T (Y.q D) i = (slots T Y D).rise i :=
  rfl

private lemma rising_eq (φ : ∀ i, U →ₗ[T.target.R] Δ → Bool → (slots T Y D).Low i) :
    (fun i => Arc.riseFamily T (Y.q D) i (φ i)) = rising φ := by
  funext i
  unfold Arc.riseFamily
  rw [climb]
  rfl

/-- If φ and α satisfy the raw witness criterion, then they give
a report on the yard. Here we compute via a relation "hit": φ
gives the local projection whenever the tuple hits this port input.

We ask that solutions lift with hits everywhere. Also that each
single-edge tie pair can be hit by a tuple exhibiting that edge. -/
lemma report_of_witnesses {coin : Edge Y.J → U → Prop} {unit : W → U}
    {α : W →ₗ[T.target.R] Δ → Bool → (slots T Y D).Line .wood}
    {φ : ∀ i, U →ₗ[T.target.R] Δ → Bool → (slots T Y D).Low i}
    {g : Link m (slots T Y D) Δ}
    (lift : (Δ → X) → W) (hit : ∀ i, (Δ → m.cabin i) → U → Prop)
    (wit : Arc.Witnesses T (Y.q D).rawTest (height p) coin unit α
      (fun i => Arc.riseFamily T (Y.q D) i (φ i)))
    (via : ∀ (i : ↥Y.J) z u, hit i z u → φ i u = g.via i z)
    (whole : ∀ i z, hit i (fun t => m.tag i (z t)) (unit (lift z)))
    (pair : ∀ (e : Edge Y.J) x y, (∀ j, m.tie e.x e.y (Y.b.ribbon K e) (x j) (y j)) →
      ∃ u, hit e.x x u ∧ hit e.y y u ∧ coin e u) :
    Report g (fun z => α (lift z)) := by
  rw [rising_eq φ] at wit
  have eval : ∀ (i : ↥Y.J) z u, hit i z u → ∀ j k, rising φ i u j k = g.project i z j k := by
    intro i z u h j k
    unfold Link.project
    rw [← via i _ _ h]
    rfl
  -- It's now just the root values an edge at a time.
  generalize rising φ = rp at wit eval
  constructor
  · intro z j k i
    rw [← eval i _ _ (whole i z)]
    exact interpret _ _ _ _ (wit.2 i (lift z) j k)
  · intro f hf e x y tied j k
    obtain ⟨u,hx,hy,c⟩ := pair e x y tied
    rw [← eval e.x _ _ hx, ← eval e.y _ _ hy]
    filter_upwards [wit.1 e u c j k] with ω h
    obtain ⟨_,_,_,_,meet⟩ := h
    exact hf _ _ _ _ _ _ _ _ meet

end OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection
