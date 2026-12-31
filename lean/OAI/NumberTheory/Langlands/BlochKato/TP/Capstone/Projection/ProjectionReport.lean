module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection.Visit
public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection.Report

/-!
The projection equations and incidences on a visit.
-/

@[expose] public section

noncomputable section

open Set Filter Function
open scoped NNReal ENNReal
open OAI.NumberTheory.Langlands.BlochKato.TP Studio CMP FIN Crown Palace CX

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection

private lemma prescribe {M : ℕ → Type} [∀ i, Zero (M i)]
    {x y : ℕ} (ne : x ≠ y) (a : M x) (b : M y) :
    ∃ u : ∀ i, M i, a = u x ∧ b = u y :=
  ⟨Function.update (Pi.single x a) y b, by simp [ne]⟩

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {R : Rates K} {p : ℕ} [Fact p.Prime]
  {Δ ι d : Type} [Fintype Δ] [DecidableEq Δ] [Fintype ι] [DecidableEq ι] [Fintype d]
  {c : Cargo K p Δ ι d} {A : Aura K} {e : Court A.S} {S : Finset VPlace}
  {tr : Routes c S} {h : A.Sound R}
  {X : Type} [AddCommGroup X] [Module A.Z.R X]

namespace Visit
variable {a : Axes A.b} {f : Orb h c.q S} {d₀ : Dress e tr}
    {b : Board} {m : Mooring A.Z (Seam K) X} (t : Visit a f d₀ b m)

def lift : (Δ → X) →ₗ[A.Z.R] Δ → book a f :=
  LinearMap.piMap fun _ => t.listen

def output (D) (z : Δ → X) : Δ → Bool → (slots A.T (yard a d₀ b) D).Line .wood :=
  t.α D (t.lift z)

include t in
lemma postcard (j : Edge a.J) : Postcard (b.ribbon K j) :=
  (t.authentic.incidence j).1

include t in
lemma tied (j : Edge a.J) (z) :
    m.tie j.x j.y (b.ribbon K j) (m.tag j.x z) (m.tag j.y z) :=
  (t.floats.ties _ j.x.2 _ j.y.2 (fun h => j.ne (Subtype.ext h)) _ (t.postcard j)).1 z

private lemma fill_edge (j : Edge (yard a d₀ b).J) (x y)
    (tie : ∀ i, m.tie j.x j.y (b.ribbon K j) (x i) (y i)) :
    ∃ u : Tuple f, t.localize j.x x = u j.x ∧ t.localize j.y y = u j.y ∧
      Carousel.coin (f.fleet.roll c.R) j.x j.y (b.ribbon K j) u := by
  have ne : (j.x : ℕ) ≠ j.y := fun h => j.ne (Subtype.ext h)
  obtain ⟨u,x₀,y₀⟩ :=
    prescribe (M := fun i => Δ → car f i) ne (t.localize j.x x) (t.localize j.y y)
  refine ⟨u,x₀,y₀,?_⟩
  intro i
  rw [← x₀, ← y₀]
  exact (t.floats.ties _ j.x.2 _ j.y.2 ne _ (t.postcard j)).2 _ _ (tie i)

private lemma enters (i) (z) :
    t.localize i (fun j => m.tag i (z j)) = unit a f (t.lift z) i :=
  funext fun j => Subtype.ext (t.floats.localizes (z j) i)

lemma reports : ∀ᶠ D in atTop,
    Report (T := A.T) (Y := yard a d₀ b) (t.tower.link D) (t.output D) := by
  filter_upwards [t.inlay.witnesses] with D w
  refine report_of_witnesses
    (T := A.T) (Y := yard a d₀ b) (D := D) (Δ := Δ)
    (W := Δ → book a f) (U := Tuple f)
    (g := t.tower.link D) (α := t.α D) (φ := t.inlay.φ D)
    t.lift (fun i z u => t.localize i z = u i) w ?_ ?_ ?_
  · exact t.via D
  · exact t.enters
  · exact t.fill_edge

end Visit

end OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection
