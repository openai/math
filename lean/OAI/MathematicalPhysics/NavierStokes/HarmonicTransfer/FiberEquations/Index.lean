module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.Basic
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FieldAndPacketColumns
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Pages
public import OAI.Analysis.AsymptoticField.AnalyticDisc.RestrictedRegularity

/-!
# Working componentwise on stories

A `Story` has layer fields (coordinate velocity etc.) and base fields
(rim displacements and pressures); indexed by `CellVar` and `BaseVar`
respectively. Here we provide:

* Predicates on all story components; and on all air components.
* Componentwise criterion for analyticity on a disc.
* Agreement of two systems of physical fields across resolutions, in
  particular two stories and exterior air.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.FiberEquations

open Analysis.AsymptoticField Story

/-! ## Componentwise predicates -/

section
variable {ι : Type} {B L : ι → Type}

/-- Predicates on families of fields (carried across all components). -/
structure StoryFamily (P : (∀ i, B i) → Prop) (Q : (∀ i, L i) → Prop)
    (s : ∀ i, Story (B i) (L i)) : Prop where
  u : Q fun i => (s i).film.u
  v : Q fun i => (s i).film.v
  w : Q fun i => (s i).film.w
  m : Q fun i => (s i).film.m
  h : Q fun i => (s i).film.h
  pressure : Q fun i => (s i).film.p
  wx : Q fun i => (s i).thread.wx
  wa : Q fun i => (s i).thread.wa
  wq : Q fun i => (s i).thread.wq
  k : Q fun i => (s i).thread.k
  rimH (b : Side) : P fun i => ((s i).rim b).h
  rimP (b : Side) : P fun i => ((s i).rim b).p

namespace StoryFamily
variable {P : (∀ i, B i) → Prop} {Q : (∀ i, L i) → Prop} {s : ∀ i, Story (B i) (L i)}

theorem cell (h : StoryFamily P Q s) : ∀ j, Q (fun i => (s i).cell j) :=
  CellVar.all.mpr
    ⟨⟨⟨h.u, h.v, h.w⟩, h.m, h.h, h.pressure⟩, ⟨h.wx, h.wa⟩, h.wq, h.k⟩

theorem base (h : StoryFamily P Q s) : ∀ j, P (fun i => (s i).base j) :=
  BaseVar.all.mpr ⟨⟨h.rimH .inner, h.rimP .inner⟩, h.rimH .outer, h.rimP .outer⟩

theorem of_all (hc : ∀ j, Q (fun i => (s i).cell j)) (hb : ∀ j, P (fun i => (s i).base j)) :
    StoryFamily P Q s :=
  ⟨hc .u, hc .v, hc .w, hc .m, hc .h, hc .p, hc .wx, hc .wa, hc .wq, hc .k,
    fun i => hb (.h i), fun i => hb (.p i)⟩

end StoryFamily
end

section
variable {B L : Type}

/-- Predicates on all story components. -/
def Storywise (P : B → Prop) (Q : L → Prop) (s : Story B L) :=
  StoryFamily (fun f => P (f ())) (fun f => Q (f ())) (fun _ => s)

namespace Storywise
variable {P P' : B → Prop} {Q Q' : L → Prop} {s : Story B L}

theorem cell (h : Storywise P Q s) : ∀ j, Q (s.cell j) := StoryFamily.cell h

theorem base (h : Storywise P Q s) : ∀ j, P (s.base j) := StoryFamily.base h

theorem of_all (hc : ∀ j, Q (s.cell j)) (hb : ∀ j, P (s.base j)) :
    Storywise P Q s := StoryFamily.of_all hc hb

theorem imp (b : ∀ {x}, P x → P' x) (l : ∀ {x}, Q x → Q' x) (h : Storywise P Q s) :
    Storywise P' Q' s :=
  of_all (fun j => l (h.cell j)) (fun j => b (h.base j))

end Storywise
end

section
variable {A : Type}

/-- A predicate on the four air components. -/
abbrev Airwise (P : A → Prop) (a : Air A) := a.All P

variable {P : A → Prop} {a : Air A}

theorem Air.All.r (h : a.All P) : P a.v.r := h.v.r
theorem Air.All.z (h : a.All P) : P a.v.z := h.v.z
theorem Air.All.ang (h : a.All P) : P a.v.a := h.v.a

theorem air_norm_le [Norm A] {a : Air A} {M : ℝ} :
    ‖a‖ ≤ M ↔ Airwise (fun f => ‖f‖ ≤ M) a := by
  simp only [Prod.norm_def, max_le_iff]
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩, fun h => ⟨h.φ, h.r, h.z, h.ang⟩⟩

end

/-! ## Analyticity -/

section
variable {B L : Type}
variable [Scale] [NormedAddCommGroup B] [NormedSpace 𝓡 B]
  [NormedAddCommGroup L] [NormedSpace 𝓡 L]

theorem disc_prod_iff (g : 𝓡 → B × L) :
    Disc g ↔ Disc (fun x => (g x).1) ∧ Disc (fun x => (g x).2) :=
  ⟨fun h => ⟨h.fst, h.snd⟩, fun h => h.1.prodMk h.2⟩

theorem Story.disc_iff {s : 𝓡 → Story B L} :
    Disc s ↔ (∀ j, Disc (fun x => (s x).cell j)) ∧ (∀ j, Disc (fun x => (s x).base j)) := by
  rw [CellVar.all, BaseVar.all]
  simp only [disc_prod_iff]
  rfl

variable {B' L' : Type}
  [NormedAddCommGroup B'] [NormedSpace 𝓡 B']
  [NormedAddCommGroup L'] [NormedSpace 𝓡 L']

theorem Story.disc_via (F : B →L[𝓡] B') (G : L →L[𝓡] L')
    {s : 𝓡 → Story B L} (h : Disc s) :
    Disc (fun z => (s z).via F G) := by
  obtain ⟨hc, hb⟩ := disc_iff.mp h
  refine disc_iff.mpr ⟨fun j => ?_, fun j => ?_⟩
  · simp only [cell_via]; exact (hc j).map G
  · simp only [base_via]; exact (hb j).map F

theorem Air.disc_via (F : B →L[𝓡] B') {f : 𝓡 → Air B} (h : Disc f) :
    Disc (fun z => (f z).via F) :=
  (h.fst.map F).prodMk ((h.snd.fst.map F).prodMk
    ((h.snd.snd.fst.map F).prodMk (h.snd.snd.snd.map F)))

end

/-! ## Agreement across resolutions

Evaluations as functions are only meaningful on the two domains,
so typically one compares on a `SameArea`.

`SameStory` parallels `Page.StoryEq`. Here we compare physical fields
across potentially different domains; there the two sides are in the
same space, but this could for example be a packet space instead of
physical fields. In the shared case they
coincide (`fld_storyEq_iff`).
-/

open scoped FastPack

variable [Scale] {X : Type} {X₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]

structure SameArea (s : Set X) (a b : Tile X) : Prop where
  isOpen : IsOpen s
  left : s ⊆ a.dom
  right : s ⊆ b.dom

section
variable (s : Set X) {a b : Tile X}

def Same (f : TrigonometricField a) (g : TrigonometricField b) : Prop := ∀ x ∈ s, f x = g x

abbrev SameWall (f : Wall (TrigonometricField a)) (g : Wall (TrigonometricField b)) :=
  Wall.Rel (Same s) f g

def SameSky (f : TrigonometricField a.sky) (g : TrigonometricField b.sky) : Prop :=
  ∀ x ∈ s, ∀ y : 𝓡, ‖y‖ < Column.reach → f (x, y) = g (x, y)

abbrev SameAir (f : Air (TrigonometricField a.sky)) (g : Air (TrigonometricField b.sky)) :=
  Air.Rel (SameSky s) f g

abbrev SameRim (f : Rim (TrigonometricField a)) (g : Rim (TrigonometricField b)) :=
  Rim.Rel (Same s) f g

variable [CellCap a] [CellCap b]

def SameLayer (f : a.FVol) (g : b.FVol) : Prop :=
  ∀ x ∈ s, ∀ d i, ∀ y ∈ yBand.dom, ∀ q ∈ qBand.dom,
    f d i ((x, y), q) = g d i ((x, y), q)

abbrev SameFilm (f : Film a.FVol) (g : Film b.FVol) :=
  Film.Rel (SameLayer s) f g

/-- Pointwise agreement of physical story fields over a subset of the base. -/
abbrev SameStory (f : Story (TrigonometricField a) a.FVol)
    (g : Story (TrigonometricField b) b.FVol) :=
  Story.Rel (Same s) (SameLayer s) f g

end

variable {r : Set X} {a b : Tile X} [CellCap a] [CellCap b]
  {s : Story (TrigonometricField a) a.FVol} {t : Story (TrigonometricField b) b.FVol}

namespace SameStory

theorem of_all (hc : ∀ j, SameLayer r (s.cell j) (t.cell j))
    (hb : ∀ j, Same r (s.base j) (t.base j)) : SameStory r s t :=
  Rel.of_all hc hb

end SameStory

variable {et ex ea : X}

theorem fld_storyEq_iff {t : Story (TrigonometricField a) a.FVol} :
    (fld a et ex ea).StoryEq r s t ↔ SameStory r s t :=
  Iff.rfl

end HarmonicTransfer.FiberEquations

end

end OAI.MathematicalPhysics.NavierStokes
