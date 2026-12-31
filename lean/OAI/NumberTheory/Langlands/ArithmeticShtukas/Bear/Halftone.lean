module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Toss
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Film
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Origin.Sun
import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Actual.Films.FilmReflection
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Context

/-! Signet focus under annual cap. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open LatticeModifications PIT Supply Cuisine Emission

open _root_.Filter Stereo Tide UV Origin Anchor
open scoped _root_.Topology

-- Projection aliases.
set_option backward.isDefEq.lazyProjDelta false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {g : Foundry B S} {s : g.Shop}
variable [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
variable {I : Type} {U : UFrame I}
variable {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape} {z : Origin l a}
variable {K : Career s U (fun _ => o.sys)} {G : Face} {σ : Bay G} {t : Buoy I B.N.op}
variable {T : I → Terrain l (fun _ => a)} {x : ℕ}

abbrev Films (K : Career s U (fun _ => o.sys)) (t : Buoy I B.N.op) (W : I → ℝ) :=
  Actual.Films (o := o) (K.radio t) W

section
variable (z K G t x T)

structure Halftone {W : I → ℝ} (film : Films K t W) (d : Deck U) : Prop where
  positive : ∃ b > 0, ∀ᶠ i in U.f, b ≤ W i
  primed : ∃ m, film.Primed U T m
  rate : ∃ r, Tendsto (fun i => (K.m.station U G).unit t.mark i * g.rank (t.aux i)) U.f (𝓝 r)
  clear : z.Clear x T d (K.word t.toSticker)

def negative (r : Radian K.years) (p : K.Issue t.toSticker) :=
  Tendsto (fun i =>
    rdist ((K.radio t i).shot.barrel.pull (raw K r t i))
      ((K.radio t i).faint ((K.radio t i).seal (p i))) /
    (K.m.station U G).unit t.mark i) U.f (𝓝 0)

/-- Pose readings agree before gloss, for any wax. -/
def Negative (r : Radian K.years) (d : Deck U) (f : Pose l) :=
  ∀ p : K.Issue t.toSticker, KH.WaxYears d T (z.fleck f x _) f.price p →
    negative K G t r p
end

namespace Halftone

variable {W : I → ℝ} {film : Films K t W} {d : Deck U}
variable (h : Halftone z K G t T x film d)
include h

omit [Serre.Available] in
private theorem focus {f : Pose l} {r : Radian K.years}
    (hf : z.Valid f) (n : Negative z K G t T x r d f) :
    film.Focused U (tossed K r t) (z.ask x T f (K.word t.toSticker)) := by
  obtain ⟨_,p⟩ := h.primed
  obtain ⟨_,q⟩ := h.rate
  exact p.focus_toss (raw K r t) _
    (.of_forall fun i => PIT.Station.unit_pos ..)
    q (n _ (h.clear.wax hf))

theorem inked (ht : t.Valid (quay K G)) (w : σ.Wide t.fare)
    {f : Pose l} (hf : z.Valid f) {r : Radian K.years}
    (n : Negative z K G t T x r d f) (b : ReadyPose r U K.m σ)
    (p : K.Issue t.toSticker)
    (paid : Tendsto (fun i => z.miss f x (T i) (K.word t.toSticker i) (p i)) U.f (𝓝 0)) (Ω) :
    ink K t p Ω = (r.recipe U K.m).k t.fare (t.batch (quay K G)) Ω := by
  obtain ⟨_,q⟩ := h.primed
  unfold ink Radian.recipe
  by_cases a : () ∈ Ω
  · simp only [ite_eq_left a]
    exact (q.rate.eq p _ paid).trans ((q.vote (h.focus hf n)).symm.trans (b.vote ht w))
  · simp only [ite_eq_right a]
    rfl

theorem tiles (ht : t.Valid (quay K G)) (w : σ.Wide t.fare)
    (r : Pose l → Radian K.years)
    (n : ∀ f, z.Valid f → Negative z K G t T x (r f) d f)
    (b : ∀ f, z.Valid f → ReadyPose (r f) U K.m σ)
    (f) (hf : z.Valid f) (π : Finpartition f.u) :
    let expense g := ((r g).recipe U K.m).k t.fare (t.batch (quay K G)) Set.univ
    expense f = π.parts.inf (fun v => expense (f.shrink v)) := by
  simp only [Radian.recipe_univ]
  obtain ⟨_,p⟩ := h.primed
  let pieces := fun v => tossed K (r (f.shrink v)) t
  let bills := fun v => z.ask x T (f.shrink v) (K.word t.toSticker)
  have hv v (i : v ∈ π.parts) := hf.shrink (π.le i)
  exact ((b f hf).vote ht w).symm.trans <|
    (p.vote_infs π.parts pieces bills
      (fun v i => h.focus (hv v i) (n _ (hv v i)))
      (h.focus hf (n f hf)) (h.clear.split hf π W h.positive)).trans
      (Finset.inf_congr rfl fun v i => (b _ (hv v i)).vote ht w)

end Halftone
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
