module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Sleigh.Skiff
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Sleigh.Choir
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.CutDoor

/-!
# Transfer at a sample by clipping both sides
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Sleigh

open LatticeModifications PIT Lab _root_.CategoryTheory DG _root_.Filter Wall Teller Venue Tyrol

-- Avoid projection unfolding for sampled venue categories
set_option backward.isDefEq.lazyProjDelta false

variable {I J D E σ : Type} [AddCommGroup D] [AddCommGroup E] [Finite σ]
  {S : I → Type} {M N : Machine J} {p : ∀ i, S i → J} {U : UFrame I}
  {R : Roster} {W : Wall.Shape R} {Q : Counter W σ}
  {s : Sleigh U M p D σ} {t : Sleigh U N p E Q.ι}

/-- Logins between sampled fronts, rows, clip crops. -/
structure Yoke (Q : Counter W σ) (s : Sleigh U M p D σ) (t : Sleigh U N p E Q.ι) where
  bill : Q.E →+ E
  front : s.flat.full.seeds.Map t.flat.full.seeds
  row (i) : (s.row i).full.seeds.Map (t.row i).full.seeds
  key : s.crop.seeds.Map t.crop.seeds
  square : key.comp t.forget = s.forget.comp front

namespace Yoke

variable (y : Yoke Q s t)

abbrev hub : Booth Q where
  A := s.flat.full
  desk := ⟨t.flat.full, y.bill⟩
  login := y.front

abbrev rim (i : I) : Booth Q where
  A := (s.row i).full
  desk := ⟨(t.row i).full, y.bill⟩
  login := y.row i

abbrev cut : CutDoor y.hub := ⟨s.cut,t.cut,y.key,y.square⟩

abbrev ride := y.cut.ramp ≫ s.scan (orthant σ)

structure Ready (n : ℕ) : Prop where
  valid : y.hub.Valid n
  row : ∀ᶠ i in U.f, (y.rim i).Valid n
  bare : s.Sings (orthant σ)
  paid : t.Afloat Q.footing.cone
  clip : t.clip.Valid
  overlap : ∀ᶠ i in U.f, Nonempty
    (Graph.Dap.Overlap ((t.lift i).pre y.key) (s.lift i) (y.rim i).gen (y.rim i).seed)

namespace Ready

variable [CanvasLaw] [CastLaw] {y} {n : ℕ} (h : y.Ready n)
include h

omit [CanvasLaw] [CastLaw] in
lemma cropped : y.cut.booth.Valid n := y.cut.valid h.valid

lemma fare : Fare y.cut.booth.bare (mix U (fun i => (y.rim i).bare)) y.ride :=
  Fare.trans (y.cut.direct h.valid).toPassport h.bare.fare

lemma crew [U.CI] : Crew U (fun i => (y.rim i).paid) :=
  ⟨inferInstance,h.valid.on_.polished.rich.finite,
    _,h.row.mono fun _ j => j.on_.polished.valid.bench _⟩

lemma samples : (s.family (orthant σ)).Samples s.lift (gens y.cut.booth.scene)
    (fun i => gens (y.rim i).scene) y.ride :=
  h.bare.samples.comp (y.cut.direct h.valid).gen

lemma link [BookLaw] [U.CI] :
    (t.family Q.footing.cone).Samples s.lift y.cut.booth.seed (fun i => (y.rim i).seed)
      (t.float Q.footing.cone) :=
  h.paid.samples.restrict h.crew.stock.inPrint.valid y.key (h.clip.total _)
    h.bare.total h.overlap

lemma check [BookLaw] [U.CI] :
    y.cut.booth.scene.CheckAcrossSample .direct y.cut.booth.seed U
      (fun i => (y.rim i).scene) .direct (fun i => (y.rim i).paid)
      (fun i => (y.rim i).seed) y.ride (t.float Q.footing.cone) :=
  let a := h.cropped.polished.valid.ready
  (Scene.dense_id a _).check_across a h.bare.total h.samples h.link

end Ready
end Yoke
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Sleigh
