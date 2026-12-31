module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Sleigh.Skiff
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Clippings.ShadeEcho
import OAI.NumberTheory.Langlands.LatticeModifications.Certify
import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Matinee
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.CutDoor

/-!
# Sleigh motion from a single pane
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Sleigh

open LatticeModifications PIT Probe Lab _root_.CategoryTheory DG _root_.Filter

variable {I J D ι : Type} [AddCommGroup D] {S : I → Type} {M : Machine J}
  {p : ∀ i, S i → J} {U : UFrame I}

/-- One existence criterion serves both the bare and the paid sleigh. -/
structure Timely (s : Sleigh U M p D ι) (L : Lab ι) : Prop where
  bare : (s.front L).Dense .direct s.forget → s.Sings L
  paid : s.Afloat L

-- Control projection unfolding for clip models.
set_option backward.isDefEq.lazyProjDelta false

variable {s : Sleigh U M p D ι} {L : Lab ι} {σ : Type} [Fintype σ] {d : σ → ℕ}
    {a : Abacus M D (Line ℚ d)} {x : Stencil σ ι} {r : ℝ} {n : ℕ}

private lemma cropped [CastLaw] [CanvasLaw] [Test.RFLaw]
    (h : s.flat.full.Polished L n) (u : a.Valid s.flat.full x r (.id _)) :
    (center (s.bow L)).Feeds (gens (s.bow L)) x (s.clip.front s.flat.full s.head a) r := by
  change Venue.Feeds _ _ _ ((a.roll s.flat.full).pre (s.cut.widen s.flat.full)) r
  rw [← s.cut.count]
  exact (s.cut.polished _ h).feeds _ (restrict_abacus (g := .id _) u (s.cut.widen _) rfl)

variable [CastLaw] [CanvasLaw] [Test.RFLaw] [PackLaw] [PileLaw]
    [Serre.Available.{0}] [U.CI]

theorem timely
    {b : ∀ i, Abacus (M.retake (p i)) D (Line ℚ d)}
    {E : AF s.flat.reader.heart.C (Heart.step U (fun i => (s.row i).reader.heart)).C}
    {μ : I → ℝ}
    (w : s.clip.Panes s.head s.flat.full (fun i => (s.row i).full) E a b)
    (e : E.Scales 1) (k : s.clip.Valid)
    (g : x.Covers L) (q : (a.roll s.flat.full).High)
    (t : Tendsto μ U.f (nhds r))
    (h : s.flat.full.Polished L n) (j : ∀ᶠ i in U.f, (s.row i).full.Polished L n)
    (u : a.Valid s.flat.full x r (.id _))
    (v : ∀ᶠ i in U.f, (b i).Valid (s.row i).full x (μ i) (.id _)) :
    s.Timely L := by
  have z : ∀ᶠ i in U.f, (center (s.rear L i)).P.Bench n :=
    j.mono fun _ i => i.valid.bench _
  refine ⟨fun d => ⟨k,trim h.toProduction,d,⟨n,z⟩,w.emulates e d g q t h j u v⟩,?_⟩
  have := h.rich.finite
  have c := (s.cut.polished _ h).valid
  exact Fenestration.echo (a := s.bow L) (x := fun i => gens (s.rear L i)) w e g
    (fun v => q (s.forget.obj v)) (cropped h u)
    (Scene.dense_id c.ready _) c.ready (c.bench _) z
    (Catalog.tiny_band w.total z (j.mono fun _ i => i.valid.tiny _)) t
    ((j.and v).mono fun _ i => i.1.feeds _ i.2)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Sleigh
