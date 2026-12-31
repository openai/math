module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Exhibits.Same

/-! Motion comparison along a match (same ultrafilter and grade). -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open _root_.CategoryTheory DG
open LatticeModifications Probe _root_.Filter

open scoped Ac

variable {ι σ : Type} [Fintype σ] {d : σ → ℕ}
  {L : Lab ι} {s : Lab.Stencil σ ι}
  {H : Heart} {G : Graph}
  {R R' : Roll G (Line ℚ d) H.C} {v : G.Obj}
  {ok ok' : Line ℚ d → Prop} {k' : ∀ t, Sb (R'.obj v t)} {k : ∀ t, Sb (R.obj v t)}
  {D : DGCat.{0}} [Stable D] {p : (ι → ℂ) → Price D.triCat}
  {A : Scene L} {c : Seal.Mode} {f : G.Map A.seed} {F : (A.sec c).C ⟶ D}
  {g : G.Rep D.Obj}
  {Z} {u : ((A.gen c).pre f).obj v ⟶ Z}
  {Z'} {u' : g.obj v ⟶ Z'}
  {r a h : ℝ}

theorem Exhibits.along [CanvasLaw]
    (e : Exhibits (H := H) L s (A.sec c).P.price r ((A.gen c).pre f) R v u ok k)
    (ready : A.Ready) (res : (A.gen c).Resolves f) (covers : s.Covers L)
    (showF : ∀ ⦃z⦄, z ∈ L.tube → F.Shows ((A.sec c).P.price z) (p z) h)
    (high : R.High) (peg : ((A.gen c).pre f).post F.h ≅ g)
    (e' : Exhibits (H := H) L s p a g R' v u' ok' k')
    (far : ∀ᶠ t in probeHigh d, ok t)
    (far' : ∀ᶠ t in probeHigh d, ok' t)
    (m : R'.Match R)
    (bridge : ∀ t (hl : R.live v t), ok t → Mor.push (m.iso v t hl).hom (k' t) = k t) :
    Align (F.h.map u) u' (Graph.Rep.isoAt peg v) := by
  obtain ⟨j,sh,x,read⟩ :=
    e'.restrict (ok' := fun t => ok t ∧ ok' t) (k' := k) m
      (fun t hl z => ⟨z.2,bridge t hl z.1⟩) H.master.toGood
  exact e.same ready res covers showF high peg H.master.toGood sh read
    ((far.and far').mono (fun _ hp => ⟨hp.1,hp,rfl⟩))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
