module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Follow

/-! Motion comparison when the roll is shared. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open _root_.CategoryTheory DG
open LatticeModifications Probe _root_.Filter

open scoped Ac

variable {ι σ : Type} [Fintype σ] {d : σ → ℕ}
  {L : Lab ι} {s : Lab.Stencil σ ι}
  {H : Heart} {G : Graph}
  {R : Roll G (Line ℚ d) H.C} {v : G.Obj}
  {ok ok' : Line ℚ d → Prop} {k k' : ∀ t, Sb (R.obj v t)}
  {D : DGCat.{0}} [Stable D] {p : (ι → ℂ) → Price D.triCat}
  {A : Scene L} {c : Seal.Mode} {f : G.Map A.seed} {F : (A.sec c).C ⟶ D}
  {g : G.Rep D.Obj}
  {Z} {u : ((A.gen c).pre f).obj v ⟶ Z}
  {Z'} {u' : g.obj v ⟶ Z'}
  {r a b h : ℝ}

theorem Exhibits.same [CanvasLaw]
    (e : Exhibits (H := H) L s (A.sec c).P.price r ((A.gen c).pre f) R v u ok k)
    (ready : A.Ready) (res : (A.gen c).Resolves f) (covers : s.Covers L)
    (showF : ∀ ⦃z⦄, z ∈ L.tube → F.Shows ((A.sec c).P.price z) (p z) h)
    (high : R.High) (peg : ((A.gen c).pre f).post F.h ≅ g)
    {Y : Mint H} (m : Y.Good a)
    {j : Light D Y.metal d} (sh : Light.Shines j L s p b)
    {x : Light.Frame j (R.post Y.up) g} (read : On x v u' ok' k')
    (bridge : ∀ᶠ t in probeHigh d, ok t ∧ ok' t ∧ k t = k' t) :
    Align (F.h.map u) u' (Graph.Rep.isoAt peg v) := by
  let i := Graph.Rep.isoAt peg v
  let y : Light.Frame j (R.post Y.up) (((A.gen c).pre f).post F.h) :=
    x.ofIso (Graph.Rep.isoPost (Graph.Rep.isoPost peg j.h) _)
  refine e.follow ready res covers high (bridge.mono fun _ b => b.1) showF m sh y ?_
  refine bridge.mono fun t b w => ?_
  have eq : (j.trace t).mapIso i.symm ≪≫ y.iso v t w = x.iso v t w :=
    Iso.ext (((j.trace t).mapIso i).inv_hom_id_assoc _)
  erw [b.2.2,eq]
  exact read t w b.2.1

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
