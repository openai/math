module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Yoke

/-! Transfer along post-yoked rolls. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open _root_.CategoryTheory DG
open LatticeModifications Emission Probe _root_.Filter

open scoped Ac

variable {ι σ : Type} [Fintype σ] {d : σ → ℕ}
  {L : Lab ι} {s : Lab.Stencil σ ι}
  {H H' : Heart} {G G' : Graph} {sig : Signal G G'}
  {R : Roll G (Line ℚ d) H.C} {S : Roll G' (Line ℚ d) H'.C} {v : G.Obj}
  {ok ok' : Line ℚ d → Prop} {k : ∀ t, Sb (R.obj v t)} {k' : ∀ t, Sb (S.obj (sig.v v) t)}
  {A : Scene L} {c : Seal.Mode} {f : G.Map A.seed}
  {D : DGCat.{0}} [Stable D] {p : (ι → ℂ) → Price D.triCat}
  {F : (A.sec c).C ⟶ D} {g : G'.Rep D.Obj}
  {Z} {u : ((A.gen c).pre f).obj v ⟶ Z}
  {Z'} {u' : g.obj (sig.v v) ⟶ Z'}
  {r r' h : ℝ}

theorem Exhibits.cross [CanvasLaw]
    (e : Exhibits (H := H) L s (A.sec c).P.price r ((A.gen c).pre f) R v u ok k)
    (e' : Exhibits (H := H') L s p r' g S (sig.v v) u' ok' k')
    (ready : A.Ready) (res : (A.gen c).Resolves f) (covers : s.Covers L)
    (showF : ∀ ⦃z⦄, z ∈ L.tube → F.Shows ((A.sec c).P.price z) (p z) h)
    (high : R.High) (high' : S.High)
    (full : sig.Full) (carry : sig.Carry (((A.gen c).pre f).post F.h) g)
    (J : Heart) {i : AF H.C J.C} {i' : AF H'.C J.C}
    (sc : i.Scales 1) (sc' : i'.Scales 1)
    (yoke : sig.Yoke (R.post i.inRoll) (S.post i'.inRoll))
    (bridge : ∀ᶠ t in probeHigh d, ok t ∧ ok' t ∧
      ∀ h h', Mor.push (yoke.iso v t h h').hom (i.sub (k t)) = i'.sub (k' t)) :
    Align (F.h.map u) u' (carry.iso v) := by
  obtain ⟨j,sh,x,read⟩ := e'.post sc' one_pos J.master.toGood
  exact Exhibits.fly (e.post sc one_pos) ready res covers showF high high' full yoke carry
    J.master.toGood sh read bridge

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
