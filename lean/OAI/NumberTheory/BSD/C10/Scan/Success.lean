module

public import OAI.NumberTheory.BSD.C10.Scan.Basic
public import OAI.NumberTheory.BSD.C10.Scan.Lift
public import OAI.NumberTheory.BSD.C10.Shadow.Defs
public import OAI.NumberTheory.BSD.C10.Loss.Weigh
public import OAI.NumberTheory.BSD.C10.Project.Sharp
public import OAI.NumberTheory.BSD.C10.Outer.Spool
public import OAI.NumberTheory.BSD.C10.Outer.Laws
public import OAI.NumberTheory.BSD.C10.Outer.Index
public import OAI.NumberTheory.BSD.Cat.Ultra.Square.Monoidal
public import OAI.NumberTheory.BSD.C10.Sec.ActualAPI

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.C10

namespace Scan

section
variable {G : PhaseGroup} {D : Deck G} {A : Actual D}
  {Ω : Sample} {X : XSystem A.engine Ω}
  {M : Stage} [M.Tensor] {P : Carrier A.engine.L M}
  {ι : Type} {forget : ι → Ind} {U : Transport (fun _ : ι => D.A.N) M} [U.Exact] [U.Monoidal]
  (S : Spool forget A.engine.P P U)

/-- Success criteria, relative to an outer vertical realization and spool. -/
structure Success (u : Ultrafilter ι) (O : Outer X P) (σ : Scan D S.piece) : Prop
    extends σ.Basic u where
  pressure {I : Idx} [Nonempty I] {E : A.engine.External} {s : X.Sel}
    (c : I → Pick G ι) (t : ℝ) (p : Penalty (X.Tpl s I E))
    (r : ∀ i, X.Tpl s I E → (S.raw I E i).Cut)
    (hr : ∀ a, (S.linkRaw I E).relCut (fun i => r i a) (O.embed s a)) :
    Tendsto (fun ij : Σ _ : ι, ℕ => (σ.word S c E ij.1 ij.2).W t (p.push (r ij.1)))
      (plusJ u).toFilter (𝓝 ((X.space s I).W 0 (probes c u) t p))

  liftable {I : Idx} [Nonempty I] {E : A.engine.External} {s : X.Sel}
    (c : I → Pick G ι) (f : Facet) (hf : ∀ k, (c k).mode = f)
    {a : X.Tpl s I E} {d : QHerm I} (ha : (X.space s I).Sharp a d) :
    Liftable u (S.linkRaw I E) (σ.word S c E) f (O.embed s a) (d.eval (probes c u))

  shadow {I : Idx} [Nonempty I] {E : A.engine.External} {s : X.Sel}
    (x : QCol I) {t l : ℝ} (hl : 0 < l) (ht : l < t) (p : Penalty (X.Tpl s I E))
    (r : ∀ i, X.Tpl s I E → (S.raw I E i).Cut)
    (hr : ∀ a, (S.linkRaw I E).relCut (fun i => r i a) (O.embed s a))
    (b : ℝ) (hb : ∀ s' (h : s ≤ s') (a : X.Tpl s' I E),
      b ≤ sh ((X.space s' I).W 0 x) ((X.space s' I).rho 0) t l (p.push (X.lift h)) a)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ (ij : Σ _ : ι, ℕ) in (plusJ u).toFilter, ∀ C : (S.raw I E ij.1).Cut,
      b - ε ≤
        sh (σ.word S (plains .hor x) E ij.1 ij.2).W len t l (p.push (r ij.1)) C +
        sh (σ.word S (plains .ver x) E ij.1 ij.2).W len t l (p.push (r ij.1)) C

end

/-- Existence of an outer realization with a successful scan,
over any full Actual engine, stage system, and square of ultras. -/
class Existence : Prop where
  exists_success {G : PhaseGroup} {D : Deck G} (A : Actual D) [A.Full]
      {Ω : Sample} (X : XSystem A.engine Ω)
      {M : Stage} [M.Full] [M.Bounded] [M.Tensor] [M.TensorVol] [M.TensorFlat]
      {U : Transport (fun _ : X.Index => D.A.N) M} [U.Exact] [U.Monoidal]
      (hu : U.Ultra X.ultra)
      {F : AddFun A.engine.L M} [F.Exact] [F.Vol] [F.Monoidal]
      {sq : Transport.Square X.forget (fun _ => .id D.A.N) F A.engine.P U}
      (hm : sq.IsMonoidal) :
    ∃ (piece : M.Obj) (S : Spool X.forget A.engine.P (Carrier.of F piece) U)
      (O : Outer X (Carrier.of F piece)) (σ : Scan D S.piece),
      (Carrier.of F piece).Good ∧ S.Compatible sq ∧ O.Good ∧
      σ.Success S X.ultra O

export Existence (exists_success)

end Scan
end OAI.NumberTheory.BSD.C10
