module

public import OAI.NumberTheory.Langlands.BlochKato.Kit.Invoice

/-!
# Interpreting prices

A side-obligations package for describing our versions of insertion
and common catalysts. Essentially repackages
the corresponding workshop results.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Kit

open Section Fam Mark Lab EN _root_.Filter _root_.Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]

/-- The cast fits the prescriptions. -/
structure Fits {K : Kit F} {A : Lab finiteKit} (S : K.Snap A)
    (C : Script.Chart B A) (z : K.remote.Refs A) (M : F.Model) : Prop where
  near : Near (C.total + K.deepSlot) F.free M
  slot (j) : Here (C.d j) (S.coat (C.d j) (C.t j)) M
  far (i p) : Here (B.far i p) (S.out i p (z i p)) M

/-- Euler characteristic really gives the constant term here. -/
structure Intercept (M : F.Model) : Prop where
  finite (w) : F.ell w M.val ⊥ < ⊤
  real : (M.chi.toReal : EReal) = M.chi
  limit : Tendsto (fun w => (F.ell w M.val ⊥).toReal - (quad w + polar M.charges w))
    atTop (𝓝 M.chi.toReal)

structure Explained (K : Kit F) : Prop extends K.Invoice where
  twist (d) (M : F.Model) : (twist d M).val = F.turn d M.val
  charts {A} {s : Script B.D A} (h : s.Valid) : ∃ C : Script.Chart B A, C.Presents s
  snaps (A : Lab finiteKit) : ∃ (w : Place A) (J : K.Job A), J.Valid w
  fits {A} {S : K.Snap A} (h : S.Valid) {C : Script.Chart B A} (hc : C.Good) (z M) :
    Fits S C z M ↔ M = S.cast C z
  intercept {A} {S : K.Snap A} (h : S.Valid) {C : Script.Chart B A} (hc : C.Good) (z) :
    Intercept (S.cast C z)
  rig {A d} (z : (K.engine.repl d).remote.Refs A) :
    K.remote.RepRefs (K.remote.refRealizer z) z

def Endorsement : Prop :=
  ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] [T2Space G]
    {B : Surface G} {F : Fam B.D} [Scene F] [Gates F] {K : Kit F},
    K.Valid → K.Explained

end Kit
end OAI.NumberTheory.Langlands.BlochKato
