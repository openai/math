module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.Span
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.ProbeResolution

/-!
# Exactness of the coefficient diagram

The middle coefficient plays a double role.
* As an extension: see `Span.ses_point`.
* As part of the syntomic resolution. This is split into two short
  exact sequences around the cycle coefficient Z, shown exact below.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Syn
open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence La Crystal Sel

variable {p : ℕ} [Fact p.Prime]
  {A : AGp (Sp (G p))} {U : A.UVE} {m : Model p (rGW p) U}

namespace Span

variable [EtIntegralBC.{0}] [QCEt]
  {c : Crystal.Package m} {d : Condition A} {n j : ℕ}
  (W : Span c d n j)


lemma ses_diff : Dossier.SES W.into W.diff :=
  W.diff.ses_into
    (fun X => W.diff_surj _ (c.botBar_surjective X.probe n)) W.diff_surj_deep

lemma ses_pair [Cartier] [Crystal.AS] [AGp.RestrictedV]
  {A' : AGp (Sp (G p))} {P : A.Bi A'} (dual : AGp.DualPair A A' P) :
    Dossier.SES W.lift W.pair where
  stalk X := by
    refine ⟨c.liftP_injective X.probe n X.pb, fun q => ⟨fun e => ?_, ?_⟩, fun z => ?_⟩
    · exact c.liftP_of_zero X.probe n X.pb X.dlog q
        (congrArg (fun z => z.val.1) e) (congrArg (fun z => z.val.2) e)
    · rintro ⟨a,rfl⟩
      exact W.pair_lift _ _
    · obtain ⟨q,dq,tq⟩ := c.lift_cycle X.probe n X.pb X.dlog dual z.val.1 z.val.2
        (sub_eq_zero.mp z.property)
      exact ⟨q,Subtype.ext (Prod.ext dq tq)⟩
  deep v := by
    refine ⟨fun _ _ e => ?_, W.pair_exact_deep v, W.pair_surj_deep v⟩
    exact Subtype.ext (c.liftP_injective (localProbe p v) n (localLift p v).pb
      (congrArg Subtype.val e))

end Span
end OAI.AlgebraicGeometry.FunctionFieldBSD.Syn
