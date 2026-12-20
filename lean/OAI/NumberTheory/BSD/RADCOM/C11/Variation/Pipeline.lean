module
public import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Statement
public import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Residual
import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Mean

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Variation
open C11 OAI.NumberTheory.HeckeWeil.AR

universe u

def Variational : Prop :=
  ∀ {L : Type u} {D : Type} [RankLat L] [Fintype D] [DecidableEq D]
    {c : Cell L D} {β : Beta} {e : QEuler D},
    c.Base → c.Fit β → e.IsSymm → c.Dual β e → c.Success β e

def AuditBound : Prop :=
  ∀ {C : Sheet} [C.Tensor] [C.Length] [C.Complete]
    {β : Beta} {P : PairData β.val},
    P.Laws → Audit C β P → P.Control

def Calc : Prop :=
  ∀ {C : Sheet} [C.Tensor] [C.Length] [C.Complete]
    {β : Beta} {P : PairData β.val},
    P.Laws → P.Control → 0 < P.off →
    ∀ {Λ : Type} [Fintype Λ] {n : ℕ} [Nonempty (Fin n)] {M : Match (Fin n) Λ},
    M.Valid →
    ∃ (e : QEuler (Fin n × Bool)) (r : Residual (Fin n × Bool)),
      e.IsSymm ∧
      (∀ I : Type, ∀ [Fintype I] [Nonempty I], r.Covers e (P.raw M I)) ∧
      ∀ {W : C.Ob} {w : Quat W (Fin n × Bool)} {d : w.Display},
        d.Success β e → ∃ T, Certified β P M d e T

def Amplification : Prop :=
  ∀ {C : Sheet} [C.Tensor] [C.Length] [C.Complete]
    {β : Beta} {σ : Type} [Fintype σ] [DecidableEq σ]
    {W : C.Ob} {w : Quat W σ} {d : w.Display} {e : QEuler σ}
    (r : Residual σ),
    d.Base → d.Fit β → e.IsSymm →
    (∀ {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
      (A : (W.word I).Col),
      ∃ f, r.Covers e f ∧ f.IsSymm ∧ (d.cell A).Dual β ((Nat.card A.I : ℝ) • f)) →
    d.Success β e

theorem matcher (audit : AuditBound) (compute : Calc)
    (amplify : Amplification) : Matcher := by
  intro C _ _ _ β P hp au off Λ _ n _ M W w d hm hd
  obtain ⟨e, r, symm, cover, done⟩ :=
    compute (C := C) hp (audit hp au) off hm
  refine ⟨e, done ?_⟩
  apply amplify r hd.toBase hd.toFit symm
  intro I _ _ _ A
  exact ⟨_, cover I, P.raw_isSymm M hp I, hd.dual A⟩

end OAI.NumberTheory.BSD.RADCOM.Variation
