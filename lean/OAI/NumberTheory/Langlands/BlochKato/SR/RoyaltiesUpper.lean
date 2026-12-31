module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Royalties
public import OAI.NumberTheory.Langlands.BlochKato.Theater.Showing
public import OAI.NumberTheory.Langlands.BlochKato.Hydrated
public import OAI.NumberTheory.Langlands.BlochKato.ChannelProducer
public import OAI.NumberTheory.Langlands.BlochKato.SR.Reprise
import OAI.NumberTheory.Langlands.BlochKato.SR.Schedule

/-!
# Recording the SR royalties
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato


namespace SR

variable [PeriodRings] [LocalWDData]
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [Stabilizers K] [_root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.HasLoc K] {O : Origins K} {S : Roll K}

variable (K)

/-- SR provenance contract. In addition to the campaign book, we
retain a theater and mounted-chamber provenance (as specified in
`Mounted`; not every choice in the proof), and from the other side,
the literal realization of the readings from the arithmetic input. -/
def Contract : Prop :=
  ∃ (O : Origins K) (S : Roll K), S.Records ∧
    ∀ {p : ℕ} [Fact p.Prime]
      {X : FRep (QpBar p) (AbsGal ℚ)} {ι : QpBar p ≃+* ℂ},
      X.Geometric → X.Simple → X.HasWeight ι (-1) →
      ∀ {m : ℕ}, 0 < m → ∀ d : Fin m → X.Z1,
        (∀ i, (d i).extension.Geometric) →
        LinearIndependent (QpBar p) (X.mkH1 ∘ d) →
        let n := X.dim
        _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Satake ι X (_root_.OAI.NumberTheory.Langlands.GaloisReciprocity.aut K (.id ℚ) ι X) ∧
        ∃ B : Movie K n m,
          B.SR S ((X.ordL ι ∅ : ℝ) / n) ∧ B.Produced O ∧ B.D.ℓ.val = p ∧
          Channel ι X B.C.base.proj B.τ.T (B.C.baseScore S) ∧ B.Native ι d ∧
          ∃ (c : Cast B) (R : Theater B.C S),
            B.Projected S R (speed n) ∧ R.Dew ∧ (∀ k, (R k).SplitOK) ∧
            CompleteLayers (R := c.music S) Device.Ripe ∧
            Repertory (R := c.music S) Device.Ripe ((m : ℝ) / n)
              (Mounted (fun T : Screen B S => ∀ i, T.E i = R (T.k i)))

variable {K}

theorem contract (re : Reprise) (nav : Navigation)
    (records : S.Records) (showing : Theater.Showing O S)
    (produce : ChannelProducer K) : Contract K := by
  refine ⟨O, S, records, ?_⟩
  intro p _ V ι g s w m pos cocycle ext li
  obtain ⟨sat,B,sr,prod,res,link,native⟩ := produce O records g s w pos cocycle ext li
  have c : Cast B := ⟨sr.toSound, sr.weight, sr.mask, sr.pivot⟩
  obtain ⟨R,proj,dew,split⟩ := showing c.toSound prod (speed V.dim)
    (by have := c.n_pos; unfold speed; positivity)
  exact ⟨sat, B, sr, prod, res, link, native, c, R, proj, dew, split,
    nav.complete _, cast_repertory re c proj dew split sr⟩

theorem Contract.royalties (h : Contract K) : Royalties K := by
  obtain ⟨O,S,_,gigs⟩ := h
  intro p _ V ι g s w m pos cocycle ext li
  obtain ⟨sat,B,sr,_,_,link,_,c,_,_,_,_,layers,theater⟩ := gigs g s w pos cocycle ext li
  exact ⟨c.n_pos, sr.nonneg, sat, c.music S, c.atom sr.atom,
    ⟨_, layers, theater.book⟩, B.C.base.proj, B.τ.T, fun _ => rfl, link⟩

end SR

end OAI.NumberTheory.Langlands.BlochKato
