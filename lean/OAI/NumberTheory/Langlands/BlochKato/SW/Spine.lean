module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Program
public import OAI.NumberTheory.Langlands.BlochKato.SW.NoProjection.Endpoint

/-!
# Spine of the SW energy contradiction

Here we prove the endpoint modulo the following major steps.

1. `LowerLaw`: numerical and spectral input; construct a hall with
   stock; the market is insolvent by clip tickets.
2. `ModelLaw`: write and rig the hall; set up for proximal pressure.
3. `ResponseLaw`: calibrated response records, at ordinary patches
   and ray desks.
4. `ProfitLaw`: HS assay and pressure accounting.
5. `TicketLaw`: local cashing of tickets (physical tilt, response
   compression, payouts).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

/-- Build programs in a permit theater, from stock for the needed radius. -/
def ModelLaw : Prop :=
  ∀ {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {n : ℕ} {B : Movie K n 1} [NeZero n] {r : Roll K} {R : Theater B.C r}
    {ρ : ℕ → ℝ}, (∀ k, (R k).Permit B.enc ρ) → (∀ k, (R k).SplitOK) →
    ∀ {T : Type} [Fintype T] {H : Hall B T} {d : Drum T} {W : Wave B} {E : Env H W R}
      {f L}, E.Sound → Stock H r (ρ B.d) d f L → E.Programs d

theorem spine (lower : LowerLaw) (models : ModelLaw)
    (response : ResponseLaw) (profit : ProfitLaw) (tickets : TicketLaw) :
    NoProjection := by
  intro K _ _ _ n _ B r R sw h split
  obtain ⟨ρ,hρ⟩ := h.permit
  obtain ⟨T,_,H,d,f,L,st,ins⟩ := lower sw r (ρ B.d) ((hρ 0).1.radius_pos B.d)
  obtain ⟨W,E,e⟩ := Env.acquire sw st.sound h.toGood
  have p := profit response e (models (fun k => (hρ k).1) split e st)
  obtain ⟨δ,hδ,g⟩ := ins
  obtain ⟨W,L,l⟩ := p.solvent tickets sw st.sound δ hδ
  exact g W L l

end OAI.NumberTheory.Langlands.BlochKato.SW
