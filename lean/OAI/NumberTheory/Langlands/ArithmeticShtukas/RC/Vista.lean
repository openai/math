module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Shade
public import OAI.NumberTheory.Langlands.CouplingAttainment
import OAI.NumberTheory.Langlands.Law.Closed

/-! # Flame invariance under law -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open scoped Ac
open ArithmeticIntersections Arith

variable {R : Arith} [R.NeutralTensor]
  {N M : Ac.{0}} [Tensor N] [Tensor M]
  {m : TFun N M} {c : Corner R m} {U V : N} {g : Mor (m U) (m V)}
open Law Filter

structure Vista (R : Arith) [R.NeutralTensor] : Prop where
  scanner : Nonempty (Scanner R)
  attains : Attains R.N

namespace Vista

variable (v : Vista R)
include v

private theorem atBook (J : Ac.{0}) (b : Book R.C) (s : Scanner R) (n : ℕ) :
    ∀ᶠ a in Book.filter R.N, ∀ {ψ ψ' : AF J R.N},
      observe a.incl ψ = observe a.incl ψ' →
        observeBi ((rack (s.q n)).pre b.incl ψ) =
        observeBi ((rack (s.q n)).pre b.incl ψ') := by
  obtain ⟨F,h⟩ := v.attains.realize ((s.real n).pull b.incl)
  have ho (ψ : AF J R.N) :
      observe F ψ = observeBi ((rack (s.q n)).pre b.incl ψ) :=
    congrArg (fun l => TLaw.pullCoeff l ψ) h
  filter_upwards [Book.records F] with a ha
  intro ψ ψ' e
  rw [← ho, ← ho]
  exact congrArg (fun l => TLaw.pull l (a.record F ha)) e

variable [CaptureAPI] [RankGenerationAPI] [ModelAPI] [Abel M] [Measured M]

theorem sees (k : Kit c g) (T : R.C) :
    ∃ a : Book R.N, ∀ {ψ ψ' : AF k.p.J R.N} (f : Flame k ψ) (f' : Flame k ψ'),
      observe a.incl ψ = observe a.incl ψ' → Seen f f' T := by
  obtain ⟨s⟩ := v.scanner
  obtain ⟨b,h⟩ := s.sees k T
  obtain ⟨a,ha⟩ := (eventually_countable_forall.mpr (v.atBook k.p.J b s)).exists
  exact ⟨a, fun f f' e => h f f' fun n => ha n e⟩

end Vista

variable [Abel M] [Measured M]
  {k : Kit c g} {ψ ψ' : AF k.p.J R.N} {f : Flame k ψ} {f' : Flame k ψ'}

theorem Seen.rankZ (h : Seen f f' (tUnit R.C)) : R.rk f.Z = R.rk f'.Z := by
  simpa using h.rank

theorem Seen.d (h : Seen f f' (tUnit R.C)) : f.d = f'.d :=
  (R.deg_iso (tRUnit _)).symm.trans (h.degree.trans (R.deg_iso (tRUnit _)))


variable [Abel N] [Measured N] {δ : ℝ}

theorem Vista.fueled [CaptureAPI] [RankGenerationAPI] [ModelAPI]
    (v : Vista R) (hf : f.Fueled δ)
    (e : observe (.id _) ψ = observe (.id _) ψ') : f'.Fueled δ := by
  have all (T : R.C) : Seen f f' T := by
    obtain ⟨a,h⟩ := v.sees k T
    exact h f f' (congrArg (fun l => TLaw.pull l a.incl) e)
  have h := all (tUnit R.C)
  have := hf.fresh.toIsTorsion
  have : IsTorsion f'.Z := R.rk_eq_zero.mp (by rw [← h.rankZ]; simp)
  constructor
  · exact h.exchange hf.exchange
  · refine ⟨inferInstance, ?_⟩
    intro T _
    change IsZeroA (f'.Z ⊗ₒ T)
    apply R.deg_eq_zero.mp
    rw [← (all T).degree]
    exact R.deg_eq_zero.mpr (hf.fresh.zero_tensor T)
  · rw [← h.d]; exact hf.pos
  · rw [← h.d, ← h.joint]; exact hf.growth

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
