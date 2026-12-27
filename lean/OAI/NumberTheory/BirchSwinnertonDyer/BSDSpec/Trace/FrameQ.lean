module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TracePlusFrame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Fiber

/-! # Counting norms in a frame -/

set_option autoImplicit false

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace

open Abelian BSD

variable (K : Type) [Field K] [NumberField K]

private lemma fiber [Places K] (n : ℕ) :
    {v : FPlace K | v.q = n}.Finite ∧
    {v : FPlace K | v.q = n}.ncard ≤ Module.finrank ℚ K := by
  rcases Set.eq_empty_or_nonempty {v : FPlace K | v.q = n} with h | ⟨v,hv⟩
  · simp [h]
  let w := ratPlace v.p
  have sub : {u : FPlace K | u.q = n} ⊆ {u | u.below ℚ = w} := by
    intro u hu
    change u.below ℚ = ratPlace _
    have : q u.toPrime = q v.toPrime := u.q_eq.symm.trans
      ((show u.q = v.q from Eq.trans hu (Eq.symm hv)).trans v.q_eq)
    have e : v.p = u.p := (Prolong.dvd_q_iff _ _).mp (by
      rw [this]; exact (Prolong.dvd_q_iff _ _).mpr rfl)
    rw [e, u.below_rat]
  have hw : {u : FPlace K | u.below ℚ = w}.Finite :=
    Set.finite_coe_iff.mp (inferInstanceAs (Finite {u : FPlace K // u.below ℚ = w}))
  refine ⟨hw.subset sub, (Set.ncard_le_ncard sub hw).trans ?_⟩
  rw [← Nat.card_coe_set_eq]
  change Nat.card {u : FPlace K // u.below ℚ = w} ≤ _
  rw [Nat.card_eq_fintype_card]
  exact FPlace.card_fiber_le _ _

open Sums

theorem standard_goodQ [Places K] : GoodQ (standard K).q where
  ge v := FPlace.one_lt_q v
  finite n := (fiber K n).1
  bound := ⟨_, fun n => (fiber K n).2⟩

theorem Sums.GoodQ.of_injective {ι κ : Type*} {q : ι → ℕ} (g : GoodQ q)
    {r : κ → ℕ} (e : κ → ι) (he : Function.Injective e) (h : ∀ v, q (e v) = r v) :
    GoodQ r where
  ge v := h v ▸ g.ge _
  finite n := by
    have : {v | r v = n} = e ⁻¹' {u | q u = n} := Set.ext fun v => by simp [h]
    rw [this]
    exact (g.finite n).preimage he.injOn
  bound := by
    obtain ⟨N,hN⟩ := g.bound
    refine ⟨N, fun n => le_trans ?_ (hN n)⟩
    refine Set.ncard_le_ncard_of_injOn e ?_ he.injOn (g.finite n)
    exact fun v hv => Eq.trans (h v) hv

theorem goodQ_q : GoodQ (q : FinitePrime K → ℕ) := by
  let := choices K
  refine (standard_goodQ K).of_injective _ (standard K).index.symm.injective fun v => ?_
  rw [Frame.q_eq, Equiv.apply_symm_apply]

theorem Frame.goodQ {K : Type} [Field K] [NumberField K] (F : Frame K) : GoodQ F.q :=
  (goodQ_q K).of_injective _ F.index.injective fun v => (F.q_eq v).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace
