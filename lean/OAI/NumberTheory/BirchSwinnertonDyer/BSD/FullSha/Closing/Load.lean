module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Inscription
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Loaded
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo.Ferry
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Stage.InkOK.Ink

/-!
# A ferry on script data gives a loaded transfer system

Here we use three main inputs:

* the script, derived from arithmetic after an edge choice; in particular
  it gives a plan for which we use a ferry, and a target shift function
  for each event;
* the physical setup in the bundle category, with unit marker, dial and
  gates; a mask, required to have enough invariance under
  shifts by a function of a tag;
* an abstract ferry for these inputs.

The resulting loaded transfer system is for the marker V and enlarged
spectator N⊗M (N original dial/mask spectator, M from the ferry).
At each event the assigned test gate is that of the target shift.

-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open P2 H _root_.CategoryTheory CategoryTheory MonoidalCategory SharedCat Geo

namespace Closing

open scoped SimpleScore

variable {A : Arith} [Shifts A] {k : Knob} {s : Stage k}
variable {p : Nat.Primes} {K₀ K K' : Level} {h : K₀ ≤ K} {h' : K ≤ K'}
variable {Γ : Type} [AddCommGroup Γ] {q : Pins K p → (Fin s.m → ℤ) →+ Γ}
  {e : Fin s.m → ℤ}
variable {V N : A.C} [Neutral V] [Neutral N] {Q : Pins K p → SimpleScore (Cut V)}

variable (S : Script s p h h' q e)
  (m : Mask V N (Cassette s Γ) S.game) (F : Ferry S.plan m)
variable (ink : s.InkOK Q) (fix : ∀ f v, (m.gate f).Fixes (Q v))

include fix in
private lemma keeps (σ : Branch h) :
    Keeps Q (F.move (S.tuple σ)) := by
  intro D hD c hc
  exact F.keeps _ c (fun f => hc (m.gate f) (fix f))

include ink fix in
private lemma pole (σ : Branch h) :
    (s.cellTrans Q σ (F.move (S.tuple σ))).hom.pole ⊤ ≤ s.P ^ (0.6 - 10*k.a) :=
  (F.robust _ _ (s.liftCut_cell Q σ) _ (fun f => ink.hom_gate σ _ (fix f))).1

private lemma cost (b : m.W.cost ≤ s.P ^ (10*k.a)) :
    (m.W.cylL F.M).cost ≤ s.P ^ (10*k.a) := by
  rw [SimpleScore.cost_cylL m.rational, F.massM, one_mul]
  exact b

private lemma matching (σ : Branch h) (t : S.drum.Point) (f)
    (hm : S.plan.Match t.1.finite (S.tuple σ) f) :
    ink.miss σ (F.move (S.tuple σ)) ((m.gate f).after F.M) (m.W.cylL F.M)
      (fun v => (fix f v).after _) (m.rational.cylL _) (S.drum.depth A t) ≤
        (S.drum.depth A t).cost * s.L^(-30:ℝ) := by
  have h := (F.robust _ _ (s.liftCut_cell Q σ) _ (fun f => ink.hom_gate σ _ (fix f))).2
    _ _ hm _ (S.drum.len_pos t) (S.drum.len_le t)
  rw [Drum.depth, ← Fiber.finite_mk t.1]
  simp only [Stage.InkOK.miss, ink.gate_after σ _ (fix f)]
  exact h

/-- Mask invariance against a tag shift, in the presence of the marker
label at that place. -/
@[expose] def Absorbs : Prop :=
  ∀ (v : Pins K p) (g : Γ → S.d.Y),
    (m.gate (g ∘ Cassette.tag (q v) e) ▶ₐ (Q v ⊠ₐ m.W)).d₁ (Q v ⊠ₐ m.W)
      ≤ s.L^(-30:ℝ)

variable (hV : mass V = 1) (hN : mass N = 1) (hL : 4 ≤ s.L)
  (absorb : Absorbs (Q := Q) S m)
include hV hN hL absorb

private lemma hit_good (t : S.drum.Point) (σ : Branch h)
    (hit : Script.Hit h' q e S.plan S.tuple t.1 (S.target t) σ) :
    ink.miss σ (F.move (S.tuple σ)) ((m.gate (S.target t)).after F.M) (m.W.cylL F.M)
      (fun v => (fix _ v).after _) (m.rational.cylL _) (S.drum.depth A t) ≤
        (S.drum.depth A t).cost * s.L^(-20:ℝ) := by
  obtain ⟨g,hg⟩ := hit
  let v := σ.target (t.1.down h')
  let df := g ∘ Cassette.tag (q v) e
  let f := S.target t + df
  have heq : m.gate f = m.gate df ≪≫ m.gate (S.target t) := by
    rw [← m.gate_add, add_comm]
  exact ink.by_perturbation hV hN F.massM hL m.rational σ _ _ _ _ heq
    (fix _) (fix _) h' _ t
    (matching S m F ink fix σ t f hg) (absorb v g)

include fix ink in
/-- Produce a loaded transfer system by following the ferry on
each branch. -/
theorem can_load (hu : K.Unram p) (hc : m.W.cost ≤ s.P^(10*k.a)) :
    Nonempty (Loaded s Q h h' S.drum
      (fun t => (m.gate (S.target t)).after F.M) (m.W.cylL F.M)) := by
  classical
  exact ⟨{
    massV := hV
    massM := by rw [mass_tensor, F.massM, hN, mul_one]
    ink := ink
    unram := hu
    fixes t v := (fix _ v).after _
    rational := m.rational.cylL _
    lower := by simpa using SimpleScore.cylL_mono (Y := F.M) m.base
    upper := by simpa using SimpleScore.cylL_mono (Y := F.M) m.cap
    cost := cost S m F hc
    move σ := F.move (S.tuple σ)
    keeps := keeps S m F fix
    pole := pole S m F ink fix
    toll := S.toll
    flat := fun _ => S.credit _ _ _
    valid := by
      intro u σ h
      obtain ⟨v, rfl, hv, -⟩ := S.walks u σ h
      exact F.valid _ v hv
    test := by
      intro u σ τ h l
      obtain ⟨v, rfl, _, hv⟩ := S.walks u σ h
      rcases hv τ l with eq | ⟨κ,lic,walk⟩
      · exact Or.inl (congrArg F.move eq)
      · exact Or.inr ⟨κ,lic,F.arc walk⟩
    accurate := by
      intro t
      let bad := {σ | ¬ Script.Hit h' q e S.plan S.tuple t.1 (S.target t) σ}
      refine ⟨bad.toFinset, ?_, ?_⟩
      · rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]
        exact (S.high t).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le s.one_lt_P.le (by norm_num))
          (Nat.cast_nonneg _))
      · intro σ h
        exact hit_good S m F ink fix hV hN hL absorb t σ (by simpa [bad] using h)
  }⟩

end Closing
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
