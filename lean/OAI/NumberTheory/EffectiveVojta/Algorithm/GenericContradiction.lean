module

public import OAI.NumberTheory.EffectiveVojta.Algorithm.Violation
public import OAI.NumberTheory.EffectiveVojta.Problem.PatchEncoding
public import OAI.NumberTheory.EffectiveVojta.Geometry.JacobianInequality
public import OAI.NumberTheory.EffectiveVojta.ContactReading.Transfer
public import OAI.NumberTheory.EffectiveVojta.HeightReading.Transfer
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTransfer
public import OAI.NumberTheory.EffectiveVojta.UniqueLift
public import OAI.NumberTheory.EffectiveVojta.ProjectiveSetup

/-!
# Excluding violations at the generic point

The height and contact tests give the local costs for the inequality
at the generic point. The resulting contradiction verifies the
termination criterion for the search for an exceptional equation.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta.Algorithm

open ManySortedModel

set_option synthInstance.maxSize 12288

attribute [local instance] Problem.integral Problem.proper Problem.smooth Problem.proper_f

/-- No violation at a realized generic point (the property we need
to invoke the cut solver). -/
def Generic (M : ManySortedModel World) : Prop :=
  ∀ [M.Basic] [M.FieldLaws fieldSort] (P : Problem) {α p q r},
    p ∈ P.patches → P.Row α p (q, r) →
    ∀ σ : Params, 0 < σ.1.2.val → Allowed P σ.2 →
    ∀ [Algebra P.K (M.ty fieldSort)] (x : P.X.pt (M.ty fieldSort)),
      P.π.pt x = Sp.pt (algebraMap P.K (M.ty fieldSort)) →
      x.support = genericPoint P.X → x.support ∈ p.U →
      algebraMap P.K (M.ty fieldSort) α = task.iBeta M →
      M.list (p.coord x) = task.iXs M →
      (∀ n : ℕ, (n : M.N) ≤ task.iSlack M) →
      ¬ task.iBad M (M.quote r) (M.quote σ)

/-- The same event rules out violations for every choice of problem parameters. -/
def generic (h : Transfer.ArithmeticEvent.{1}) : Event Generic := by
  event_upwards [violations, HeightReading.shadow fieldSort, ContactReading.shadow fieldSort,
    h World fieldSort, nf fieldSort, saturated World]
    with M bad height contact arith _ _ _ _ P α p q r hp hr σ he hm _ x hx hg hs hβ hxs hsla hb
  obtain ⟨deg, k, a, c, hk, ha, hc, fail⟩ := bad _ _ hb
  obtain ⟨y, rfl, -⟩ := existsUnique_lift (P.iso_over p hp) x hs
  rw [← hβ, ← hxs] at hk ha hc
  -- Reading prices at the generic point (heights via its lift).
  have pk : Geometry.Price (P.f.pt y) (Vojta.FixedRank.logCanonicalBundle P.π P.D) k :=
    height hr.2.1 y hx hs hk
  have pa : Geometry.Price (P.f.pt y) P.err a := height hr.2.2.1 y hx hs ha
  obtain ⟨cost, pc, rfl⟩ := contact hr.2.2.2 _ hx hs hc
  -- Apply the external inequality.
  exact fail (Geometry.genericPointInequality_of_numberFieldJacobianBound
    arith.1 arith.2 ⟨_, deg⟩ P.π P.nc P.line P.big
    hg pk pa pc he (allowance_ok M hsla P _ hm))

theorem promise {i} (hi : Promise i) :
    task.Promise Generic i := by
  obtain ⟨P, α, u, m, hu, hm, rfl⟩ := hi
  obtain ⟨p, hp, hne⟩ := P.nonempty
  obtain ⟨⟨q, r⟩, hq, hr⟩ := hu.mem hp
  have he : 0 < u.2.2.val := hu.2.2.1.symm ▸ P.eps_pos
  exact ⟨q, r, hq, P.K, inferInstance, inferInstance, P.X, inferInstance, P.π, inferInstance,
    p, α, hu.1, hr.1, hne, fun _ _ _ h _ => h P hp hr _ he hm⟩

end OAI.NumberTheory.EffectiveVojta.Algorithm
