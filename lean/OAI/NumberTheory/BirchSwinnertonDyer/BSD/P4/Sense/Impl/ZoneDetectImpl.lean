module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.ZoneExt

/-! # Detection on subzones passing a constant test -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Impl
open P2 P3 SharedCat

variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I]
variable (S : Sense R p I) {x y u v : Wrd I}

lemma detect_steady {f : WOp x y} (hf : f.WFAt p)
    {r : WZone I} (hr : r.WFAt p) (fits : ∀ k ∈ f.keys, r.Fits k)
    {d} {a b : Sat (S.slot u (r.scuts p)) (S.slot v (r.scuts p)) d}
    (eq : ∀ s, s ≤ r → s.WFAt p → ∀ g, f.Steady p S.n s g →
      ∀ h : S.Restr (r.scuts p) (s.scuts p),
        a.descend (h u) (h v) = b.descend (h u) (h v)) :
    a = b := by
  obtain ⟨F,hF⟩ := (hf.eventually_readsAt S.n).exists
  exact slice_sat_ext F hr fun g _ =>
    eq _ (r.slice_le F g) (hr.slice F g) g (hF.steady_slice fits g)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Impl
