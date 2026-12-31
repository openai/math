module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Catch
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Duo.SeeSaw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalDegree

/-! Toric packet shutter tracking on the reversed tape. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Duo
open ArithmeticIntersections Arith Toric Shutter
open scoped Ac

variable {E B : Base} {L : ℝ} (y : Duo E B L)
open Filter JetLaw

lemma big : ∀ᶠ p : Nat.Primes in cofinite, 5 ≤ p.val := by
  refine Set.Finite.subset ((Set.finite_Iio (5:ℕ)).preimage Subtype.val_injective.injOn) ?_
  exact fun p h => (show p.val < 5 from lt_of_not_ge h)

lemma frob {p : Nat.Primes} (h : 5 ≤ p.val) : Function.Injective (Site.frob p) := by
  rintro (_|_|⟨c,a⟩) (_|_|⟨d,b⟩) e <;> try rfl
  all_goals try cases e
  simp only [Site.frob,Site.unit.injEq] at e
  rw [e.1]
  congr 1
  obtain ⟨m,u⟩ := DyadRoot.exists_mem_grid (a/b)
  have r : (a/b)^p.val = 1 := by rw [div_pow,e.2,div_self']
  have k := Nat.dvd_gcd
    (orderOf_dvd_of_pow_eq_one (DyadRoot.mem_grid.mp u))
    (orderOf_dvd_of_pow_eq_one r)
  have t : (2^m : ℕ).Coprime p.val :=
    Nat.Coprime.pow_left _ ((Nat.coprime_primes Nat.prime_two p.2).mpr (by omega))
  rw [t, Nat.dvd_one, orderOf_eq_one_iff, div_eq_one] at k
  exact k

private lemma res {I K} (j : K ≤ I) (w i P d) :
    (y.t.resG I K w).push (y.r.cut (y.pkt I w i P d)) ≤ y.r.cut (y.pkt K w i P d) := by
  have e : y.t.resG I K w = y.r.g.map (y.e.resG I K w) := y.r.map_map ..
  rw [e,←Reversal.cut_pull]
  exact (congrArg y.r.cut (y.laws.res _ w i P d j)).le

private lemma down [IsDense E.R] (w) (e : LowBox L) (i P d)
    {p : Nat.Primes} (h : 5 ≤ p.val) :
    Hooks (t := y.t) e w (y.r.cut (y.pkt e.B w i P d)) p
      (y.r.cut (y.pkt (e.C p) w i (Site.frob p P) d)) :=
  (y.transfer (neg_add_cancel _) (neg_add_cancel _) (e.cross p) ..).mpr
    (y.laws.cross _ _ i d h
      (flip_cross (neg_add_cancel _) (neg_add_cancel _) (e.cross p)) rfl)

lemma track [IsDense E.R] [Coherent E.R] (w) :
    Tracks y.t w (fun I => y.lid I w) where
  lit _ j := y.res j ..
  dim _ j := y.res j ..
  track e z := by
    filter_upwards [big] with p h
    refine ⟨⟨z.i,Site.frob p z.P,Site.frob p z.Q,(frob h).ne z.ne,z.d⟩,?_,?_⟩
    · exact y.down _ e _ _ _ h
    · exact y.down _ e _ _ _ h

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Duo
