module

public import OAI.NumberTheory.Langlands.FRep.TraceDefs
public import OAI.NumberTheory.Langlands.GeoTate
import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.FRep.OK
import OAI.NumberTheory.Langlands.FRep.Tate

/-!
# Weights of determinants and Tate twists
-/

namespace OAI.NumberTheory.Langlands.FRep

open _root_.Filter

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)} {w : ℤ}

private theorem norm_prod {r : ℝ} {s : Multiset (QpBar p)}
    (h : ∀ x ∈ s, HasAllNorm x r) : HasAllNorm s.prod (r ^ s.card) := by
  induction s using Multiset.induction with
  | empty => simpa using (hasAllNorm_one (k := QpBar p))
  | cons x s ih =>
    rw [Multiset.prod_cons,Multiset.card_cons,pow_succ']
    exact (h x (by simp)).mul (ih fun y hy => h y (by simp [hy]))

public theorem GoodWeight.det (h : X.GoodWeight w) :
    (line X.det).GoodWeight (X.dim * w) := by
  apply h.mono
  intro v hv x hx
  rw [aFrobRoots, roots_line, Multiset.mem_singleton] at hx
  have hn := norm_prod hv
  rw [aFrobRoots,card_roots,prod_roots] at hn
  rw [hx,Int.cast_mul,Int.cast_natCast,mul_div_assoc, mul_comm (X.dim : ℝ),
    Real.rpow_mul_natCast (by positivity)]
  exact hn

public theorem GoodWeight.tate (h : X.GoodWeight w) (n : ℤ) :
    (X.tate n).GoodWeight (w + 2*n) := by
  unfold GoodWeight at *
  filter_upwards [h,tendsto_bigGoodPrime.eventually (eventually_cofinite_ne p)]
    with v hv hv' x hx
  rw [aFrobRoots_tate _ _ hv',Multiset.mem_map] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  have e : ((w + 2*n : ℤ) : ℝ) / 2 = n + (w:ℝ)/2 := by push_cast; ring
  rw [e, Real.rpow_add (by exact_mod_cast v.one_lt_q.trans' Nat.zero_lt_one), Real.rpow_intCast]
  exact ((hasAllNorm_natCast _).zpow n).mul (hv y hy)

end OAI.NumberTheory.Langlands.FRep
