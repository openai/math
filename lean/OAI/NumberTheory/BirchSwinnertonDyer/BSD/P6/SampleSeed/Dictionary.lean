module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BKTwist
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSpec.Tally
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Result
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Westerly
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSpec.Exp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Thaw


namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed

open Common Hodge P4 SampleSpec BSDSpec.Samples

set_option autoImplicit false
public lemma crisDet_of_good (Y : SampleSeed) (n : ℕ) (p : Nat.Primes)
    (h : (Y.euler p).natDegree = Fintype.card Y.coeff.ι) :
    CrisDet atlas (profile (Y.obj n)) p (Y.δ n p) := by
  refine crisDet _ _ _ ?_ (Y.det_obj_diagonal p n)
  let e := D.mapIso .cris (base p) (Y.coeff.shiftIso n p p)
  let V := (Y.coeff.atPrime p p).V
  refine (e.trans (Cris.twist (base p) V n).symm).finrank_eq.trans ?_
  rw [← LinearMap.charpoly_natDegree (Cris.phi (base p) V), Y.diagonal, Polynomial.natDegree_map]
  rwa [← Y.map_eulerQ, Polynomial.natDegree_map] at h

public lemma exponentials (Y : SampleSeed) (n : ℕ) (p : Nat.Primes) :
    ∃ u, Exp atlas (profile (Y.obj n)) (Y.w n) p u := by
  choose x hx using fun i => CRep.H1.mk_surjective ((Y.obj n).dropExp p (Y.bp n p i))
  exact ⟨_, (exp_iff ..).mpr
    ⟨Y.bp n p, by rw [mul_comm]; exact Y.bp_four n p, x, fun i => (hx i).symm, rfl⟩⟩

lemma vdet_zero (V : Coeff) (w : ℕ) (p : Nat.Primes)
    (b d : Module.Basis V.ι ℚ_[p] (DR (base p) (V.localRep p).V))
    (hb : (((V.localRep p).columns .dr (base p) b).det * BDR.t p ^ w)^4 = 1)
    (hd : (BDR.t p ^ w * ((V.localRep p).columns .dr (base p) d).det)^4 = 1) :
    (b.det d).valuation = 0 := by
  have col : (V.localRep p).columns .dr (base p) d =
      (V.localRep p).columns .dr (base p) b *
        (algebraMap ℚ_[p] (BDR p)).mapMatrix (b.toMatrix d) :=
    Matrix.ext_col fun i => (V.localRep p).col_repr .dr (base p) b (d i)
  rw [mul_comm] at hb
  rw [col, Matrix.det_mul, ← RingHom.map_det, ← mul_assoc, mul_pow, hb, one_mul] at hd
  have e : (b.det d)^4 = 1 :=
    (algebraMap ℚ_[p] (BDR p)).injective (by rw [map_pow, Module.Basis.det_apply, hd, map_one])
  simpa using congrArg Padic.valuation e

variable (Y : SampleSeed) {n : ℕ} (hn : 0 < n) (p : Nat.Primes)
include hn

public lemma tally (hr : Y.ready n p)
    (ms : Y.coeff.ι → Symbol (Y.obj n))
    (hb : ∀ i, (ms i).Backed) (hk : ∀ i, (ms i).BK)
    (hi : LinearIndependent ℚ_[p] (fun i => (ms i).z p))
    (S : Finset Nat.Primes) (hS : Y.Supports S)
    (u) (hu : Exp atlas (profile (Y.obj n)) (Y.w n) p u) (m : ℤ) :
    Tally atlas (profile (Y.obj n)) p S (Y.δ n p) (fun i => (ms i).z p) u m ↔
      m = Y.bill n ms S p := by
  obtain ⟨d, hd', x, hx, rfl⟩ := (exp_iff ..).mp hu
  let e := LinearEquiv.ofBijective _ (Y.mk_bijective n hn p)
  have f := Y.flow n hn
  refine (tally_iff f ((hS.falls n).small p) hr
    (by rw [Y.tangent_rank n hn, Nat.card_eq_fintype_card])
    (fun i => (hb i).mem_pool (hk i) p)
    hi
    (d.map e) x ?_ (fun _ => Y.det_obj_diagonal p n) m).trans ?_
  · intro i; rw [Module.Basis.map_apply]; exact hx i
  · erw [f.thaw_t ((Y.bp n p).map e) (d.map e), Module.Basis.det_map,
      show e.symm ∘ (d.map e) = d from funext fun i => by simp,
      vdet_zero _ _ _ _ _ (Y.bp_four n p) hd', add_zero, Module.Basis.coe_map]
    rfl

public lemma fees_away (q) (hq : q ≠ p) :
    ∃ i, Fee (profile (Y.obj n)) p (LocalCondition atlas (profile (Y.obj n)) p q)
      (cobAt atlas (profile (Y.obj n)) p q) i :=
  ⟨_, (fee_away (Y.flow n hn) hq _).mpr rfl⟩

public lemma fees_same (u) (hu : Exp atlas (profile (Y.obj n)) (Y.w n) p u) :
    ∃ i, Fee (profile (Y.obj n)) p (LocalCondition atlas (profile (Y.obj n)) p p)
      (Sum.elim (cobAt atlas (profile (Y.obj n)) p p) u) i := by
  obtain ⟨d, _, x, hx, rfl⟩ := (exp_iff ..).mp hu
  let e := LinearEquiv.ofBijective _ (Y.mk_bijective n hn p)
  refine ⟨_, (fee_same (Y.flow n hn) (d.map e) x ?_ _).mpr rfl⟩
  intro i; rw [Module.Basis.map_apply]; exact hx i

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed
