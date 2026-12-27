module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord.Pair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.CY.S.Widen
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.CY.Tail

/-!
# Witnessing the unboxed functional
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord

open CY Common Common.Hodge

variable {p : Nat.Primes} {I J : Band}

private lemma sGal_one (x : S p J) : S.gal 1 x = x :=
  Subtype.ext (one_smul _ _)

open S in
private lemma tail_av {n} (h : Ready p J n) (a : S p J) (ha : IsTail n a) :
    IsTail n (av a) := by
  intro y hy
  have t (g : Gp p) : residue (y * S.gal g a) = 0 := by
    rw [← S.residue_gal g⁻¹, map_mul, ← S.gal_mul,inv_mul_cancel,sGal_one,ha _ (gal_mem h _ hy),mul_zero]
  rw [av_apply,tr,mul_smul_comm,map_smul,Finset.mul_sum,map_sum,
    Finset.sum_eq_zero (fun _ _ => t _),smul_zero]

/-- Invariance of the functional implies weight −1 for its scalar witness. -/
private lemma cw_wit (e : I ≤ J) (z : S p I)
    (hz : ∀ g ∈ H' p, ∀ a, S.residue (S.res e (S.gal g a) * z) =
                                S.residue (S.res e a * z)) :
    CW z := by
  intro g hg
  apply sub_eq_zero.mp
  refine S.nondegen fun x => S.res_dense e |>.induction_on x ?_ ?_
  · exact isClosed_eq (S.residue.continuous.comp (continuous_id.mul continuous_const)) continuous_const
  · intro a
    obtain ⟨b,rfl⟩ : ∃ b, S.gal g b = a :=
      ⟨S.gal g⁻¹ a, by rw [← S.gal_mul,mul_inv_cancel,sGal_one]⟩
    rw [mul_sub,map_sub,hz g hg,S.res_gal,mul_smul_comm,map_smul,
      ← map_mul,smul_eq_mul,S.residue_gal,sub_self]

variable {V : CRep ℚ_[p] (Gp p)} [Module.Finite ℚ_[p] V]
  [IsModuleTopology ℚ_[p] V] (c : Coord V)

theorem cupCY_sep (hc : c.Integral) (y : c.codo.D I)
    (hy : ∀ x, c.cupCY x y = 0) : y = 0 := by
  obtain ⟨u,_⟩ := Gauge.small_exists (J := I) hc 2 (by norm_num)
  exact separates u (fun _ => S.nondegen) y hy

local notation "K" => ℚ_[p]

theorem cupCY_witness (hc : c.Integral)
    (e : I ≤ J) (lo : J.lo < I.lo) (hi : I.hi < J.hi)
    (L : c.D J →L[K] K)
    (fix : ∀ x, L (c.gal (gamma p) x) = L x)
    (left : ∃ F : c.D (Band.pt J.lo) →L[K] K, ∀ x, L x = F (c.res J.pt_lo x))
    (right : ∃ F : c.D (Band.pt J.hi) →L[K] K, ∀ x, L x = F (c.res J.pt_hi x)) :
    ∃ y, ∀ x, c.cupCY (c.res e x) y = L x := by
  obtain ⟨u,hu⟩ := vertical_tail c hc J
  obtain ⟨n,ht,hs,hr⟩ := (hu.and ((S.split_tail p J).and (Ready.eventually_ready p J))).exists
  have t (j) : ∃ z, ∀ a, S.residue (S.res e a * z) = L (feed u j a) := by
    refine S.witness hr e lo hi (L.comp (feed u j)) ?_ ?_ hs ?_
    · obtain ⟨F,h⟩ := left
      exact ⟨F.comp (feed (u.res _) j), fun a =>
        (h _).trans (congrArg F (res_feed u J.pt_lo j a))⟩
    · obtain ⟨F,h⟩ := right
      exact ⟨F.comp (feed (u.res _) j), fun a =>
        (h _).trans (congrArg F (res_feed u J.pt_hi j a))⟩
    · intro a ha
      have g (i) : S.IsTail n (u.read (feed u j a) i) := by
        rw [read_feed]
        split
        · exact tail_av hr a ha
        · intro _ _; rw [mul_zero,map_zero]
      obtain ⟨y,hy⟩ := ht _ g
      exact (congrArg L hy.symm).trans ((map_sub L _ _).trans (sub_eq_zero.mpr (fix y)))
  choose z hz using t
  have cw (j) : CW (z j) := cw_wit e _ fun _ hg a =>
    (hz j _).trans ((congrArg L (feed_gal u j a hg)).trans (hz j a).symm)
  obtain ⟨y,hy⟩ := realize (u.res e) z cw
  refine ⟨y, fun x => ?_⟩
  let M := (c.cupCY.flip y).comp (c.res e)
  change M x = L x
  rw [← sum_feed u x,map_sum M,map_sum L]
  refine Finset.sum_congr rfl fun j _ => ?_
  let a := u.read x j
  exact (congrArg (fun w => c.cupCY w y) (res_feed u e j a)).trans <|
    (cupCY_feed ..).trans <|
    (congrArg (fun s => S.residue (S.res e a * s)) (hy j)).trans (hz j a)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord
