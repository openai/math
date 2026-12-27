module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.GW.Tie
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTCard

/-!
# Anchored GW count

Compare local trivialization counts by PT. This file is over an
arbitrary number field and auxiliary ring; one side of the partition
must consist of finite places.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
namespace CRep

namespace GW
open _root_.CategoryTheory CategoryTheory Function

variable {R : Type} [CommRing R]
variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
  {M N T : CRep R (GalS K S)} [DiscreteTopology M] [DiscreteTopology N] [DiscreteTopology T]
  [Finite M] [Finite N] (P : Pair M N T) (r : Ref K)
  {n : ℕ} [NeZero n] (c : T.absGal.IsCycl n) (hn : SupportedOn S n)
  (nd : P.map.Nondegenerate)
  {I J : Type} (a : I → SPlace K S) (b : J → SPlace K S)
  (ab : Bijective (Sum.elim a b))
  (fin : ∀ i, ∃ v, (a i).val = .finite v)

include c hn nd

private lemma detect (x : M.H 1) (v : SPlace K S) (hf : ∃ w, v.val = .finite w) :
    M.locAtH r v 1 x = 0 ↔
      ∀ y, P.cupC r (M.h1Equiv x) (N.toCompactAt r v 1 y) = 0 := by
  obtain ⟨v, hv⟩ := v
  obtain ⟨w, rfl⟩ := hf
  let v : SPlace K S := ⟨.finite w, hv⟩
  let V := (M.loc r v)
  rw [← (map_eq_zero_iff _ V.h1Equiv.injective), locAtH, h1Equiv_rest]
  change M.locH1 r v _ = 0 ↔ _
  rw [(N.loc r v).h1Equiv.symm.surjective.forall]
  refine Iff.trans (b := ∀ y, (P.loc r v).cup (M.locH1 r v (M.h1Equiv x)) y = 0)
    ⟨fun h y => by rw [h, map_zero]; rfl,
     ((P.loc r v).nondegenerate_cup (F := w.Completion) (c.loc r v) nd).1 _⟩ (forall_congr' fun y => ?_)
  erw [P.cupC_toCompactAt r v, neg_eq_zero]
  exact (map_eq_zero_iff _ (c.injective_toCompactAt hn r v)).symm

include ab fin

private lemma ann (x : M.H 1) :
    x ∈ null M r a ↔
      ∀ y ∈ (bound N r b).range, P.cupC r (M.h1Equiv x) y = 0 := by
  let := Fintype.ofFinite (SPlace K S)
  let F : (N.Hc r (1+1)) →ₗ[R] (T.Hc r 3) := P.cupC r (M.h1Equiv x)
  have hf i : loc M r a x i = 0 ↔ ∀ y, F (N.toCompactAt r (a i) 1 y) = 0 := by
    rw [loc_apply]; exact detect P r c hn nd x _ (fin i)
  change loc M r a x = 0 ↔ ∀ y ∈ (bound N r b).range, F y = 0
  constructor
  · rintro hx _ ⟨⟨y, hy⟩, rfl⟩
    change F (N.toCompact r 1 y) = 0
    rw [← sum_toCompactAt, map_sum]
    apply Finset.sum_eq_zero
    intro v _
    obtain ⟨i|j, rfl⟩ := ab.2 v
    · exact (hf i).mp (congrFun hx i) _
    · have : N.localProj r (b j) 1 y = 0 := congrFun hy j
      rw [Sum.elim_inr, this, map_zero, map_zero]
  · intro h
    refine funext fun i => (hf i).mpr fun y => h _ ?_
    refine ⟨⟨N.localIncl r (a i) 1 y, funext fun j => ?_⟩, rfl⟩
    have ne : a i ≠ b j := fun e => Sum.inl_ne_inr (ab.1 e)
    exact ConcreteCategory.congr_hom (N.localIncl_proj_ne r ne 1) y

private lemma pairing :
    Nat.card (M.H 1) = Nat.card (null M r a) * Nat.card (bound N r b).range := by
  have := M.finite_H1_global ((c.cyclic.killed_left nd).admissible hn)
  have := N.finite_Hc r ((c.cyclic.killed_right nd).admissible hn) 2
  let A : Submodule R (N.Hc r 2) := (bound N r b).range
  let i := A.subtype.toAddMonoidHom
  have cyc := c.cyclic_Hc_three hn r
  let f := ((QModZ.dual i).comp (cyc.pairDual (P.cupC r))).comp M.h1Equiv.toAddMonoidHom
  have sur : Surjective f :=
    ((QModZ.dual_surjective i Subtype.val_injective).comp
      (cyc.pairDual_bijective (P.nondegenerate_cupC c hn nd r)).2).comp M.h1Equiv.surjective
  have ker : f.ker = (null M r a).toAddSubgroup := by
    ext x
    change f x = 0 ↔ x ∈ null M r a
    rw [ann P r c hn nd a b ab fin]
    constructor
    · exact fun h y hy => cyc.injective_embed
        ((DFunLike.congr_fun h (⟨y, hy⟩ : A)).trans cyc.embed.map_zero.symm)
    · intro h
      ext y
      change cyc.embed (P.cupC r (M.h1Equiv x) y.val) = 0
      exact (congrArg _ (h _ y.2)).trans cyc.embed.map_zero
  have eq := f.ker.card_eq_card_quotient_mul_card_addSubgroup
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f sur).toEquiv,
      QModZ.card_dual, ker, mul_comm] at eq
  exact eq

omit ab fin in
private lemma compact :
    Nat.card (N.Hc r 1) * Nat.card (M.H 0) = Nat.card (M.H 1) := by
  have m := (c.cyclic.killed_left nd).admissible hn
  have n := (c.cyclic.killed_right nd).admissible hn
  have := M.finite_H1_global m
  have := N.finite_Hc r n 2
  rw [← P.card_three c hn nd r, N.euler_compact r n,
      Nat.card_congr M.h1Equiv.toEquiv]
  exact ((c.cyclic_Hc_three hn r).card_pair (P.nondegenerate_cupC c hn nd r)).symm

omit c hn nd ab fin in
private lemma balance {n m i k l na ma nb x y s t : ℕ}
    (hn : 0 < n) (hm : 0 < m) (hi : 0 < i)
    (hc : x*n*y = na*nb*l*i) (hd : x*m = k*i) (ha : s*m = ma*k) (hb : t*n = nb*l) :
    na*ma*t = s*y := by
  apply Nat.eq_of_mul_eq_mul_right (show 0 < n*m*i by positivity)
  calc
    na*ma*t*(n*m*i) = ma*m*(na*(t*n)*i) := by ac_rfl
    _ = ma*m*(x*n*y) := by rw [hb, hc]; ac_rfl
    _ = ma*(x*m)*(n*y) := by ac_rfl
    _ = s*m*(n*y*i) := by rw [hd, ha]; ac_rfl
    _ = _ := by ac_rfl

omit ab fin

lemma count (a : Option I → SPlace K S) (b : Option J → SPlace K S)
    (hab : Bijective (Sum.elim a b))
    (hf : ∀ i, ∃ v, (a i).val = .finite v) :
    Nat.card (L N r a 0) * Nat.card (L M r a 0) * Nat.card (tie N r b) =
      Nat.card (tie M r a) * Nat.card (L N r a 1) := by
  have m := (c.cyclic.killed_left nd).admissible hn
  have n := (c.cyclic.killed_right nd).admissible hn
  have := M.finite_H_global m 0
  have := N.finite_H_global n 0
  have := N.finite_Hc r n (1+1)
  have loc := card_localization N r b
  rw [card_ker_proj N r a b hab, card_localH N r a b hab] at loc
  exact balance Nat.card_pos Nat.card_pos Nat.card_pos loc
    ((compact P r c hn nd).trans (pairing P r c hn nd a b hab hf))
    (card_tie M r a) (card_tie N r b)

end GW

variable {R : Type} [CommRing R]

lemma card_one_q (q p : Nat.Primes) (M : CRep R (GalAbs ℚ_[q]))
    [DiscreteTopology M] [Finite M] (h : Admissible {p} M) :
    Nat.card (M.H 1) =
      Nat.card (M.H 0) * Nat.card (M.H 2) * if q = p then Nat.card M else 1 := by
  have e := M.euler_local q
  rw [Module.finrank_self, pow_one] at e
  split
  next he =>
    subst q
    have ne : (Nat.card M : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
    have hn : ‖(Nat.card M : ℚ_[p])‖ = (Nat.card M : ℝ)⁻¹ := by
      obtain ⟨k, hk⟩ := h.supported.singleton
      rw [hk, Nat.cast_pow, norm_pow, Padic.norm_p, inv_pow, Nat.cast_pow]
    rw [hn, ← div_eq_inv_mul] at e
    exact_mod_cast (div_eq_iff ne).mp e.symm
  next he =>
    have hn := Padic.norm_natCast_eq_one_iff.mpr (h.coprime (p := q) (by simpa))
    rw [hn, one_mul] at e
    rw [mul_one]
    exact_mod_cast e.symm

namespace GW
open Function

variable {S : Finset Nat.Primes}
  {M N T : CRep R (GalS ℚ S)} [DiscreteTopology M] [DiscreteTopology N] [DiscreteTopology T]
  [Finite M] [Finite N] (P : Pair M N T) (r : Ref ℚ)
  (p : Nat.Primes) (hp : p ∈ S)
  {n : ℕ} (c : T.absGal.IsCycl (p.val ^ n))
  (nd : P.map.Nondegenerate)
  {I J : Type} [Finite I]
  (a : Option I → SPlace ℚ S) (b : Option J → SPlace ℚ S)
  (hab : Bijective (Sum.elim a b))
  (hf : ∀ i, ∃ v, (a i).val = .finite v)
  (ha : (a none).val = .finite (ratPlace p))

include c nd b hab hf ha

private lemma qL :
    Nat.card (L N r a 1) =
      Nat.card (L N r a 0) * Nat.card (L M r a 0) * Nat.card N := by
  classical
  have h := (c.cyclic.killed_right nd).admissible ((SupportedOn.prime
    (Finset.mem_singleton_self p)).pow n)
  have eq (q : Nat.Primes) :
      Nat.card ((N.loc r (.finite (ratPlace q))).H 1) =
        Nat.card ((N.loc r (.finite (ratPlace q))).H 0) *
          Nat.card ((M.loc r (.finite (ratPlace q))).H 0) *
          if q = p then Nat.card N else 1 := by
    let w : Place ℚ := .finite (ratPlace q)
    erw [← (P.loc r w).card_two (F := ℚ_[q]) (c.loc r w) nd]
    exact card_one_q q p (N.loc r w) h
  have fact (i) :
      Nat.card ((N.loc r (a i)).H 1) =
        Nat.card ((N.loc r (a i)).H 0) * Nat.card ((M.loc r (a i)).H 0) *
          if i = none then Nat.card N else 1 := by
    obtain ⟨v, hv⟩ := hf i
    change Nat.Primes at v
    change _ = Place.finite (ratPlace v) at hv
    have he : v = p ↔ i = none :=
      ⟨fun h => Sum.inl.inj (hab.1 (Subtype.ext (hv.trans (h ▸ ha).symm))),
       fun h => Place.finite.inj ((h ▸ hv).symm.trans ha)⟩
    rw [hv, eq v]
    simp only [he]
  let := Fintype.ofFinite I
  unfold L
  rw [Nat.card_pi, Nat.card_pi, Nat.card_pi]
  simp_rw [fact]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  simp

include hp

lemma count_q :
    Nat.card (tie N r b) = Nat.card N * Nat.card (tie M r a) := by
  have := finite_L M r a 0
  have := finite_L N r a 0
  apply Nat.eq_of_mul_eq_mul_left
    (show 0 < Nat.card (L N r a 0) * Nat.card (L M r a 0) from
      Nat.mul_pos Nat.card_pos Nat.card_pos)
  rw [count P r c ((SupportedOn.prime hp).pow n) nd a b hab hf,
      qL P r p c nd a b hab hf ha]
  ac_rfl

end GW

end CRep
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
