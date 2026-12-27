module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.EmpyreanSplit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Voyager.Frequency
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Prescribing primary Sha
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSDSpec Conductor Polynomial _root_.CategoryTheory CategoryTheory _root_.Function Function

namespace BSD.P8.Voyager
open Common Shoal

variable {E : AV ℚ} {P : Biext E.toGS E.toGS} {y : E.pts ℚ}
    {s : Nat.Primes → ℕ → Set Nat.Primes} {p q : Nat.Primes} {n : ℕ}
    {χ : Character q n} {Θ : Polynomial ℤ}

namespace Chart

variable (c : Chart P y p χ Θ) (hn : 2 < n) (hw : Win E p q)
include c hn hw

theorem parcel {d : ℕ} (hd : d ∣ n / keel p) (hd1 : 1 < d) :
    ∃ Z : AV ℚ, Power (K q n) E Z ∧ Nonempty (ZMod d ≃+ Z.ShaPrimary p) := by
  let m := keel p * d
  have f : m ∣ n := by
    have h := mul_dvd_mul_left (keel p) hd
    rwa [Nat.mul_div_cancel' (c.pp.keel_dvd (by omega))] at h
  have h := c.lower f
  have hm : 2 < m := h.pp.big.mpr (lt_mul_of_one_lt_right (NeZero.pos _) hd1)
  have : NeZero m := ⟨by omega⟩
  have he : m / keel p = d := Nat.mul_div_cancel_left _ (NeZero.pos _)
  obtain ⟨e,_⟩ := h.win_class hm hw
  exact ⟨_,Power.kernel χ f (by omega),
    ⟨(ZMod.ringEquivCongr he.symm).toAddEquiv.trans e⟩⟩

theorem cargo (D : Type*) [AddCommGroup D] [Finite D]
    (he : ∀ x : D, (n / keel p) • x = 0) :
    ∃ Z : AV ℚ, Power (K q n) E Z ∧ Nonempty (D ≃+ Z.ShaPrimary p) := by
  classical
  obtain ⟨ι,_,d,gt,⟨g⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' D
  let e : D ≃+ (∀ i, ZMod (d i)) := g.trans (DirectSum.addEquivProd _)
  rcases isEmpty_or_nonempty ι with ha | ha
  · have := c.sha
    refine ⟨E,Power.one,⟨e.trans ?_⟩⟩
    exact AddEquiv.ofBijective (0 : _ →+ _) ⟨injective_of_subsingleton _,fun x => ⟨0,Subsingleton.elim _ _⟩⟩
  have dv i : d i ∣ n / keel p := by
    rw [←ZMod.addOrderOf_one (n:=d i),addOrderOf_dvd_iff_nsmul_eq_zero]
    obtain ⟨x,hx⟩ := e.surjective (fun _ => 1)
    have hx' := congrArg e (he x)
    rw [map_nsmul,hx,map_zero] at hx'
    exact congrFun hx' i
  choose Z power iso using fun i => c.parcel hn hw (dv i) (gt i)
  exact ⟨_,Power.product power,⟨e.trans ((AddEquiv.piCongrRight (fun i => (iso i).some)).trans
    (GS.piShaPrimary (fun i => (Z i).toGS) p).symm)⟩⟩

end Chart

theorem Beacon.prescribe (h : Beacon P y s) (p : Nat.Primes)
    (D : Type*) [AddCommGroup D] [Finite D] (hp : PP p (Nat.card D)) :
    ∃ (n : ℕ) (q : Nat.Primes) (Z : AV ℚ),
      PP p n ∧ 2 < n ∧ q ∈ s p n ∧ Win E p q ∧
      Power (K q n) E Z ∧ Nonempty (D ≃+ Z.ShaPrimary p) := by
  obtain ⟨d,hp,hd,he⟩ : ∃ d, PP p d ∧ 1 < d ∧ ∀ x : D, d • x = 0 := by
    rcases subsingleton_or_nontrivial D with k|k
    · exact ⟨p.val,⟨1,(pow_one _).symm⟩,p.prop.one_lt,fun _ => k.allEq _ _⟩
    · exact ⟨_,hp.of_dvd AddGroup.exponent_dvd_nat_card, AddMonoid.one_lt_exponent,
        Monoid.pow_exponent_eq_one (G := Multiplicative D)⟩
  have pp : PP p (keel p * d) := by
    obtain ⟨a,ha⟩ := keel_pow p; obtain ⟨b,hb⟩ := hp
    exact ⟨a+b,by rw [pow_add,ha,hb]⟩
  have gt := pp.big.mpr (lt_mul_of_one_lt_right (NeZero.pos _) hd)
  obtain ⟨q,hq,hw⟩ := (h.infinite pp gt).nonempty
  obtain ⟨χ,Θ,c⟩ := h.charted pp (by omega) hq
  obtain ⟨Z,hZ⟩ := c.cargo gt hw D (by rwa [Nat.mul_div_cancel_left d (NeZero.pos _)])
  exact ⟨_,_,_,pp,gt,hq,hw,hZ⟩

end BSD.P8.Voyager

end OAI.NumberTheory.BirchSwinnertonDyer
