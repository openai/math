module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment.Lattice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment.Moment
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Continuous
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.ElementaryTorsion

/-! # The 3-torsion criterion -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment

section Lattice

variable {M : Type*} [AddCommGroup M]
variable (T : Module.End ℤ M)
variable (h : ∀ x, ∃ z, T x - x = (3 : ℤ) • z)
include h

private lemma expansion (x y : M) (m : ℤ) (e : T x - x = m • y) (n : ℕ) :
    ∃ z, (T ^ n) x - x = m • ((n : ℤ) • y + (3 : ℤ) • z) := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨z,f⟩ := ih
    obtain ⟨u,d⟩ := h y
    use (n : ℤ) • u + T z
    rw [pow_succ', Module.End.mul_apply, sub_eq_iff_eq_add.mp f,
      map_add, map_smul, map_add, map_smul, map_smul, sub_eq_iff_eq_add.mp d,
      sub_eq_iff_eq_add.mp e, Nat.cast_succ]
    module

private lemma cube (x y : M) (m : ℤ) (e : T x - x = m • y) :
    ∃ z, (T ^ 3) x - x = (m * 3) • (y + (3 : ℤ) • z) := by
  obtain ⟨u,d⟩ := h y
  obtain ⟨v,c⟩ := h u
  use v + u
  rw [pow_succ, pow_two, Module.End.mul_apply, Module.End.mul_apply]
  simp only [sub_eq_iff_eq_add.mp e, map_add, map_smul,
    sub_eq_iff_eq_add.mp d, sub_eq_iff_eq_add.mp c]
  module

variable [IsAddTorsionFree M]

private lemma boost (x y : M) (m : ℤ) (hm : m ≠ 0) (e : T x - x = m • y)
    {p : ℕ} (hp : p.Prime) (ht : T ^ p = 1) :
    ∃ w, y = (3 : ℤ) • w := by
  by_cases he : p = 3
  · subst p
    obtain ⟨z,f⟩ := cube T h x y m e
    rw [ht, Module.End.one_apply, sub_self] at f
    have l : y + (3 : ℤ) • z = 0 :=
      zsmul_right_injective (mul_ne_zero hm (by decide : (3 : ℤ) ≠ 0))
        (f.symm.trans (smul_zero _).symm)
    exact ⟨-z, by rw [smul_neg, eq_neg_iff_add_eq_zero]; exact l⟩
  obtain ⟨z,f⟩ := expansion T h x y m e p
  rw [ht, Module.End.one_apply, sub_self] at f
  have l : (p : ℤ) • y + (3 : ℤ) • z = 0 :=
    zsmul_right_injective hm (f.symm.trans (smul_zero _).symm)
  obtain ⟨a,b,g⟩ : IsCoprime (p : ℤ) 3 :=
    ((Nat.coprime_primes hp (by decide)).mpr he).isCoprime
  use b • y - a • z
  calc
    y = (a * p + b * 3) • y := by rw [g, one_smul]
    _ = _ := by
      rw [add_smul, mul_smul, (eq_neg_iff_add_eq_zero.mpr l)]
      module

variable [Module.Free ℤ M]

private lemma prime_case {p : ℕ} (hp : p.Prime) (ht : T ^ p = 1) :
    T = 1 := by
  refine LinearMap.ext fun x => ?_
  have dvd (k : ℕ) : ∃ y, T x - x = ((3 : ℤ)^k) • y := by
    induction k with
    | zero => exact ⟨_, by rw [pow_zero, one_smul]⟩
    | succ k ih =>
      obtain ⟨y,e⟩ := ih
      obtain ⟨w,rfl⟩ := boost T h x y _ (by positivity) e hp ht
      exact ⟨w, by rw [pow_succ, mul_smul, e]⟩
  let b := Module.Free.chooseBasis ℤ M
  refine sub_eq_zero.mp (b.ext_elem fun i => ?_)
  let f := b.coord i
  change f (T x - x) = f 0
  rw [map_zero]
  by_contra h
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (f (T x - x)).natAbs (show (1 : ℕ) < 3 by decide)
  obtain ⟨y,e⟩ := dvd k
  refine hk.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr h) ?_)
  rw [e,map_smul,smul_eq_mul,Int.natAbs_mul,Int.natAbs_pow]
  exact dvd_mul_right _ _

private lemma minkowski (ho : IsOfFinOrder T) : T = 1 := by
  by_cases e : orderOf T = 1
  · exact orderOf_eq_one_iff.mp e
  obtain ⟨p,hp,n,en⟩ := Nat.exists_prime_and_dvd e
  have nt : 0 < n := Nat.pos_of_mul_pos_left (en ▸ ho.orderOf_pos)
  have t : T ^ n = 1 := by
    refine prime_case _ (fun x => ?_) hp ?_
    · obtain ⟨y,f⟩ := h x
      obtain ⟨z,g⟩ := expansion T h x y 3 f n
      exact ⟨_,g⟩
    · rw [← pow_mul, mul_comm, ← en, pow_orderOf_eq_one]
  have hle := Nat.le_of_dvd nt (orderOf_dvd_of_pow_eq_one t)
  rw [en] at hle
  exact False.elim ((lt_mul_of_one_lt_left nt hp.one_lt).not_ge hle)

end Lattice

open Abelian BSD BSD.Common CategoryTheory

variable {K : Type} [Field K] [NumberField K]
local notation "Ω" => AlgebraicClosure K

variable (A B : GS K) [A.IsAV] [B.IsAV]

public lemma fixes_three (g : Galois K) (ha : Fixes3 A.spec g) (hb : Fixes3 B.spec g) :
    onHom A B g = 1 := by
  apply minkowski
  · intro f
    let t := f.gal g - f
    have h : ∃ y, (3 : ℕ) • y = t := by
      apply (GS.exists_divisor_ac (by norm_num) _ (RingHom.id Ω)).mpr
      intro x hx
      change A.pts Ω at x
      change (f.gal g).onBase x - f.onBase x = 0
      refine sub_eq_zero.mpr ?_
      calc
        _ = (f.gal g).onBase (g • x) :=
          congrArg _ (show g • x = x from ha x hx).symm
        _ = _ := by
          rw [GS.NatHom.gal_naturality]
          exact hb _ ((map_nsmul f.onBase 3 x).symm.trans
            ((congrArg f.onBase hx).trans (map_zero f.onBase)))
    obtain ⟨y,e⟩ := h
    exact ⟨y,e.symm.trans (natCast_zsmul y 3).symm⟩
  · let ρ := onHom A B
    have : Finite ((Galois K) ⧸ ρ.ker) :=
      ρ.ker.quotient_finite_of_isOpen (onHom_open A B)
    exact (QuotientGroup.lift _ ρ le_rfl).isOfFinOrder (isOfFinOrder_of_finite (g : _ ⧸ ρ.ker))

omit [NumberField K] in
private lemma mem_tors (g : Galois K) :
    g ∈ (A.torsGal 3).ρ.ker ↔ Fixes3 A.spec g := by
  change _ = (1 : Module.End ℤ (A.torsGal 3)) ↔ _
  constructor
  · intro h x hx
    exact congrArg Subtype.val (LinearMap.congr_fun h ⟨x,hx⟩)
  · intro h
    exact LinearMap.ext fun x => Subtype.ext (h _ x.property)

omit [NumberField K] in
open Filter in
private lemma open_ker (V : CRep ℤ (Galois K)) [Finite V] [DiscreteTopology V] :
    IsOpen (V.ρ.ker : Set (Galois K)) := by
  apply V.ρ.ker.isOpen_of_mem_nhds (g := 1)
  have t (x : V) : ∀ᶠ g in nhds 1, V.ρ g x = x := by
    have c : Continuous (fun g => V.ρ g x) :=
      V.cont.comp (continuous_id.prodMk continuous_const)
    simpa using (c.tendsto 1).eventually (show ∀ᶠ y in nhds (V.ρ 1 x), y = V.ρ 1 x by simp [nhds_discrete])
  filter_upwards [eventually_all.mpr t] with g hg
  exact LinearMap.ext hg

private lemma tors_open : IsOpen ((A.torsGal 3).ρ.ker : Set (Galois K)) :=
  @open_ker _ _ _ (inferInstanceAs (Finite (ntors A.galPts 3)))
    (inferInstanceAs (DiscreteTopology (ntors A.galPts 3)))

public lemma quotient_three :
    ∃ (D : Type) (_ : Group D) (_ : Fintype D) (π : Galois K →* D),
    Function.Surjective π ∧ IsOpen (π.ker : Set (Galois K)) ∧
    ∀ g, π g = 1 ↔ Fixes3 A.spec g ∧ Fixes3 B.spec g := by
  let H := (A.torsGal 3).ρ.ker ⊓ (B.torsGal 3).ρ.ker
  have h : IsOpen (H : Set (Galois K)) := (tors_open A).inter (tors_open B)
  have := H.quotient_finite_of_isOpen h
  refine ⟨_, inferInstance, Fintype.ofFinite _, QuotientGroup.mk' H,
    QuotientGroup.mk'_surjective H, ?_, fun g => ?_⟩
  · rwa [QuotientGroup.ker_mk']
  · change g ∈ (QuotientGroup.mk' H).ker ↔ _
    rw [QuotientGroup.ker_mk', ← mem_tors A g, ← mem_tors B g]
    rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment
