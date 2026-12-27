module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Mute.Mute
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ballast
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Knot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.NOSGlobal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Special

/-!
# Rank-zero magnitude formula

Apply the strict contraction with local generator and volume formula.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV
open P4 _root_.CategoryTheory CategoryTheory
open Function
namespace Mute

open Module hiding Finite Injective
open CRep ZWeight
open scoped _root_.Matrix

variable (A : AV ℚ) (p : Nat.Primes) {ι : Type}

local notation "R" => ℤ_[p]
local notation "K" => ℚ_[p]
local notation "toK" => algebraMap ℤ_[p] ℚ_[p]
open Filter

private lemma via_kernel {G : Type} [Group G] [TopologicalSpace G]
    {R' : Type} [CommRing R'] {M N : CRep R' G} (e : M ≅ N) : M.ρ.ker ≤ N.ρ.ker := by
  intro g h
  rw [MonoidHom.mem_ker] at h ⊢
  ext x
  obtain ⟨x, rfl⟩ := (Hom.bijective e.hom).surjective x
  rw [← e.hom.comm, h]
  rfl

variable {A p} {S : Finset Nat.Primes}

lemma off (hp : p ∈ S) : A.cof.Small S p ↔ ∀ q ∉ S, A.GoodAt (ratPlace q) := by
  have ne (q) (hq : q ∉ S) : p ≠ q := fun e => hq (e ▸ hp)
  constructor
  · intro s q hq
    rw [A.goodAt_iff_inertia _ p (ne q hq)]
    refine le_trans ?_ (via_kernel (A.vpCofIso p))
    rintro _ ⟨g, hg, rfl⟩
    exact s.unramQ hq hg
  · exact fun h q hq => (A.unram_ρT q (h q.p hq) p (ne q.p hq)).trans
      (via_kernel (A.tpCofIso p).symm)

variable {y : Basis ι ℤ A.cof.plus}

namespace Bow
variable (t : Bow A p)

variable [Fintype ι]
variable {z : ι → (W A p).Z1}

omit [Fintype ι] in
lemma tuple (b : Basis ι ℚ A.Lie) (z : ι → (W A p).Z1) :
    Sum.elim (A.cof.bub p ∘ tang A p b) (A.cof.ell p ∘ fun i => (z i : _ → _)) =
      joint b z :=
  funext (by
    rintro (i | i)
    · rw [Sum.elim_inl, comp_apply, tang, Basis.map_apply]
      rfl
    · exact A.cof.ell_apply p (z i))

variable [DecidableEq ι]

lemma criterion (a : Anchored A p y) (b : Basis ι ℚ A.Lie) (hz : ∀ i, z i qbarConj = 0) :
    (A.grid p t.o b z).det ≠ 0 ↔ LinearIndependent K (A.keys p y z) := by
  have r := Coeff.based_page (a.flow.fixed p) (tang A p b)
  have h := t.rigid.joint a.based r (z := fun i => z i) (fun i => ⟨(z i).prop, hz i⟩)
  rw [tuple] at h
  exact (t.tune b z).1.trans h.symm


lemma depth (a : Anchored A p y)
    (h : A.cof.Small (insert p S) p)
    (b : Basis ι ℚ A.Lie) (hz : ∀ i, z i qbarConj = 0)
    (hn : (A.grid p t.o b z).det ≠ 0) :
    A.cof.Mag (insert p S) p (A.keys p y z) +
      A.cof.thawIx S p (plus A p y) (tang A p b) =
      (A.grid p t.o b z).det.valuation -
        (if p ∈ S then 0 else (A.cof.crys p).valuation) := by
  have li := (t.tune b z).1.mp hn
  have c : Based p (inc A p) (joint b z) := by
    refine ⟨fgL .., ?_, li, fun i => ?_⟩
    · rw [← (invert_inc A p).finrank]
      rw [show finrank K (H A p) = _ from t.rigid.local_rank p, _root_.ite_eq_left rfl, card_cof,
        ← rankT A p, finrank_eq_nat_card_basis (A.lieBasisOver K b), Nat.card_sum, two_mul]
    · exact (invert_inc A p).span.ge True.intro
  have fee : A.cof.toll p (joint b z) = (A.grid p t.o b z).det.valuation := by
    change weight p (inc A p) _ - width A p p = _
    rw [(t.tune b z).2 li]
    abel
  have zero : ∑ q ∈ S.erase p, A.cof.feeAway p q = 0 := by
    refine Finset.sum_eq_zero (fun q hq => ?_)
    change (alog p (L A p q) : ℤ) - width A p q = _
    rw [t.length_away (Finset.mem_erase.mp hq).1, sub_self]
  have h' := t.rigid.contraction h a.flow a.frost a.based (tang A p b)
    (z := fun i => z i) (fun i => ⟨(z i).prop, hz i⟩)
  rw [tuple, fee, zero, add_zero] at h'
  exact h' c

end Bow

private def corr (A : AV ℚ) (S : Finset Nat.Primes) (p : Nat.Primes) : ℚ :=
  if p ∈ S then 1 else A.countFactor p

private lemma correction (g : ∀ q ∉ S, A.GoodAt (ratPlace q)) :
    corr A S p ≠ 0 ∧
    A.euler.DS (insert p S : Finset Nat.Primes) 0 = A.euler.DS S 0 * corr A S p ∧
    padicValRat p (corr A S p) = if p ∈ S then 0 else (A.cof.crys p).valuation := by
  unfold corr
  split_ifs with hp
  · simp [Finset.insert_eq_of_mem hp]
  refine ⟨(A.countFactor_pos p).ne', ?_, ?_⟩
  · rw [A.countFactor_eq, (g _ hp).tamagawa_eq_one, Nat.cast_one, one_mul,
      mul_comm]
    exact Finset.prod_insert (f := fun v : Nat.Primes => A.euler.D v 0) hp
  · rw [A.crys_good (g _ hp), Padic.valuation_ratCast]

variable [Finite A.Sha]

namespace Bow
variable (t : Bow A p)

section
variable [Fintype ι] [DecidableEq ι]
variable {z : ι → (W A p).Z1}

lemma formula {b : Basis ι ℚ A.Lie}
    (hn : (A.grid p t.o b z).det ≠ 0) (y : Basis ι ℤ A.cof.plus) (hz : ∀ i, z i qbarConj = 0)
    (hb : A.IsNeronBasis b) (s : A.cof.Small (insert p S) p)
    (gp : p ∉ S → A.GoodAt (ratPlace p)) :
    ∃ m e : ℚ, A.B * A.euler.DS S 0 = (A.pitch b y).det * m ∧
      A.euler.DS S 0 = e * A.euler.DS (insert p S : Finset Nat.Primes) 0 ∧
      ((e : K) * (A.grid p t.o b z).det).valuation =
        A.cof.Mag (insert p S) p (A.keys p y z) + padicValRat p m := by
  have g (q) (hq : q ∉ S) : A.GoodAt (ratPlace q) := by
    obtain rfl | ne := eq_or_ne q p
    · exact gp hq
    exact (off (Finset.mem_insert_self p S)).mp s q (by simp [ne, hq])
  obtain ⟨a, α, _, vol, val⟩ := volume g hb y (t.rank hn)
  obtain ⟨cn, ds, cv⟩ := correction (p := p) g
  refine ⟨α, (corr A S p)⁻¹, vol.symm, ?_, ?_⟩
  · have ne : (corr A S p : ℂ) ≠ 0 := by exact_mod_cast cn
    rw [Rat.cast_inv, ds]
    field_simp
  · have ne : (corr A S p : K) ≠ 0 := by exact_mod_cast cn
    rw [Rat.cast_inv, Padic.valuation_mul (inv_ne_zero ne) hn,
      Padic.valuation_inv, Padic.valuation_ratCast, cv, val, add_comm (-_),
      ← sub_eq_add_neg]
    exact (t.depth (a p) s b hz hn).symm

lemma anchored (rk : A.rank = 0) (b : Basis ι ℚ A.Lie) (y : Basis ι ℤ A.cof.plus) :
    Anchored A p y :=
  (volume A.eventually_off_good.exists.choose_spec (A.exists_neron_basis b).choose_spec y rk).1 p

end

include t in
lemma sound (rk : A.rank = 0) :
    A.cof.Full p := by
  have a := anchored (p := p) rk A.basisAb (A.realBasisAb.map A.realPlus)
  obtain ⟨S, hs, g⟩ :=
    ((eventually_ge_atTop ({p} : Finset Nat.Primes)).and A.eventually_off_good).exists
  exact t.rigid.full a.flow a.frost
    ((off (hs (Finset.mem_singleton_self p))).mpr g)

end Bow
end Mute

namespace Mute
variable {A : AV ℚ} {p : Nat.Primes}

lemma Bow.reaches (t : Bow A p) : A.Reaches p t.o where
  rigid := t.rigid
  rank _ _ hn := t.rank hn
  full rk := t.sound rk
  det rk _ _ _ b _ y hz := t.criterion (anchored rk b y) b hz
  formula _ _ hn y hz hb _ hs gp := t.formula hn y hz hb hs gp

end Mute
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV
