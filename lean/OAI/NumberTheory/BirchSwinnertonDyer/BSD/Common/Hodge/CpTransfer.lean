module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BKTwist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DPotential

/-!
# Base reduction for continuous cocycles in Cp
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

public noncomputable section
namespace BSD.Common.Hodge

variable {p : Nat.Primes}

/-- The Cp calculation for the base field. -/
@[expose] def CpBaseTheorem (p : Nat.Primes) :=
  ∀ (i : ℤ) (c : Gp p → Cp p), Continuous c →
  (∀ g h, c (g*h) = c g + tateChar ℚ_[p] p ℚ_[p] i g • (g • c h)) →
  ∃! a : ℚ_[p], (i ≠ 0 → a = 0) ∧ ∃ b : Cp p, ∀ g,
    c g = logChi (base p) g • algebraMap _ _ a +
      (tateChar ℚ_[p] p ℚ_[p] i g • (g • b) - b)

variable (K : Base p)

lemma tateChar_iota (i : ℤ) (g : GalAbs K) :
    tateChar ℚ_[p] p ℚ_[p] i (K.iota g) = tateChar K p ℚ_[p] i g := by
  rw [tateChar_apply, tateChar_apply, K.cyc_iota]

lemma logChi_iota (g : GalAbs K) :
    logChi (base p) (K.iota g) = logChi K g :=
  congrArg (ulog p) (tateChar_iota K 1 g)


end BSD.Common.Hodge

end

noncomputable section
namespace BSD.Common.Hodge.CpTransfer

variable {p : Nat.Primes} (K : Base p)

private abbrev H : Subgroup (Gp p) := K.iota.toMonoidHom.range
private abbrev Q := Gp p ⧸ H K
private lemma hopen : IsOpen (H K : Set (Gp p)) := K.openEmbedding_iota.isOpen_range
private local instance : Fintype (Q K) :=
  have := (H K).quotient_finite_of_isOpen (hopen K)
  Fintype.ofFinite (Q K)

open Classical in
private def s (q : Q K) : Gp p :=
  if q = ((1 : Gp p) : Q K) then 1 else q.out

private lemma s_one : s K ↑(1 : Gp p) = 1 := by simp [s]

private lemma coe_s (q : Q K) : ((s K q) : Q K) = q := by
  unfold s
  split
  · exact Eq.symm ‹_›
  · exact Quotient.out_eq _

private lemma correction_exists (g : Gp p) (q : Q K) :
    ∃ h, K.iota h = (s K (g • q))⁻¹ * (g * s K q) := by
  change (s K (g • q))⁻¹ * (g * s K q) ∈ H K
  apply QuotientGroup.eq.mp
  rw [coe_s]
  change g • q = g • (s K q : Q K)
  rw [coe_s]

private def d (g : Gp p) (q : Q K) : GalAbs K := (correction_exists K g q).choose
private lemma d_eq (g : Gp p) (q : Q K) :
    K.iota (d K g q) = (s K (g • q))⁻¹ * (g * s K q) :=
  (correction_exists K g q).choose_spec

private lemma d_mul (g j : Gp p) (q : Q K) :
    d K (g*j) q = d K g (j • q) * d K j q := by
  apply K.openEmbedding_iota.injective
  rw [map_mul, d_eq, d_eq, d_eq, mul_smul]
  group

private lemma s_cont : Continuous (s K) := by
  have : DiscreteTopology (Q K) := QuotientGroup.discreteTopology (hopen K)
  exact continuous_of_discreteTopology

private lemma d_cont (q : Q K) : Continuous (fun g => d K g q) := by
  rw [K.openEmbedding_iota.isEmbedding.continuous_iff, Function.comp_def]
  simp_rw [d_eq]
  have := s_cont K
  fun_prop

private lemma corner (g : GalAbs K) :
    K.iota g • (↑(1 : Gp p) : Q K) = (↑(1 : Gp p) : Q K) := by
  symm
  change _ = (↑(K.iota g * 1) : Q K)
  apply QuotientGroup.eq.mpr
  exact ⟨g, by group; rfl⟩

private lemma d_corner (g : GalAbs K) :
    d K (K.iota g) (↑(1 : Gp p) : Q K) = g := by
  apply K.openEmbedding_iota.injective
  rw [d_eq, corner, s_one]
  group

private lemma fixed (g : GalAbs K) (x : K) :
    K.iota g • algebraMap K (Cp p) x = algebraMap _ _ x := by
  rw [IsScalarTower.algebraMap_apply _ (PadicAlgCl p), Cp.smul_algebraMap]
  congr 1
  rw [← K.clos.commutes x, K.iota_apply, AlgEquiv.commutes]

private def act (i : ℤ) (g : Gp p) : Cp p →+ Cp p where
  toFun x := tateChar ℚ_[p] p ℚ_[p] i g • (g • x)
  map_zero' := by simp
  map_add' x y := by rw [smul_add, smul_add]

variable (i : ℤ)

private lemma act_mul (g j : Gp p) (x) :
    act i (g*j) x = act i g (act i j x) := by
  simp only [act, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [map_mul, mul_smul, mul_smul, ← smul_comm g]

private lemma act_scalar (g : Gp p) (a x) :
    act i g (a * x) = (g • a) * act i g x := by
  simp only [act, AddMonoidHom.coe_mk, ZeroHom.coe_mk, smul_mul', mul_smul_comm]

private lemma act_one (x : Cp p) : act i (1 : Gp p) x = x := by simp [act]

private lemma act_down (g : GalAbs K) (x) :
    act i (K.iota g) x = tateChar K p ℚ_[p] i g • K.iota g • x := by
  simp only [act, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [tateChar_iota]

variable (c : GalAbs K → Cp p)

private def cor (g : Gp p) : Cp p :=
  ∑ q : Q K, act i (s K (g • q)) (c (d K g q))

private lemma cor_cont (hc : Continuous c) : Continuous (cor K i c) := by
  have := s_cont K
  have := d_cont K
  unfold cor
  simp only [act, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  fun_prop

private lemma cor_mul (cm : ∀ h j, c (h*j) = c h + act i (K.iota h) (c j)) (g j : Gp p) :
    cor K i c (g*j) = cor K i c g + act i g (cor K i c j) := by
  unfold cor
  conv_rhs =>
    lhs
    rw [← Equiv.sum_comp (MulAction.toPerm j)]
  rw [map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [mul_smul, d_mul, cm, map_add, ← act_mul, ← act_mul, d_eq, mul_inv_cancel_left]
  rfl

open Module

private lemma delta {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℚ_[p] K) (q : Q K) [Decidable (q = (↑(1 : Gp p) : Q K))] :
    ∑ j, algebraMap _ (Cp p) (b.traceDual j) *
      (s K q • algebraMap _ _ (b j)) = if q = (↑(1 : Gp p) : Q K) then 1 else 0 := by
  classical
  let f := IsScalarTower.toAlgHom ℚ_[p] K (PadicAlgCl p)
  have e : (s K q).toAlgHom.comp f = f ↔ q = (↑(1 : Gp p) : Q K) := by
    constructor
    · intro h
      symm
      rw [← coe_s K q, QuotientGroup.eq, inv_one, one_mul]
      change _ ∈ K.iota.toMonoidHom.range
      rw [K.iota_range, IntermediateField.mem_fixingSubgroup_iff]
      rintro _ ⟨x,rfl⟩
      exact DFunLike.congr_fun h x
    · rintro rfl
      rw [s_one]; rfl
  simp_rw [IsScalarTower.algebraMap_apply K (PadicAlgCl p) (Cp p), Cp.smul_algebraMap,
    ← map_mul, ← map_sum]
  exact (congrArg (algebraMap _ (Cp p))
    (separability_delta b f ((s K q).toAlgHom.comp f))).trans (by simp [e])

private def scale (x : K) (g : GalAbs K) := algebraMap _ _ x * c g

private lemma rebuild {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℚ_[p] K) (g : GalAbs K) :
    ∑ j, algebraMap _ _ (b.traceDual j) *
      cor K i (scale K c (b j)) (K.iota g) = c g := by
  classical
  simp only [cor, scale, act_scalar, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, delta]
  let q : Q K := (↑(1 : Gp p) : Q K)
  rw [Finset.sum_eq_single_of_mem q (Finset.mem_univ q)]
  · unfold q
    rw [corner, d_corner, s_one, _root_.ite_eq_left rfl, one_mul, act_one]
  · intro t _ h
    rw [_root_.ite_eq_right, zero_mul]
    rw [← corner K g]
    exact fun e => h (MulAction.injective _ e)

private def Read (a : K) :=
  (i ≠ 0 → a = 0) ∧ ∃ b : Cp p, ∀ g,
    c g = logChi K g • algebraMap _ _ a + (act i (K.iota g) b - b)

private lemma surj (hbase : CpBaseTheorem p)
    (hc : Continuous c) (hm : ∀ g h, c (g*h) = c g + act i (K.iota g) (c h)) :
    ∃ a : K, Read K i c a := by
  let b := finBasis ℚ_[p] K
  have mx x g h : scale K c x (g*h) = scale K c x g + act i (K.iota g) (scale K c x h) := by
    unfold scale
    rw [hm, mul_add, act_scalar, fixed]
  have hu j := (hbase i (cor K i (scale K c (b j)))
    (cor_cont K i _ (continuous_const.mul hc)) (cor_mul K i _ (mx _))).exists
  choose a ha using hu
  choose x hx using fun j => (ha j).2
  refine ⟨∑ j, b.traceDual j * algebraMap _ _ (a j), fun hi =>
    Finset.sum_eq_zero fun j _ => by rw [(ha j).1 hi, map_zero, mul_zero],
    ∑ j, algebraMap _ _ (b.traceDual j) * x j, fun g => ?_⟩
  rw [← rebuild K i c b g, map_sum, map_sum, Finset.smul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, ← IsScalarTower.algebraMap_apply, act_scalar, fixed, hx, logChi_iota,
    mul_add, mul_smul_comm, mul_sub]
  rfl

private def shift (g : Gp p) (x : Cp p) :=
  logChi (base p) g • (1 : Cp p) + g • x

private lemma shift_mul (g h : Gp p) (x : Cp p) :
    shift (g*h) x = shift g (shift h x) := by
  unfold shift
  rw [logChi_mul, add_smul, smul_add, mul_smul, smul_comm g (logChi (base p) h), smul_one, add_assoc]

private lemma shift_free (hbase : CpBaseTheorem p) (x : Cp p)
    (h : ∀ g, shift (K.iota g) x = x) : False := by
  let f q := shift (s K q) x
  have eq g q : shift g (f q) = f (g • q) := by
    unfold f
    have e : s K (g • q) * K.iota (d K g q) = g * s K q := by
      rw [d_eq, mul_inv_cancel_left]
    rw [← shift_mul, ← e, shift_mul, h]
  have hn : (Fintype.card (Q K) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply hn
  refine (hbase 0 (fun _ => 0) continuous_const (by simp)).unique
    ⟨by simp, ∑ q, f q, fun g => ?_⟩ ⟨by simp, 0, by simp⟩
  have hs := Equiv.sum_comp (MulAction.toPerm g) f
  simp only [MulAction.toPerm_apply, ← eq, shift, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ] at hs
  rw [map_natCast, tateChar_zero, one_smul, ← add_sub_assoc, Finset.smul_sum]
  rw [← nsmul_one, smul_comm (logChi (base p) g) (Fintype.card (Q K)), hs, sub_self]

private lemma unique (hbase : CpBaseTheorem p) {a b : K}
    (ha : Read K i c a) (hb : Read K i c b) : a = b := by
  obtain hi|rfl := ne_or_eq i 0
  · rw [ha.1 hi, hb.1 hi]
  obtain ⟨x,hx⟩ := ha.2
  obtain ⟨y,hy⟩ := hb.2
  by_contra h
  apply shift_free K hbase (algebraMap _ _ (a-b)⁻¹ * (x-y))
  intro g
  apply mul_left_cancel₀ (show algebraMap K (Cp p) (a-b) ≠ 0 by
    exact (map_ne_zero _).mpr (sub_ne_zero.mpr h))
  rw [shift, logChi_iota, smul_mul', fixed, map_inv₀, mul_add]
  have hu : algebraMap K (Cp p) (a-b) ≠ 0 := (map_ne_zero _).mpr (sub_ne_zero.mpr h)
  rw [mul_inv_cancel_left₀ hu, mul_inv_cancel_left₀ hu, mul_smul_comm, mul_one]
  have e := (hx g).symm.trans (hy g)
  rw [act_down, act_down, tateChar_zero, one_smul, one_smul] at e
  rw [map_sub, smul_sub, smul_sub]
  exact sub_eq_zero.mp (by convert sub_eq_zero.mpr e using 1; abel)

public theorem of_base (hbase : CpBaseTheorem p) : CpLogTheorem p := by
  intro L j z hc hm
  obtain ⟨a,ha⟩ := surj L j z hbase hc (fun g h => by rw [hm, act_down])
  unfold Read at *
  simp_rw [← act_down]
  exact ⟨a,ha,fun _ hb => unique L j z hbase hb ha⟩

end BSD.Common.Hodge.CpTransfer

end
end OAI.NumberTheory.BirchSwinnertonDyer
