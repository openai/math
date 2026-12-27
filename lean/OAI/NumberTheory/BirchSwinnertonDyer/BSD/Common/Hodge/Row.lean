module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Spec
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DRFil
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DTensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BDR.FixedMod
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BDR.DRConstant

/-!
# Logarithmic rows

If the Tate module representation is de Rham, filtered comparison and
Tate's invariants let us lift the Lie coordinate on division to an
order-raising functional on periods filled in to all orders.
It induces a linear functional on the de Rham tangent. We'll later
identify it by varying the formal division tower.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Module

namespace BSD.Common
namespace Hodge

variable {p : Nat.Primes}

namespace MatchesJet

variable {n : ℕ} {x : BDR p} {y : Jet p n}

lemma plus (h : MatchesJet x y) : x ∈ BDR.plus p :=
  ⟨_, h.choose_spec.1⟩

lemma residue [NeZero n] (h : MatchesJet x y) :
    BDR.residue x = Jet.θ y := by
  obtain ⟨z,rfl,rfl⟩ := h
  rw [BDR.residue_plus, Jet.θ_algebraMap]

lemma zero_iff : MatchesJet x (0 : Jet p n) ↔ x ∈ BDR.fil p n := by
  constructor
  · rintro ⟨z,rfl,e⟩
    rwa [BDR.mem_fil_nat, ← Jet.eq_zero]
  · intro hx
    obtain ⟨z,rfl⟩ := (BDR.mem_fil_zero _).mp (BDR.fil_anti p (by simp) hx)
    refine ⟨z,rfl,?_⟩
    rwa [Jet.eq_zero, ← BDR.mem_fil_nat]

end MatchesJet

variable {K : Base p} {V : CRep ℚ_[p] (GalAbs K)}

attribute [local instance] D.drFinite

/-- A functional on periods raising the filtration. -/
structure LogRow (K : Base p) (V : CRep ℚ_[p] (GalAbs K)) where
  per : Periods p V →ₗ[BDR p] BDR p
  gal (g x) : per (Periods.gal K V g x) = K.iota g • per x
  fil {i x} : x ∈ Periods.fil p V i → per x ∈ BDR.fil p (i+1)

namespace LogRow

variable (q : LogRow K V)

private lemma exists_tan :
    ∃ f : Tangent K V →ₗ[K] K, ∀ d : DR K V,
      q.per d.val = algebraMap _ _ (f (Tangent.mk K V d)) := by
  let f : DR K V →ₗ[K] K := {
    toFun x := K.constant (q.per x.val)
    map_add' x y := by rw [D.val_add,map_add,map_add]
    map_smul' c x := by rw [D.val_smul, LinearMap.map_smul_of_tower, map_smul]; rfl
  }
  have hf : DR.fil K V 0 ≤ LinearMap.ker f := by
    intro x hx
    exact K.constant_eq_zero (q.fil ((DR.mem_fil ..).mp hx))
  refine ⟨Tangent.lift K f hf, fun d => ?_⟩
  obtain ⟨a,ha⟩ := BDR.fixed K (x := q.per d.val) (by
    intro g
    rw [← q.gal, d.property.1])
  rw [Tangent.lift_mk]
  change _ = algebraMap _ _ (K.constant (q.per d.val))
  rw [← ha, Embedded.constant_algebraMap]

def tan : Tangent K V →ₗ[K] K := q.exists_tan.choose

lemma per_d (d : DR K V) :
    q.per d.val = algebraMap _ _ (q.tan (Tangent.mk K V d)) :=
  q.exists_tan.choose_spec d

lemma reads_iff {b t} (hr : ReadsLog K V b t) (a : K) :
    q.per b + algebraMap _ _ a ∈ BDR.fil p 1 ↔ q.tan t = a := by
  obtain ⟨d,rfl,hd⟩ := hr
  have hq := q.fil hd
  rw [map_add,q.per_d] at hq
  refine ⟨fun hh => ?_, fun e => e ▸ hq⟩
  have hz := (BDR.fil p 1).sub_mem hq hh
  rw [add_sub_add_left_eq_sub, ← map_sub, Embedded.algebraMap_mem_fil_iff] at hz
  exact sub_eq_zero.mp (hz.resolve_left (by decide))

lemma fil_pure (v : V) : q.per (Periods.pure p V v) ∈ BDR.fil p 1 :=
  q.fil (Periods.pure_mem_fil p v)

end LogRow

private lemma jet_filler [Module.Finite ℚ_[p] V] {n : ℕ} (q : V →ₗ[ℚ_[p]] Jet p n) :
    ∃ f : Periods p V →ₗ[BDR p] BDR p, ∀ v, MatchesJet (f (Periods.pure p V v)) (q v) := by
  obtain ⟨a,ha⟩ := Module.projective_lifting_property
    (IsScalarTower.toAlgHom ℚ_[p] (BDRPlus p) (Jet p n)).toLinearMap q (Jet.surjective p n)
  refine ⟨Periods.extend ((IsScalarTower.toAlgHom _ _ _).toLinearMap.comp a), fun v => ?_⟩
  rw [Periods.extend_pure]
  exact ⟨a v, rfl, LinearMap.congr_fun ha v⟩

private lemma jet_discrepancy [Module.Finite ℚ_[p] V] {n : ℕ} (q : V →ₗ[ℚ_[p]] Jet p n)
    (g : GalAbs K) (hq : ∀ v, q (V.ρ g v) = K.iota g • q v)
    {f : Periods p V →ₗ[BDR p] BDR p} (hf : ∀ v, MatchesJet (f (Periods.pure p V v)) (q v))
    {i x} (hx : x ∈ Periods.fil p V i) :
    K.iota g • f x - f (Periods.gal K V g x) ∈ BDR.fil p (i+n) := by
  refine Periods.fil_induction x hx ?_ ?_
  · intro a b ha hb
    rw [map_add, smul_add, map_add, map_add, add_sub_add_comm]
    exact Submodule.add_mem _ ha hb
  · intro c v hc
    rw [map_smul, smul_eq_mul, smul_mul', Periods.gal_smul, Periods.gal_pure, map_smul,
      smul_eq_mul, ← mul_sub]
    apply BDR.mul_mem_fil (BDR.stable_fil _ hc)
    apply MatchesJet.zero_iff.mp
    simpa only [hq, sub_self] using ((hf v).galois (K.iota g)).sub (hf (V.ρ g v))

lemma IsDR.lift_jet (h : IsDR K V) {n : ℕ} (q : V →ₗ[ℚ_[p]] Jet p n)
    (hq : ∀ g v, q (V.ρ g v) = K.iota g • q v) :
    ∃ f : Periods p V →ₗ[BDR p] BDR p, (∀ v, MatchesJet (f (Periods.pure p V v)) (q v)) ∧
      ∀ g x, f (Periods.gal K V g x) = K.iota g • f x := by
  have := h.finite
  obtain ⟨b,w,hb⟩ := DR.adapted_exists (K := K) (V := V) (Fintype.card_fin _).symm
  let m := h.comparison b
  have hm (j) : m j = (b j).val := h.comparison_apply b j
  have hmg (j) (g) : Periods.gal K V g (m j) = m j := by
    rw [hm]
    exact (b j).property.1 g
  obtain ⟨f,hf⟩ := jet_filler q
  have hh (j) (g) : K.iota g • f (m j) - f (m j) ∈ BDR.fil p (-w j+n) := by
    have hj : m j ∈ Periods.fil p V (-w j) := by
      rw [hm]
      exact (DR.mem_fil ..).mp (hb.mem j)
    simpa only [hmg] using jet_discrepancy q g (hq g) hf hj
  choose c hc using fun j => BDR.fixed_mod_fil K (hh j)
  let F := m.constr (BDR p) (fun j => algebraMap _ (BDR p) (c j))
  have hF (j) : F (m j) = algebraMap _ _ (c j) := Basis.constr_basis ..
  refine ⟨F, fun v => ?_, fun g x => ?_⟩
  · have h0 : f (Periods.pure p V v) - F (Periods.pure p V v) ∈ BDR.fil p n := by
      rw [← m.sum_repr (Periods.pure p V v), map_sum, map_sum, ← Finset.sum_sub_distrib]
      refine Submodule.sum_mem _ (fun j _ => ?_)
      rw [map_smul,map_smul,hF,← smul_sub,smul_eq_mul]
      simpa using BDR.mul_mem_fil (hb.comparison_pure h v j) (hc j)
    simpa using (hf v).sub (MatchesJet.zero_iff.mpr h0)
  · rw [← m.sum_repr x,map_sum,map_sum,map_sum,Finset.smul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Periods.gal_smul,hmg,map_smul,map_smul,hF,smul_eq_mul,smul_eq_mul,smul_mul',
      K.smul_algebraMap]

lemma IsDR.exists_row (h : IsDR K V) {n : ℕ} [NeZero n] (q : V →ₗ[ℚ_[p]] Jet p n)
    (hq : ∀ g v, q (V.ρ g v) = K.iota g • q v) (h0 : ∀ v, Jet.θ (q v) = 0) :
    ∃ f : LogRow K V, ∀ v, MatchesJet (f.per (Periods.pure p V v)) (q v) := by
  have := h.finite
  obtain ⟨f,hf,hg⟩ := h.lift_jet q hq
  refine ⟨⟨f,hg,?_⟩,hf⟩
  intro i x hx
  refine Periods.fil_induction x hx ?_ ?_
  · intro a b ha hb
    rw [map_add]
    exact Submodule.add_mem _ ha hb
  · intro c v hc
    rw [map_smul, smul_eq_mul]
    exact BDR.mul_mem_fil hc ((BDR.residue_eq_zero_iff (hf v).plus).mp
      ((hf v).residue.trans (h0 v)))

end Hodge

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
