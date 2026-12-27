module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope.Dome
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldFactor
import OAI.NumberTheory.BirchSwinnertonDyer.Representation.Character
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RamificationAbsolute

/-!
# Recovering conductor from calibration on permutation characters

For a rational linear functional on inertia traces, agreeing with
discriminant exponents on permutation characters, evaluating it on
a rational-valued character (open kernel on inertia) recovers the
Artin conductor.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common Common.Hodge
open Module Filter Topology
variable {p : Nat.Primes}


open Herbrand _root_.Representation Representation MeasureTheory

variable {k V : Type*} [Field k] [CharZero k] [AddCommGroup V] [Module k V]
variable [FiniteDimensional k V] (ρ : Representation k (Gp p) V)

/-- Codimension of invariants by the upper ramification group. -/
def notch (r : ℝ) : ℝ :=
  finrank k V - (finrank k (ρ.pull (localUpper ℚ_[p] r).subtype).invariants : ℝ)

/-- Artin conductor (when integral converges). -/
def tax : ℝ := ∫ r in Set.Ioi (-1), notch ρ r

/-- Calibration data sufficient for evaluating on rational-valued characters. -/
def Calibrated (L : (localInertia ℚ_[p] → ℚ) →ₗ[ℚ] ℝ) : Prop :=
  ∀ K : Base p, L (fun g => permCount K.iota.toMonoidHom.range g) = K.discVal

namespace Dome

variable (M : Dome p) {L : (localInertia ℚ_[p] → ℚ) →ₗ[ℚ] ℝ}

/-- Agreement on class functions invariant on generators of cyclic subgroups. -/
theorem agrees (hL : Calibrated L)
    (f : M.G → ℚ) (hc : ∀ g x, f (x⁻¹ * g * x) = f g)
    (hp : Function.FactorsThrough f Subgroup.zpowers) :
    M.cost f = L (fun g => f (M.q g)) := by
  let := Fintype.ofFinite (CyclicSub M.G)
  obtain ⟨b,hb⟩ := artin_triangular f hc hp
  let P (H : CyclicSub M.G) : M.G → ℚ := fun g => permCount H.1 g
  let J : (M.G → ℚ) →ₗ[ℚ] ℝ :=
    L.comp (show (M.G → ℚ) →ₗ[ℚ] _ from
      { toFun := fun t g => t (M.q g), map_add' := by intros; rfl, map_smul' := by intros; rfl })
  have hP (H) : M.cost (P H) = J (P H) := by
    obtain ⟨K,hK⟩ := M.exists_base H.val
    rw [cost_perm M K H.val hK, ← hL K, ← hK]
    simp_rw [perm_comap M.q M.surj]
    rfl
  have he : Nat.card M.G • f = ∑ H, b H • P H := by
    funext g
    rw [Pi.smul_apply, hb, Finset.sum_apply]
    exact Finset.sum_congr rfl (fun H _ => by rw [nsmul_eq_mul, mul_comm]; rfl)
  change M.cost f = J f
  have hz : Nat.card M.G • M.cost f = Nat.card M.G • J f := by
    rw [← map_nsmul, ← map_nsmul, he]
    simp_rw [map_sum, map_smul, hP]
  rw [nsmul_eq_mul, nsmul_eq_mul] at hz
  exact mul_left_cancel₀ (by exact_mod_cast (Nat.card_pos (α := M.G)).ne') hz


private theorem char_generator {G : Type*} [Group G] [Finite G]
    (α : Representation k G V)
    {x y : G} {r : ℚ} (he : Subgroup.zpowers x = Subgroup.zpowers y)
    (hx : α.character x = r) : α.character y = r := by
  let k' := AlgebraicClosure k
  let β := trivial k' G (Fin 0 → k')
  have hb (g : G) : β.character g = 0 := by
    rw [show β.character g = β.character 1 from rfl, char_one]
    simp
  have h : (α.baseChange k').character y - β.character y = r :=
    character_sub_rat_of_zpowers _ _ he (by rw [hb, sub_zero, character_baseChange, hx, map_ratCast])
  rw [hb, sub_zero, character_baseChange] at h
  exact (algebraMap k k').injective (h.trans (map_ratCast _ _).symm)

abbrev qI : localInertia ℚ_[p] →* M.I :=
  (M.q.comp (localInertia ℚ_[p]).subtype).codRestrict _ (fun g => M.q_mem g.property)

theorem surjI : Function.Surjective M.qI := by
  intro g
  obtain ⟨x,hx,h⟩ := (show g.val ∈ (localInertia ℚ_[p]).map M.q by rw [M.mapI]; exact g.property)
  exact ⟨⟨x,hx⟩,Subtype.ext h⟩

omit [CharZero k] [FiniteDimensional k V] in
private theorem exists_artin
    (h : ∀ᶠ g : localInertia ℚ_[p] in 𝓝 1, ρ g = 1) :
    ∃ (N : Dome p) (α : Representation k N.I V), ∀ g, ρ g.val = α (N.qI g) := by
  obtain ⟨s,hs,hs'⟩ := mem_comap.mp
    (show {g : localInertia ℚ_[p] | ρ g = 1} ∈ comap Subtype.val (𝓝 1)
      by rw [nhds_induced Subtype.val (1 : localInertia ℚ_[p])] at h; exact h)
  obtain ⟨N,hN⟩ := exists_dome hs
  obtain ⟨α,hα⟩ := exists_factor_of_surjective N.qI N.surjI (ρ.pull (localInertia ℚ_[p]).subtype)
    (fun g hg => hs' (hN (show g.val ∈ N.q.ker from
      congrArg Subtype.val (show N.qI g = 1 from hg))))
  exact ⟨N,α,fun g => DFunLike.congr_fun hα g⟩

variable (α : Representation k M.I V)
    (ha : ∀ g, ρ g.val = α (M.qI g))
include ha

private theorem extend_t (t : localInertia ℚ_[p] → ℚ)
    (ht : ∀ g, ρ.character g.val = (t g : k)) :
    ∃ f : M.G → ℚ, (∀ g : M.I, α.character g = (f g : k)) ∧
      (∀ g, t g = f (M.q g)) ∧
      (∀ g x, f (x⁻¹ * g * x) = f g) ∧ Function.FactorsThrough f Subgroup.zpowers := by
  classical
  have hh (x) : α.character (M.qI x) = ρ.character x.val :=
    congrArg (LinearMap.trace _ _) (ha x).symm
  let f (g : M.G) : ℚ := if h : g ∈ M.I then t (M.surjI ⟨g,h⟩).choose else 0
  have hf (g : M.I) : α.character g = (f g : k) := by
    unfold f
    rw [_root_.dite_eq_left g.property, ← ht, ← hh, (M.surjI _).choose_spec]
  have hf' (x : localInertia ℚ_[p]) : (f (M.q x.val) : k) = ρ.character x.val :=
    (hf (M.qI x)).symm.trans (hh x)
  refine ⟨f,hf,fun x => Rat.cast_injective (α := k) ((ht x).symm.trans (hf' x).symm),?_,?_⟩
  · intro g x
    have hn : M.I.Normal := normal_localLower _ _ _
    have he : x⁻¹*g*x ∈ M.I ↔ g ∈ M.I := by rw [hn.mem_comm_iff, mul_inv_cancel_left]
    by_cases hg : g ∈ M.I
    · rw [← M.mapI] at hg
      obtain ⟨y,hy,rfl⟩ := hg
      obtain ⟨z,rfl⟩ := M.surj x
      have hy' := (inferInstance : (localInertia ℚ_[p]).Normal).conj_mem' _ hy z
      apply Rat.cast_injective (α := k)
      rw [← map_inv, ← map_mul, ← map_mul]
      exact (hf' ⟨_,hy'⟩).trans ((by simpa using char_conj ρ y z⁻¹ :
        ρ.character (z⁻¹*y*z) = ρ.character y).trans (hf' ⟨_,hy⟩).symm)
    · simp [f,he,hg]
  · intro g x he
    have hx : x ∈ M.I ↔ g ∈ M.I := by
      rw [← Subgroup.zpowers_le, ← he, Subgroup.zpowers_le]
    by_cases hg : g ∈ M.I
    · have hy : Subgroup.zpowers (⟨g,hg⟩ : M.I) = Subgroup.zpowers ⟨x,hx.mpr hg⟩ := by
        apply Subgroup.map_injective M.I.subtype_injective
        rw [MonoidHom.map_zpowers, MonoidHom.map_zpowers]
        exact he
      have h := char_generator α hy (hf _)
      exact Rat.cast_injective (α := k) (h.symm.trans (hf _))
    · simp [f,hx,hg]

variable (f : M.G → ℚ) (hf : ∀ g : M.I, α.character g = (f g : k))
include hf

private theorem avg (U : Subgroup (Gp p)) (S : Subgroup M.G)
    (hU : U ≤ localInertia ℚ_[p]) (hm : U.map M.q = S) :
    finrank k V - (finrank k (ρ.pull U.subtype).invariants : ℝ) =
      (Law.subgroup S).expect (fun g => (f 1 : ℝ) - f g) := by
  classical
  have hS : S ≤ M.I := by rw [← hm, ← M.mapI]; exact Subgroup.map_mono hU
  let β := α.pull (Subgroup.inclusion hS)
  have hb : (ρ.pull U.subtype).invariants = β.invariants := by
    ext x
    change (∀ g : U, ρ g x = x) ↔ ∀ g : S, α (Subgroup.inclusion hS g) x = x
    constructor
    · rintro h ⟨g,hg⟩
      have hgm : g ∈ U.map M.q := hm.symm ▸ hg
      obtain ⟨y,hy,rfl⟩ := hgm
      exact (DFunLike.congr_fun (ha ⟨y,hU hy⟩).symm _).trans (h ⟨_,hy⟩)
    · intro h g
      have hg : M.q g ∈ S := hm ▸ ⟨_,g.property,rfl⟩
      exact (DFunLike.congr_fun (ha ⟨_,hU g.property⟩) _).trans (h ⟨_,hg⟩)

  have hfa : finrank k β.invariants = (Nat.card S : ℚ)⁻¹ * ∑ g : S, f g := by
    apply Rat.cast_injective (α := k)
    push_cast
    rw [← character_invariants_dim β]
    refine congrArg (_ * ·) (Finset.sum_congr rfl (fun g _ => ?_))
    exact hf (Subgroup.inclusion hS g)
  have hfd : finrank k V = f 1 := by
    apply Rat.cast_injective (α := k)
    rw [Rat.cast_natCast, ← char_one α]
    exact hf 1
  have haa : finrank k β.invariants = (Nat.card S : ℝ)⁻¹ * ∑ g : S, (f g : ℝ) := by
    simpa using congrArg (fun x : ℚ => (x : ℝ)) hfa
  have hdd : finrank k V = (f 1 : ℝ) := by exact_mod_cast hfd
  rw [hb, haa, hdd, Law.expect_subgroup, smul_eq_mul, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
    mul_sub, inv_mul_cancel_left₀ (NeZero.ne _)]

private theorem notch_avg (r : ℝ) :
    notch ρ r = (Law.subgroup (localUpperOver ℚ_[p] M r)).expect
      (fun g => (f 1 : ℝ) - f g) :=
  avg ρ M α ha f hf _ _ (localUpper_le_inertia _ _) (map_localUpper M.val r)

private theorem tax_cost :
    tax ρ = M.cost f ∧ IntegrableOn (notch ρ) (Set.Ioi (-1)) := by
  have hu := isUpper_localUpperOver ℚ_[p] M
  let d (g : M.G) := (f 1 : ℝ) - f g
  have hd : d 1 = 0 := sub_self _
  rw [tax, funext (notch_avg ρ M α ha f hf)]
  constructor
  · rw [hu.integral_expect d hd, cost_apply, Finset.sum_div]
    refine Finset.sum_congr rfl (fun g _ => ?_)
    by_cases he : g = 1
    · simp [he, hd]
    · unfold localUpperOver
      rw [(isLower_localLower ℚ_[p] M).mass_eq he,
        card_localLower_zero, smul_eq_mul]
      exact div_mul_eq_mul_div ..
  · apply hu.integrableOn_Ioi (fun S => (Law.subgroup S).expect d)
    rw [Law.expect_subgroup, Fintype.sum_unique, show (default : (⊥ : Subgroup M.G)) = 1 from
      Subsingleton.elim _ _, OneMemClass.coe_one, hd, smul_zero]

end Dome

theorem charge {L} (hL : Calibrated L)
    (h : ∀ᶠ g : localInertia ℚ_[p] in 𝓝 1, ρ g = 1)
    (t : localInertia ℚ_[p] → ℚ)
    (ht : ∀ g, ρ.character g.val = (t g : k)) :
    tax ρ = L t ∧ IntegrableOn (notch ρ) (Set.Ioi (-1)) := by
  obtain ⟨M,α,ha⟩ := Dome.exists_artin ρ h
  obtain ⟨f,hf,e,hc,hp⟩ := M.extend_t ρ α ha t ht
  rw [funext e, ← M.agrees hL f hc hp]
  exact M.tax_cost ρ α ha f hf

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope
