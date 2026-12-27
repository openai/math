module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Kol.Axis
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tame
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Axes from CM

When inertia is transitive on primitive torsion, it rotates the
projective line regularly: the CM square trick already gives the
dihedral structure, and inertia is tame in this action by the size.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Kol
open Common
structure Frame (E : EC ℚ) (S : Scenario) (p ℓ : Nat.Primes) extends Axis S p ℓ where
  d : Index ℓ → E.pts Ω
  exact_order (i) : addOrderOf (d i) = ℓ.val
  apart (i j) (k : ℕ) : k • d i = d j → i = j
  orbit (g : Γ) (i) : ∃ a : (ZMod ℓ)ˣ, g • d i = (a.val).val • d (σ g i)

namespace Frame
variable {E : EC ℚ} {S : Scenario} {p ℓ : Nat.Primes}
    {L : Type}

private lemma generator {G : Type} [Group G] (ρ : Γ →* G) (lc : IsLocallyConstant ρ)
    (card : Nat.card ((ratPlace ℓ).inertia.map ρ) = ℓ.val + 1) :
    let H := (ratPlace ℓ).inertia.map ρ
    ∃ t : H, ∀ y, y ∈ Subgroup.zpowers t := by
  intro H
  let F := (ratPlace ℓ).Completion
  let R := ρ.comp (ratPlace ℓ).loc.toMonoidHom
  have hR : IsLocallyConstant R := lc.comp_continuous (ratPlace ℓ).loc.continuous
  have mem {s} (hs : s ∈ localInertia F) : R s ∈ H :=
    ⟨_, ⟨s, hs, rfl⟩, rfl⟩
  obtain ⟨s, hs, st⟩ := exists_tame_generator _ le_rfl (isClosed_localInertia F)
  let Z := Subgroup.zpowers (R s)
  have hz : localInertia F ≤ Z.comap R := by
    refine st _ (isOpen_compl_iff.mp (hR (Z : Set G)ᶜ)) (Subgroup.mem_zpowers _) ?_
    rintro g ⟨hg, hg'⟩
    change R g ∈ Z
    suffices R g = 1 by rw [this]; exact Z.one_mem
    rw [← orderOf_eq_one_iff]
    by_contra h
    obtain ⟨q, pq, hq⟩ := Nat.exists_prime_and_dvd h
    have hd : q ∣ Nat.card H := hq.trans (orderOf_dvd_of_pow_eq_one
      (congrArg Subtype.val (pow_card_eq_one' (x := (⟨R g, mem hg⟩ : H)))))
    have : CharP (LocalRes F) ℓ.val := (ratPlace ℓ).charP_localRes
    have ne : (q : LocalRes F) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff _ ℓ.val]
      intro hq
      have hd' := hq.trans hd
      change Nat.card H = _ at card
      rw [card, Nat.dvd_add_self_left, Nat.dvd_one] at hd'
      exact ℓ.prop.ne_one hd'
    obtain ⟨m, hm, eq⟩ := exists_pow_wild (ℓ := ⟨q,pq⟩) ne hg'
      ((hR {1}).mem_nhds (map_one R))
    have eq' : R g ^ m = 1 := (map_pow R g m).symm.trans eq
    have : Fact q.Prime := ⟨pq⟩
    exact pq.coprime_iff_not_dvd.mp (Padic.norm_natCast_eq_one_iff.mp hm)
      (hq.trans (orderOf_dvd_of_pow_eq_one eq'))
  refine ⟨⟨R s, mem hs⟩, ?_⟩
  rintro ⟨_, _, ⟨g, hg, rfl⟩, rfl⟩
  obtain ⟨k, hk⟩ := hz hg
  exact ⟨k, Subtype.ext hk⟩

private lemma dihedral (ρ : Γ →* Equiv.Perm L)
    (hs : ∀ g, S.χ g = -1 → ρ g * ρ g = 1)
    (g h : Γ) (pos : S.χ h = 1) :
    ρ g * ρ h = (ρ h) ^ (S.χ g).val * ρ g := by
  have neg (x : Γ) (hx : S.χ x = -1) :
      ρ x * ρ h = (ρ h)⁻¹ * ρ x := by
    have he := mul_eq_one_iff_eq_inv.mp (hs (x*h) (by rw [map_mul, hx, pos, mul_one]))
    rw [map_mul, mul_inv_rev, mul_eq_one_iff_inv_eq.mp (hs x hx)] at he
    exact he
  rcases Int.units_eq_one_or (S.χ g) with hg|hg
  · rw [hg, Units.val_one, zpow_one]
    apply mul_left_cancel (a := ρ S.τ)
    rw [← mul_assoc, ← map_mul, neg _ (by rw [map_mul, S.neg, hg, mul_one]),
      map_mul, ← mul_assoc (ρ S.τ), neg _ S.neg, mul_assoc]
  · rw [hg, Units.val_neg, Units.val_one, zpow_neg, zpow_one]
    exact neg g hg

open Equiv Multiplicative

private lemma make_axis (ρ : Γ →* Perm L) (lc : IsLocallyConstant ρ)
    (card : Nat.card L = ℓ.val + 1)
    (hp : 2 < p.val) (hℓ : Admissible p ℓ)
    (hs : ∀ g, S.χ g = -1 → ρ g * ρ g = 1)
    (trans : ∀ x y, ∃ g ∈ (ratPlace ℓ).inertia, ρ g x = y)
    (ram : ∀ r : Nat.Primes, r.val ≠ 2 → r ≠ ℓ →
      ∀ g ∈ (ratPlace r).inertia, S.χ g = 1 → ρ g = 1) :
    ∃ (X : Axis S p ℓ) (e : Index ℓ ≃ L), ∀ g i, e (X.σ g i) = ρ g (e i) := by
  have pos {g} (hg : g ∈ (ratPlace ℓ).inertia) :=
    S.away (fun he ↦ hℓ.ne_seven (congrArg _ he)) hg
  let H := (ratPlace ℓ).inertia.map ρ
  have rel (g) (y : H) : ρ g * y.val = y.val ^ (S.χ g).val * ρ g := by
    obtain ⟨_, h, hh, rfl⟩ := y
    exact dihedral ρ hs g h (pos hh)
  have comm {g} (hg : g ∈ (ratPlace ℓ).inertia) (y : H) : ρ g * y.val = y.val * ρ g := by
    rw [rel, pos hg, Units.val_one, zpow_one]
  obtain ⟨x⟩ := (Nat.card_pos_iff.mp (show 0 < Nat.card L by omega)).1
  have bij : Function.Bijective (fun y : H ↦ y.val x) := by
    constructor
    · intro y z he
      apply Subtype.ext
      ext w
      obtain ⟨g, hg, rfl⟩ := trans x w
      rw [← Perm.mul_apply, ← comm hg, Perm.mul_apply,
        ← Perm.mul_apply z.val, ← comm hg, Perm.mul_apply]
      exact congrArg (ρ g) he
    · intro w
      obtain ⟨g, hg, hw⟩ := trans x w
      exact ⟨⟨_, g, hg, rfl⟩, hw⟩
  let ev := ofBijective _ bij
  have hc := (Nat.card_congr ev).trans card
  obtain ⟨t, ht⟩ := generator ρ lc hc
  let f := zmodMulEquivOfGenerator ht hc
  let e : Index ℓ ≃ L := (ofAdd.trans f.toEquiv).trans ev
  let σ := e.symm.permCongrHom.toMonoidHom.comp ρ
  have act (g i) : e (σ g i) = ρ g (e i) := apply_symm_apply e _
  have add (i j) : e (i+j) = (f (ofAdd i)).val (e j) := by
    change (f _).val x = _
    rw [ofAdd_add, map_mul]; rfl
  refine ⟨⟨hp, hℓ, σ, lc.comp e.symm.permCongrHom, ?_, ?_, ?_⟩, e, act⟩
  · intro g i
    apply e.injective
    rw [act, add, act, ← zsmul_eq_mul, ofAdd_zsmul, map_zpow, SubgroupClass.coe_zpow,
      ← Perm.mul_apply, ← rel, Perm.mul_apply, ← add, add_zero]
  · exact fun r h h' g hg hg' ↦
      (congrArg e.symm.permCongrHom (ram r h h' g hg hg')).trans (map_one _)
  · obtain ⟨g, hg, he⟩ := (f (ofAdd 1)).property
    refine ⟨g, hg, fun i ↦ e.injective ?_⟩
    rw [act, he, add_comm i, add]

open scoped LinearAlgebra.Projectivization
open Projectivization

private lemma projective (E : EC ℚ) (ℓ : Nat.Primes) :
    ∃ ρ : Γ →* Perm (ℙ (ZMod ℓ) (V E ℓ)), IsLocallyConstant ρ ∧
    (∀ g x y, ρ g x = y → ∃ a : (ZMod ℓ)ˣ, a • y.rep = (V E ℓ).ρ g x.rep) ∧
    (∀ g (x y : ℙ (ZMod ℓ) (V E ℓ)) (a : ZMod ℓ),
      a • y.rep = (V E ℓ).ρ g x.rep → ρ g x = y) := by
  let U := V E ℓ
  let T (g : Γ) : U →ₗ[ZMod ℓ] U :=
    { toFun := U.ρ g, map_add' := map_add _, map_smul' := ZMod.map_smul _ }
  have one : T 1 = LinearMap.id :=
    LinearMap.ext fun v ↦ show U.ρ 1 v = _ by rw [map_one]; rfl
  have mul (g h : Γ) : T (g*h) = (T g).comp (T h) :=
    LinearMap.ext fun v ↦ show U.ρ (g*h) v = _ by rw [map_mul]; rfl
  have inj (g) : Function.Injective (T g) :=
    Function.LeftInverse.injective (g := T g⁻¹) fun x ↦
      show ((T g⁻¹).comp (T g)) x = x by rw [← mul, inv_mul_cancel, one]; rfl
  let : MulAction Γ (ℙ (ZMod ℓ) U) :=
    { smul g := map (T g) (inj g)
      one_smul x := by
        change map _ _ x = _
        simp [one]
      mul_smul g h x := by
        change map (T _) _ x = map _ _ (map _ _ x)
        simp only [mul]
        exact congrFun (map_comp _ (inj h) _ (inj g)) x }
  refine ⟨MulAction.toPermHom Γ (ℙ (ZMod ℓ) U), ?_, ?_, ?_⟩
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    have h : ∀ᶠ s in nhds g, ∀ v, T s v = T g v :=
      Filter.eventually_all.mpr fun v ↦
        (CRep.continuous_ρ (X := U) continuous_id (continuous_const (y := v))).continuousAt
          ((isOpen_discrete {T g v}).mem_nhds rfl)
    filter_upwards [h] with s hs
    ext x
    change map _ (inj s) x = map _ (inj g) x
    simp only [LinearMap.ext hs]
  · intro g x y he
    change map _ (inj g) x = y at he
    rw [← mk_rep x, ← mk_rep y, map_mk, mk_eq_mk_iff] at he
    exact he
  · intro g x y a ha
    change map _ (inj g) x = y
    rw [← mk_rep x, ← mk_rep y, map_mk, mk_eq_mk_iff']
    exact ⟨a, ha⟩

lemma exists_frame {a : ℤ} (C : CM E S.χ a) (hp : 2 < p.val) (hℓ : Admissible p ℓ)
    (trans : ∀ v w : V E ℓ, v ≠ 0 → w ≠ 0 → ∃ g ∈ (ratPlace ℓ).inertia, (V E ℓ).ρ g v = w)
    (ram : ∀ r : Nat.Primes, r.val ≠ 2 → r ≠ ℓ →
      ∀ g ∈ (ratPlace r).inertia, S.χ g = 1 →
        ∀ x : E.pts Ω, ℓ.val • x = 0 → g • x = x ∨ g • x = -x) :
    Nonempty (Frame E S p ℓ) := by
  obtain ⟨ρ, lc, proj, rep⟩ := projective E ℓ
  have card : Nat.card (ℙ (ZMod ℓ) (V E ℓ)) = ℓ.val + 1 := by
    have h := Projectivization.card (ZMod ℓ) (V E ℓ)
    rw [Nat.card_zmod, card_V] at h
    refine Nat.mul_right_cancel (Nat.sub_pos_of_lt ℓ.prop.one_lt) ?_
    rw [← h, ← Nat.sq_sub_sq, one_pow]
  obtain ⟨X, e, act⟩ := make_axis ρ lc card hp hℓ (S := S)
    (fun g hg ↦ by
      rw [← map_mul, ← sq]
      exact Perm.ext fun x ↦ rep _ x x (-(cycMod ℚ ℓ g).val)
        (by rw [neg_smul, C.square_V g hg]))
    (fun x y ↦ by
      obtain ⟨g, hg, he⟩ := trans _ _ x.rep_nonzero y.rep_nonzero
      exact ⟨g, hg, rep g x y 1 (by rw [one_smul, he])⟩)
    (fun r hr hr' g hg hg' ↦ Perm.ext fun x ↦ by
      rcases ram r hr hr' g hg hg' _ (valV_tors x.rep) with h|h
      · exact rep _ x x 1 (valV_injective (by rw [one_smul, valV_ρ, h]))
      · exact rep _ x x (-1) (valV_injective (by rw [neg_one_smul, map_neg, valV_ρ, h])))
  refine ⟨X, fun i ↦ valV (e i).rep, ?_, ?_, ?_⟩
  · exact fun i ↦ addOrderOf_eq_prime (valV_tors _)
      (fun h ↦ (e i).rep_nonzero (valV_injective (h.trans (map_zero _).symm)))
  · intro i j k h
    apply e.injective
    symm
    rw [← mk_rep (e i), ← mk_rep (e j), mk_eq_mk_iff']
    exact ⟨k, valV_injective (by rw [Nat.cast_smul_eq_nsmul, map_nsmul]; exact h)⟩
  · intro g i
    obtain ⟨b, hb⟩ := proj _ _ _ (act g i).symm
    exact ⟨b, (valV_ρ g _).symm.trans ((congrArg valV hb.symm).trans (valV_smul b.val _))⟩

end Frame
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Kol
