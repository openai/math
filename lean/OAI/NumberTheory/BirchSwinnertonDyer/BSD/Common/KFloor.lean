module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ModN
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FaltingsShort
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Rank


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory Filter Function
open scoped Topology

namespace AV

variable {K : Type} [Field K]
variable (A : AV K) (n : ℕ)

abbrev ShortMW := Modn n (A.pts K)

instance instFiniteShortMW [NumberField K] [NeZero n] : Finite (A.ShortMW n) := by
  have := A.mordellWeil K
  exact inferInstanceAs (Finite (Modn n (A.pts K)))

/-- Agree on all nth parts of rational points. -/
@[expose] def AgreeParts (f g : GalAbs K) : Prop :=
  ∀ (x : A.pts K) (z : A.pts (AlgebraicClosure K)),
    n • z = A.extend K _ x → f • z = g • z

@[refl] theorem agreeParts_refl (f : GalAbs K) : A.AgreeParts n f f :=
  fun _ _ _ => rfl

namespace AgreeParts

variable {A n} {f g k : GalAbs K}

@[symm] theorem symm (h : A.AgreeParts n f g) : A.AgreeParts n g f :=
  fun x z hz => (h x z hz).symm

theorem trans (h : A.AgreeParts n f g) (h' : A.AgreeParts n g k) : A.AgreeParts n f k :=
  fun x z hz => (h x z hz).trans (h' x z hz)

theorem mul_left (k : GalAbs K) (h : A.AgreeParts n f g) :
    A.AgreeParts n (k * f) (k * g) := by
  intro x z hz
  rw [mul_smul, mul_smul, h x z hz]

theorem mul_right (h : A.AgreeParts n f g) (k : GalAbs K) :
    A.AgreeParts n (f * k) (g * k) := by
  intro x z hz
  rw [mul_smul, mul_smul]
  apply h x
  rw [smul_comm, hz, GS.smul_extend]

theorem ρₙ (h : A.AgreeParts n f g) : A.ρₙ n f = A.ρₙ n g :=
  LinearEquiv.ext fun v => Subtype.ext <| h 0 v <| by rw [map_zero, ntors.smul_val]

end AgreeParts

/-- Kummer displacement lies in n-torsion. -/
@[expose] def bump (f : GalAbs K) {x : A.pts K} {z : A.pts (AlgebraicClosure K)}
    (hz : n • z = A.extend K _ x) : A.Short n :=
  ⟨f • z - z, ntors.mem_iff.mpr <| by rw [smul_sub, smul_comm, hz, GS.smul_extend, sub_self]⟩

theorem bump_eq (f : GalAbs K) {x : A.pts K} {z : A.pts (AlgebraicClosure K)}
    (hz : n • z = A.extend K _ x) :
    (A.bump n f hz).val = f • z - z := rfl

variable [NeZero (n : K)]

theorem exists_part (x : A.pts K) :
    ∃ z : A.pts (AlgebraicClosure K), n • z = A.extend K _ x := by
  have := NeZero.of_faithfulSMul K (AlgebraicClosure K) n
  exact A.surjective_nsmul _ n _

/-- Kummer displacement gives a homomorphism after passing to any
quotient on which Frobenius acts trivially. -/
private theorem exists_delta {D : Type} [AddCommGroup D] [Module (ZMod n) D]
    (f : GalAbs K) (L : A.Short n →ₗ[ZMod n] D)
    (h : ∀ v, L (A.ρₙ n f v) = L v) :
    ∃ d : A.ShortMW n →ₗ[ZMod n] D,
      ∀ (x : A.pts K) (z : A.pts (AlgebraicClosure K))
      (hz : n • z = A.extend K _ x), d (Modn.mk n x) = L (A.bump n f hz) := by
  choose y hy using A.exists_part n
  let r (x : A.pts K) := L (A.bump n f (hy x))
  have hr (x : A.pts K) (z : A.pts (AlgebraicClosure K)) (hz : n • z = A.extend K _ x) :
      r x = L (A.bump n f hz) := by
    let v : A.Short n := ⟨y x - z, ntors.mem_iff.mpr <| by rw [smul_sub, hy, hz, sub_self]⟩
    have : A.bump n f (hy x) = A.bump n f hz + (A.ρₙ n f v - v) := by
      apply Subtype.ext
      change f • y x - y x = f • z - z + (f • (y x - z) - (y x - z))
      rw [smul_sub]
      abel
    unfold r
    rw [this, map_add, map_sub, h, sub_self, add_zero]
  have ha (x x' : A.pts K) : r (x + x') = r x + r x' := by
    rw [hr _ (y x + y x') (by rw [smul_add, hy, hy, map_add])]
    unfold r
    rw [← map_add L]
    apply congrArg L ∘ Subtype.ext
    change f • (y x + y x') - _ = f • y x - y x + (f • y x' - y x')
    rw [smul_add]
    abel
  exact ⟨Modn.liftₗ n (AddMonoidHom.mk' _ ha), hr⟩

omit [NeZero (n : K)] in
private theorem trivial_action (f : (A.ρₙ n).ker) (v : A.Short n) :
    A.ρₙ n f v = v := by
  rw [MonoidHom.mem_ker.mp f.prop]
  rfl

/-- Kummer translation when the linear action is trivial. -/
def translation (f : (A.ρₙ n).ker) : A.ShortMW n →ₗ[ZMod n] A.Short n :=
  (A.exists_delta n f LinearMap.id (A.trivial_action n f)).choose

theorem translation_mk (f : (A.ρₙ n).ker)
    {x : A.pts K} {z : A.pts (AlgebraicClosure K)}
    (hz : n • z = A.extend K _ x) :
    (A.translation n f (Modn.mk n x)).val = f.val • z - z := by
  unfold translation
  rw [(A.exists_delta n f LinearMap.id (A.trivial_action n f)).choose_spec x z hz]
  rfl

theorem translation_mul (f g : (A.ρₙ n).ker) :
    A.translation n (f * g) = A.translation n f + A.translation n g := by
  refine LinearMap.ext fun a => ?_
  obtain ⟨x, rfl⟩ := Modn.mk_surjective n a
  obtain ⟨z, hz⟩ := A.exists_part n x
  have h' : n • (g.val • z) = A.extend K _ x := by rw [smul_comm, hz, GS.smul_extend]
  apply Subtype.ext
  rw [LinearMap.add_apply, AddSubgroup.coe_add,
      A.translation_mk n (f * g) hz, A.translation_mk n f h', A.translation_mk n g hz,
      Subgroup.coe_mul, mul_smul]
  abel

theorem translation_one : A.translation n 1 = 0 := by
  simpa [eq_comm] using A.translation_mul n 1 1

theorem translation_inv (f : (A.ρₙ n).ker) :
    A.translation n (f⁻¹) = -(A.translation n f) := by
  rw [eq_neg_iff_add_eq_zero, ← translation_mul, inv_mul_cancel, translation_one]

theorem translation_pow (f : (A.ρₙ n).ker) (a : ℕ) :
    A.translation n (f ^ a) = a • A.translation n f := by
  induction a with
  | zero => rw [pow_zero, zero_smul, translation_one]
  | succ a ih => rw [pow_succ, translation_mul, ih, succ_nsmul]

theorem translation_conj (σ : GalAbs K) (f g : (A.ρₙ n).ker)
    (h : g.val = σ * f.val * σ⁻¹) (x : A.ShortMW n) :
    A.translation n g x = A.ρₙ n σ (A.translation n f x) := by
  obtain ⟨x, rfl⟩ := Modn.mk_surjective n x
  obtain ⟨z, hz⟩ := A.exists_part n x
  have h' : n • (σ • z) = A.extend K _ x := by rw [smul_comm, hz, GS.smul_extend]
  apply Subtype.ext
  rw [GS.val_ρₙ, A.translation_mk n f hz, A.translation_mk n g h', h, mul_smul,
      inv_smul_smul, mul_smul, smul_sub]

theorem translation_hom (f : (A.ρₙ n).ker) (u : A.Hom A) (x : A.ShortMW n) :
    A.translation n f (Modn.map n (u.onPts K) x) = u.short n (A.translation n f x) := by
  obtain ⟨x, rfl⟩ := Modn.mk_surjective n x
  obtain ⟨z, hz⟩ := A.exists_part n x
  have h' : n • u.onPts _ z = A.extend K _ (u.onPts K x) := by
    rw [← map_nsmul, hz]
    exact u.onPts_mapPts _ _
  apply Subtype.ext
  rw [GS.val_short, A.translation_mk n f hz, Modn.map_mk, A.translation_mk n f h', map_sub,
      GS.NatHom.onPts_smul]

theorem agreeParts_iff_translation (f : (A.ρₙ n).ker) :
    A.AgreeParts n f 1 ↔ A.translation n f = 0 := by
  constructor
  · intro h
    refine LinearMap.ext fun a => ?_
    obtain ⟨x, rfl⟩ := Modn.mk_surjective n a
    obtain ⟨z, hz⟩ := A.exists_part n x
    apply Subtype.ext
    rw [A.translation_mk n f hz, h x z hz, one_smul, sub_self]
    rfl
  · intro h x z hz
    rw [one_smul, ← sub_eq_zero, ← A.translation_mk n f hz, h]
    rfl

theorem agreeParts_comm (f g : (A.ρₙ n).ker) :
    A.AgreeParts n (f.val * g.val * f.val⁻¹ * g.val⁻¹) 1 := by
  apply (A.agreeParts_iff_translation n (f*g*f⁻¹*g⁻¹)).mpr
  rw [translation_mul, translation_mul, translation_mul, translation_inv, translation_inv]
  abel

/-- Fixing Kummer cocycles is an open condition. -/
theorem eventually_agreeParts [NumberField K] [NeZero n] (f : GalAbs K) :
    ∀ᶠ g in 𝓝 f, A.AgreeParts n g f := by
  have hs (x : A.ShortMW n) :
      ∀ᶠ g in 𝓝 (1 : GalAbs K), ∀ h, A.translation n ⟨g, h⟩ x = 0 := by
    obtain ⟨x, rfl⟩ := Modn.mk_surjective n x
    obtain ⟨z, hz⟩ := A.exists_part n x
    filter_upwards [A.gal_eventually_smul z] with g hg h
    apply Subtype.ext
    rw [A.translation_mk n _ hz, hg, sub_self]
    rfl
  have he : ∀ᶠ g in 𝓝 (1 : GalAbs K), A.AgreeParts n g 1 := by
    filter_upwards [eventually_all.mpr hs,
      (IsLocallyConstant.iff_eventually_eq _).mp (A.lc_ρₙ n) 1] with g hg hg'
    have hm : g ∈ (A.ρₙ n).ker := hg'.trans (map_one _)
    apply (A.agreeParts_iff_translation n ⟨g, hm⟩).mpr
    exact LinearMap.ext fun x => hg x hm
  have ht : Tendsto (· * f⁻¹) (𝓝 f) (𝓝 1) := by rw [← mul_inv_cancel f]; exact tendsto_id.mul_const _
  filter_upwards [ht.eventually he] with g hg
  simpa using hg.mul_right f

/-- Coinvariants at an operator. -/
abbrev Coin (L : A.Short n ≃ₗ[ZMod n] A.Short n) :=
  A.Short n ⧸ LinearMap.range (L.toLinearMap - 1)

/-- Projection onto coinvariants. -/
abbrev coinMk (L : A.Short n ≃ₗ[ZMod n] A.Short n) :
    A.Short n →ₗ[ZMod n] A.Coin n L := Submodule.mkQ _

omit [NeZero (n : K)] in
private theorem coin_action (L : A.Short n ≃ₗ[ZMod n] A.Short n)
    (f : GalAbs K) (h : A.ρₙ n f = L) (v : A.Short n) :
    A.coinMk n L (A.ρₙ n f v) = A.coinMk n L v := by
  rw [h, ← sub_eq_zero, ← map_sub, coinMk, ← LinearMap.mem_ker, Submodule.ker_mkQ]
  exact ⟨v, rfl⟩

/-- Formal localization at f, with its linear Frobenius L as
explicit parameter so the codomain stays fixed when varying f. -/
def locMap (L : A.Short n ≃ₗ[ZMod n] A.Short n)
    (f : GalAbs K) (h : A.ρₙ n f = L) :
    A.ShortMW n →ₗ[ZMod n] A.Coin n L :=
  (A.exists_delta n f _ (A.coin_action n L f h)).choose

theorem locMap_mk (L : A.Short n ≃ₗ[ZMod n] A.Short n)
    (f : GalAbs K) (h : A.ρₙ n f = L)
    {x : A.pts K} {z : A.pts (AlgebraicClosure K)}
    (hz : n • z = A.extend K _ x) :
    A.locMap n L f h (Modn.mk n x) = A.coinMk n L (A.bump n f hz) :=
  (A.exists_delta n f _ (A.coin_action n L f h)).choose_spec x z hz

theorem locMap_shift (L : A.Short n ≃ₗ[ZMod n] A.Short n)
    (f : GalAbs K) (h : A.ρₙ n f = L) (k : (A.ρₙ n).ker) :
    A.locMap n L (k * f) (by rw [map_mul, MonoidHom.mem_ker.mp k.prop, one_mul, h]) =
      A.locMap n L f h + A.coinMk n L ∘ₗ A.translation n k := by
  refine LinearMap.ext fun a => ?_
  obtain ⟨x, rfl⟩ := Modn.mk_surjective n a
  obtain ⟨z, hz⟩ := A.exists_part n x
  rw [LinearMap.add_apply, LinearMap.comp_apply, A.locMap_mk n _ _ _ hz, A.locMap_mk n _ f _ hz,
    ← map_add]
  apply congrArg _ ∘ Subtype.ext
  have h' : n • (f • z) = A.extend K _ x := by rw [smul_comm, hz, GS.smul_extend]
  rw [bump_eq, AddSubgroup.coe_add, bump_eq, A.translation_mk n k h', mul_smul]
  abel

theorem locMap_congr (L : A.Short n ≃ₗ[ZMod n] A.Short n)
    (f g : GalAbs K) (h : A.ρₙ n f = L) (h' : A.ρₙ n g = L)
    (e : A.AgreeParts n f g) : A.locMap n L f h = A.locMap n L g h' := by
  refine LinearMap.ext fun a => ?_
  obtain ⟨x, rfl⟩ := Modn.mk_surjective n a
  obtain ⟨z, hz⟩ := A.exists_part n x
  rw [A.locMap_mk n _ _ _ hz, A.locMap_mk n _ _ _ hz]
  apply congrArg _ ∘ Subtype.ext
  rw [bump_eq, bump_eq, e x z hz]

/-- Relations at f. -/
@[expose] def relators (f : GalAbs K) : Submodule (ZMod n) (A.ShortMW n) :=
  LinearMap.ker (A.locMap n _ f rfl)

/-- The reduction surjectivity test at f. -/
@[expose] def TestOnto (f : GalAbs K) : Prop :=
  Surjective (A.locMap n _ f rfl)

theorem relators_eq (L : A.Short n ≃ₗ[ZMod n] A.Short n)
    (f : GalAbs K) (h : A.ρₙ n f = L) :
    A.relators n f = LinearMap.ker (A.locMap n L f h) := by subst L; rfl

theorem testOnto_iff (L : A.Short n ≃ₗ[ZMod n] A.Short n)
    (f : GalAbs K) (h : A.ρₙ n f = L) :
    A.TestOnto n f ↔ Surjective (A.locMap n L f h) := by subst L; rfl

variable {A n} in
theorem AgreeParts.relators_eq {f g : GalAbs K} (h : A.AgreeParts n f g) :
    A.relators n f = A.relators n g := by
  rw [A.relators_eq n _ f h.ρₙ, A.relators_eq n _ g rfl, A.locMap_congr n _ f g _ rfl h]

variable {A n} in
theorem AgreeParts.testOnto_iff {f g : GalAbs K} (h : A.AgreeParts n f g) :
    A.TestOnto n f ↔ A.TestOnto n g := by
  rw [A.testOnto_iff n _ f h.ρₙ, A.testOnto_iff n _ g rfl, A.locMap_congr n _ f g _ rfl h]

theorem lc_relators [NumberField K] [NeZero n] : IsLocallyConstant (A.relators n) :=
  (IsLocallyConstant.iff_eventually_eq _).mpr fun f =>
    (A.eventually_agreeParts n f).mono fun _ h => h.relators_eq

theorem lc_testOnto [NumberField K] [NeZero n] : IsLocallyConstant (A.TestOnto n) :=
  (IsLocallyConstant.iff_eventually_eq _).mpr fun f =>
    (A.eventually_agreeParts n f).mono fun _ h => propext h.testOnto_iff

theorem locMap_eq_coinMk (f : GalAbs K) (x : A.pts K) (v : A.Short n) :
    A.locMap n _ f rfl (Modn.mk n x) = A.coinMk n _ v ↔
    ∃ z : A.pts (AlgebraicClosure K), n • z = A.extend K _ x ∧ f • z - z = v.val := by
  constructor
  · obtain ⟨z, hz⟩ := A.exists_part n x
    rw [A.locMap_mk n _ _ _ hz, ← sub_eq_zero, ← map_sub, coinMk, ← LinearMap.mem_ker,
      Submodule.ker_mkQ]
    rintro ⟨w, hw⟩
    refine ⟨z - w.val, by rw [smul_sub, hz, ntors.smul_val, sub_zero], ?_⟩
    have d : f • w.val - w.val = (f • z - z) - v.val := congrArg Subtype.val hw
    rw [smul_sub, sub_sub_sub_comm, d]
    abel
  · rintro ⟨z, hz, e⟩
    rw [A.locMap_mk n _ _ _ hz]
    exact congrArg _ (Subtype.ext e)

theorem mk_mem_relators (f : GalAbs K) (x : A.pts K) :
    Modn.mk n x ∈ A.relators n f ↔
    ∃ z : A.pts (AlgebraicClosure K), n • z = A.extend K _ x ∧ f • z = z := by
  rw [relators, LinearMap.mem_ker]
  simpa [sub_eq_zero] using A.locMap_eq_coinMk n f x 0

theorem testOnto_iff_exists (f : GalAbs K) :
    A.TestOnto n f ↔ ∀ v : A.Short n,
    ∃ (x : A.pts K) (z : A.pts (AlgebraicClosure K)),
      n • z = A.extend K _ x ∧ f • z - z = v.val := by
  unfold TestOnto Surjective
  have h : Surjective (A.coinMk n (A.ρₙ n f)) := Submodule.mkQ_surjective _
  rw [h.forall]
  apply forall_congr' fun v => ?_
  rw [(Modn.mk_surjective n).exists]
  exact exists_congr fun x => A.locMap_eq_coinMk n f x v

private theorem conj_relators_le (σ f : GalAbs K) :
    A.relators n f ≤ A.relators n (σ * f * σ⁻¹) := by
  intro a
  obtain ⟨x, rfl⟩ := Modn.mk_surjective n a
  rw [mk_mem_relators, mk_mem_relators]
  rintro ⟨z, hz, e⟩
  exact ⟨σ • z, by rw [smul_comm, hz, GS.smul_extend],
    by rw [mul_smul, inv_smul_smul, mul_smul, e]⟩

theorem relators_conj (σ f : GalAbs K) :
    A.relators n (σ * f * σ⁻¹) = A.relators n f := by
  refine le_antisymm ?_ (A.conj_relators_le n σ f)
  simpa [← mul_assoc] using A.conj_relators_le n σ⁻¹ (σ * f * σ⁻¹)

private theorem conj_testOnto (σ f : GalAbs K) :
    A.TestOnto n f → A.TestOnto n (σ * f * σ⁻¹) := by
  rw [testOnto_iff_exists, testOnto_iff_exists]
  intro h v
  obtain ⟨x, z, hz, e⟩ := h (A.ρₙ n σ⁻¹ v)
  exact ⟨x, σ • z, by rw [smul_comm, hz, GS.smul_extend],
    by rw [mul_smul, inv_smul_smul, mul_smul, ← smul_sub, e, GS.val_ρₙ, smul_inv_smul]⟩

theorem testOnto_conj (σ f : GalAbs K) :
    A.TestOnto n (σ * f * σ⁻¹) ↔ A.TestOnto n f := by
  refine ⟨?_, A.conj_testOnto n σ f⟩
  simpa [← mul_assoc] using A.conj_testOnto n σ⁻¹ (σ * f * σ⁻¹)

abbrev invSpace (L : A.Short n ≃ₗ[ZMod n] A.Short n) :
    Submodule (ZMod n) (A.Short n) := LinearMap.ker (L.toLinearMap - 1)

theorem card_coin (L : A.Short n ≃ₗ[ZMod n] A.Short n) :
    Nat.card (A.Coin n L) = Nat.card (A.invSpace n L) := by
  let d := L.toLinearMap - 1
  have h := d.ker.card_eq_card_quotient_mul_card
  rw [Nat.card_congr d.quotKerEquivRange.toEquiv, d.range.card_eq_card_quotient_mul_card,
    mul_comm _ (Nat.card d.range)] at h
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h

theorem finrank_coin [Fact n.Prime] (L : A.Short n ≃ₗ[ZMod n] A.Short n) :
    Module.finrank (ZMod n) (A.Coin n L) = Module.finrank (ZMod n) (A.invSpace n L) := by
  let d := L.toLinearMap - 1
  exact Nat.add_right_cancel ((d.range.finrank_quotient_add_finrank.trans
      d.finrank_range_add_finrank_ker.symm).trans (add_comm ..))

theorem test_easy (f : GalAbs K) (h : ∀ v, A.ρₙ n f v = v → v = 0) :
    A.TestOnto n f ∧ A.relators n f = ⊤ := by
  let L := A.ρₙ n f
  have : Subsingleton (A.invSpace n L) :=
    .intro fun v w => Subtype.ext ((h _ (sub_eq_zero.mp v.prop)).trans
      (h _ (sub_eq_zero.mp w.prop)).symm)
  have : Subsingleton (A.Coin n L) := (Nat.card_eq_one_iff_unique.mp
    (by rw [card_coin]; exact Nat.card_unique)).1
  refine ⟨fun _ => ⟨0, Subsingleton.elim ..⟩, ?_⟩
  exact top_unique fun a _ => LinearMap.mem_ker.mpr (Subsingleton.elim ..)

end AV

/-- Restriction to a local field. -/
@[expose] def AV.localizeShort (A : AV ℚ) (n : ℕ) (q : Nat.Primes) :
    A.ShortMW n →ₗ[ZMod n] Modn n (A.pts ℚ_[q]) :=
  Modn.map n (A.extend ℚ ℚ_[q])

namespace IsMWBasis

open Submodule

attribute [local instance high] Submodule.Quotient.module Submodule.Quotient.instSMul

variable {M : Type*} [AddCommGroup M] [Module.Finite ℤ M] {r n : ℕ} {y : Fin r → M}

theorem exists_basis_modn (hy : IsMWBasis y) (hn : ∀ x : M, n • x = 0 → x = 0) :
    ∃ b : Module.Basis (Fin r) (ZMod n) (Modn n M), ∀ i, b i = Modn.mk n (y i) := by
  let T := torsion ℤ M
  let c : M →+ (Fin r → ℤ) := (hy.basis.equivFun.toLinearMap.comp T.mkQ).toAddMonoidHom
  have cs : Surjective c := hy.basis.equivFun.surjective.comp T.mkQ_surjective
  let c' : M →+ (Fin r → ZMod n) :=
    { toFun := fun x i => c x i
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp }
  let d := Modn.liftₗ n c'
  have ds : Surjective d := by
    intro v
    choose w hw using fun i => ZMod.intCast_surjective (v i)
    obtain ⟨x, hx⟩ := cs w
    refine ⟨Modn.mk n x, funext fun i => ?_⟩
    change ↑(c x i) = v i
    rw [hx, hw]
  have di : Injective d := by
    apply (injective_iff_map_eq_zero d).mpr
    intro a
    obtain ⟨x, rfl⟩ := Modn.mk_surjective n a
    intro hx
    choose w hw using fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd (c x i) n).mp
      (congrFun hx i)
    obtain ⟨v, hv⟩ := cs w
    have ht : x - n • v ∈ T := by
      have : c (x - n • v) = 0 := by
        rw [map_sub, map_nsmul, hv, sub_eq_zero]
        ext i
        rw [Pi.smul_apply, nsmul_eq_mul, hw]
      change hy.basis.equivFun (T.mkQ _) = 0 at this
      rw [EmbeddingLike.map_eq_zero_iff, ← LinearMap.mem_ker, ker_mkQ] at this
      exact this
    have : Finite T := finite_torsion M
    have hs : Surjective (nsmulAddMonoidHom (α := T) n) := by
      apply Finite.surjective_of_injective
      rw [injective_iff_map_eq_zero]
      exact fun x hx => Subtype.ext (hn x (congrArg Subtype.val hx))
    obtain ⟨u, hu⟩ := hs ⟨_, ht⟩
    exact (Modn.mk_eq_zero ..).mpr
      ⟨u + v, by rw [smul_add, ← eq_sub_iff_add_eq]; exact congrArg Subtype.val hu⟩
  let e := LinearEquiv.ofBijective d ⟨di, ds⟩
  refine ⟨Module.Basis.ofEquivFun e, fun i => ?_⟩
  apply (Module.Basis.ofEquivFun e).equivFun.injective
  ext j
  rw [Module.Basis.equivFun_self, Module.Basis.equivFun_ofEquivFun]
  change _ = (↑(hy.basis.equivFun (T.mkQ (y i)) j) : ZMod n)
  rw [← hy.basis_apply, Module.Basis.equivFun_self]
  split <;> simp

end IsMWBasis

namespace AV

variable {K : Type} [Field K] [NumberField K] (A : AV K)

theorem finrank_shortMW {p : ℕ} [Fact p.Prime] (hn : ∀ x : A.pts K, p • x = 0 → x = 0) :
    Module.finrank (ZMod p) (A.ShortMW p) = A.rank := by
  have := A.mordellWeil K
  obtain ⟨y, hy⟩ := A.exists_isMWBasis
  obtain ⟨b, -⟩ := hy.exists_basis_modn hn
  rw [Module.finrank_eq_nat_card_basis b, Nat.card_fin]

end AV

namespace AV

section

variable {K : Type} [Field K] [CharZero K] (A : AV K) (ℓ : ℕ) [Fact ℓ.Prime]

/-- If some central scalar acts nontrivially, Kummer translations jointly
separate R. The usual proof of Sah's lemma, applied to the Kummer cocycle. -/
theorem translation_joint (σ : GalAbs K) (c : ZMod ℓ)
    (hσ : ∀ v, A.ρₙ ℓ σ v = c • v) (hc : c ≠ 1)
    (x : A.ShortMW ℓ) (hx : ∀ k, A.translation ℓ k x = 0) : x = 0 := by
  obtain ⟨x, rfl⟩ := Modn.mk_surjective ℓ x
  obtain ⟨z, hz⟩ := A.exists_part ℓ x
  let d (f : GalAbs K) := A.bump ℓ f hz
  have eq (f g : GalAbs K) (he : A.ρₙ ℓ f = A.ρₙ ℓ g) : d f = d g := by
    let k : (A.ρₙ ℓ).ker := ⟨f * g⁻¹, MonoidHom.mem_ker.mpr
      (by rw [map_mul, map_inv, he, mul_inv_cancel])⟩
    have hg : ℓ • (g • z) = A.extend K _ x := by rw [smul_comm, hz, GS.smul_extend]
    have t := A.translation_mk ℓ k hg
    rw [hx] at t
    have e := (sub_eq_zero.mp t.symm)
    change (f * g⁻¹) • (g • z) = _ at e
    rw [mul_smul, inv_smul_smul] at e
    exact Subtype.ext (congrArg (· - z) e)
  have mul (f g : GalAbs K) : d (f*g) = A.ρₙ ℓ f (d g) + d f := by
    apply Subtype.ext
    change (f*g) • z - z = f • (g • z - z) + (f • z - z)
    rw [mul_smul, smul_sub]
    abel
  let v := (c-1)⁻¹ • d σ
  have cv : (c-1) • v = d σ := smul_inv_smul₀ (sub_ne_zero.mpr hc) _
  have fixed (f : GalAbs K) : f • (z - v.val) = z - v.val := by
    have h : A.ρₙ ℓ (σ*f) = A.ρₙ ℓ (f*σ) := by
      rw [map_mul, map_mul]
      refine LinearEquiv.ext fun w => ?_
      change A.ρₙ ℓ σ (A.ρₙ ℓ f w) = A.ρₙ ℓ f (A.ρₙ ℓ σ w)
      rw [hσ, hσ, map_smul]
    have hs := eq _ _ h
    rw [mul, mul, hσ] at hs
    have e : d f = A.ρₙ ℓ f v - v := by
      apply smul_right_injective _ (sub_ne_zero.mpr hc)
      dsimp only
      rw [smul_sub, ← map_smul, cv, sub_smul, one_smul]
      rw [sub_eq_sub_iff_add_eq_add]
      exact hs
    have e' : f • z - z = f • v.val - v.val := congrArg Subtype.val e
    rw [smul_sub]
    rw [sub_eq_sub_iff_add_eq_add] at e' ⊢
    exact e'.trans (add_comm ..)
  obtain ⟨u, hu⟩ := A.gal_descend _ fixed
  refine (Modn.mk_eq_zero ..).mpr ⟨u, A.extend_injective K (AlgebraicClosure K) ?_⟩
  rw [map_nsmul, hu, smul_sub, hz, ntors.smul_val, sub_zero]

end

end AV

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
