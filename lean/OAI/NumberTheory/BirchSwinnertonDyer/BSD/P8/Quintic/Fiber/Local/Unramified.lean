module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Local.Lift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalRam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Existence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ClosureNorm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GalDescent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FormalBase
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Impl.SpecializationImpl

/-!
# The cyclic resolution on unramified points
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Local

open BSD.Common IsLocalRing Function
open scoped LocalIntAlgebra LocalNorm

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] (n : ℕ+)

local notation "Ω" => AlgebraicClosure K
local notation "φ" => localFrob K

/-- Arithmetic degree modulo n. -/
def residueStep (g : GalAbs K) : ZMod n := (ZHat.evalMul n (localDegreeMap K g)).toAdd

lemma step_mul (g h : GalAbs K) :
    residueStep n (g * h) = residueStep n g + residueStep n h := by
  unfold residueStep; rw [map_mul, map_mul]; rfl

lemma step_inv (g : GalAbs K) :
    residueStep n g⁻¹ = -residueStep n g := by
  unfold residueStep; rw [map_inv, map_inv]; rfl

lemma step_frob : residueStep n φ = 1 := by
  unfold residueStep; rw [localDegreeMap_frob]; exact map_one (ZHat.eval n)

lemma step_pow (i : ℕ) : residueStep n (φ ^ i) = (i : ZMod n) := by
  induction i with
  | zero => simp [residueStep]
  | succ i ih => rw [pow_succ, step_mul, ih, step_frob, Nat.cast_succ]

lemma factor_step_zero (g : GalAbs K) (hg : residueStep n g = 0) :
    ∃ h i, i ∈ localInertia K ∧ g = h ^ (n : ℕ) * i := by
  obtain ⟨x, hx⟩ := (evalMul_eq_one_iff n (localDegreeMap K g)).mp hg
  obtain ⟨h, rfl⟩ := localDegreeMap_surjective K x
  refine ⟨h, _, ?_, (mul_inv_cancel_left _ _).symm⟩
  exact localDegreeMap_eq_one_iff.mp (by rw [map_mul, map_inv, map_pow, hx, inv_mul_cancel])

variable (K) in
/-- Points over the unramified extension of degree n. -/
def Here {M : Type*} [MulAction (GalAbs K) M] (x : M) : Prop :=
  ∀ g : GalAbs K, residueStep n g = 0 → g • x = x

lemma Here.eq {n : ℕ+} {M : Type*} [MulAction (GalAbs K) M] {x : M}
    (hx : Here K n x) (g h : GalAbs K) (e : residueStep n g = residueStep n h) :
    g • x = h • x := by
  have a := hx (h⁻¹ * g) (by rw [step_mul, step_inv, e, neg_add_cancel])
  simpa [← mul_smul] using congrArg (h • ·) a

section

open BSD.Common.Neron

attribute [-instance] ResidueField.algebraOfIsIntegral
attribute [local instance] LocalInt.scalarTower_trans

local notation "E" => LocalFld.ur K n

lemma fix_step (g : GalAbs K) : residueStep n g = 0 ↔ g ∈ (E).fixingSubgroup := by
  rw [LocalFld.fixing_ur]
  exact Iff.rfl

lemma here_iff (G : GS K) (x : G.pts Ω) :
    Here K n x ↔ ∃ y, G.extend E Ω y = x := by
  constructor
  · intro h
    exact G.gal_descend_of_tower x (fun σ => h _ ((fix_step n _).mpr
      (fun z => σ.commutes z)))
  · rintro ⟨y, rfl⟩ g hg
    rw [GS.smul_pts, GS.extend, GS.mapPts_mapPts]
    congr 2
    exact AlgHom.ext fun z => ((fix_step n _).mp hg) z

variable (K) in
abbrev τ := (φ).restrictNormal E

lemma τ_ext (x : E) :
    (τ K n x : Ω) = φ x :=
  (φ).restrictNormal_commutes E x

lemma ext_τ (G : GS K) (y : G.pts E) :
    G.extend E Ω (G.mapPts (τ K n).toAlgHom y) = φ • G.extend E Ω y := by
  rw [GS.smul_pts, GS.extend, GS.mapPts_mapPts, GS.mapPts_mapPts]
  exact congrArg (G.mapPts · y) (AlgHom.ext (τ_ext n))

lemma ex_τ_int :
    ∃ σ : LocalInt E →ₐ[LocalInt K] LocalInt E, ∀ x, (σ x : E) = τ K n x :=
  ⟨{ toFun := fun x => ⟨τ K n x, (norm_algHom (τ K n).toAlgHom x).trans_le x.prop⟩
     map_zero' := Subtype.ext (map_zero _)
     map_one' := Subtype.ext (map_one _)
     map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
     map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
     commutes' := fun x => Subtype.ext ((τ K n).commutes x.val) }, fun _ => rfl⟩

lemma adic (π : LocalInt K) (hπ : Ideal.span {π} = maximalIdeal _) :
    IsAdicComplete (Ideal.span {π}) (LocalInt K) := by
  have hv := (LocalFld.span_eq_maximalIdeal K).mp hπ
  exact isAdicComplete_principal_localInt _
    (by intro h; rw [h, map_zero] at hv; exact WithZero.exp_ne_zero hv.symm)
    (LocalInt.mem_maximalIdeal_iff.mp (by rw [← hπ]; exact Ideal.mem_span_singleton_self π))

lemma τ_int_period
    (σ : LocalInt E →ₐ[LocalInt K] LocalInt E) (hσ : ∀ x, (σ x : E) = τ K n x) :
    σ.toRingHom ^ (n : ℕ) = 1 := by
  let f (x : LocalInt E) : Ω := (x : E)
  have hf x : φ (f x) = f (σ x) := (τ_ext n _).symm.trans (congrArg Subtype.val (hσ x).symm)
  exact RingHom.ext fun x => by
    have it (i : ℕ) : (φ ^ i) (f x) = f ((σ.toRingHom ^ i) x) := by
      induction i with
      | zero => rw [pow_zero, pow_zero]; rfl
      | succ i ih =>
        rw [pow_succ', pow_succ']
        exact (congrArg φ ih).trans (hf _)
    exact Subtype.ext (Subtype.ext ((it n).symm.trans
      (((fix_step n _).mp (by rw [step_pow, ZMod.natCast_self])) (x : E))))

lemma resolves_integral (G : GS (LocalInt K)) [G.IsSmooth] [G.FiniteType]
    (ht : n.val.Coprime (((G.bc (residue _)).neutralι).onPts (LocalRes K)).range.index)
    (σ : LocalInt E →ₐ[LocalInt K] LocalInt E) (hσ : ∀ x, (σ x : E) = τ K n x) :
    Resolves n (G.mapPts σ) := by
  let f (x : LocalInt E) : Ω := (x : E)
  have hf x : φ (f x) = f (σ x) := (τ_ext n _).symm.trans (congrArg Subtype.val (hσ x).symm)
  have hp := τ_int_period n σ hσ
  have hr (x : LocalInt E) :
      residue _ (σ x) = residue _ x ^ Nat.card (LocalRes K) := by
    let i := algebraMap (LocalRes E) (LocalRes Ω)
    let j := algebraMap (LocalInt E) (LocalInt Ω)
    apply i.injective
    rw [map_pow]
    change residue _ (j (σ x)) = (residue _ (j x)) ^ _
    rw [show j (σ x) = φ • j x from Subtype.ext (hf x).symm, LocalInt.residue_smul]
    exact (isLocalArithFrob_iff_residue K φ).mp (localFrob_spec K) _
  obtain ⟨u, hu⟩ := LocalFld.exists_uniformizer K
  let π := algebraMap (LocalInt K) (LocalInt E) u
  have hπ : Ideal.span {π} = maximalIdeal _ := by
    rw [LocalFld.span_eq_maximalIdeal]
    refine (LocalFld.val_algebraMap K E u).trans ?_
    rw [LocalFld.localRam_ur, pow_one, hu]
  have := adic π hπ
  exact resolves_points_coprime _ σ hp hr (LocalFld.localDeg_ur K n)
    ht π (σ.commutes u) hπ

lemma resolves_int_coprime (A : AV K) (ht : n.val.Coprime A.localTamagawa)
    (σ : LocalInt E →ₐ[LocalInt K] LocalInt E) (hσ : ∀ x, (σ x : E) = τ K n x) :
    Resolves n (A.localNeron.scheme.mapPts σ) := by
  exact resolves_integral n _ ht σ hσ

lemma resolves_ur_coprime (A : AV K) (ht : n.val.Coprime A.localTamagawa) :
    Resolves n (A.toGS.mapPts (τ K n).toAlgHom) := by
  obtain ⟨σ, hσ⟩ := ex_τ_int (K := K) n
  have h := resolves_int_coprime n A ht σ hσ
  exact h.of_iso (Impl.generic A E)
    (Impl.generic_map A E E (τ K n).toAlgHom.toRingHom (RingHom.ext (τ K n).commutes)
      σ.toRingHom (RingHom.ext σ.commutes) (RingHom.ext hσ))
    ⟨Impl.generic_injective A E, Impl.generic_surjective A E⟩

lemma solves_d_coprime (A : AV K) (ht : n.val.Coprime A.localTamagawa)
    (b : Bool) (x : A.pts Ω) (hx : Here K n x)
    (h : d n (A.toGS.mapPts (φ).toAlgHom) (!b) x = 0) :
    ∃ y, Here K n y ∧ d n (A.toGS.mapPts (φ).toAlgHom) b y = x := by
  obtain ⟨x, rfl⟩ := (here_iff ..).mp hx
  let f := A.toGS.extend E Ω
  let α : AddMonoid.End _ := A.toGS.mapPts (τ K n).toAlgHom
  let β : AddMonoid.End _ := A.toGS.mapPts (φ).toAlgHom
  have hf z : f (α z) = β (f z) := ext_τ n _ z
  obtain ⟨y, hy⟩ := resolves_ur_coprime n A ht b x (A.toGS.extend_injective _ _
    ((map_d n f hf (!b) x).trans (h.trans (map_zero f).symm)))
  exact ⟨f y, (here_iff ..).mpr ⟨_, rfl⟩, (map_d n f hf b y).symm.trans (congrArg f hy)⟩

lemma resolves_int (A : AV K) (ht : A.localTamagawa = 1)
    (σ : LocalInt E →ₐ[LocalInt K] LocalInt E) (hσ : ∀ x, (σ x : E) = τ K n x) :
    Resolves n (A.localNeron.scheme.mapPts σ) := by
  exact resolves_int_coprime n A (by rw [ht]; exact Nat.coprime_one_right _) σ hσ

lemma resolves_ur (A : AV K) (ht : A.localTamagawa = 1) :
    Resolves n (A.toGS.mapPts (τ K n).toAlgHom) := by
  exact resolves_ur_coprime n A (by rw [ht]; exact Nat.coprime_one_right _)

lemma solves_d (A : AV K) (ht : A.localTamagawa = 1)
    (b : Bool) (x : A.pts Ω) (hx : Here K n x)
    (h : d n (A.toGS.mapPts (φ).toAlgHom) (!b) x = 0) :
    ∃ y, Here K n y ∧ d n (A.toGS.mapPts (φ).toAlgHom) b y = x := by
  exact solves_d_coprime n A (by rw [ht]; exact Nat.coprime_one_right _) b x hx h

end

/-- Twisted-cyclic trace witness. -/
lemma trace (A : AV K) (ht : A.localTamagawa = 1)
    (x : A.pts Ω) (hx : ∀ g : GalAbs K, g • x = x) :
    ∃ y : ZMod n → A.pts Ω, ∑ i, y i = x ∧
      ∀ (g : GalAbs K) i, g • y i = y (i + residueStep n g) := by
  obtain ⟨z, hz, e⟩ := solves_d n A ht false x (fun g _ => hx g)
    (sub_eq_zero.mpr (hx φ))
  let y (i : ZMod n) := φ ^ i.val • z
  have hy (g : GalAbs K) i : g • y i = y (i + residueStep n g) := by
    unfold y; rw [← mul_smul]; apply hz.eq
    rw [step_mul, step_pow, step_pow, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_comm]
  refine ⟨y, ?_, hy⟩
  rw [← e, tr_apply]
  let f : AddMonoid.End _ := A.toGS.mapPts (φ).toAlgHom
  have ev (j : ℕ) : φ ^ j • z = (f ^ j) z := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', mul_smul, ih, pow_succ']; rfl
  exact Finset.sum_nbij' ZMod.val Nat.cast
    (fun i _ => Finset.mem_range.mpr i.val_lt)
    (fun _ _ => Finset.mem_univ _)
    (fun i _ => ZMod.natCast_zmod_val i)
    (fun _ h => ZMod.val_natCast_of_lt (Finset.mem_range.mp h))
    (fun i _ => ev i.val)

/-- Quadratic Hilbert 90. -/
lemma difference (A : AV K) (ht : A.localTamagawa = 1)
    (x : A.pts Ω) (hx : Here K 2 x) (hf : φ • x = -x) :
    ∃ y : A.pts Ω, ∀ g : GalAbs K, g • y - y = if residueStep 2 g = 0 then 0 else x := by
  let f : AddMonoid.End _ := A.toGS.mapPts (φ).toAlgHom
  have h : d 2 f false x = 0 := by
    rw [tr_apply, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
    change x + φ • x = 0
    rw [hf, add_neg_cancel]
  obtain ⟨y, hy, e⟩ := solves_d 2 A ht true x hx h
  refine ⟨y, fun g => ?_⟩
  split_ifs with s
  · rw [hy _ s, sub_self]
  · have : residueStep 2 g = residueStep 2 φ := by
      rw [step_frob]; exact (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ s
    rw [hy.eq _ _ this]
    exact e

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Local
