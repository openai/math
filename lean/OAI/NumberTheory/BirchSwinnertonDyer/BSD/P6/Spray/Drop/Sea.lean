module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop.Brine.Pour
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.Analysis.Normed.Field.Dense
import Mathlib.Analysis.Normed.Field.Instances

/-!
# The completed algebraic closure and the lift group
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common.Hodge BSD.Modular.Geo Filter Topology
open scoped LaurentSeries PowerSeries

namespace BSD.P6.Spray.Drop

variable {p : Nat.Primes}

namespace SeaPkg

structure Package (p : Nat.Primes) where
  K : Type
  [field : NontriviallyNormedField K]
  [complete : CompleteSpace K]
  [alg : NormedAlgebra (Brine p) K]
  [ultra : IsUltrametricDist K]
  [ac : IsAlgClosed K]
  dense : Dense {x : K | IsAlgebraic (Brine p) x}

open UniformSpace

private def fromAC (E : Type) [NontriviallyNormedField E]
    [NormedAlgebra (Brine p) E] [Algebra.IsAlgebraic (Brine p) E] [IsAlgClosed E] :
    Package p :=
  let K := Completion E
  letI : NontriviallyNormedField K := {
    non_trivial := by
      obtain ⟨x, hx⟩ := NormedField.exists_one_lt_norm E
      exact ⟨algebraMap _ _ x, by rwa [norm_algebraMap']⟩ }
  have : CharZero K := charZero_of_injective_ringHom (algebraMap (Brine p) K).injective
  have : IsUltrametricDist K := by
    rw [isUltrametricDist_iff_forall_norm_natCast_le_one]
    intro n; rw [← map_natCast (algebraMap (Brine p) K), norm_algebraMap']
    exact IsUltrametricDist.norm_natCast_le_one _ _
  { K := K
    ac := IsAlgClosed.of_denseRange (K := E) Completion.denseRange_coe
    dense := (show DenseRange (algebraMap E K) from Completion.denseRange_coe).mono (by
      rintro _ ⟨x, rfl⟩
      exact (Algebra.IsAlgebraic.isAlgebraic x).algHom (IsScalarTower.toAlgHom _ E K)) }

opaque pkg (p : Nat.Primes) : Package p :=
  let E := AlgebraicClosure (Brine p)
  letI := spectralNorm.nontriviallyNormedField (Brine p) E
  letI := spectralNorm.normedAlgebra (Brine p) E
  fromAC E

end SeaPkg
open SeaPkg

def Sea (p : Nat.Primes) := (pkg p).K

namespace Sea

instance : NontriviallyNormedField (Sea p) := (pkg p).field
instance : CompleteSpace (Sea p) := (pkg p).complete
instance : IsUltrametricDist (Sea p) := (pkg p).ultra
instance : IsAlgClosed (Sea p) := (pkg p).ac
instance : NormedAlgebra (Brine p) (Sea p) := (pkg p).alg

theorem dense : Dense {x : Sea p | IsAlgebraic (Brine p) x} := (pkg p).dense

local notation "φ" => algebraMap (Brine p) (Sea p)

instance : CharZero (Sea p) := charZero_of_injective_ringHom (φ).injective

instance : Algebra (Rift p) (Sea p) := ((φ).comp (algebraMap _ _)).toAlgebra
instance : NormedAlgebra (Cp p) (Sea p) := .restrictScalars _ (Brine p) _
instance : NormedAlgebra ℚ_[p] (Sea p) := .restrictScalars _ (Brine p) _
instance : IsScalarTower (Rift p) (Brine p) (Sea p) := .of_algebraMap_eq' rfl
instance : IsScalarTower (Cp p) (Brine p) (Sea p) := .of_algebraMap_eq' rfl
instance : IsScalarTower (Cp p) (Rift p) (Sea p) := .of_algebraMap_eq' rfl
instance : IsScalarTower ℚ_[p] (Brine p) (Sea p) := .of_algebraMap_eq' rfl
instance : IsScalarTower ℚ_[p] (Cp p) (Sea p) := .of_algebraMap_eq' rfl
instance : IsScalarTower ℚ_[p] (Rift p) (Sea p) := .of_algebraMap_eq' rfl

def S (p : Nat.Primes) : Sea p := algebraMap _ _ (Brine.S p)
@[simp] lemma brine_S : φ (Brine.S p) = S p := rfl
@[simp] lemma rift_X : algebraMap (Rift p) (Sea p) Rift.X = S p := rfl
@[simp] lemma norm_S : ‖S p‖ = 1 := by rw [S, norm_algebraMap', Brine.norm_S]
@[simp] lemma S_ne_zero : S p ≠ 0 := norm_ne_zero_iff.mp (by simp)
@[simp] lemma norm_rift (x : Rift p) : ‖algebraMap _ (Sea p) x‖ = ‖x‖ := by
  rw [IsScalarTower.algebraMap_apply _ (Brine p), norm_algebraMap', Brine.norm_rift]

lemma injective_rift : Function.Injective (algebraMap (Rift p) (Sea p)) :=
  (AddMonoidHomClass.isometry_of_norm _ norm_rift).injective

def wind (p : Nat.Primes) : Subgroup (Gp p × (Sea p ≃+* Sea p)) where
  carrier := {g | Isometry g.2 ∧
    ∀ x : Brine p, g.2 (algebraMap _ _ x) = algebraMap _ _ (g.1 • x)}
  one_mem' := ⟨isometry_id, fun x => congrArg (algebraMap _ (Sea p)) (one_smul (Gp p) x).symm⟩
  mul_mem' := by
    rintro g h ⟨ga, gb⟩ ⟨ha, hb⟩
    refine ⟨ga.comp ha, fun x => ?_⟩
    change g.2 (h.2 _) = algebraMap _ _ ((g.1*h.1) • x)
    rw [hb, gb, mul_smul]
  inv_mem' := by
    rintro g ⟨ga, gb⟩
    refine ⟨?_, fun x => ?_⟩
    · change Isometry g.2.symm
      intro x y; rw [← ga.edist_eq]; simp
    · change g.2.symm _ = algebraMap _ _ (g.1⁻¹ • x)
      apply g.2.injective
      rw [RingEquiv.apply_symm_apply, gb, smul_inv_smul]

end Sea

/-- Group of isometries lifting the local Galois action. -/
def Zephyr (p : Nat.Primes) : Type := Sea.wind p

namespace Zephyr

instance : Group (Zephyr p) := inferInstanceAs (Group (Sea.wind p))

def res : Zephyr p →* Gp p where
  toFun g := g.1.1
  map_one' := rfl
  map_mul' _ _ := rfl

instance : MulSemiringAction (Zephyr p) (Sea p) where
  smul g := g.1.2
  smul_zero _ := map_zero _
  smul_one _ := map_one _
  smul_add _ := map_add _
  smul_mul _ := map_mul _
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

lemma isometry (g : Zephyr p) : Isometry (fun x : Sea p => g • x) := g.2.1

@[simp] lemma norm_smul (g : Zephyr p) (x : Sea p) : ‖g • x‖ = ‖x‖ :=
  g.isometry.norm_map_of_map_zero (smul_zero _) x

lemma smul_brine (g : Zephyr p) (x : Brine p) :
    g • algebraMap _ (Sea p) x = algebraMap _ _ (g.res • x) := g.2.2 x

lemma smul_rift (g : Zephyr p) (x : Rift p) :
    g • algebraMap _ (Sea p) x = algebraMap _ _ (g.res • x) := by
  simp only [IsScalarTower.algebraMap_apply (Rift p) (Brine p) (Sea p),
    smul_brine, Brine.smul_rift]

lemma smul_cp (g : Zephyr p) (x : Cp p) :
    g • algebraMap _ (Sea p) x = algebraMap _ _ (g.res • x) := by
  simp only [IsScalarTower.algebraMap_apply (Cp p) (Brine p) (Sea p),
    smul_brine, Brine.smul_algebraMap]

@[simp] lemma smul_qp (g : Zephyr p) (x : ℚ_[p]) :
    g • algebraMap _ (Sea p) x = algebraMap _ _ x := by
  rw [IsScalarTower.algebraMap_apply _ (Cp p), smul_cp,
    IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p), Cp.smul_algebraMap, AlgEquiv.commutes]

@[simp] lemma smul_S (g : Zephyr p) : g • Sea.S p = Sea.S p := by
  rw [Sea.S, smul_brine, Brine.smul_S]

/-! ### Supply of lifts -/

local notation "φ" => algebraMap (Brine p) (Sea p)

private lemma dense_image {K : Type*} [Field K] [IsAlgClosed K] (v : Brine p →+* K)
    (f : K →+* Sea p) (h : ∀ x, φ x = f (v x)) : DenseRange f := by
  let := v.toAlgebra
  let := f.toAlgebra
  have : IsScalarTower (Brine p) K (Sea p) := IsScalarTower.of_algebraMap_eq h
  refine Sea.dense.mono ?_
  intro x hx
  have : x ∈ algebraicClosure K (Sea p) :=
    mem_algebraicClosure_iff.mpr (IsAlgebraic.tower_top K hx)
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure K _),
    IntermediateField.mem_bot] at this
  exact this

private lemma specs {K : Type*} [Field K] [IsAlgClosed K] [Algebra (Brine p) K]
    [Algebra.IsAlgebraic (Brine p) K] (g : Gp p)
    (f : K →+* Sea p) (h : ∀ x, f (algebraMap _ _ x) = φ (g • x)) :
    DenseRange f ∧ ∀ x, ‖f x‖ = spectralNorm (Brine p) K x := by
  refine ⟨dense_image ((algebraMap _ _).comp
    (MulSemiringAction.toRingHom _ _ g⁻¹)) f ?_, ?_⟩
  · intro x; change _ = f (algebraMap _ _ (g⁻¹ • x)); rw [h, smul_inv_smul]
  · exact spectralNorm_unique_field_norm_ext
      (f := (NormedField.toAbsoluteValue _).comp f.injective) fun x => by
        change ‖f _‖ = _
        rw [h, norm_algebraMap', Brine.norm_gq]

private lemma extend_ac {K : Type*} [Field K] [IsAlgClosed K] [Algebra (Brine p) K]
    [Algebra.IsAlgebraic (Brine p) K] (g : Gp p) (u v : K →+* Sea p)
    (hu : ∀ x, u (algebraMap _ _ x) = φ x)
    (hv : ∀ x, v (algebraMap _ _ x) = φ (g • x)) :
    ∃ z : Zephyr p, z.res = g ∧ ∀ x, z • u x = v x := by
  obtain ⟨du, nu⟩ := specs 1 u (by simpa)
  obtain ⟨dv, nv⟩ := specs g v hv
  let := spectralNorm.nontriviallyNormedField (Brine p) K
  have iu := AddMonoidHomClass.isometry_of_norm u nu
  have iv := AddMonoidHomClass.isometry_of_norm v nv
  let f := IsDenseInducing.extendRingHom iu.isUniformInducing du iv.uniformContinuous
  have cf : Continuous f :=
    (uniformContinuous_uniformly_extend iu.isUniformInducing du iv.uniformContinuous).continuous
  have hf (x) : f (u x) = v x :=
    (iu.isUniformInducing.isDenseInducing du).extend_eq iv.continuous x
  have hi := AddMonoidHomClass.isometry_of_norm f (fun x => by
    refine du.induction_on x (isClosed_eq cf.norm continuous_norm) ?_
    intro a; rw [hf, nu, nv])
  have hs : Function.Surjective f := fun y =>
    dv.induction_on y hi.isClosedEmbedding.isClosed_range fun x => ⟨_, hf x⟩
  refine ⟨⟨(g, RingEquiv.ofBijective f ⟨hi.injective, hs⟩), hi, ?_⟩, rfl, hf⟩
  intro x; change f _ = _
  rw [← hu, hf, hv]

/-- Extend a relabeling on any algebraic extension. -/
theorem extend {K : Type*} [Field K] [Algebra (Brine p) K] [Algebra.IsAlgebraic (Brine p) K]
    (g : Gp p) (u v : K →+* Sea p)
    (hu : ∀ x, u (algebraMap _ _ x) = φ x)
    (hv : ∀ x, v (algebraMap _ _ x) = φ (g • x)) :
    ∃ z : Zephyr p, z.res = g ∧ ∀ x, z • u x = v x := by
  let L := AlgebraicClosure K
  have lift (w : K →+* Sea p) : ∃ f : L →+* Sea p, ∀ x, f (algebraMap _ _ x) = w x := by
    let := w.toAlgebra
    let f : L →ₐ[K] Sea p := IsAlgClosed.lift
    exact ⟨f.toRingHom, f.commutes⟩
  obtain ⟨a, ha⟩ := lift u
  obtain ⟨b, hb⟩ := lift v
  have : Algebra.IsAlgebraic (Brine p) L := .trans _ K _
  obtain ⟨z, hz, he⟩ := extend_ac g a b
    (fun x => by rw [IsScalarTower.algebraMap_apply _ K, ha, hu])
    (fun x => by rw [IsScalarTower.algebraMap_apply _ K, hb, hv])
  exact ⟨z, hz, fun x => by rw [← ha, he, hb]⟩

theorem surjective : Function.Surjective (res (p := p)) := by
  intro g
  obtain ⟨z, hz, -⟩ := extend g φ ((φ).comp (MulSemiringAction.toRingHom _ _ g))
    (fun _ => rfl) (fun _ => rfl)
  exact ⟨z, hz⟩

end Zephyr

namespace Rift

variable {n : ℕ} (hn : 0 < n) {t : Sea p} (ht : t ^ n = Sea.S p)
local notation "ι" => algebraMap (Rift p) (Brine p)

def pour : Rift p →ₐ[Cp p] Sea p where
  toRingHom := (Brine.pour hn ht).comp ι
  commutes' x := by
    change Brine.pour hn ht (ι _) = _
    rw [← IsScalarTower.algebraMap_apply, Brine.pour_constant, ← IsScalarTower.algebraMap_apply]

lemma norm_pour (x : Rift p) : ‖pour hn ht x‖ = ‖x‖ :=
  (Brine.norm_pour ..).trans (Brine.norm_rift _)

lemma pour_X : pour hn ht X = t := Brine.pour_S ..

lemma pour_pull (x : Rift p) : pour hn ht (pull hn x) = algebraMap _ _ x := by
  change Brine.pour hn ht (ι _) = _
  rw [← Brine.pull_rift, Brine.pour_pull, ← IsScalarTower.algebraMap_apply]

lemma pour_comp {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (he : n = k * m)
    {u : Sea p} (hu : u ^ m = Sea.S p) (he' : t ^ k = u) (x : Rift p) :
    pour hn ht (pull hk x) = pour hm hu x := by
  change Brine.pour hn ht (ι _) = _
  rw [← Brine.pull_rift]
  exact Brine.pour_comp hn ht hm hk he hu he' _

lemma smul_pour (g : Zephyr p) {u : Sea p} (hu : u ^ n = Sea.S p)
    (he : g • t = u) (x : Rift p) : g • pour hn ht x = pour hn hu (g.res • x) := by
  change _ = Brine.pour hn hu (ι _)
  rw [← Brine.smul_rift]
  exact Brine.pour_equivariant hn ht (MulSemiringAction.toRingHom _ _ g)
    _ g.smul_brine hu he _

lemma pour_rotate {u : Sea p} (hu : u ^ n = Sea.S p)
    (z : Cp p) (hz : z ^ n = 1) (he : algebraMap _ _ z * u = t)
    (x y : Rift p) (h : ∀ i, coeff i y = z ^ i * coeff i x) :
    pour hn ht x = pour hn hu y :=
  Brine.pour_rotate hn ht hu z hz (by rw [← IsScalarTower.algebraMap_apply, he]) _ _
    (fun i => by rw [Brine.coeff_rift, Brine.coeff_rift, h])

end Rift

namespace Sea
open Cardinal

lemma cardinal : #(Sea p) = 𝔠 := by
  have hc : #(Cp p) = 𝔠 :=
    (mk_congr (atPlace_exists p).choose.symm.toEquiv).trans mk_complex
  refine le_antisymm ?_
    (hc.symm.trans_le (mk_le_of_injective (algebraMap _ (Sea p)).injective))
  have hb : #(Brine p) ≤ 𝔠 := by
    have hi : Function.Injective (fun x : Brine p => fun i => Brine.coeff i x) :=
      fun _ _ h => Brine.ext (congrFun h)
    simpa [mk_arrow, hc] using mk_le_of_injective hi
  let L := algebraicClosure (Brine p) (Sea p)
  have hl : #L ≤ 𝔠 :=
    (Algebra.IsAlgebraic.cardinalMk_le_max (Brine p) L).trans
      (max_le hb aleph0_lt_continuum.le)
  have seq (x : Sea p) : ∃ f : ℕ → L, Tendsto (fun i => (f i).val) atTop (𝓝 x) := by
    obtain ⟨a, h, t⟩ := mem_closure_iff_seq_limit.mp (dense x)
    exact ⟨fun i => ⟨a i, mem_algebraicClosure_iff.mpr (h i)⟩, t⟩
  choose f hf using seq
  refine (mk_le_of_injective (f := f) (fun x y h =>
    tendsto_nhds_unique (hf x) (by rw [h]; exact hf _))).trans ?_
  simpa [mk_arrow] using power_le_power_right hl (c := ℵ₀)

theorem exists_phi {K : Type} [Field K] [Countable K]
    (i : K →+* Sea p) (j : K →+* ℂ) : ∃ φ : Sea p ≃+* ℂ, ∀ x, φ (i x) = j x :=
  exists_equiv_ext (by rw [cardinal]; exact aleph0_lt_continuum)
    (cardinal.trans mk_complex.symm) i j i.injective j.injective

end Sea
end BSD.P6.Spray.Drop

end OAI.NumberTheory.BirchSwinnertonDyer
