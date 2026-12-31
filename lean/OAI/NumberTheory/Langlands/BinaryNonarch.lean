module

public import OAI.NumberTheory.Langlands.RS.Binary.BinaryLocal
public import OAI.NumberTheory.Langlands.RS.LocalTest
public import OAI.NumberTheory.Langlands.FiniteRS.PairAPI
public import OAI.NumberTheory.Langlands.BZ.Classification
public import OAI.NumberTheory.Langlands.BZ.Lower
public import OAI.NumberTheory.Langlands.SphericalClassification
import OAI.NumberTheory.Langlands.BZ.OccursBasic
import OAI.NumberTheory.Langlands.FiniteRS.PairProof.PairRootProof
import OAI.NumberTheory.Langlands.BZ.IrredTwist
import OAI.NumberTheory.Langlands.BZ.LowerBasic
import OAI.NumberTheory.Langlands.BZ.CompactProducts
import OAI.NumberTheory.Langlands.HilbDual.GenericIff
import OAI.NumberTheory.Langlands.MGL.Congruence

/-! Nonarchimedean packet via lower induction. -/

public section

namespace OAI.NumberTheory.Langlands

open BZ Filter MGL _root_.Topology

variable {a b n : ℕ} {K : Type} [NontriviallyNormedField K] [LocalFld K]
  [IsUltrametricDist K]

private lemma cutoff (P : Subgroup (MGL n K)) (U : Set (MGL n K)) (hU : IsOpen U)
    (hU' : ∀ (p : P) g, g ∈ U → p.val * g ∈ U) (x) (hx : x ∈ U) :
    ∃ t : MGL n K → ℝ, Continuous t ∧ (∀ (p : P) g, t (p.val * g) = t g) ∧
      (∀ g, t g ≠ 0 → g ∈ U) ∧ t x ≠ 0 ∧
      ∀ᶠ k in 𝓝 (1 : MGL n K), ∀ g, t (g*k) = t g := by
  classical
  obtain ⟨m, -, hm⟩ := (basis_congrK n K).mem_iff.mp
    ((continuous_const.mul continuous_id).tendsto 1
      (hU.mem_nhds (show x * 1 ∈ U from by simpa)))
  let H := congrK n K m
  let D (g : MGL n K) := ∀ k ∈ H, g * k ∈ U
  let t (g) : ℝ := if D g then 1 else 0
  have left (p : P) {g} (h : D g) : D (p.val * g) :=
    fun k hk => by rw [mul_assoc]; exact hU' p _ (h k hk)
  have right {k} (hk : k ∈ H) {g} (h : D g) : D (g*k) :=
    fun l hl => by rw [mul_assoc]; exact h _ (H.mul_mem hk hl)
  have hr : ∀ᶠ k in 𝓝 (1 : MGL n K), ∀ g, t (g*k) = t g := by
    filter_upwards [(basis_congrK n K).mem_of_mem (i := m) trivial] with k hk g
    have e : D (g*k) ↔ D g :=
      ⟨fun h => by simpa using right (H.inv_mem hk) h, right hk⟩
    simp [t, e]
  refine ⟨t, continuous_iff_continuousAt.2 ?_, ?_, ?_, ?_, hr⟩
  · intro g
    have h : Tendsto (fun y => g⁻¹ * y) (𝓝 g) (𝓝 1) := by
      simpa using (show Continuous (fun y => g⁻¹ * y) from
        continuous_const.mul continuous_id).tendsto g
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [h.eventually hr] with y hy using by simpa using hy g
  · intro p g
    have e : D (p.val*g) ↔ D g :=
      ⟨fun h => by simpa using left p⁻¹ h, left p⟩
    simp [t, e]
  · intro g hg
    have : D g := by simpa [t] using hg
    simpa using this 1 H.one_mem
  · simpa [t] using (show D x from fun k hk => hm hk)

private theorem lower_multiplier (h : a+b = n) (π : SmRep (MGL a K))
    (τ : SmRep (MGL b K)) (t : MGL n K → ℝ)
    (ht : ∀ (p : (Blocks.bin a b h).lower K) g, t (p.val * g) = t g)
    (hs : ∀ᶠ k in 𝓝 (1 : MGL n K), ∀ g, t (g*k) = t g)
    (x : lowerProdAt h π τ) :
    ∃ y, ∀ g, lowerEval h π τ g y = (t g : ℂ) • lowerEval h π τ g x := by
  refine ⟨mkLower h π τ (fun g => (t g : ℂ) • lowerEval h π τ g x) ?_ ?_ ?_,
    fun g => lowerEval_mkLower ..⟩
  · intro u hu g
    have et := ht ⟨u, Blocks.lowerUnipotent_le_lower _ hu⟩ g
    dsimp only at et
    rw [et, lowerEval_unipotent h π τ hu]
  · intro m g
    have et := ht ⟨_, block₂_mem_lower h m⟩ g
    dsimp only at et
    rw [et, lowerEval_block, map_smul, smul_comm]
  · filter_upwards [hs, lowerEval_smooth h π τ x] with k hk he g
    rw [hk, he]

namespace RS.Binary

open RepresentationTheory.Langlands

private noncomputable abbrev twist (π : SmRep (MGL n K)) (s : ℂ) :=
  π.detTwist (.normPow K s)

private noncomputable abbrev finitePairInd (τ : SmRep (MGL a K))
    (σ : SmRep (MGL b K)) (z : ℝ) :=
  lowerProd (twist τ (left b z)) (twist σ (right a))

private lemma fixed_twist (π : SmRep (MGL n K)) (s : ℂ) {x : twist π s}
    (h : Fixed π.fiber x) :
    x ∈ (twist π s).fixed (maxK n K) := by
  rw [SmRep.mem_fixed]
  intro k hk
  rw [SmRep.detTwist_ρ, normPow_det_maxK hk, Units.val_one, one_smul]
  exact h k hk

omit [IsUltrametricDist K] in
private lemma half_mul (z : ℝ) (p : par a b K) :
    (deltaHalf (first p, second p) : ℂ)⁻¹ *
      ((LocalChar.normPow K (left b z) (det (first p)) : ℂ) *
       (LocalChar.normPow K (right a) (det (second p)) : ℂ)) =
      (weight z p : ℂ) := by
  have h : (LocalChar.normPow K (-z) (det (first p)) : ℂ) = weight z p := by
    rw [weight, Real.rpow_def_of_pos (detNorm_pos _), mul_comm, Complex.ofReal_exp,
      Complex.ofReal_mul, Complex.ofReal_neg]
    rfl
  rw [inv_mul_eq_iff_eq_mul₀ (Units.ne_zero _), ← h, deltaHalf_apply, Units.val_mul,
    left, LocalChar.normPow_add, ContinuousMonoidHom.mul_apply, Units.val_mul,
    mul_assoc, mul_comm]
  rfl

open scoped TensorProduct

variable (K) in
@[expose]
def LowerSurj : Prop :=
  ∀ (a b : ℕ) (τ : SmRep (MGL a K)) (σ : SmRep (MGL b K)),
    Function.Surjective (lowerEval rfl τ σ 1)

set_option backward.isDefEq.respectTransparency.types false in
private lemma evaluates_finitePairInd (hs : LowerSurj K)
    (τ : SmRep (MGL a K)) (σ : SmRep (MGL b K)) (z : ℝ) :
    Evaluates τ.fiber σ.fiber (algTarget ..) z (finitePairInd τ σ z).fiber := by
  let X := twist τ (left b z)
  let Y := twist σ (right a)
  let A := lowerProd X Y
  let T := algTarget τ.fiber.V σ.fiber.V
  have : DiscreteTopology A.fiber.V := A.fiber_discrete
  have : DiscreteTopology T.Vectors := algTarget_discrete ..
  let E : A.fiber.V →L[ℂ] T.Vectors := ⟨lowerEval rfl X Y 1, continuous_of_discreteTopology⟩
  have e (g x) : E (A.fiber.act g x) = lowerEval rfl X Y g x :=
    (lowerEval_ρ rfl X Y _ _ _).trans (by rw [one_mul])
  refine ⟨E, {
    continuous := A.fiber_continuous
    discrete := fun {_} => A.fiber_discrete
    equivariant := ?_
    lift := fun _ _ => hs _ _ X Y _
    lift_fixed := ?_
    cutoffs := ?_
  }⟩
  · intro p
    let d := (deltaHalf (first p, second p) : ℂ)⁻¹
    let L : T.Vectors →L[ℂ] T.Vectors :=
      ⟨d • TensorProduct.map (X.ρ (first p)) (Y.ρ (second p)), continuous_of_discreteTopology⟩
    refine ⟨L, ?_, ?_⟩
    · intro x
      have h := lowerEval_mul rfl X Y p 1 x
      rw [mul_one] at h
      exact (e _ _).trans h
    intro u w
    change d • TensorProduct.map (X.ρ (first p)) (Y.ρ (second p)) (u ⊗ₜ[ℂ] w) =
      (weight z p : ℂ) • ((τ.ρ (first p) u) ⊗ₜ[ℂ] (σ.ρ (second p) w))
    rw [TensorProduct.map_tmul, SmRep.detTwist_ρ, SmRep.detTwist_ρ,
      ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← mul_smul _ _ (_ ⊗ₜ[ℂ] _),
      smul_smul, half_mul]
  · intro _ u w hu hw
    exact exists_fixed_lower rfl X Y (fixed_twist _ _ hu) (fixed_twist _ _ hw)
  · intro U hU hU' g hg
    obtain ⟨t, ct, ht, ht', hn, hs⟩ := cutoff _ U hU hU' g hg
    refine ⟨t, ct, ht, ht', hn, ?_⟩
    intro x
    obtain ⟨y, hy⟩ := lower_multiplier rfl X Y t ht hs x
    exact ⟨y, fun k => (e _ _).trans ((hy k).trans (congrArg _ (e _ _).symm))⟩

variable [HasNonarchAdmissibility]

private noncomputable abbrev shift (π : HilbDual (MGL n K)) (s : ℂ) :=
  twist π.rep.sm s

private lemma irred_shift (π : HilbDual (MGL n K)) (s : ℂ) : (shift π s).Irred :=
  π.sm_irred.detTwist _

private lemma ofRep_shift (π : HilbDual (MGL n K)) (s : ℂ) :
    Irr.ofRep (shift π s) = π.toIrr.nu s :=
  (Irr.twist_ofRep π.sm_irred _).symm

private lemma spherical_shift [Satake.Classify] {π : HilbDual (MGL n K)}
    (h : π.Spherical) (s : ℂ) :
    (shift π s).Spherical ∧ (Irr.ofRep (shift π s)).satake = shiftedSatake π s := by
  have d := (π.spherical_toIrr.mpr h).data
  rw [← Irr.spherical_ofRep (irred_shift _ _), ofRep_shift]
  refine ⟨d.twist (LocalChar.unramified_normPow s), ?_⟩
  rw [Irr.nu, d.twist_satake (LocalChar.unramified_normPow s), h.satake_toIrr,
    FiniteRS.PairProof.normPow_uniformizer]
  rfl

private lemma eigen_pairInd [Satake.Classify]
    {τ : HilbDual (MGL a K)} {σ : HilbDual (MGL b K)}
    (ht : τ.Spherical) (hs : σ.Spherical) (z : ℝ) :
    (finitePairInd τ.rep.sm σ.rep.sm z).fiber.HasEigen
      (shiftedSatake τ (left b z) + shiftedSatake σ (right a)) := by
  rw [add_comm (shiftedSatake ..), ← (spherical_shift hs _).2, ← (spherical_shift ht _).2]
  exact Fiber.HasEigen.ofSm ((Satake.Classify.results K).prodAt (Nat.add_comm b a)
    (irred_shift ..) (irred_shift ..) (spherical_shift hs _).1 (spherical_shift ht _).1)

private lemma gamma_pairInd [FiniteRS.Theory] [SupportTheory K]
    (hn : stdCharacter K ≠ 1) (π : HilbDual (MGL n K))
    (τ : HilbDual (MGL a K)) (σ : HilbDual (MGL b K)) (z : ℝ)
    (h : (finitePairInd τ.rep.sm σ.rep.sm z).Irred) :
    FiniteRS.pairGamma (stdCharacter K) π.toIrr
      (Irr.ofRep (finitePairInd τ.rep.sm σ.rep.sm z)) =
      binaryGamma π τ σ z := by
  have hs := SupportTheory.support_prodAt (h := Nat.add_comm b a)
    (Irr.occurs_ofRep h) (irred_shift σ (right a)) (irred_shift τ (left b z))
  rw [ofRep_shift, ofRep_shift, add_comm (Irr.support _)] at hs
  rw [FiniteRS.Factors.symm hn, FiniteRS.Factors.support hn, hs,
    Multiset.map_add, Multiset.prod_add,
    ← FiniteRS.Factors.support hn, ← FiniteRS.Factors.support hn,
    FiniteRS.Factors.nu hn, FiniteRS.Factors.nu hn,
    FiniteRS.Factors.symm hn τ.toIrr, FiniteRS.Factors.symm hn σ.toIrr,
    binaryGamma, pairGamma_nonarch, pairGamma_nonarch]

omit [HasNonarchAdmissibility] in
private lemma pairL_splice [FiniteRS.PairRoots K] (p t u x : Irr K) (w z : ℂ)
    (h : x.blocks = (t.nu w).blocks + (u.nu z).blocks) :
    FiniteRS.pairL p x = (FiniteRS.pairL p t).translate w * (FiniteRS.pairL p u).translate z := by
  have hb : x.blocks = ({t.nu w,u.nu z} : Multiset _).bind Irr.blocks := by simp [h]
  unfold FiniteRS.pairL
  rw [FiniteRS.PairRoots.symm, FiniteRS.PairRoots.blocks hb]
  simp only [Multiset.insert_eq_cons, Multiset.cons_bind, Multiset.singleton_bind]
  rw [MerUnits.ofRoots_add, FiniteRS.PairRoots.nu, FiniteRS.PairRoots.nu,
    FiniteRS.PairRoots.symm t, FiniteRS.PairRoots.symm u,
    MerUnits.translate_ofRoots (one_lt_resCard K),
    MerUnits.translate_ofRoots (one_lt_resCard K)]

private lemma eventually_pairInd [Classification K] [FiniteRS.PairRoots K]
    (π : HilbDual (MGL n K)) (τ : HilbDual (MGL a K)) (σ : HilbDual (MGL b K))
    (gt : τ.Generic) (gs : σ.Generic) :
    ∀ᶠ z in cofinite, (finitePairInd τ.rep.sm σ.rep.sm z).Irred ∧
      FiniteRS.pairL π.toIrr (Irr.ofRep (finitePairInd τ.rep.sm σ.rep.sm z)) =
        binaryL π τ σ z := by
  have hu := (τ.generic_iff_toIrr.mp gt).eventually_unlinked_twist (σ.generic_iff_toIrr.mp gs)
  have hi : Function.Injective (fun z => (left b z).re - (right a).re) := by
    intro x y h
    simpa [left] using h
  filter_upwards [hi.tendsto_cofinite.eventually hu] with z hz
  have hu : PairwiseUnlinked
      ((Irr.ofRep (shift σ (right a))).blocks + (Irr.ofRep (shift τ (left b z))).blocks) := by
    rw [ofRep_shift, ofRep_shift, add_comm]
    exact hz _ _ (by simp)
  obtain ⟨hr,hb⟩ := hu.prodAt_unlinked (Nat.add_comm b a) (irred_shift ..) (irred_shift ..)
  rw [ofRep_shift, ofRep_shift, add_comm (Irr.blocks _)] at hb
  exact ⟨hr, pairL_splice _ _ _ _ _ _ hb⟩

theorem nonarchPacket [MeasurableSpace K] [BorelSpace K]
    [Satake.Classify] [FiniteRS.Theory] [GK.Theory] [Classification K]
    [FiniteRS.PairRoots K] (hg : FiniteRS.GCD.Results K)
    (hn : stdCharacter K ≠ 1) (hs : LowerSurj K) :
    NonarchPacket K := by
  intro d a b _ _ π τ σ _ gt gs
  have hi := eventually_pairInd π τ σ gt gs
  have le : (cocountable : Filter ℝ) ≤ cofinite :=
    fun _ h => mem_cocountable.mpr (mem_cofinite.mp h).countable
  filter_upwards [hi.filter_mono le] with z hz
  refine ⟨_, ⟨evaluates_finitePairInd hs .., fun _ => whUnique_nonarch hz.1, ?_⟩,
    fun t s => eigen_pairInd t s _⟩
  rw [← hz.2, ← gamma_pairInd hn _ _ _ _ hz.1]
  exact pairTest_nonarch hg d (add_pos (NeZero.pos a) (NeZero.pos b)) hn π.sm_irred hz.1

end RS.Binary
end OAI.NumberTheory.Langlands
