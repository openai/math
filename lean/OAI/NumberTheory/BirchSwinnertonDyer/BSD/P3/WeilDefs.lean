module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGalois

/-!
# Local Weil group

The Weil group at `p` with topology (inertia compact and open). We define
it directly by congruence to integral powers of arithmetic Frobenius modulo
inertia; see `WeilDegree.lean` for the description by pullback of the degree map.
-/
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set Filter Topology

namespace BSD.P3

variable {p : Nat.Primes}
def weilSubgroup (p : Nat.Primes) :
    Subgroup (GalAbs ℚ_[p] × Multiplicative ℤ) where
  carrier := { x | QuotientGroup.mk' (localInertia ℚ_[p]) x.1 =
    QuotientGroup.mk' (localInertia ℚ_[p]) (localFrob ℚ_[p]) ^ x.2.toAdd }
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    dsimp only [_root_.Set.mem_ofPred_eq] at *
    rw [Prod.fst_mul, Prod.snd_mul, map_mul, hx, hy, toAdd_mul, zpow_add]
  inv_mem' {x} hx := by
    dsimp only [_root_.Set.mem_ofPred_eq] at *
    rw [Prod.fst_inv, Prod.snd_inv, map_inv, hx, toAdd_inv, zpow_neg]

/-- Weil group, with the topology making inertia an open subgroup. -/
def WeilGroup (p : Nat.Primes) := ↥(weilSubgroup p)
deriving Group, TopologicalSpace, T2Space, IsTopologicalGroup

namespace WeilGroup

/-- Projection to the local Galois group. -/
def gal : WeilGroup p →ₜ* GalAbs ℚ_[p] :=
  (ContinuousMonoidHom.fst _ _).comp ⟨(weilSubgroup p).subtype, continuous_subtype_val⟩

/-- Degree homomorphism. -/
def degree : WeilGroup p →ₜ* Multiplicative ℤ :=
  (ContinuousMonoidHom.snd _ _).comp ⟨(weilSubgroup p).subtype, continuous_subtype_val⟩

/-- Integral degree. -/
def deg (w : WeilGroup p) : ℤ := (degree w).toAdd

@[fun_prop]
lemma continuous_deg : Continuous (deg (p := p)) :=
  continuous_toAdd.comp degree.continuous

@[simp] lemma deg_one : deg (1 : WeilGroup p) = 0 := rfl
@[simp] lemma deg_mul (x y : WeilGroup p) : deg (x*y) = x.deg + y.deg := rfl
@[simp] lemma deg_inv (x : WeilGroup p) : deg x⁻¹ = -x.deg := rfl
@[simp] lemma deg_div (x y : WeilGroup p) : deg (x/y) = x.deg - y.deg := rfl
@[simp] lemma deg_zpow (x : WeilGroup p) (n : ℤ) : deg (x ^ n) = n*x.deg := by simp [deg]
@[simp] lemma deg_pow (x : WeilGroup p) (n : ℕ) : deg (x ^ n) = n*x.deg := by simp [deg]

lemma congruent (w : WeilGroup p) :
    gal w / localFrob ℚ_[p] ^ w.deg ∈ localInertia ℚ_[p] := by
  rw [← QuotientGroup.eq_iff_div_mem, QuotientGroup.mk_zpow]
  exact w.2

lemma gal_mem (w : WeilGroup p) (h : w.deg = 0) : gal w ∈ localInertia ℚ_[p] := by
  simpa [h] using w.congruent

def mk (g : GalAbs ℚ_[p]) (n : ℤ)
    (h : g / localFrob ℚ_[p] ^ n ∈ localInertia ℚ_[p]) : WeilGroup p :=
  ⟨(g, Multiplicative.ofAdd n), by
    rw [← QuotientGroup.eq_iff_div_mem, QuotientGroup.mk_zpow] at h
    exact h⟩

@[simp] lemma gal_mk (g : GalAbs ℚ_[p]) (n : ℤ) (h) : gal (mk g n h) = g := rfl
@[simp] lemma deg_mk (g : GalAbs ℚ_[p]) (n : ℤ) (h) : deg (mk g n h) = n := rfl

lemma ext {x y : WeilGroup p} (hg : gal x = gal y) (hd : deg x = deg y) : x = y :=
  Subtype.ext (Prod.ext hg (Multiplicative.toAdd.injective hd))

/-- Chosen Frobenius. -/
def frob (p : Nat.Primes) : WeilGroup p :=
  mk (localFrob _) 1 (by simp)

@[simp] lemma gal_frob : gal (frob p) = localFrob ℚ_[p] := rfl
@[simp] lemma deg_frob : deg (frob p) = 1 := rfl
@[simp] lemma deg_frob_zpow (n : ℤ) : deg (frob p ^ n) = n := by simp

lemma deg_surjective : Function.Surjective (deg (p := p)) :=
  fun n ↦ ⟨_, deg_frob_zpow n⟩

/-- Inertia inclusion. -/
def ofInertia : localInertia ℚ_[p] →ₜ* WeilGroup p where
  toFun g := mk g 0 (by simp)
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := (continuous_subtype_val.prodMk continuous_const).subtype_mk _

@[simp] lemma gal_ofInertia (g : localInertia ℚ_[p]) : gal (ofInertia g) = g := rfl
@[simp] lemma deg_ofInertia (g : localInertia ℚ_[p]) : deg (ofInertia g) = 0 := rfl

lemma exists_ofInertia_mul_frob (w : WeilGroup p) :
    ∃ i, w = ofInertia i * frob p ^ w.deg := by
  refine ⟨⟨_, w.congruent⟩, ext ?_ (by simp)⟩
  simp

open scoped LocalNorm in
lemma inertia_closed : IsClosed (localInertia ℚ_[p] : Set (GalAbs ℚ_[p])) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro σ h
  change ¬ ∀ x, ‖x‖ ≤ 1 → ‖σ x - x‖ < 1 at h
  push Not at h
  obtain ⟨x, hx, hx'⟩ := h
  have ht : Tendsto (fun τ ↦ σ⁻¹ * τ) (𝓝 σ) (𝓝 1) := by
    simpa using! (continuous_const.mul continuous_id (f := fun _ ↦ σ⁻¹)).tendsto σ
  filter_upwards [ht.eventually (gal_eventually_one x)] with τ hτ
  have e : τ x = σ x := by simpa [← AlgEquiv.mul_apply] using congrArg σ hτ
  exact fun hm ↦ (hm x hx).not_ge (by rw [e]; exact hx')

lemma closed : IsClosed (weilSubgroup p : Set (GalAbs ℚ_[p] × Multiplicative ℤ)) := by
  have : (weilSubgroup p : Set (GalAbs ℚ_[p] × Multiplicative ℤ)) =
      (fun g ↦ g.1 / localFrob ℚ_[p] ^ g.2.toAdd) ⁻¹' localInertia ℚ_[p] := by
    ext g
    rw [mem_preimage, SetLike.mem_coe, SetLike.mem_coe, ← QuotientGroup.eq_iff_div_mem,
      QuotientGroup.mk_zpow]
    rfl
  rw [this]
  exact inertia_closed.preimage (continuous_fst.div'
    (continuous_of_discreteTopology.comp continuous_snd))

lemma proper_degree : IsProperMap (degree (p := p)) :=
  isProperMap_snd_of_compactSpace.comp closed.isClosedEmbedding_subtypeVal.isProperMap

lemma proper_deg : IsProperMap (deg (p := p)) := proper_degree

instance : LocallyCompactSpace (WeilGroup p) := closed.locallyCompactSpace

open MeasureTheory TopologicalSpace

lemma isCompact_deg (n : ℤ) : IsCompact {w : WeilGroup p | w.deg = n} :=
  proper_deg.isCompact_preimage (isCompact_singleton (x := n))

lemma isOpen_deg (n : ℤ) : IsOpen {w : WeilGroup p | w.deg = n} :=
  (isOpen_discrete {n}).preimage continuous_deg

instance : MeasurableSpace (WeilGroup p) := borel _
instance : BorelSpace (WeilGroup p) := ⟨rfl⟩

def unitFiber (p : Nat.Primes) : PositiveCompacts (WeilGroup p) :=
  ⟨⟨_, isCompact_deg 0⟩, ⟨1, mem_interior_iff_mem_nhds.mpr ((isOpen_deg 0).mem_nhds rfl)⟩⟩

instance : MeasureSpace (WeilGroup p) where
  volume := Measure.haarMeasure (unitFiber p)

instance : Measure.IsHaarMeasure (volume : Measure (WeilGroup p)) :=
  inferInstanceAs (Measure.IsHaarMeasure (Measure.haarMeasure (unitFiber p)))

lemma volume_deg_zero : volume {w : WeilGroup p | w.deg = 0} = 1 :=
  Measure.haarMeasure_self (K₀ := unitFiber p)

lemma volume_deg (n : ℤ) : volume {w : WeilGroup p | w.deg = n} = 1 := by
  rw [← measure_preimage_mul volume (frob p ^ n)]
  convert volume_deg_zero (p := p) using 2
  ext; simp

instance : SigmaCompactSpace (WeilGroup p) := closed.sigmaCompactSpace

end WeilGroup
end BSD.P3

end OAI.NumberTheory.BirchSwinnertonDyer
