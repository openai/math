module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope.Leaf.Rotation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope.Glass

/-! # Fourier columns for a Join -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope

open Common Common.Hodge
open Module Filter Topology
variable {p : Nat.Primes}

variable {V : CRep ℚ_[p] (Gp p)} [Module.Finite ℚ_[p] V]
variable {m : ℕ} [NeZero m]

structure Wheel (P : Fan V m) (K : Base p) where
  z : Fin m → Kˣ
  z_inj : Function.Injective z
  z_pow (k : Fin m) : (z k : K) ^ m = 1
  t : P.ι → Kˣ
  t_pow (j : P.ι) : (t j : K) ^ m = algebraMap _ _ (P.l j).a

namespace Wheel


lemma exists_base (S : Set (PadicAlgCl p)) (h : S.Finite) :
    ∃ K : Base p, ∀ x ∈ S, ∃ y : K, algebraMap _ _ y = x := by
  let F := IntermediateField.adjoin ℚ_[p] S
  have : _root_.Finite S := h
  have : Module.Finite ℚ_[p] F := IntermediateField.finiteDimensional_adjoin
    (fun x _ => Algebra.IsIntegral.isIntegral x)
  refine ⟨Base.ofField F, fun x hx => ?_⟩
  rw [← Embedded.mem_range]
  rw [Base.range_ofField]
  exact IntermediateField.subset_adjoin _ _ hx

lemma exists_wheel (P : Fan V m) : ∃ K, Nonempty (Wheel P K) := by
  choose t ht using fun j => IsAlgClosed.exists_pow_nat_eq
    (algebraMap _ (PadicAlgCl p) (P.l j).a) (NeZero.pos m)
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) m
  obtain ⟨K,hK⟩ := exists_base (insert z (Set.range t)) ((Set.finite_range t).insert _)
  obtain ⟨u,hu⟩ := hK z (by simp)
  choose v hv using fun j => hK (t j) (by simp)
  have eu : u ^ m = 1 :=
    (algebraMap _ (PadicAlgCl p)).injective (by rw [map_pow, hu, map_one, hz.pow_eq_one])
  have ev (j) : v j ^ m = algebraMap _ K (P.l j).a :=
    (algebraMap _ (PadicAlgCl p)).injective (by
      rw [map_pow, hv, ht, ← IsScalarTower.algebraMap_apply])

  have un : u ≠ 0 := by
    intro e
    rw [e, zero_pow (NeZero.ne _)] at eu
    exact zero_ne_one eu
  have vn (j) : v j ≠ 0 := by
    intro e
    have ee := ev j
    rw [e, zero_pow (NeZero.ne _)] at ee
    exact ((map_ne_zero _).mpr (P.l j).ne) ee.symm
  refine ⟨K, ⟨⟨fun k => Units.mk0 (u ^ k.val) (pow_ne_zero _ un), ?_, ?_,
    fun j => Units.mk0 (v j) (vn j), ev⟩⟩⟩
  · intro i k e
    refine Fin.ext (hz.pow_inj i.isLt k.isLt ?_)
    rw [← hu, ← map_pow, ← map_pow]
    exact congrArg _ (show u ^ i.val = u ^ k.val from congrArg Units.val e)
  · intro k
    rw [Units.val_mk0, pow_right_comm, eu, one_pow]

private lemma tick (i : Fin m) :
    ((i+1 : Fin m) = 0 ∧ i.val + 1 = m) ∨
    ((i+1 : Fin m) ≠ 0 ∧ (i+1 : Fin m).val = i.val + 1) := by
  cases m with
  | zero => exact i.elim0
  | succ n =>
    rw [Ne, Fin.ext_iff, Fin.val_add_one, Fin.val_zero]
    split
    · subst i; exact .inl ⟨rfl,rfl⟩
    · omega


variable {P : Fan V m} {K : Base p} (R : Wheel P K)

/-- Fourier powers in coefficient extension. -/
def amp (k : Fin m) (j : P.ι) (i : Fin m) : K :=
  ((R.z k : K) * (R.t j : K)) ^ i.val

lemma amp_tick (k : Fin m) (j : P.ι) (i : Fin m) :
    (R.z k : K) * (R.t j : K) * R.amp k j i =
      R.amp k j (i+1) * algebraMap _ _ ((P.l j).w (i+1)) := by
  rw [amp, amp, ← pow_succ', Leaf.w]
  rcases tick i with ⟨h,e⟩ | ⟨h,e⟩
  · rw [_root_.ite_eq_left h, h, Fin.val_zero, pow_zero, one_mul, e, mul_pow, z_pow, t_pow, one_mul]
  · rw [_root_.ite_eq_right h, map_one, mul_one, e]

def rate (j : P.ι) : Kˣ :=
  Units.mk0 ((p : K) / (R.t j : K))
    (div_ne_zero (Nat.cast_ne_zero.mpr p.property.ne_zero) (R.t j).ne_zero)

lemma rate_amp (k : Fin m) (j : P.ι) (i : Fin m) :
    (R.z k : K) * (R.amp k j i *
      ((p : K) * algebraMap _ _ ((P.l j).w (i+1))⁻¹)) =
      (R.rate j : K) * R.amp k j (i+1) := by
  rw [rate, Units.val_mk0, map_inv₀]
  have h := ((map_ne_zero (algebraMap _ K)).mpr ((P.l j).w_ne (i+1)))
  field_simp
  linear_combination (p : K) * R.amp_tick k j i


abbrev Sky (m : ℕ) (b : Coord V) := Σ _ : Fin m, b.ι

variable (b : Coord V)

/-- Column for a general stack. -/
def burst (j : P.ι) : (P.l j).Stack →ₗ[ℚ_[p]] Sky m b → JoinRing K where
  toFun x l := ∑ i, R.amp l.1 j i • glass b K (x i) l.2
  map_add' x y := by
    funext l
    simp only [Pi.add_apply, Submodule.coe_add, map_add, smul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    funext l
    simp only [Pi.smul_apply, Submodule.coe_smul_of_tower, map_smul, RingHom.id_apply]
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

omit [NeZero m] in
lemma burst_apply (j : P.ι) (x : (P.l j).Stack) (l : Sky m b) :
    R.burst b j x l = ∑ i, R.amp l.1 j i • glass b K (x i) l.2 := rfl

omit [NeZero m] in
lemma burst_snow (j : P.ι) (a : Snow p) :
    ∃ c : JoinRing K, ∀ x, R.burst b j (a • x) = c • R.burst b j x := by
  obtain ⟨c,h⟩ := glass_snow b K a
  refine ⟨c, fun x => funext fun l => ?_⟩
  rw [burst_apply, Pi.smul_apply, burst_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Pi.smul_apply, Submodule.coe_smul_of_tower, h, Pi.smul_apply, smul_comm]


lemma burst_phi (j : P.ι) (x : (P.l j).hail) (l : Sky m b) :
    (R.z l.1 : K) • JoinRing.phi K (R.burst b j ((P.l j).thaw x) l) =
      (R.rate j : K) • R.burst b j ((P.l j).thaw x) l := by
  rw [burst_apply, map_sum, Finset.smul_sum, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.addRight 1) _ _ fun i => ?_
  rw [map_smul, glass_phi, Leaf.thaw_phi, map_smul, Pi.smul_apply,
    ← IsScalarTower.algebraMap_smul K ((P.l j).w (i+1))⁻¹]
  simp only [← mul_smul, rate_amp, Equiv.coe_addRight]

omit [NeZero m] in
lemma burst_gal (g : Gp p) (k : Fin m) (j : P.ι) (x : (P.l j).Stack) (a : b.ι) :
    (∑ c, b.ρ g a c • JoinRing.gal K g (R.burst b j x ⟨k,c⟩)) =
      tateChar ℚ_[p] p ℚ_[p] 1 g • R.burst b j ((P.l j).gust g x) ⟨k,a⟩ := by
  simp_rw [burst_apply, map_sum, map_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_comm (tateChar _ _ _ _ _), Leaf.gust_apply, ← glass_gal, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _


def clearSide : Word K where
  ι := P.ι
  V j := (P.l j).hail.tateTwist p 1
  b j :=
    { ι := (P.l j).ix
      b := (P.l j).hailBasis }
  c := R.rate

variable [IsModuleTopology ℚ_[p] V]

def rawSide : Word K where
  ι := Fin m
  V _ := V
  b _ := b
  c := R.z

def matrix : (R.rawSide b).Mat R.clearSide :=
  Matrix.of (fun l j => R.burst b j.1 ((P.l j.1).thaw ((P.l j.1).hailBasis j.2)) l)

lemma matrix_join : IsJoin (R.matrix b) where
  phi _ _ := burst_phi ..
  gal g k j a i := by
    change Fin m at k
    change P.ι at j
    change b.ι at a
    change (P.l j).ix at i
    let L := P.l j
    let y : L.hail := (R.clearSide.V j).ρ g (L.hailBasis i)
    have e : ∑ c, (R.clearSide.b j).ρ g c i • L.hailBasis c = y := by
      simp_rw [Coord.ρ, LinearMap.toMatrix_apply]
      exact L.hailBasis.sum_repr y
    change (∑ c, b.ρ g a c • JoinRing.gal K g (R.burst b j
            (L.thaw (L.hailBasis i)) ⟨k,c⟩)) =
      ∑ c, (R.clearSide.b j).ρ g c i • R.burst b j (L.thaw (L.hailBasis c)) ⟨k,a⟩
    rw [burst_gal, ← Leaf.thaw_gal, ← Pi.smul_apply, ← map_smul, ← map_smul]

    change R.burst b j (L.thaw y) ⟨k,a⟩ = _
    rw [← e, map_sum, map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun c _ => by rw [map_smul, map_smul, Pi.smul_apply]

end Wheel
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope
