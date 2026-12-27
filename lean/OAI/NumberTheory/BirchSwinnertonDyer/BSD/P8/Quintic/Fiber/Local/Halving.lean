module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Existence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Local.Unramified
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FinitePoints
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DefinitionField

/-!
# Inverting doubling on a finite-index subgroup
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Local

open BSD.Common IsLocalRing
open scoped LocalNorm LocalIntAlgebra

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]
local notation "Ω" => AlgebraicClosure K

variable (A : AV K)

lemma nsmul_lift (n : ℕ) (hn : (n : LocalRes K) ≠ 0)
    (x : A.pts K) (y) (hy : A.reducePts x = n • y) :
    ∃! z, n • z = x ∧ A.reducePts z = y := by
  let f := A.localNeron.points
  have hi : Function.Bijective f := A.localNeron_spec.bijective_points
  obtain ⟨w, rfl⟩ := hi.2 x
  obtain ⟨π, hπ⟩ := LocalFld.exists_uniformizer K
  have hj := (LocalFld.span_eq_maximalIdeal K).mpr hπ
  have := adic π hj
  apply hi.existsUnique_iff.mpr
  simp only [← map_nsmul, hi.1.eq_iff]
  simp only [f, A.reducePts_points] at *
  exact Neron.Congruence.residue_nsmul_lift _ _ hj
    ((residue_ne_zero_iff_isUnit _).mp (by simpa)) _ _ hy

/-- Multiplication-by-5 lifts at a place away from 5 if coprime to the
number of points on the special fiber. -/
lemma lift_of_coprime (n : ℕ) (hn : (n : LocalRes K) ≠ 0)
    (hc : Nat.Coprime n (Nat.card (A.special.pts (LocalRes K)))) (x : A.pts K) :
    ∃ y, n • y = x := by
  obtain ⟨w, hw⟩ := (nsmulCoprime hc.symm).surjective (A.reducePts x)
  obtain ⟨y, hy, _⟩ := (nsmul_lift A n hn x w hw.symm).exists
  exact ⟨y, hy⟩

def Fast {M : Type} [AddCommGroup M] (u : AddSubgroup M) : Prop :=
  ∀ x ∈ u, ∃! y, y ∈ u ∧ (2 : ℕ) • y = x

lemma fast_power (hn : (2 : LocalRes K) ≠ 0) :
    ∃ i : ℕ, Fast (nsmulAddMonoidHom (α := A.pts K) (2 ^ i)).range := by
  let f (i : ℕ) := fun x : A.special.pts (LocalRes K) => (2 : ℕ) ^ i • x
  obtain ⟨i, j, hij, e⟩ : ∃ i j, i < j ∧ f i = f j := by
    obtain ⟨i, j, h, e⟩ := Finite.exists_ne_map_eq_of_infinite f
    exact h.lt_or_gt.elim (fun h => ⟨i, j, h, e⟩) fun h => ⟨j, i, h, e.symm⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
  let u := (nsmulAddMonoidHom (α := A.pts K) (2 ^ i)).range
  have hp x (hx : x ∈ u) :
      (2 : ℕ) ^ (k + 1) • A.reducePts x = A.reducePts x := by
    obtain ⟨z, h⟩ := hx
    rw [← h, nsmulAddMonoidHom_apply, map_nsmul, ← mul_smul, mul_comm, ← pow_add,
      ← add_assoc]
    exact congrFun e.symm _
  refine ⟨i, fun x hx => ?_⟩
  have life := nsmul_lift A 2 (by simpa) x ((2 : ℕ) ^ k • A.reducePts x)
    (by rw [← mul_smul, ← pow_succ', hp x hx])
  obtain ⟨y, hy, hyr⟩ := life.exists
  refine ⟨y, ⟨?_, hy⟩, fun w ⟨hw, e'⟩ => life.unique ⟨e', ?_⟩ ⟨hy, hyr⟩⟩
  · obtain ⟨z, hz⟩ := hx
    obtain ⟨w, hw, _⟩ := (nsmul_lift A (2 ^ i) (by simpa using pow_ne_zero i hn)
      y ((2 : ℕ) ^ k • A.reducePts z)
      (by rw [hyr, ← hz, nsmulAddMonoidHom_apply, map_nsmul, smul_comm])).exists
    exact ⟨w, hw⟩
  · rw [← e', map_nsmul, ← mul_smul, ← pow_succ, hp w hw]

lemma Fast.map {M N : Type} [AddCommGroup M] [AddCommGroup N]
    {u : AddSubgroup M} (h : Fast u) {f : M →+ N} (hi : Function.Injective f) :
    Fast (u.map f) := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, ⟨hy, hxy⟩, hu⟩ := h x hx
  refine ⟨f y, ⟨⟨_, hy, rfl⟩, by rw [← map_nsmul, hxy]⟩, ?_⟩
  rintro _ ⟨⟨z, hz, rfl⟩, hzx⟩
  exact congrArg f (hu z ⟨hz, hi (by rw [map_nsmul, hzx])⟩)

section
attribute [-instance] ResidueField.algebraOfIsIntegral

lemma fast_subgroup {ι : Type} [Finite ι] (hn : (2 : LocalRes K) ≠ 0) (x : ι → A.pts Ω) :
    ∃ (u : AddSubgroup (A.pts Ω)) (m : ℕ), Fast u ∧
      (∀ (g : GalAbs K), ∀ z ∈ u, g • z ∈ u) ∧
      ∀ j, (2 : ℕ) ^ m • x j ∈ u := by
  let L := ⨆ j, A.toGS.definitionField (x j)
  have : FiniteDimensional K L := by unfold L; infer_instance
  let E := IntermediateField.normalClosure K L Ω
  have hE j : A.toGS.definitionField (x j) ≤ E :=
    le_trans (le_iSup (fun j => A.toGS.definitionField (x j)) j) L.le_normalClosure
  let F := algebraMap (LocalRes K) (LocalRes E)
  obtain ⟨m, hm⟩ := fast_power (A.bc (algebraMap K E))
    (by simpa only [map_ofNat, map_zero] using F.injective.ne hn)
  let f := A.toGS.extend E Ω
  change Fast (nsmulAddMonoidHom (α := A.pts E) (2 ^ m)).range at hm
  refine ⟨_, m, hm.map (A.toGS.extend_injective E Ω), ?_, ?_⟩
  · rintro g _ ⟨_, ⟨z, rfl⟩, rfl⟩
    let s := g.restrictNormal E
    refine ⟨_, ⟨s • z, rfl⟩, ?_⟩
    simp only [nsmulAddMonoidHom_apply, map_nsmul, smul_comm g ((2 : ℕ) ^ m)]
    apply congrArg ((2 : ℕ) ^ m • ·)
    rw [GS.smul_pts, GS.smul_pts, GS.extend, GS.mapPts_mapPts, GS.mapPts_mapPts]
    exact congrArg (A.toGS.mapPts · z) (AlgHom.ext (g.restrictNormal_commutes E))
  · intro j
    obtain ⟨y, hy⟩ := (A.toGS.exists_extend_iff _ _).mpr (hE j)
    exact ⟨_, ⟨y, rfl⟩, (map_nsmul f _ _).trans (congrArg ((2 : ℕ) ^ m • ·) hy)⟩
end

namespace Fast

variable {M : Type} [AddCommGroup M] {u : AddSubgroup M} (h : Fast u)
include h

lemma unique {x y} (hx : x ∈ u) (hy : y ∈ u) (e : (2 : ℕ) • x = (2 : ℕ) • y) : x = y :=
  (h _ (u.nsmul_mem hx 2)).unique ⟨hx, rfl⟩ ⟨hy, e.symm⟩

lemma unique_sum {ι : Type} [Fintype ι] (x : ι → M) (hx : ∀ i, x i ∈ u)
    (he : ∑ i, (2 : ℕ) • x i = 0) : ∑ i, x i = 0 :=
  h.unique (u.sum_mem fun i _ => hx i) u.zero_mem (by rw [smul_zero, Finset.smul_sum, he])

variable [Fact (Nat.Prime 5)]

omit h in
lemma shift_all {a : ZMod 5} (ha : a ≠ 0) (P : ZMod 5 → Prop) (hs : ∀ i, P i → P (i + a))
    {i} (hi : P i) (j) : P j := by
  have f (n : ℕ) : P (i + n • a) := by
    induction n with
    | zero => simpa
    | succ n ih => rw [succ_nsmul, ← add_assoc]; exact hs _ ih
  simpa [nsmul_eq_mul, ZMod.natCast_zmod_val, ha] using f ((j-i)/a).val

def SmallTwo (M : Type) [AddCommGroup M] : Prop :=
  ∀ t : ZMod 5 → M, (∀ i, (2 : ℕ) • t i = 0) → ¬Function.Injective t

omit h in
lemma no_two (ht : SmallTwo M) (a : ZMod 5) (ha : a ≠ 0)
    (φ : M →+ M) (x : ZMod 5 → M) (hx : ∑ i, x i = 0)
    (he : ∀ i, φ (x i) = x (i + a)) (hz : ∀ i, (2 : ℕ) • x i = 0) : ∀ i, x i = 0 := by
  obtain ⟨i, j, e, n⟩ := Function.not_injective_iff.mp (ht x hz)
  have p (k) : x k = x (k + (j-i)) :=
    shift_all ha (fun k => x k = x (k + (j-i))) (fun k h => by rw [add_right_comm, ← he, ← he, ← h])
      (i := i) (by simpa using e) k
  intro k
  have q : ∀ l, x l = x k := shift_all (sub_ne_zero.mpr n.symm) _
    (fun i h => by rw [← p i]; exact h) (i:=k) rfl
  have h5 : (5 : ℕ) • x k = 0 := by simpa [q, ZMod.card] using hx
  rw [show 5 = 2 * 2 + 1 from rfl, add_smul, mul_smul, hz, smul_zero, zero_add, one_smul] at h5
  exact h5

lemma down (ht : SmallTwo M) (a : ZMod 5) (ha : a ≠ 0)
    (φ : M →+ M) (hp : ∀ t ∈ u, φ t ∈ u)
    (x : ZMod 5 → M) (hx : ∑ i, x i = 0)
    (he : ∀ i, φ (x i) = x (i + a)) (hxu : ∀ i, (2 : ℕ) • x i ∈ u) :
    ∀ i, x i ∈ u := by
  choose y hy e using fun i => (h _ (hxu i)).exists
  have hy0 := h.unique_sum y hy (by simp_rw [e, ← Finset.smul_sum, hx, smul_zero])
  have ey i := h.unique (hp _ (hy i)) (hy (i + a)) (by rw [← map_nsmul, e, map_nsmul, he, e])
  have z := no_two ht a ha φ (fun i => x i - y i) (by simp [Finset.sum_sub_distrib, hx, hy0])
    (by intro; rw [map_sub, he, ey]) (by intro; rw [smul_sub, e, sub_self])
  exact fun i => (sub_eq_zero.mp (z i)).symm ▸ hy i

/-- If some 2-power multiples belong to `u`, so does the tuple. -/
lemma descent (ht : SmallTwo M) (a : ZMod 5) (ha : a ≠ 0)
    (φ : M →+ M) (hp : ∀ t ∈ u, φ t ∈ u)
    (x : ZMod 5 → M) (hx : ∑ i, x i = 0)
    (he : ∀ i, φ (x i) = x (i + a))
    (m : ℕ) (hxu : ∀ i, (2 : ℕ) ^ m • x i ∈ u) : ∀ i, x i ∈ u := by
  induction m with
  | zero => simpa using hxu
  | succ m ih =>
    exact ih (h.down ht a ha φ hp _
      (by rw [← Finset.smul_sum, hx, smul_zero])
      (by intro; rw [map_nsmul, he])
      (by simpa only [← mul_smul, ← pow_succ']))

end Fast

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Local
