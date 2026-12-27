module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GalRam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Fiber
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TensorInertia
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Partition

/-!
# Killing inertia in extensions

Proofs for [varying the field with restricted ramification](../../Ram.lean).
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RamImpl
open GalRam GalAbs

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
    [Places K] [Places L] [Algebra K L]
    (s : Set Nat.Primes)

/-- Preview of FieldUnram. -/
abbrev Unram (K L : Type) [Field K] [Field L] [NumberField L]
    [Places L] [Algebra K L] (s : Set Nat.Primes) :=
  ∀ w : FPlace L, w.p ∉ s → w.ramificationIdx K = 1

private theorem inertia_test (v : FPlace K) (a : L →ₐ[K] AlgebraicClosure K) :
    (v.over a).ramificationIdx K = 1 ↔ ∀ g ∈ v.inertia, ∀ x, g (a x) = a x := by
  rw [← v.inertia_le_fixingSubgroup_iff]
  constructor
  · exact fun h g hg x => h hg ⟨_, x, rfl⟩
  · rintro h g hg ⟨_,x,rfl⟩
    exact h g hg x

theorem inertia :
    Unram K L s ↔ ∀ v : FPlace K, v.p ∉ s →
      ∀ i : L →ₐ[K] AlgebraicClosure K, ∀ g ∈ v.inertia, ∀ x, g (i x) = i x := by
  constructor
  · intro h v hv a
    rw [← inertia_test]
    apply h
    rwa [← (v.over a).p_below K, v.below_over]
  · intro h w hw
    obtain ⟨a,ha⟩ := (w.below K).exists_over (w := w) rfl
    exact (congrArg (fun z => z.ramificationIdx K) ha.symm).trans
      ((inertia_test (w.below K) a).mpr (h _ (by simpa) a))

open Filter in
theorem finite : ∃ S : Finset Nat.Primes, Unram K L S := by
  classical
  let p (v : FPlace K) := ∀ a : L →ₐ[K] AlgebraicClosure K,
    ∀ g ∈ v.inertia, ∀ x, g (a x) = a x
  have hp : ∀ᶠ v in cofinite, p v := by
    apply eventually_all.mpr
    intro a
    obtain ⟨i,rfl⟩ := embedding_surjective a
    filter_upwards [FPlace.eventually_inertia_le (isOpen_range_restrict i)] with v h
    exact fun g hg => (mem_range_restrict i g).mp (h hg)
  let e : {v | p v}ᶜ.Finite := hp
  refine ⟨e.toFinset.image FPlace.p, (inertia _).mpr fun v hv => ?_⟩
  exact of_not_not fun hn => hv (Finset.mem_image_of_mem _ (e.mem_toFinset.mpr hn))

variable (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)

theorem map_le : (subgroup L s).map (restrict i).toMonoidHom ≤ subgroup K s := by
  rw [Subgroup.map_le_iff_le_comap]
  refine subgroup_le ((show IsClosed (subgroup K s : Set (GalAbs K)) from inferInstance).preimage
    (restrict i).continuous) ?_
  intro w hw g hg
  let v := w.below K
  let := w.completionAlg (show w.below K = v from rfl)
  obtain ⟨σ, sq⟩ := (w.isCompletionTower (v := v) rfl).exists_square_fin i (GalAbs.lift _ _)
  have hm := inertia_le_subgroup v (by simpa [v]) (sq.mem_inertia_iff g |>.mpr hg)
  simpa [mul_assoc] using Subgroup.Normal.conj_mem' (inferInstance : (subgroup K s).Normal) _ hm σ

private theorem conjugate (h : Unram K L s)
    (v : FPlace K) (hv : v.p ∉ s)
    (x : GalAbs K) (hx : x ∈ v.inertia) (g : GalAbs K) :
    g * x * g⁻¹ ∈ (subgroup L s).map (restrict i).toMonoidHom := by
  obtain ⟨τ,hτ,rfl⟩ := hx
  change _ * v.loc τ * _ ∈ _
  let w := v.over (g⁻¹.toAlgHom.comp (embedding i))
  have hw : w.below K = v := v.below_over _
  have hp : w.p ∉ s := by rwa [← w.p_below K, hw]
  let := w.completionAlg hw
  let j := GalAbs.lift v.Completion w.Completion
  obtain ⟨σ, sq⟩ := (w.isCompletionTower hw).exists_square_fin i j
  obtain ⟨α, β, e⟩ := (sq.over_iff_fin g⁻¹).mp rfl
  have hα := Subgroup.Normal.conj_mem'
    (inferInstance : (localInertia v.Completion).Normal) _ hτ α
  obtain ⟨δ, ed⟩ := (w.isCompletionTower hw).localInertia_le j (h w hp) hα
  change restrict j δ = _ at ed
  have hd : w.loc δ ∈ subgroup L s :=
    inertia_le_subgroup w hp ⟨δ, (restrict_mem_localInertia j δ).mp (ed.symm ▸ hα), rfl⟩
  refine ⟨_, (inferInstance : (subgroup L s).Normal).conj_mem' _ hd β, ?_⟩
  change restrict i _ = _
  have hi : restrict i (w.loc δ) = σ⁻¹ * v.loc (restrict j δ) * σ := by
    rw [← sq.restrict_loc_fin]; simp [mul_assoc]
  rw [e, show g = _ from inv_eq_iff_eq_inv.mp e, map_mul, map_mul, map_inv,
    hi, ed, map_mul, map_mul, map_inv]
  group

theorem map_eq (h : Unram K L s) :
    (subgroup L s).map (restrict i).toMonoidHom = subgroup K s := by
  apply (map_le s i).antisymm
  rw [subgroup_eq K s]
  refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).mpr ?_)
    ((restrict i).continuous.isClosedMap _ (by infer_instance))
  intro y hy
  obtain ⟨x,hx,hxy⟩ := Group.mem_conjugatesOfSet_iff.mp hy
  obtain ⟨v,hv,hx⟩ := Set.mem_iUnion₂.mp hx
  obtain ⟨g,rfl⟩ := isConj_iff.mp hxy
  exact conjugate s i h v hv x hx g

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RamImpl
