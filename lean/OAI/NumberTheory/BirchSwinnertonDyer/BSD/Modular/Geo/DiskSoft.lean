module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Soft

/-!
# Disk blocks and soft norm
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open Filter Set Common

/-- Islands of integral coefficients. -/
structure Island (q : Nat.Primes) where
  T : Subring (ballCp q)
  unram (a : UO q) : algebraMap _ _ a ∈ T
  relTB : RelTB (Subtype.val '' (T : Set (ballCp q)))
  closed : IsClosed (Subtype.val '' (T : Set (ballCp q)))

variable {q : Nat.Primes}

namespace Island

instance : Preorder (Island q) := Preorder.lift T

lemma exists_over {S : Set (ballCp q)} (h : RelTB (Subtype.val '' S)) :
    ∃ I : Island q, S ⊆ I.T := by
  let U : Set (Cp q) := Subtype.val '' S ∪ range (algebraMap (UO q) _)
  have hub : ∀ x ∈ U, ‖x‖ ≤ 1 := by
    rintro _ (⟨x,hx,rfl⟩|⟨x,rfl⟩)
    · exact x.property
    · rw [UO.toCp_norm]; exact x.property
  let V := (Subring.closure U).topologicalClosure
  have hv : RelTB (V : Set (Cp q)) := ((h.union (RelTB.UK_ball q)).ringClosure hub).closure
  have huv : U ⊆ V := fun _ hx => Subring.le_topologicalClosure _ (Subring.subset_closure hx)
  let T := V.comap (algebraMap (ballCp q) (Cp q))
  have e : Subtype.val '' (T : Set (ballCp q)) = (V : Set (Cp q)) ∩ {x | ‖x‖ ≤ 1} := by
    ext x
    constructor
    · rintro ⟨x,hx,rfl⟩; exact ⟨hx,x.property⟩
    · rintro ⟨hx,hb⟩; exact ⟨⟨x,hb⟩,hx,rfl⟩
  refine ⟨{
    T := T
    unram := fun a => huv (.inr ⟨a,rfl⟩)
    relTB := by rw [e]; exact hv.subset inter_subset_left
    closed := by rw [e]; exact isClosed_closure.inter (isClosed_le continuous_norm continuous_const)
  }, fun x hx => huv (.inl ⟨x,hx,rfl⟩)⟩

instance : Nonempty (Island q) :=
  (exists_over (S := ∅) (RelTB.finite (finite_empty.image _))).nonempty

instance : IsDirectedOrder (Island q) where
  directed I J := by
    obtain ⟨K,h⟩ := exists_over (S := (I.T : Set (ballCp q)) ∪ J.T)
      (by rw [image_union]; exact I.relTB.union J.relTB)
    exact ⟨K,fun _ hx => h (.inl hx),fun _ hx => h (.inr hx)⟩

lemma eventually_over {S : Set (ballCp q)} (h : RelTB (Subtype.val '' S)) :
    ∀ᶠ I : Island q in atTop, S ⊆ I.T :=
  let ⟨I,hI⟩ := exists_over h
  (eventually_ge_atTop I).mono fun _ hj _ hx => (show I.T ≤ _ from hj) (hI hx)

lemma eventually_mem (x : ballCp q) : ∀ᶠ I : Island q in atTop, x ∈ I.T :=
  (eventually_over (RelTB.finite ((finite_singleton x).image _))).mono fun _ h => h rfl

variable (I : Island q)

lemma rel {ι : Type*} {f : ι → ballCp q} (h : ∀ i, f i ∈ I.T) :
    RelTB (range fun i => (f i).val) :=
  I.relTB.subset (by rintro _ ⟨i,rfl⟩; exact ⟨_,h i,rfl⟩)

lemma complete : IsComplete (I.T : Set (ballCp q)) := by
  have : IsClosed (I.T : Set (ballCp q)) := by
    simpa only [preimage_image_eq _ Subtype.val_injective] using
      I.closed.preimage (f := fun x : ballCp q => x.val) continuous_subtype_val
  exact this.isComplete

open DiskPos

/-- Disk block: series with coefficients in one island. -/
def D : Subring (DiskPos q) where
  carrier := {f | ∀ i, f.coeff i ∈ I.T}
  zero_mem' _ := by rw [map_zero]; exact I.T.zero_mem
  one_mem' i := by
    rw [← map_one (algebraMap (ballCp q) _), coeff_algebraMap]
    split
    · exact I.T.one_mem
    · exact I.T.zero_mem
  add_mem' hx hy i := by rw [map_add]; exact I.T.add_mem (hx i) (hy i)
  neg_mem' hx i := by rw [map_neg]; exact I.T.neg_mem (hx i)
  mul_mem' hx hy i := by
    rw [← coeff_series,map_mul,PowerSeries.coeff_mul]
    exact I.T.sum_mem fun _ _ => I.T.mul_mem (hx _) (hy _)

lemma mem_D {f : DiskPos q} : f ∈ I.D ↔ ∀ i, f.coeff i ∈ I.T := Iff.rfl

lemma eventually_D (f : DiskPos q) :
    ∀ᶠ I : Island q in atTop, f ∈ I.D :=
  (eventually_over (S := range fun i => f.coeff i) (by rw [← range_comp]; exact f.relTB)).mono
    fun J hj => J.mem_D.mpr (fun i => hj ⟨i,rfl⟩)

lemma mk_mem (f : ℕ → ballCp q) (h : ∀ i, f i ∈ I.T) :
    DiskPos.mk f (I.rel h) ∈ I.D :=
  I.mem_D.mpr fun _ => by rw [coeff_mk]; exact h _

lemma D_constant {a : ballCp q} (h : a ∈ I.T) :
    algebraMap _ _ a ∈ I.D :=
  I.mem_D.mpr fun _ => by rw [coeff_algebraMap]; split; exact h; exact I.T.zero_mem

lemma D_X : X ∈ I.D :=
  I.mem_D.mpr fun _ => by rw [coeff_X]; split; exact I.T.one_mem; exact I.T.zero_mem

lemma D_unram (f : PowerSeries (UO q)) : DiskPos.unram f ∈ I.D :=
  I.mem_D.mpr fun _ => by rw [coeff_unram]; exact I.unram _

lemma D_lift (f : PowerSeries (kq q)) : ∃ x ∈ I.D, side x = f := by
  obtain ⟨g,rfl⟩ := PowerSeries.map_surjective _ (unred_surjective q) f
  exact ⟨_,I.D_unram g,side_unram g⟩

end Island

namespace DiskPos

private def raw (f : DiskPos q) : Disk q :=
  Disk.mk (fun i => (f.coeff i : Cp q) * q.val ^ i) (by
    obtain ⟨I,h⟩ := (Island.eventually_D f).exists
    have z (i : ℕ) : f.coeff i * q.val ^ i ∈ I.T :=
      I.T.mul_mem (I.mem_D.mp h i) (I.T.pow_mem (natCast_mem I.T _) _)
    simpa using I.rel z)

private lemma raw_coeff (f : DiskPos q) (i : ℕ) :
    Disk.coeff i (raw f) = (f.coeff i : Cp q) * q.val ^ i :=
  Disk.coeff_mk ..

private lemma raw_const (a : ballCp q) :
    raw (algebraMap _ _ a) = algebraMap (Cp q) (Disk q) a := by
  ext i
  rw [raw_coeff, coeff_algebraMap, Disk.coeff_algebraMap]
  by_cases h : i = 0 <;> simp [h]

/-- Embedding inducing the soft norm. -/
@[no_expose]
def shrink : DiskPos q →ₐ[ballCp q] Disk q where
  toFun := raw
  commutes' := raw_const
  map_zero' := by simpa using raw_const (q := q) 0
  map_one' := by simpa using raw_const (q := q) 1
  map_add' x y := by ext; simp [raw_coeff, add_mul]
  map_mul' x y := by
    ext i
    rw [raw_coeff, Disk.coeff_mul, ← coeff_series, map_mul, PowerSeries.coeff_mul]
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [raw_coeff,raw_coeff,← Finset.mem_antidiagonal.mp hp,pow_add]
    exact mul_mul_mul_comm ..

lemma coeff_shrink (x : DiskPos q) (i : ℕ) :
    Disk.coeff i (shrink x) = (x.coeff i : Cp q) * q.val ^ i := raw_coeff ..

private lemma nz (q : Nat.Primes) (i : ℕ) : (q.val : Cp q) ^ i ≠ 0 :=
  pow_ne_zero _ (Nat.cast_ne_zero.mpr q.property.ne_zero)

lemma shrink_injective : Function.Injective (shrink (q := q)) := by
  intro x y h
  apply DiskPos.ext
  intro i
  exact Subtype.ext (mul_right_cancel₀ (nz q i) (by rw [← coeff_shrink,← coeff_shrink,h]))

end DiskPos

open DiskPos

namespace Soft

scoped instance : NormedCommRing (DiskPos q) := .induced _ _ shrink shrink_injective

lemma norm_shrink (x : DiskPos q) : ‖shrink x‖ = ‖x‖ := rfl

scoped instance : IsUltrametricDist (DiskPos q) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm (fun x y => by
    rw [← norm_shrink (x+y),map_add]
    exact IsUltrametricDist.norm_add_le_max ..)

lemma disk_const (a : ballCp q) :
    ‖algebraMap _ (DiskPos q) a‖ = ‖a‖ := by
  rw [← norm_shrink, shrink.commutes]
  exact norm_algebraMap' _ (a : Cp q)

lemma disk_bound (x : DiskPos q) : ‖x‖ ≤ 1 := by
  rw [← norm_shrink, Disk.norm_le]
  intro i
  rw [coeff_shrink,norm_mul,norm_pow]
  exact (mul_le_of_le_one_left (by positivity) (x.coeff i).property).trans
    (pow_le_one₀ (norm_nonneg _) (norm_char_lt q).le)

lemma disk_lt (x : DiskPos q) :
    ‖x‖ < 1 ↔ x ∈ IsLocalRing.maximalIdeal _ := by
  rw [← center_zero,center_eq,redHom_zero,← norm_shrink,Disk.norm_lt]
  constructor
  · intro h
    specialize h 0
    rw [coeff_shrink,pow_zero,mul_one] at h
    exact h
  · intro h i
    rw [coeff_shrink,norm_mul,norm_pow]
    cases i with
    | zero => rw [pow_zero,mul_one]; exact h
    | succ i =>
      exact (mul_le_of_le_one_left (by positivity) (x.coeff _).property).trans_lt
        (pow_lt_one₀ (norm_nonneg _) (norm_char_lt q) (Nat.succ_ne_zero i))

lemma disk_complete (I : Island q) : IsComplete (I.D : Set (DiskPos q)) := by
  have iso : Isometry (shrink (q := q)) := fun _ _ => rfl
  apply iso.isUniformInducing.isComplete_iff.mp
  let p (i : ℕ) (y : Disk q) := y.coeff i / (q.val : Cp q)^i
  let S := Subtype.val '' (I.T : Set (ballCp q))
  have e : shrink '' (I.D : Set (DiskPos q)) = ⋂ i, p i ⁻¹' S := by
    ext y
    rw [mem_iInter]
    constructor
    · rintro ⟨x,hx,rfl⟩ i
      exact ⟨_,I.mem_D.mp hx i, by unfold p; rw [coeff_shrink,mul_div_cancel_right₀ _ (nz q i)]⟩
    · intro h
      choose a ha he using show ∀ i, p i y ∈ S from h
      refine ⟨_,I.mk_mem a ha,?_⟩
      ext i
      rw [coeff_shrink,coeff_mk,he]; unfold p; rw [div_mul_cancel₀ _ (nz q i)]
  rw [e]
  exact (isClosed_iInter fun i => I.closed.preimage ((Disk.continuous_coeff i).div_const _)).isComplete

def disk (q : Nat.Primes) : Soft q (DiskPos q) where
  bound := disk_bound
  lt := disk_lt
  blocks := Filter.map Island.D atTop
  complete := eventually_map.mpr (Eventually.of_forall disk_complete)
  mem x := eventually_map.mpr (Island.eventually_D x)
  coeff f := eventually_map.mpr ((Island.eventually_D f).mono
    fun I h i => I.D_constant (I.mem_D.mp h i))

lemma disk_responsive (q : Nat.Primes) : Responsive q (DiskPos q) :=
  (disk q).responsive

end Soft
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
