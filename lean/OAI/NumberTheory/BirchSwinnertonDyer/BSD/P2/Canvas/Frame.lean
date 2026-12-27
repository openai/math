module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Reference
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SecDefs

/-!
# Multihomogeneous coefficient space
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2


namespace Canvas

variable {ι : Type} (P : ι → Pencil) (d : ι → ℕ)

/-- The underlying monomial. -/
def mon (m : Frame P d) : MMon P := fun j => (m j).1

@[simp] theorem mon_apply (m : Frame P d) (i) : mon P d m i = (m i).1 := rfl

theorem mon_injective : Function.Injective (mon P d) :=
  fun _ _ h => funext fun i => Subtype.ext (congrFun h i)

@[simp] theorem weight_mon (m) : MMon.weight P (mon P d m) = d :=
  funext fun i => (m i).2

theorem mon_range {m} (h : MMon.weight P m = d) :
    ∃ y, mon P d y = m :=
  ⟨fun i => ⟨m i, congrFun h i⟩, rfl⟩

/-- Homogeneous coordinates. -/
def restrict : Sec P →ₗ[Qbar] (Frame P d → Qbar) where
  toFun s m := s.coeff (mon P d m)
  map_add' _ _ := funext fun _ => by simp
  map_smul' _ _ := funext fun _ => by simp

@[simp] theorem restrict_apply (s m) :
    restrict P d s m = s.coeff (mon P d m) := rfl

theorem mon_update [DecidableEq ι] (m : Frame P d) (i u) :
    mon P d (Function.update m i u) = MMon.put P (mon P d m) i u.1 := by
  funext j
  rcases eq_or_ne j i with rfl | h <;> simp [*]

variable [Fintype ι] [DecidableEq ι]

/-- Assemble a section from homogeneous coordinates. -/
def inflate : (Frame P d → Qbar) →ₗ[Qbar] Sec P where
  toFun z := ∑ m, z m • Sec.ofMon P (mon P d m)
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum, smul_smul]

theorem inflate_def (z) :
    inflate P d z = ∑ m, z m • Sec.ofMon P (mon P d m) := rfl

@[simp] theorem coeff_inflate (z m) :
    (inflate P d z).coeff (mon P d m) = z m := by
  classical
  simp [inflate_def, Finsupp.single_apply, (mon_injective P d).eq_iff]

theorem coeff_inflate_of_ne (z) {m} (h : MMon.weight P m ≠ d) :
    (inflate P d z).coeff m = 0 := by
  have hm : ∀ u, mon P d u ≠ m := by rintro u rfl; exact h (weight_mon ..)
  simp [inflate_def, hm]

@[simp] theorem restrict_inflate (z) : restrict P d (inflate P d z) = z :=
  funext fun _ => coeff_inflate ..

theorem inflate_injective : Function.Injective (inflate P d) :=
  Function.LeftInverse.injective (restrict_inflate P d)

theorem pure_inflate (z) : (inflate P d z).Pure d :=
  fun _ h => by_contra fun hn => h (coeff_inflate_of_ne P d z hn)

theorem inflate_restrict {s : Sec P} (hs : s.Pure d) :
    inflate P d (restrict P d s) = s := by
  apply Sec.ext
  intro m
  by_cases hm : MMon.weight P m = d
  · obtain ⟨y,rfl⟩ := mon_range P d hm
    exact coeff_inflate ..
  · rw [coeff_inflate_of_ne P d _ hm]
    exact (not_not.mp (mt (hs m) hm)).symm

theorem all_coeff_inflate (z) (g : Qbar → Prop) (h : g 0) :
    (∀ m, g ((inflate P d z).coeff m)) ↔ ∀ m, g (z m) := by
  refine ⟨fun hz m => by simpa using hz (mon P d m), ?_⟩
  intro hz m
  by_cases hm : MMon.weight P m = d
  · obtain ⟨y,rfl⟩ := mon_range P d hm
    simpa using hz y
  · rw [coeff_inflate_of_ne P d _ hm]
    exact h

theorem entire_inflate (z) :
    (inflate P d z).Entire ↔ ∀ m, IsIntegral ℤ (z m) :=
  all_coeff_inflate P d z _ isIntegral_zero

theorem slice_inflate (z i m) :
    (inflate P d z).slice i (mon P d m) =
      (P i).inflate (d i) (fun u => z (Function.update m i u)) := by
  refine Eq.trans ((P i).inflate_of_pure (d i)
    ((pure_inflate P d z).slice i (mon P d m))).symm ?_
  congr 1
  funext u
  rw [Sec.slice_apply, ← mon_update, coeff_inflate]

omit [Fintype ι] in
theorem vanish_iff (i b r z) :
    Vanish P d i b r z ↔
      ∀ m : Frame P d, ((P i).taylor b (d i) r).mulVec
        (fun u => z (Function.update m i u)) = 0 := by
  unfold Vanish
  rename_i dec
  rw [Subsingleton.elim dec (fun _ _ => Classical.propDecidable _)]

theorem vanish_iff_order (i b r z) :
    Vanish P d i b r z ↔ (r : ℕ∞) ≤ (inflate P d z).order i b := by
  simp_rw [vanish_iff, Pencil.taylor_mulVec_eq_zero_iff, ← slice_inflate, Sec.le_order]
  refine ⟨?_, fun h m => h _⟩
  intro h m
  by_cases hm : (inflate P d z).slice i m = 0
  · simp [hm]
  obtain ⟨u,hu⟩ : ∃ u, (inflate P d z).slice i m u ≠ 0 := by
    by_contra! e
    exact hm (Finsupp.ext e)
  obtain ⟨m',he⟩ := mon_range P d ((pure_inflate P d z) _ (by rwa [Sec.slice_apply] at hu))
  simpa only [he, Sec.slice_put] using h m'

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Canvas
