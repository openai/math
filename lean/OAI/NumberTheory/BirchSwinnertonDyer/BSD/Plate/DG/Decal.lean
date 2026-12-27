module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Filtration

/-!
# Décalage filtration on cohomology

We don't need a décalage construction on complexes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Function

namespace BSD.Plate.DG

variable {A B C : DG} {i j k : ℤ}

/-- Décalage weight on cohomology. Shift by the cohomological degree. -/
def decal (A : DG) (W : ℤ → A.Sub) (n : ℤ) : A.H.Sub where
  carrier := {x | ∀ i, A.H.part i x ∈ (W (n-i)).hIm}
  zero_mem' := fun _ ↦ by simp
  add_mem' hx hy i := by rw [map_add]; exact Sub.add_mem _ (hx i) (hy i)
  neg_mem' hx i := by rw [map_neg]; exact Sub.neg_mem _ (hx i)
  d_mem' _ _ i := by rw [d_H]; simp
  part_mem' _ hx i j := by
    rw [part_part]
    split
    · exact hx j
    · exact Sub.zero_mem _

variable {W : ℤ → A.Sub} {n m l : ℤ}

theorem mem_decal {x} :
    x ∈ A.decal W n ↔ ∀ i, A.H.part i x ∈ (W (n-i)).hIm := Iff.rfl

instance {R : Type} [CommRing R] [Module R A] [A.Linear R]
    [∀ n, (W n).Linear R] :
    (A.decal W n).Linear R where
  smul_mem r _ hx i := by rw [part_smul]; exact Sub.smul_mem _ r (hx i)

theorem Deg.mem_decal {x} (dx : A.H.Deg i x) :
    x ∈ A.decal W n ↔ x ∈ (W (n-i)).hIm := by
  constructor
  · intro hx
    exact dx.eq ▸ hx i
  · intro hx j
    rw [dx.part]
    split
    · subst j; exact hx
    · exact Sub.zero_mem _

theorem decal_mono (h : Monotone W) : Monotone (A.decal W) :=
  fun _ _ e _ hx i ↦ Sub.hIm_mono (h (sub_le_sub e le_rfl)) (hx i)

theorem decal_le {W' : ℤ → A.Sub} (e : ∀ i, W (n-i) ≤ W' (m-i)) :
    A.decal W n ≤ A.decal W' m :=
  fun _ hx i ↦ Sub.hIm_mono (e i) (hx i)

theorem decal_const (s : A.Sub) (n) :
    A.decal (fun _ ↦ s) n = s.hIm :=
  Sub.ext fun _ ↦ s.hIm.mem_iff_parts.symm

theorem decal_bot (hw : Monotone W) (bot : W m = ⊥) (h : A.H.GE i) :
    A.decal W (m+i) = ⊥ := by
  ext x
  rw [Sub.mem_bot]
  refine ⟨fun hx ↦ part_ext fun j ↦ ?_, by rintro rfl; simp⟩
  rw [map_zero]
  by_cases e : j < i
  · exact (h e).part x
  have t := Sub.hIm_mono (hw (by omega : m+i-j ≤ m)) (hx j)
  simpa [bot] using t

theorem decal_top (hw : Monotone W) (top : W m = ⊤) (h : A.H.LE i) :
    A.decal W (m+i) = ⊤ := by
  refine eq_top_iff.mpr fun x _ j ↦ ?_
  by_cases e : i < j
  · rw [(h e).part]; exact Sub.zero_mem _
  exact Sub.hIm_mono (hw (by omega : m ≤ m+i-j)) (by simp [top])

theorem Sub.all_of_deg (s : A.Sub) {P : A → Prop}
    (deg : ∀ i, ∀ x ∈ s, A.Deg i x → P x)
    (add : ∀ x y, P x → P y → P (x+y)) :
    ∀ x ∈ s, P x :=
  fun _ hx ↦ of_parts P (deg 0 0 s.zero_mem (deg_zero ..)) add
    (fun i ↦ deg i _ (s.part_mem hx i) (deg_part ..))

theorem all_decal {P : A.H → Prop}
    (deg : ∀ i, ∀ x ∈ (W (n-i)).hIm, A.H.Deg i x → P x)
    (add : ∀ x y, P x → P y → P (x+y)) :
    ∀ x ∈ A.decal W n, P x :=
  Sub.all_of_deg _ (fun i x hx dx ↦ deg i x (dx.mem_decal.mp hx) dx) add

/-! ## Maps -/

variable {X : ℤ → B.Sub} {Y : ℤ → C.Sub}

/-- General criterion to respect one step of filtration on cohomology. -/
theorem map_decal (f : A.H.Hom B.H k)
    (h : ∀ i, ∀ x ∈ (W (n-i)).hIm, A.H.Deg i x → f x ∈ (X (m-(i+k))).hIm) :
    ∀ x ∈ A.decal W n, f x ∈ B.decal X m :=
  all_decal (fun i x hx dx ↦ (f.deg dx).mem_decal.mpr (h i x hx dx))
    fun _ _ h₁ h₂ ↦ by rw [map_add]; exact Sub.add_mem _ h₁ h₂

theorem Hom.decal_add (f : A.Hom B k)
    (h : ∀ n, ∀ x ∈ W n, f x ∈ X (n+l)) {x} (hx : x ∈ A.decal W n) :
    f.H x ∈ B.decal X (n+l+k) := by
  refine map_decal f.H (fun i y hy _ ↦ ?_) x hx
  rw [show n+l+k-(i+k) = n-i+l by omega]
  exact f.hIm (h _) hy

theorem Hom.decal (f : A.Hom B)
    (h : ∀ n, ∀ x ∈ W n, f x ∈ X n) {x} (hx : x ∈ A.decal W n) :
    f.H x ∈ B.decal X n :=
  map_decal f.H (fun i y hy _ ↦ by rw [add_zero]; exact f.hIm (h _) hy) x hx

/-- Reflection criterion. -/
theorem decal_iff (f : A.H.Hom B.H k)
    (h : ∀ i x, A.H.Deg i x →
      (f x ∈ (X (m-(i+k))).hIm ↔ x ∈ (W (n-i)).hIm)) (x) :
    f x ∈ B.decal X m ↔ x ∈ A.decal W n := by
  refine ⟨fun hx i ↦ (h i _ (deg_part ..)).mp ?_, map_decal f
    (fun i y hy dy ↦ (h i y dy).mpr hy) x⟩
  rw [f.map_part]
  exact hx _

theorem decal_of_along (f : A.H.Hom B.H)
    (h : ∀ i, (W i).Along (X i) f) (x) :
    f x ∈ B.decal X n ↔ x ∈ A.decal W n :=
  decal_iff f (fun _ y _ ↦ by rw [add_zero]; exact (h _).mem y) x

theorem Hom.QI.decal {f : A.Hom B} (hf : f.QI)
    (h : ∀ n, ∀ x ∈ W n, f x ∈ X n)
    (q : ∀ n, (f.restrict (W n) (X n) (h n)).QI) (x) :
    f.H x ∈ B.decal X n ↔ x ∈ A.decal W n :=
  decal_of_along _ (fun n ↦ hf.along (h n) (q n)) x

/-! ## Pairings -/

theorem cup_decal (p : A.H.Pair B.H C.H)
    (h : ∀ i j, ∀ x ∈ (W (n-i)).hIm, A.H.Deg i x →
      ∀ y ∈ (X (m-j)).hIm, B.H.Deg j y → p x y ∈ (Y (l-(i+j))).hIm) :
    ∀ x ∈ A.decal W n, ∀ y ∈ B.decal X m, p x y ∈ C.decal Y l := by
  refine all_decal (fun i x hx dx ↦ ?_) ?_
  · refine all_decal (fun j y hy dy ↦ (p.deg dx dy).mem_decal.mpr
      (h i j x hx dx y hy dy)) ?_
    intro _ _ h₁ h₂
    simpa using Sub.add_mem _ h₁ h₂
  · intro _ _ h₁ h₂ y hy
    simpa using Sub.add_mem _ (h₁ y hy) (h₂ y hy)

theorem Pair.decal (p : A.Pair B C)
    (h : ∀ i j, ∀ x ∈ W i, ∀ y ∈ X j, p x y ∈ Y (i+j))
    {x y} (hx : x ∈ A.decal W n) (hy : y ∈ B.decal X m) :
    p.H x y ∈ C.decal Y (n+m) := by
  refine cup_decal p.H (fun i j x hx _ y hy _ ↦ ?_) x hx y hy
  rw [show n+m-(i+j) = (n-i)+(m-j) by omega]
  exact p.hIm (h _ _) hx hy

end BSD.Plate.DG

end OAI.NumberTheory.BirchSwinnertonDyer
