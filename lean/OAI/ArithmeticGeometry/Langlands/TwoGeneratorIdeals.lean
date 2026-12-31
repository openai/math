module

public import OAI.ArithmeticGeometry.Langlands.AinfBoxDefs

/-!
# Two-generator ideals and regular sequences

Elementary colon and exactness formulas.
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands

open Function

variable {T : Type*} [CommRing T] {x y z : T}

theorem boxPair_comm (x y : T) : boxPair x y = boxPair y x := by
  rw [boxPair, boxPair, Set.pair_comm]

theorem mem_boxPair : z ∈ boxPair x y ↔ ∃ a b, a*x + b*y = z :=
  Ideal.mem_span_pair ..

theorem boxPair_left (x y : T) : x ∈ boxPair x y :=
  Ideal.subset_span (Set.mem_insert ..)

theorem boxPair_right (x y : T) : y ∈ boxPair x y := by
  rw [boxPair_comm]
  exact boxPair_left _ _

theorem boxPair_le (I : Ideal T) : boxPair x y ≤ I ↔ x ∈ I ∧ y ∈ I := by
  simp [boxPair, Ideal.span_le, Set.pair_subset_iff]

theorem boxPair_mono {x' y' : T} (hx : x ∣ x') (hy : y ∣ y') :
    boxPair x' y' ≤ boxPair x y :=
  (boxPair_le _).mpr
    ⟨Ideal.mem_of_dvd _ hx (boxPair_left _ _), Ideal.mem_of_dvd _ hy (boxPair_right _ _)⟩

theorem boxPair_mul_le (x y z : T) : boxPair (x*y) z ≤ boxPair x z :=
  boxPair_mono (dvd_mul_right ..) (dvd_refl _)

theorem boxPair_one_left (x : T) : boxPair 1 x = ⊤ :=
  (Ideal.eq_top_iff_one _).mpr (boxPair_left _ _)

/-- `x` is regular modulo `z`. -/
def BoxRegularMod (x z : T) : Prop := ∀ a, z ∣ x * a → z ∣ a

theorem BoxRegularMod.swap (h : BoxRegularMod x y) (hy : IsRegular y) :
    BoxRegularMod y x := by
  rintro a ⟨b, e⟩
  obtain ⟨c, rfl⟩ := h b ⟨a, e.symm⟩
  rw [mul_left_comm] at e
  exact ⟨c, hy.left e⟩

theorem BoxRegularMod.mul (hx : BoxRegularMod x z) (hy : BoxRegularMod y z) :
    BoxRegularMod (x*y) z := by
  intro a h
  rw [mul_assoc] at h
  exact hy _ (hx _ h)

theorem BoxRegularMod_one (z : T) : BoxRegularMod 1 z := by
  intro a
  rw [one_mul]
  exact id

theorem BoxRegularMod.pow (hx : BoxRegularMod x z) (n : ℕ) : BoxRegularMod (x^n) z := by
  induction n with
  | zero => rw [pow_zero]; exact BoxRegularMod_one _
  | succ n ih => rw [pow_succ]; exact ih.mul hx

theorem BoxRegularMod.mul_right (hy : BoxRegularMod x y) (hz : BoxRegularMod x z)
    (h : IsRegular y) : BoxRegularMod x (y*z) := by
  rintro a ⟨b, hb⟩
  rw [mul_assoc] at hb
  obtain ⟨a, rfl⟩ := hy a ⟨_, hb⟩
  rw [mul_left_comm] at hb
  exact mul_dvd_mul_left _ (hz _ ⟨_, h.left hb⟩)

theorem boxPair_mul_mem (x : T) {a : T} (h : a ∈ boxPair y z) :
    x * a ∈ boxPair (x*y) z := by
  obtain ⟨b,c,rfl⟩ := mem_boxPair.mp h
  exact mem_boxPair.mpr ⟨b, x*c, by ring⟩

theorem BoxRegularMod.cancel (h : BoxRegularMod x z) (y a : T) :
    x * a ∈ boxPair (x*y) z ↔ a ∈ boxPair y z := by
  refine ⟨fun ha ↦ ?_, boxPair_mul_mem _⟩
  obtain ⟨b,c,he⟩ := mem_boxPair.mp ha
  have : z ∣ x * (a - b*y) := by
    refine ⟨c, ?_⟩
    rw [mul_sub, ← he]
    ring
  obtain ⟨d, hd⟩ := h _ this
  exact mem_boxPair.mpr ⟨b, d, by rw [mul_comm d z, ← hd, add_sub_cancel]⟩

/-- Multiplication map for a product of equations. -/
def boxPairIncl (x y z : T) : T ⧸ boxPair y z →ₗ[T] T ⧸ boxPair (x*y) z :=
  (boxPair y z).liftQ ((boxPair (x*y) z).mkQ.comp (LinearMap.mulLeft T x)) <| by
    intro a ha
    change Ideal.Quotient.mk _ (x*a) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (boxPair_mul_mem x ha)

theorem boxPairIncl_mk (x y z a : T) :
    boxPairIncl x y z (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (x*a) := rfl

theorem BoxRegularMod.inj (h : BoxRegularMod x z) (y : T) :
    Injective (boxPairIncl x y z) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [boxPairIncl_mk, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.Quotient.eq_zero_iff_mem, h.cancel]
  exact id

theorem boxPair_exact (x y z : T) :
    Exact (boxPairIncl x y z) (Submodule.factor (boxPair_mul_le x y z)) := by
  intro a
  constructor
  · obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
    intro h
    change Ideal.Quotient.mk (boxPair x z) a = 0 at h
    obtain ⟨b,c,rfl⟩ := mem_boxPair.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
    refine ⟨Ideal.Quotient.mk _ b, ?_⟩
    have hz : Ideal.Quotient.mk (boxPair (x*y) z) z = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (boxPair_right _ _)
    rw [boxPairIncl_mk, mul_comm x b, map_add, map_mul _ c z, hz, mul_zero, add_zero]
  · rintro ⟨b, rfl⟩
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective b
    change Ideal.Quotient.mk (boxPair x z) (x*b) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mul_mem_right _ _ (boxPair_left _ _))

theorem boxPair_fg (x y : T) : (boxPair x y).FG :=
  Submodule.fg_span (Set.toFinite {x,y})

theorem boxPair_fp (x y : T) : Module.FinitePresentation T (T ⧸ boxPair x y) := by
  apply Module.finitePresentation_of_surjective _ (Submodule.mkQ_surjective _)
  rw [Submodule.ker_mkQ]
  exact boxPair_fg x y

end OAI.ArithmeticGeometry.Langlands
