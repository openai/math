module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Root
public import OAI.ArithmeticGeometry.Langlands.TeichCp

/-!
# Basic properties of thick roots and contacts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open ArithmeticGeometry.Langlands

open AinfOrder

variable {p : ℕ} [Fact p.Prime]
variable {y y' y'' : AinfC p} {δ d d' : ℚ}

lemma Thick.mono (hy : Thick d y) (le : d' ≤ d) : Thick d' y :=
  (boxBracket_dvd _ le).trans hy

lemma Thick.isRoot (hy : Thick d y) (pos : 0 < d) : IsRoot y :=
  ⟨d, pos, hy⟩

lemma thick_zero : Thick d (0 : AinfC p) := dvd_zero _

lemma isRoot_zero : IsRoot (0 : AinfC p) := thick_zero.isRoot zero_lt_one

lemma thick_cpTeich {z : Tilt p (Cp p)} (hd : 0 ≤ d) (hz : ‖z‖ ≤ pRad p d) :
    Thick d (cpTeich z) := by
  have hb : ‖(boxTilt p d).val‖ = pRad p d := by
    rw [boxTilt_val _ hd, Tilt.norm_scale]
  have hz' : ‖z‖ ≤ 1 := hz.trans (hb ▸ (boxTilt p d).2)
  have hp : 0 < ‖(boxTilt p d).val‖ := hb.symm ▸ pRad_pos p _
  rw [cpTeich_eq hz', Thick, boxBracket_eq]
  apply map_dvd
  refine ⟨⟨z / (boxTilt p d).val, ?_⟩, ?_⟩
  · rw [mem_unitBall, norm_div]
    exact (div_le_one hp).mpr (hz.trans hb.ge)
  · exact Subtype.ext (mul_div_cancel₀ z (norm_pos_iff.mp hp)).symm

/-! ## Slice ideals -/

section

variable {T : Type*} [CommRing T] [Algebra (AinfC p) T]


lemma slice_first {x : T} : x ∈ boxSlice p x d := Ideal.subset_span (Set.mem_insert ..)

lemma slice_second {x : T} : boxScale p T d ∈ boxSlice p x d :=
  Ideal.subset_span (Set.mem_insert_of_mem _ rfl)

lemma slice_le {x : T} {I : Ideal T} (hx : x ∈ I) (hd : boxScale p T d ∈ I) :
    boxSlice p x d ≤ I :=
  Ideal.span_le.mpr <| Set.insert_subset hx (Set.singleton_subset_iff.mpr hd)

lemma slice_anti (p : ℕ) [Fact p.Prime] {T : Type*} [CommRing T] [Algebra (AinfC p) T]
    (x : T) : Antitone (boxSlice p x) :=
  fun _ _ h ↦ slice_le slice_first <| Ideal.mem_of_dvd _
    (map_dvd _ (boxBracket_dvd p h)) slice_second

lemma slice_reduce {x x' : T} (eq : boxSlice p x d = boxSlice p x' d)
    (h : d' ≤ d) : boxSlice p x d' = boxSlice p x' d' :=
  le_antisymm
    (slice_le ((slice_anti p x' h) (eq ▸ slice_first)) slice_second)
    (slice_le ((slice_anti p x h) (eq.symm ▸ slice_first)) slice_second)

lemma slice_assoc {x x' : T} (eq : Associated x x') :
    boxSlice p x d = boxSlice p x' d :=
  le_antisymm
    (slice_le (Ideal.mem_of_dvd _ eq.symm.dvd slice_first) slice_second)
    (slice_le (Ideal.mem_of_dvd _ eq.dvd slice_first) slice_second)

lemma slice_eq_of_dvd_sub {x x' : T} (h : boxScale p T d ∣ x - x') :
    boxSlice p x d = boxSlice p x' d := by
  have hx (z : T) : x - x' ∈ boxSlice p z d :=
    Ideal.mem_of_dvd _ h slice_second
  apply le_antisymm <;> refine slice_le ?_ slice_second
  · simpa using add_mem (hx x') (slice_first (x := x'))
  · simpa using sub_mem (slice_first (x := x)) (hx x)

end

namespace Request

variable {F : GField} {r : Request F} {ι : F →+* Cp p} {k : ℤ} {g : F.G}

lemma Close.refl : r.Close ι y y d := Eq.refl _

lemma Close.symm (h : r.Close ι y y' d) : r.Close ι y' y d := Eq.symm h

lemma Close.trans (h : r.Close ι y y' d) (h' : r.Close ι y' y'' d) : r.Close ι y y'' d :=
  Eq.trans h h'

lemma Close.mono (h : r.Close ι y y' d) (le : d' ≤ d) : r.Close ι y y' d' :=
  slice_reduce h le

lemma Hits.mono (h : r.Hits ι k g y d) (le : d' ≤ d) : r.Hits ι k g y d' :=
  slice_reduce h le

lemma Hits.close (h : r.Hits ι k g y d) (h' : r.Hits ι k g y' d) : r.Close ι y y' d :=
  Eq.trans h (Eq.symm h')

lemma Close.hits (h : r.Close ι y y' d) (h' : r.Hits ι k g y' d) : r.Hits ι k g y d :=
  Eq.trans h h'

variable (r ι)

lemma return_self : r.Return ι 0 r.g := by simp [Return, sheet]

lemma letter_sub :
    r.letter ι y - r.letter ι y' =
      sheetIdem p (r.sheet ι) * algebraMap _ _ (y' - y) := by
  simp only [letter, motion, map_sub]
  rw [add_sub_add_left_eq_sub, ← mul_sub, sub_sub_sub_cancel_left]

lemma close_of_thick_sub (h : Thick d (y' - y)) : r.Close ι y y' d := by
  apply slice_eq_of_dvd_sub
  rw [letter_sub]
  exact dvd_mul_of_dvd_right (map_dvd _ h) _

lemma close_of_thick (hy : Thick d y) (hy' : Thick d y') : r.Close ι y y' d :=
  r.close_of_thick_sub ι (dvd_sub hy' hy)

end Request
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
