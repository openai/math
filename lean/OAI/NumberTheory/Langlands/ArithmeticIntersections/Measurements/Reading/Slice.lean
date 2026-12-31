module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Reading.ReadingBasic
import OAI.ArithmeticGeometry.Langlands.RectangleRegularity

/-!
# Products of slices at a real depth
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Reading

open ArithmeticGeometry.Langlands

open Filter

variable {p : ℕ} [Fact p.Prime]
variable {T : Type} [CommRing T] [Algebra (AinfC p) T]

abbrev From (p : ℕ) (d : ℝ) := {r : ℚ // d ≤ r * Real.log p}

instance (p : ℕ) [Fact p.Prime] (d) : Nonempty (From p d) :=
  let ⟨_,h,_⟩ := exists_depth_btwn p (lt_add_one d)
  ⟨⟨_,h.le⟩⟩

lemma mem_slice_eventually (x z : T) (d : ℝ) :
    z ∈ slice p x d ↔ ∀ᶠ r : From p d in atBot, z ∈ boxSlice p x r := by
  rw [mem_slice]
  constructor
  · rintro ⟨r,h,g⟩
    filter_upwards [eventually_le_atBot (⟨r,h⟩ : From p d)] with s hs
    exact boxSlice_anti _ _ hs g
  intro h
  obtain ⟨r,hr⟩ := h.exists
  exact ⟨r,r.property,hr⟩

variable {X : Type} [Finite X]
local notation "R" => AinfC p

def sliced (x : T) (y : X → T) (w : ℝ) : Reading p X where
  ball d := Submodule.comap (combine p y) ((slice p x d).restrictScalars R)
  weight := w

lemma valid_sliced (x : T) (y : X → T) (w : ℝ) (hw : 0 ≤ w)
    (size : SliceSize p x w)
    (model : ∀ a : ℚ, 0 ≤ a → ∃ (ι : Type) (_ : Finite ι) (k : ℕ) (t : ι → X → R),
      ∀ z b, 0 ≤ b → b ≤ a → (combine p y z ∈ boxSlice p x b ↔
        ∀ i, combine p (t i) z ∈ boxRect p k b)) :
    (sliced (p := p) x y w).Valid where
  weight_nonneg := hw
  bound d e := (boxOut_comap_le (combine p y) _ _).trans_eq (size.out d e)
  model cap := by
    obtain ⟨a,ha,-⟩ := exists_depth_btwn p (lt_add_one (max 0 cap))
    obtain ⟨ι,_,k,t,h⟩ := model a ((depth_nonneg p).mp ((le_max_left ..).trans ha.le))
    let _ := Fintype.ofFinite ι
    use Finset.univ.toList.map fun i => ⟨k,t i⟩
    intro d hd
    rw [iInf_mem_map]
    ext z
    change combine p y z ∈ slice p x d ↔ _
    simp only [Finset.mem_toList, Finset.mem_univ, iInf_true, DigitRow.reading,
      Submodule.mem_iInf, mem_digit]
    rcases le_total d 0 with hd' | hd'
    · simp [slice_top _ _ hd']
    simp_rw [mem_slice_eventually, ← eventually_all]
    refine eventually_congr ?_
    have : d ≤ a * Real.log p := hd.trans ((le_max_right ..).trans ha.le)
    filter_upwards [eventually_le_atBot (⟨a,this⟩ : From p d)] with b hb
    exact h z b ((depth_nonneg p).mp (hd'.trans b.property)) hb

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Reading
