module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ModelBand
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model.Tape
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Ink.Shade

/-!
# Cell ideals for box profiles

The branch condition on cells is indexed by frequency in the belt.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model
open Ink P2 Count

variable (p : Nat.Primes) {R : Type*} [CommRing R] [Algebra (Ink p) R]

/-- A coefficient and a depth generate one rectangular test ideal. -/
def slab (a : R) (d : ℝ) : Ideal R :=
  Ideal.span {a, algebraMap (Ink p) R (shade p d)}

variable {a b x : R} {d e : ℝ}

lemma mem_slab :
    x ∈ slab p a d ↔ ∃ y z : R, x = a*y + shade p d • z := by
  simp [slab, Ideal.mem_span_pair, Algebra.smul_def, mul_comm, eq_comm]

lemma slab_le {I : Ideal R} :
    slab p a d ≤ I ↔ a ∈ I ∧ algebraMap (Ink p) R (shade p d) ∈ I := by
  simp [slab, Ideal.span_le, Set.insert_subset_iff]

lemma slab_mem (a : R) (d) : a ∈ slab p a d := ((slab_le p).mp le_rfl).1
lemma shade_mem_slab (a : R) (d) :
    algebraMap (Ink p) R (shade p d) ∈ slab p a d := ((slab_le p).mp le_rfl).2

lemma slab_mono (ha : a ∣ b) (hd : d ≤ e) : slab p b e ≤ slab p a d := by
  rw [slab_le]
  exact ⟨Ideal.mem_of_dvd _ ha (slab_mem p a d),
    Ideal.mem_of_dvd _ (map_dvd _ (shade_dvd p hd)) (shade_mem_slab p a d)⟩

lemma slab_top (a : R) (hd : d ≤ 0) : slab p a d = ⊤ :=
  (Ideal.eq_top_iff_one _).mpr (by simpa [shade_of_nonpos p hd] using shade_mem_slab p a d)

variable (σ : Scale) (β : ℤ → R)

/-- Cell ideal for the box branch request, from the list of branch generators `β`. -/
def cellIdeal (D : ℝ) (B : FreqBox) (n : ℕ) (r : ℝ) : Ideal R :=
  ⨅ j, ⨅ (_ : r ∈ slice p B j), slab p (β j ^ rounds σ B.h n) (σ.k n * r * D)

lemma cell_on (D : ℝ) {B : FreqBox} (n : ℕ) {r : ℝ} {j : ℤ} (hj : r ∈ slice p B j) :
    cellIdeal p σ β D B n r = slab p (β j ^ rounds σ B.h n) (σ.k n * r * D) :=
  le_antisymm (iInf₂_le j hj) (le_iInf₂ fun _ hi => (slice_unique p B hj hi) ▸ le_rfl)

lemma cell_off (D : ℝ) {B : FreqBox} (n : ℕ) {r : ℝ} (h : ∀ j, r ∉ slice p B j) :
    cellIdeal p σ β D B n r = ⊤ :=
  top_le_iff.mp (le_iInf₂ fun j hj => (h j hj).elim)

lemma cell_duration (h : d ≤ e) (B : FreqBox) (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    cellIdeal p σ β e B n r ≤ cellIdeal p σ β d B n r :=
  iInf_mono fun _ => iInf_mono fun _ =>
    slab_mono p dvd_rfl (mul_le_mul_of_nonneg_left h (by positivity))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model
