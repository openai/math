module

public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Pages

/-!
# Finite standard pole variations
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.REC

open Scale Studio CX CX.Stream

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {I : Batch} {R : Type} [Ring R] {J : Type}
  {F : Fabric R (HD I K)}
  {S : Finset (Place ℚ)} {d : Shift (HD I K)}

abbrev Poles (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K] := ℕ →₀ Pole K

def width (b : ℕ → ℝ) (v : Poles K) (x : ℕ) : ℝ :=
  b x + Pole.width (v x)

def Warm (b : ℕ → ℝ) (v : Poles K) : Prop := ∀ x, 0 < width b v x

def ratio (b : ℕ → ℝ) (v : Poles K) :=
  ∏ x ∈ v.support, ENNReal.ofReal (width b v x / b x)

def charge (I : Batch) : Poles K →+ HD I K :=
  rect.comp (Finsupp.mapRange.addMonoidHom (HP.const I))

lemma charge_fst (v : Poles K) (x) : (charge I v).1 x = HP.const I (v x) := rfl

lemma charge_snd (v : Poles K) : (charge I v).2 = 0 := rfl

def offset (I : Batch) (v : Poles K) := shift (charge I v)

@[simp] lemma offset_zero : offset I (0 : Poles K) = 0 := by simp [offset]

@[simp] lemma offset_apply (v : Poles K) (a) : offset I v a = charge I v + a := rfl

lemma charge_single (x) (p : Pole K) :
    charge I (Finsupp.single x p) = mark x (HP.const I p) := by
  refine Prod.ext ?_ rfl
  ext y : 1
  by_cases h : x = y <;> simp [charge_fst, h]

lemma hpc_inf (p q : Pole K) :
    HP.const I p ⊓ HP.const I q = HP.const I (p ⊓ q) :=
  (((HP.draw_const ..).inf (HP.draw_const ..)).eq (HP.draw_const ..)).mpr
    (Filter.Eventually.of_forall fun _ _ => rfl)

lemma hpc_mono : Monotone (HP.const I (K := K)) := by
  intro p q h
  rw [← inf_eq_left, hpc_inf, inf_eq_left.mpr h]

lemma charge_mono : Monotone (charge I (K := K)) :=
  fun _ _ h => ⟨fun x => hpc_mono (h x),le_rfl⟩

lemma offset_mono {v w : Poles K} (h : v ≤ w) (a) :
    offset I v a ≤ offset I w a :=
  add_le_add_left (charge_mono h) _

lemma offset_diff (v : Poles K) (x) (p q) (a) :
    offset I (v.update x q) a =
      offset I (v.update x p) a + mark x (HP.const I (q-p)) := by
  have : v.update x q = v.update x p + Finsupp.single x (q-p) := by
    ext y : 1
    by_cases h : x = y
    · subst y; simp
    · simp [Ne.symm h]
  rw [this, offset_apply, map_add, charge_single, add_right_comm, offset_apply]

lemma Warm.update {v : Poles K} {b : ℕ → ℝ} (h : Warm b v)
    (x p) (hp : 0 < b x + Pole.width p) :
    Warm b (v.update x p) := by
  intro y
  rcases eq_or_ne y x with rfl|ne
  · simpa [width] using hp
  · simpa [width, ne] using h y

lemma warm_zero {b : ℕ → ℝ} (hb : ∀ i, 0 < b i) : Warm b (0 : Poles K) := by
  simpa [Warm, width]

lemma ratio_pos {b : ℕ → ℝ} (hb : ∀ i, 0 < b i)
    {v : Poles K} (h : Warm b v) : 0 < ratio b v :=
  pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ =>
    (ENNReal.ofReal_pos.mpr (div_pos (h i) (hb i))).ne')

@[simp] lemma ratio_zero (b) : ratio b (0 : Poles K) = 1 := by simp [ratio]

end OAI.NumberTheory.Langlands.BlochKato.TP.REC
