module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fees

/-!
# Compatibility of palette scales
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter Scale
open scoped Studio.Slices

open scoped Studio.RowGrowth
open HB (natScale cubeFee invScale logScale)

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {P : Packets K}

section

variable {I : ℕ → Type} {E : HS I K} {c : HT I} {r s : ℝ} {h : HB I}

lemma HS.Tinted.widen (he : E.Tinted P c r h) (hrs : r ≤ s) (hs : 2*s < Real.log 2) :
    E.Tinted P c s h := { he with dab := he.dab.widen hrs hs }

lemma HS.Stout.widen (he : E.Stout P c r h) (hrs : r ≤ s) (hs : 2*s < Real.log 2) :
    E.Stout P c s h := { he with toTinted := he.toTinted.widen hrs hs }

end

variable {I : Batch} {E : HS I K}

lemma palette_radius {r : ℝ} (h : r ≤ 0.17) : 2 * r < Real.log 2 :=
  lt_of_lt_of_le (by linarith) (Real.one_sub_inv_le_log_of_pos (by norm_num))

lemma Sample.pencil (he : Sample P E) (π : I.Blocks) : Pencil π P E := by
  refine ⟨_, _, he.stout.widen (by norm_num) (palette_radius (by norm_num)),
    ?_, ?_, ?_, he.flat.of_all _, ?_, ?_⟩
  · row_growth []
  · row_growth []
  · row_growth []
  · ultra with n i j h
    rfl
  · ultra with n i j h
    rfl

lemma Sample.broad (he : Sample P E) : Broad P E sampleTime := by
  refine ⟨_, he.stout.toTinted.widen (by norm_num) (palette_radius (by norm_num)),
    Nano.of_le ?_ zero_le_one, ?_, ?_, he.flat, ?_, ?_⟩
  · row_growth []
  · row_growth []
  · row_growth []
  · ultra with n i j h
    rfl
  · ultra with n i j h
    rfl

lemma NoiseStrong.noise (he : NoiseStrong P E) : Noise E := by
  refine ⟨_, (he.stout.dab.widen (by norm_num) (palette_radius (by norm_num))).grow ?_,
    ?_, ?_, he.flat, ?_⟩
  · row_growth []
  · row_growth []
  · row_growth []
  · ultra with n i j h
    rfl

/-- Skinny trial with a specified minimum rebate scale at the second end. -/
def Slim (P : Packets K) (E : HS I K) (M : HB I) : Prop :=
  ∃ h, E.Stout P slimTime 0.06 h ∧ h ≪ₙ invScale ^ 5 ∧
    2 * M ≤ (turn E).mass ∧ Batch.Flat I.all (rows E) ∧ Batch.Flat I.all (rows h)

lemma front_slimTime : (slimTime : HT I).front = natScale ^ 5 := by
  row_growth []

variable {M : HB I}

lemma Slim.trial (he : Slim P E M) : Trial P E := by
  obtain ⟨h, hs, hh, _, hf, hf'⟩ := he
  refine ⟨_, _, hs.toTinted, Nano.of_le ?_ zero_le_one, ?_, ?_, hf, ?_, hf'⟩
  · row_growth []
  · simpa only [front_slimTime, ← mul_pow, HB.natScale_mul_invScale, one_pow] using
      hh.mul_left (HT.front_nonneg slimTime)
  · row_growth []
  · ultra with n i j h'
    rfl

lemma Slim.nonneg (he : Slim P E M) : 0 ≤ E := he.trial.nonneg

variable {S : Finset (Place ℚ)} {x y : ℕ} {d : HB I}

lemma Slim.envoy_double (h : Slim P E M) (hxy : x ≠ y)
    (hd : invScale ^ 2 ≤ d) :
    Envoy S x y (E+E) (mark x (HP.stamp S d)) := by
  obtain ⟨_,hs,hh,_⟩ := h
  apply (hs.dab.add hs.dab).envoy hxy
  apply le_trans _ hd
  obtain ⟨_, hb⟩ := hh.nat_bound
  row_growth [hs.dab.thick, hb]

lemma Slim.envoy (h : Slim P E M) (hxy : x ≠ y)
    (hd : invScale ^ 2 ≤ d) :
    Envoy S x y E (mark x (HP.stamp S d)) :=
  (h.envoy_double hxy hd).single h.nonneg

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
