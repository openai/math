module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Pi
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Pattern
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.TestBasics
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene.BlendBasic

/-!
# Pattern basics
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Measurements
open scoped RealInnerProductSpace

variable {p : ℕ} [Fact p.Prime] {N : Type}

lemma putHeat_zero (c : LocalScene p N) (ap : Apt N) (L : Type) [Finite L] (t) :
    putHeat c ap L t 0 = c.D.record (0,t) id := by
  simp [putHeat, Apt.atTime]

lemma record_le_putHeat (c : LocalScene p N) (ap : Apt N) (L : Type) [Finite L] (t M) :
    c.D.record (0,t) id ≤ putHeat c ap L t M := le_sup_left

lemma vert_putHeat (c : LocalScene p N) (ap : Apt N) (L : Type) [Finite L] (t M h) :
    c.D.vertState h (putHeat c ap L t M) = putHeat c ap L (t+h) M := by
  simp [putHeat, Scene.vert_record, higher, Apt.atTime]

@[fun_prop]
lemma continuous_peak (s : Rise) (a b M T : ℝ) : Continuous (peak s a b M T) := by
  unfold peak; fun_prop

lemma isDepth_peak (s : Rise) (a b M T : ℝ) : IsDepth (peak s a b M T) :=
  .of_continuous (continuous_peak ..)

lemma real_inner_plane (x : ℝ) (q : Plane) : ⟪(x:Plane), q⟫ = x*q.re := by
  rw [Complex.inner]; simp [mul_comm]

lemma Reading.radio_valid [ProfileAPI] (r : Reading) (ι : r.F →+* Cp p) :
    (r.radio ι).Valid := Measurements.Reading.valid_physical _

lemma Story.Cube.radio_valid [ProfileAPI] (q : Story.Cube) (ι : q.F →+* Cp p) :
    (q.radio ι).Valid := Measurements.Reading.valid_branch _ _ _

variable [Nontrivial N] [VerticalSystem]
variable (c : LocalScene p N) (ap : Apt N)

section
variable {L : Type} [Finite L]

lemma putHeat_le_putRead (r : Measurements.Reading p L) (s a b t M T) :
    putHeat c ap L t M ≤ putRead c ap r s a b t M T := le_sup_left

lemma record_le_putRead (r : Measurements.Reading p L) (s a b t M T) :
    c.D.record (0,t) id ≤ putRead c ap r s a b t M T :=
  (record_le_putHeat ..).trans (putHeat_le_putRead ..)

variable {r : Measurements.Reading p L} [TestAPI]

lemma putRead_zero (hr : r.Valid) (s a b t M) :
    putRead c ap r s a b t M 0 = putHeat c ap L t M := by
  unfold putRead putHeat
  rw [sup_eq_left]
  have hm := c.test_mono ap t hr (isDepth_peak s a b M 0)
    (g := fun q => ⟪(M:Plane), q⟫)
    (Filter.Eventually.of_forall fun q => by
      simp only [peak, zero_mul, add_zero, real_inner_plane]
      rcases le_total q.re 0 with h|h
      · rw [posPart_eq_zero.mpr h, mul_zero]
        exact posPart_nonneg _
      · rw [posPart_of_nonneg h]; exact le_posPart _)
  apply hm.trans
  rw [← State.pull_id (c.test ..)]
  exact c.test_site (c.held_iff.mpr le_sup_left) (c.held_iff.mpr le_sup_right) hr

lemma vert_putRead (hr : r.Valid) (s a b t M T h) :
    c.D.vertState h (putRead c ap r s a b t M T) = putRead c ap r s a b (t+h) M T := by
  unfold putRead
  rw [map_sup, vert_putHeat, c.vert_test hr (isDepth_peak _ _ _ _ _)]

end

namespace Story

variable (x : Story) (emb : Hopper p) (s : ℕ)

lemma record_le_slotPly (t u v) (i : x.Slot s) :
    c.D.record (0,t) id ≤ x.slotPly c ap emb s t u v i := by
  rcases i with i|i|i
  · exact record_le_putRead ..
  · exact record_le_putRead ..
  · exact record_le_putHeat ..

variable [TestAPI]

def baseline : x.Slot s → ℝ
  | .inl i => (x.phys i.1).M
  | .inr (.inl i) => (x.box i.1).M / (x.box i.1).α i.2.1
  | .inr (.inr i) => (x.heat i).M

lemma slotPly_zero (t u) (i : x.Slot s) :
    x.slotPly c ap emb s t u 0 i = putHeat c ap _ t (u*x.baseline s i) := by
  rcases i with i|i|i
  · rw [slotPly, Phys.ply, zero_mul, putRead_zero _ _ (Reading.radio_valid ..)]
    rfl
  · rw [slotPly, Box.ply, zero_mul, putRead_zero _ _ (Cube.radio_valid ..)]
    rfl
  · rw [slotPly, Heat.ply, zero_mul, add_zero]
    rfl

lemma vert_slotPly (t u v) (i : x.Slot s) (h) :
    c.D.vertState h (x.slotPly c ap emb s t u v i) = x.slotPly c ap emb s (t+h) u v i := by
  rcases i with i|i|i
  · exact vert_putRead _ _ (Reading.radio_valid ..) ..
  · exact vert_putRead _ _ (Cube.radio_valid ..) ..
  · exact vert_putHeat ..

lemma vert_ply (t u v h) :
    c.D.vertState h (x.ply c ap emb s t u v) = x.ply c ap emb s (t+h) u v := by
  simp only [ply, OrderIso.map_iSup, Scene.vertState_pull, vert_slotPly]

end Story

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Measurements
variable {p : ℕ} [Fact p.Prime] {N : Type} (c : LocalScene p N) (ap : Apt N)

lemma putHeat_pull {L K : Type} [Finite L] [Finite K] (t M)
    (f : K → L) (hf : Function.Injective f) :
    (putHeat c ap L t M).pull f = putHeat c ap K t M := by
  simp only [putHeat, State.pull_sup, Scene.pull_record, id_eq]
  congr 1 <;> exact c.D.record_eq _ (fun _ _ => hf.eq_iff)

lemma putHeat_prod (L K : Type) [Finite L] [Finite K] (t M) :
    putHeat c ap (L × K) t M =
      (putHeat c ap L t M).pull Prod.fst ⊔ (putHeat c ap K t M).pull Prod.snd := by
  have h z := c.D.record_prod z (Prod.fst : L × K → L) Prod.snd
  change ∀ z, c.D.record z id = _ at h
  simp only [putHeat, State.pull_sup, Scene.pull_record, id_eq, h]
  exact sup_sup_sup_comm ..

lemma putHeat_pi {I : Type} [Finite I] (X : I → Type) [∀ i, Finite (X i)] (t M) :
    putHeat c ap (∀ i, X i) t M =
      ⨆ i, (putHeat c ap (X i) t M).pull (fun w => w i) := by
  simp only [putHeat, State.pull_sup, Scene.pull_record, id_eq]
  rw [iSup_sup_eq, Scene.record_pi_id, Scene.record_pi_id]

variable [Nontrivial N] [VerticalSystem]

namespace Story

variable (x : Story) (emb : Hopper p) (s : ℕ)

lemma record_le_ply (t u v) :
    c.D.record (0,t) id ≤ x.ply c ap emb s t u v := by
  rw [c.D.record_pi_id]
  refine iSup_mono fun i => ?_
  convert State.pull_mono (fun w : x.Word s => w i) (x.record_le_slotPly c ap emb s t u v i)
    using 1
  rw [Scene.pull_record]
  rfl

lemma ply_cold [TestAPI] (t) :
    x.ply c ap emb s t 0 0 = c.D.record (0,t) id := by
  simp only [ply, slotPly_zero, zero_mul, putHeat_zero, Scene.pull_record, id_eq]
  rw [c.D.record_pi_id]

end Story

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
