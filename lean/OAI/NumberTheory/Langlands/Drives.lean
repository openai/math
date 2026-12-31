module

import OAI.NumberTheory.Langlands.RankHomGrid
import OAI.NumberTheory.Langlands.BT.CAT
import OAI.NumberTheory.Langlands.CAT0Line
import OAI.NumberTheory.Langlands.VelocityLaws
public import OAI.NumberTheory.Langlands.LocalMarks
public import OAI.NumberTheory.Langlands.VelocityTensor
public import OAI.NumberTheory.Langlands.ThermometerLift

/-!
# Tensor products of marked lines

It is convenient to forget which cell or base form: a real meter
`Drives` a curve when it gives the two velocities at infinity and the
curve follows both rays from time zero (whether or not they join in
a geodesic line).
-/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands
open scoped Ac
open EBT Set _root_.Filter

variable [GenericKit.{u}] [VelocityKit.{u}] {C : Ac.{u}} [Abel C]
variable [TauDepth C] [Measured C] [LengthComplete C] {P : FG C}

namespace Meter

def Drives (m : Meter (Sb P) ℝ) (f : ℝ → CForm P) : Prop :=
  ∀ t : ℝ, ∀ ⦃n⦄, m.Read n (t * ·) →
    ∃ F : Score2 (Sb P), F.toScore = n.score ∧ f t = CForm.advance (f 0) F

variable {m : Meter (Sb P) ℝ} {f : ℝ → CForm P} {L : LForm P}

theorem Marks.drives_slide {g : ℝ → L.Cell} (h : m.Marks g) (x : L.Cell) :
    m.Drives (fun t => (slide g x t).val) := by
  intro t n r
  simp only [slide_zero]
  obtain ⟨_, h₁, h₂⟩ := h.slide_advance t r
  exact ⟨_, h₁, h₂ x⟩

theorem Marks.drives {g : ℝ → L.Cell} (h : m.Marks g) :
    m.Drives (fun t => (g t).val) := by
  have := BT.cat L.Cell
  simpa only [h.line.slide_line, zero_add] using h.drives_slide (g 0)

theorem Drives.read_scale (h : m.Drives f) (s : ℝ) {n} (r : m.Read n (s * ·)) :
    n.Drives (fun t => f (s * t)) := by
  intro t k q
  simp only [mul_zero]
  apply h
  rw [mul_comm, show ((t * s) * ·) = fun u => t * (s * u) by ext; rw [mul_assoc]]
  exact r.trans q

theorem Drives.ray (h : m.Drives f) :
    ∃ F : Score2 (Sb P), F.toScore = m.score ∧
      ∀ t : ℝ, 0 ≤ t → f t = CForm.advance (f 0) (F.scale t) := by
  obtain ⟨F, hf, -⟩ := h 1 (n := m) (by simp only [one_mul]; exact m.read_self)
  refine ⟨F, hf, fun t ht => ?_⟩
  obtain ⟨G, hg, e⟩ := h t (m.read_map _ (by fun_prop))
  have : G = F.scale t :=
    Score2.toScore_injective (by rw [hg, Score2.toScore_scale, hf, score_map_scale m ht])
  rwa [this] at e

private theorem Drives.pos {g : ℝ → L.Cell} (h : m.Drives (fun t => (g t).val))
    (hg : IsGeoLine g) :
    (L.velocity.symm (titsEnd g)).toScore = m.score := by
  have := BT.cat L.Cell
  obtain ⟨F, hf, e⟩ := h.ray
  have : titsEnd g = L.velocity F := by
    refine Tits.unique (g 0) fun t ht => ?_
    apply Cell.ext
    rw [hg.end_ray 0 ht, zero_add, L.velocity_ray_val, e t ht]
  rwa [this, IsometryEquiv.symm_apply_apply]

theorem Drives.marks {g : ℝ → L.Cell} (h : m.Drives (fun t => (g t).val))
    (hg : IsGeoLine g) : m.Marks g := by
  refine ⟨hg, h.pos hg, ?_⟩
  have hr : m.Read (m.map _ measurable_neg) (-1 * ·) := by simpa using m.read_map _ measurable_neg
  have hd := h.read_scale (-1) hr
  simp only [neg_one_mul] at hd
  exact Drives.pos (g := fun t => g (-t)) hd hg.rev

theorem drives_const (x : CForm P) : (Meter.const _ 0).Drives (fun _ => x) := by
  intro t n r
  rw [← r.map_eq, const_map, mul_zero]
  exact ⟨0, by rw [score_const]; rfl, by simp⟩

variable {Q : FG C}

theorem Drives.via_iso (h : m.Drives f) (e : IsoA P Q) :
    (m.via e).Drives (fun t => CForm.reframe e (f t)) := by
  intro t n r
  have s := m.read_map (t * ·) (by fun_prop)
  obtain ⟨F, hf, eq⟩ := h t s
  let G : Score2 (Sb Q) := ⟨e.rankHom.mapScore F, F.l2.mapScore _⟩
  refine ⟨G, ?_, ?_⟩
  · change e.rankHom.mapScore _ = _
    rw [hf, ← score_push, r.eq (s.push e.rankHom) .rfl]
  · dsimp only
    rw [eq, CForm.advance_reframe e (f 0) (F := F) (G := G)]
    intro u a
    change _ ∈ e.sub _ ↔ _
    rw [IsoA.mem_sub]
    simp

variable [LocalCore C] [SemTensor C] [TailTensor C] [TensorMeasured (FG C)]

theorem Drives.tensorAdd {n : Meter (Sb Q) ℝ} {g : ℝ → CForm Q}
    (h : m.Drives f) (k : n.Drives g) :
    (m.tensorAdd n).Drives (fun t => CForm.tensor (f t) (g t)) := by
  intro t p r
  have s := m.read_map (t * ·) (by fun_prop)
  have u := n.read_map (t * ·) (by fun_prop)
  obtain ⟨F, hf, ef⟩ := h t s
  obtain ⟨G, hg, eg⟩ := k t u
  refine ⟨FG.tensorFlag F G, ?_, ?_⟩
  · have e :=
      ((m.read_self.tensorAdd_of_joint n.read_self (boxJoint _ _)).trans r).eq
        (s.tensorAdd_of_joint u (boxJoint _ _)) (.of_forall (fun _ => mul_add ..))
    rw [e, score_tensorAdd, ← hf, ← hg]
    rfl
  · dsimp only
    rw [ef, eg, CForm.advance_tensor]

end Meter

/-! ## Integral tensor meters -/

namespace LForm.IntegralMeter

open scoped Ac
variable {Q : FG C} {L : LForm P} {M : LForm Q}
variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
variable {m : Meter (Sb P) S}

omit [VelocityKit.{u}] in
theorem via_iso (e : IsoA P Q) (hf : L.Integral M e.hom)
    (hg : M.Integral L e.inv) (hm : L.IntegralMeter m) :
    M.IntegralMeter (m.via e) := by
  intro a
  rw [Meter.via, Meter.proj_push_iso]
  exact hg.seq ((hm a).seq hf)

variable [LocalCore C] [SemTensor C] [TailTensor C] [TensorMeasured (FG C)]

theorem spaceTensor {n : Meter (Sb Q) T} (hm : L.IntegralMeter m)
    (hn : M.IntegralMeter n) (h : m.BoxJoint n) :
    (L.tensor M).IntegralMeter (m.spaceTensor n) := by
  rw [Meter.spaceTensor, Meter.tensor]
  refine IntegralMeter.prod ?_ ?_ h
  · intro a
    rw [Meter.proj_onLeft]
    simpa using (hm a).tensor M.integral_aid
  · intro b
    rw [Meter.proj_onRight]
    simpa using L.integral_aid.tensor (hn b)

end LForm.IntegralMeter
end OAI.NumberTheory.Langlands
