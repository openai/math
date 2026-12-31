module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveRecipeEBlock
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Settings.Periodic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRClassicalDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsLaw

-- internal

/-!
# Periodicity of block coefficients

Shared step of X,C and metric block compilation: repeat any function
of the local input.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.BlockOK

set_option autoImplicit false

open Wave Set Filter Topology

variable {B : Set (X 3)} {t u L : ℝ}

lemma time_interior (x : X 4) (hx : x ∈ interior (cyl B t u)) :
    x 0 ∈ Ioo t u := /-impl-/ by
  rw [← interior_Icc]
  have h := (isOpenMap_eval 0).image_interior_subset _ (mem_image_of_mem _ hx)
  refine interior_mono ?_ h
  rintro _ ⟨y, hy, rfl⟩
  exact hy.1

variable {k l : ℕ∞} {s : Settings} {g : TenF}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A local coefficient, regular on the cylinder, remains regular
with repeated settings. Here the metric and base settings are periodic
(up to scale), and scale channels satisfy the end condition. In the proof
we have actual germ agreement (not just seam jets). -/
lemma input_periodic (h : BlockOK k (cyl B t (t + L)) s g)
    (hL : 0 < L) (hs : s.Periodic L) (hs' : s.ScaleEnds t (t + L))
    (hg : Function.Periodic g (X.cons L 0))
    (F : Inp ℝ → E)
    (hF : COn l (F ∘ (s.law.freeze g).input g) (cyl B t (t + L))) :
    let a := F ∘ ((s.repeated t L).freeze g).input g
    let b := F ∘ (s.law.freeze g).input g
    (COn l a {x | x.tail ∈ B} ∧ Function.Periodic a (X.cons L 0) ∧
      EqOn b a (cyl B t (t + L))) ∧ JetsSeam l B t (t + L) b := /-impl-/ by
  intro a b
  have per : shift L a = a := by
    have hg' : Match univ L g g := .of_eq (funext hg)
    have move := hs.move t hL 1
    rw [Int.cast_one, one_mul] at move
    exact (((move.freeze hg').input hg').map F).shift_eq
  have same : Match {x | x 0 ∈ Icc t (t + L)} 0 a b := by
    obtain ⟨d, -, hc⟩ := h.channels
    have seam : s.Seamed k _ d t L := ⟨hL, time_interior, hc, hs'⟩
    exact (((seam.start hs.Lambda).freeze (.refl g)).input (.refl g)).map F
  refine ⟨⟨?_, fun x => congrFun per x, fun x hx => (same.eqOn hx.1).symm⟩, ?_⟩
  · intro x hx
    obtain ⟨m, y, ht, rfl⟩ := exists_base t hL x
    rw [← shift_cAt_iff, shift_periods per]
    have hy : y ∈ cyl B t (t + L) := by
      refine ⟨Ico_subset_Icc_self ht, ?_⟩
      change y.tail + 0 ∈ B at hx
      rwa [add_zero] at hx
    exact (hF y hy).congr_of_eventuallyEq (same.at0 hy.1)
  · intro w _ y _
    have ht : t ≤ t + L := le_add_of_nonneg_right hL.le
    rw [← pds_congr w (same.at0 (x := X.cons t y) ⟨le_rfl, ht⟩),
      ← pds_congr w (same.at0 (x := X.cons (t + L) y) ⟨ht, le_rfl⟩)]
    have eq : X.cons (t + L) y = X.cons t y + X.cons L 0 := by
      funext i
      cases i using Fin.cases
      · rfl
      · exact (add_zero _).symm
    rw [eq]
    change _ = shift L (pds w a) _
    rw [← pds_shift, per]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.BlockOK
