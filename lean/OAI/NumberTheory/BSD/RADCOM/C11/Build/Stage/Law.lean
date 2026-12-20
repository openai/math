module
public import OAI.NumberTheory.BSD.RADCOM.C11.Build.Stage.Amplified
import OAI.NumberTheory.BSD.RADCOM.C11.Graded.GradeWeak
import OAI.NumberTheory.BSD.RADCOM.C11.Graded.Length
import OAI.NumberTheory.BSD.RADCOM.C11.World.Coherent
import OAI.NumberTheory.BSD.RADCOM.C11.World.RawTest
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.EIOpt
import OAI.NumberTheory.BSD.RADCOM.C11.Graded.DegreeBasic

/-!
# Word and phase laws on both graded systems
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Energy OAI.NumberTheory.HeckeWeil.AR

theorem Deg.EIGood.weak_test {M : Type*} [RankLat M] {B : Blocks} {v : Dims B}
    {d : Deg M (Form v)} {e : Euler v} (h : d.EIGood e)
    {X} (hX : 0 ≤ X) : (d.test X).Weak :=
  ⟨(h.test hX).toLaw, h.usc_test hX, (h.test hX).bdd, ⊤, fun _ _ => le_top⟩

namespace C11.Sample.Valid

variable {β : Beta} {C : Sheet} [C.Tensor] [C.Length] [C.Complete]
  [C.Rectangle] [C.Linear KB] {s : Sample C β} (h : s.Valid)
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
include h

theorem weak_plane (p : I → PProbe) : (s.plane.words.chart p).Weak := by
  intro A _
  apply (Deg.weak_comap_Iic_iff (fun _ => (h.plane.law.law p).le (A := A))).mp
  rw [plane_words, ← separate_combine (PProbe.image s.A ∘ p),
    ← s.raw.real_test_coord β]
  exact (h.raw.ei I A).weak_test (β.sq_nonneg _)

variable [C.Ab] [C.Biexact] [C.PureRects] [C.ProductLength]
  [PowerService] [PowerGradeService]

theorem weak_unc (p : I → PProbe) : (s.unc.words.chart p).Weak := by
  intro B _
  exact ((h.grades_unc.link p).same (h.slices_col B)).symm.weak
    ((h.weak_plane p trivial).gradeFil (h.filters_words B p) _)

theorem weak_cen (p : I → PProbe) : (s.cen.words.chart p).Weak := by
  intro B _
  exact ((h.grades_cen.link p).same (h.slices_col B)).symm.weak
    ((h.weak_plane p trivial).gradeFil (h.filters_words B p) _)

theorem compatible_unc : s.unc.Compatible := by
  intro J _ _ _ B X hX
  change Plane.Coherent ((((s.plane.chart J).D (s.baseCol B)).gradeFil (s.slices B) 0).deg X)
  rw [Deg.gradeFil_deg_zero]
  exact .sum fun x _ =>
    (s.compatible (hX.2 x)).sub (s.compatible ((h.filters_col B).lo x))

private theorem shift_coherent (B : (s.gr.word I).Col) (x : I → s.chain.ι)
    (r : ℝ) (hr : 0 ≤ r)
    (hr' : r ≤ len ((s.slices B).hi x) - len ((s.slices B).lo x)) :
    Plane.Coherent (r • (fun _ => -s.wordG x)) := by
  let m := len ((s.slices B).hi x) - len ((s.slices B).lo x)
  by_cases hm : m = 0
  · rw [le_antisymm (hr'.trans_eq hm) hr, zero_smul]
    exact .zero
  apply Plane.Coherent.smul
  apply Plane.Coherent.neg (G := fun _ => s.wordG x)
  rw [← inv_smul_smul₀ hm (fun _ => s.wordG x)]
  apply Plane.Coherent.smul
  have a := (s.compatible ((h.filters_col B).hi x)).sub
    (s.compatible ((h.filters_col B).lo x))
  convert a using 1
  exact funext (h.slices_phase B x)

theorem compatible_cen : s.cen.Compatible := by
  intro J _ _ _ B X hX
  change Plane.Coherent ((((s.plane.chart J).D (s.baseCol B)).gradeFil
    (s.slices B) (fun x _ => -s.wordG x)).deg X)
  rw [Deg.gradeFil_deg]
  exact .sum fun x _ =>
    ((s.compatible (hX.2 x)).sub (s.compatible ((h.filters_col B).lo x))).add
      (h.shift_coherent B x _ (sub_nonneg.mpr (len_mono ((s.slices B).lo_le_pull x X)))
        (sub_le_sub_right (len_mono ((s.slices B).pull_le_hi x X)) _))

variable [C.Compatible KB]

theorem law_unc : s.unc.Law where
  law := h.facts_unc.law
  spectator := h.facts_unc.spectator h.weak_plane h.plane.spectator rfl
  scalars := h.facts_unc.scalars KB h.plane.scalars
  compatible := h.compatible_unc
  rk := s.fil_chain.rk_gr.trans h.raw.rk
  total := h.total_unc

theorem law_cen : s.cen.Law where
  law := h.facts_cen.law
  spectator := h.facts_cen.spectator h.weak_plane h.plane.spectator s.shift_zero
  scalars := h.facts_cen.scalars KB h.plane.scalars
  compatible := h.compatible_cen
  rk := s.fil_chain.rk_gr.trans h.raw.rk
  total := h.total_cen

end C11.Sample.Valid
end OAI.NumberTheory.BSD.RADCOM
