module
public import OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grade.Scene
import OAI.NumberTheory.BSD.RADCOM.Mix.Variation

/-!
# The reference factor gives a conservation base
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grading

open Mix Translation Conservation

variable [EvalTheory]

namespace Scene

variable (s : Scene)

theorem marks : s.m.Valid := marks_valid s.ok.spread

theorem ref_valid : (refFrame s.p).Valid := (frames_valid s.p).split.right
theorem z_valid : (zFrame s.p).Valid := (frames_valid s.p).split.left

theorem lane (i) : (s.p i).lane ∈ (refFrame s.p).slots := by
  change _ ∈ (frames _).slots
  rw [frames_slots]
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

theorem ref_aux : (refFrame s.p).aux = s.m.refs := (marks_refs s.p).symm

theorem frame_mixed {b : Frame s.n} (h : b.Valid) :
    Mixed (s.M.pen b) b.mark b.aux 0 where
  toEx := s.M.ex h
  toLinear := s.M.linear h
  bun := s.M.all_bundle h
  supp := s.M.supp h
  disjoint := h.disj
  dom := s.M.dom h
  tail := .zero

theorem reference : Reference s.H s.m.refs s.Cov where
  toMixed := s.ref_aux ▸ s.frame_mixed s.ref_valid
  rank := s.axis.cal.rank rfl
  semi {x} hx := by
    have ok := (s.M.mem_dom s.ref_valid).mp hx
    have result := s.M.semi ok
    rw [Frame.energy_aux rfl, ok.inner_gram_eq (G := s.Cov) rfl
      (fun _ _ _ _ => Frame.re_cov_qinc _ _ _)] at result
    exact result

theorem base : Base s.m s.A s.H s.F s.ta s.tw s.Cov where
  toAmbient := s.panel.ambient
  left := s.panel.core
  joint := s.panel.joint
  ref := s.reference
  entry i j k := (Frame.cov_qinc_μ_μ _ (s.lane i) (s.lane i) j k).trans (ite_eq_left rfl)

end Scene

end OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grading
