module

public import OAI.NumberTheory.BSD.C10.Stage.Expansion
import OAI.NumberTheory.BSD.C10.Project.Grow

public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10.XStage
open Filter
open scoped Quaternion

variable {Ω : Sample} {I : Idx} {s : XStage I Ω}

theorem Split.eventually_expansion {L : Region I Ω} {loc} (hs : s.Split L loc)
    (D : Idx) (R : Matrix I D ℍ) (T : Matrix D I ℍ)
    (k : D → L.Index) (hR : L.Mat L.site k (fun _ => R))
    (hT : L.Mat k L.site (fun _ => T)) :
    ∀ᶠ b in atTop, ∃ (e : s.Expansion D R T b) (loc' : e.stage.A → L.Index),
      e.stage.Split L loc' ∧
      (∀ a, loc' (e.emb.anc a) = loc a) ∧
      (∀ d, loc' (e.fresh d) = k d) := by
  filter_upwards [s.p.eventually_ok_block D s.cont
      (continuous_const (y := s.B * R)) s.ok] with b hok
  let e : s.Expansion D R T b := {
    stage := s.grow D _ _ T continuous_const continuous_const hok
    emb := s.toGrow ..
    fresh := .inr
    clean := s.p.fresh_toGrow D
    B := rfl
    cross := fun _ => rfl
    diag := fun _ => rfl
  }
  refine ⟨e, Sum.elim loc k, ?_, fun _ => rfl, fun _ => rfl⟩
  exact hs.grow continuous_const continuous_const hok (hs.B.mul hR) (.smul b .one) hT

theorem eventually_expansion (s : XStage I Ω) (D : Idx)
    (R : Matrix I D ℍ) (T : Matrix D I ℍ) :
    ∀ᶠ b in atTop, Nonempty (s.Expansion D R T b) := by
  have h := s.split_whole (fun _ => ())
  filter_upwards [h.eventually_expansion D R T (fun _ => ()) .whole .whole] with b hb
  exact ⟨hb.choose⟩

end OAI.NumberTheory.BSD.C10.XStage
