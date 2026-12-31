module

public import OAI.NumberTheory.Langlands.InterpolateGlass
import OAI.NumberTheory.Langlands.Cyc.Family.Regular
import OAI.NumberTheory.Langlands.Study.StudyWittBasic

/-!
# Regular root system
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Cyc.Chamber


open BLine

variable {p : ℕ} [Fact p.Prime] {o : K p} {target : Set (K p)} {T δ D : ℝ}
    (H : Chamber o target T δ D)

lemma root_regular (s : Study (K p)) (hs : H.openSet ⊆ s.region)
    (hi : s.RegOn H.openSet id) (n) :
    s.WRegOn H.openSet (fun z => H.root n (H.proj z)) := by
  have f := Family.of_open hs H.isOpen hi (fun _ hz => (H.good hz).disk)
  refine (f.step (-(n : ℤ))).reg_E.congr hs (fun x hx => ?_)
  filter_upwards [(tendsto_pt_cn x).eventually (H.isOpen.mem_nhds hx)] with z hz
  rw [H.proj_mem hz]
  rfl

end OAI.NumberTheory.Langlands.Cyc.Chamber
