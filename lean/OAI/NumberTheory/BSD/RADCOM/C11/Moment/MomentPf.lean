module
public import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Passage
import OAI.NumberTheory.BSD.RADCOM.C11.GVal.Add
import OAI.NumberTheory.BSD.RADCOM.C11.Score.PowerLemmas
import OAI.NumberTheory.BSD.RADCOM.C05.EI.Cross

/-!
# Assemble the moment comparison
-/

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.RADCOM.C11.Moment
open Sheet Energy Filter MeasureTheory

variable {B : Blocks} {v : Dims B} {C D : Sheet}

private theorem Stage.Valid.symm [C.Length] [C.Complete] {s : Stage C v} (h : s.Valid) :
    s.e.IsSymm := by
  have := (h.raw_ei s.W.oneCol).symm
  change ((Nat.card Unit : ℝ) • s.e).IsSymm at this
  simpa using this

private theorem Corridor.Valid.symm [UPTheory] [C.Length] [C.Complete] {u : Ultrafilter ℕ}
    [D.Length] {F : (UP u (fun _ => C)).Map D} [F.PP] {r : Corridor F v} (h : r.Valid) :
    r.e.IsSymm := fun _ _ =>
  tendsto_nhds_unique_of_eventuallyEq
    (Euler.tendsto_apply h.e_lim tendsto_const_nhds tendsto_const_nhds)
    (Euler.tendsto_apply h.e_lim tendsto_const_nhds tendsto_const_nhds)
    (.of_forall fun i => (h.stage i).symm _ _)


set_option synthInstance.maxSize 1024 in
public theorem momentTheorem
    [ProbeTheorem] [ChamberTheorem] [PassageTheorem] [CorridorTheorem] :
    MomentTheorem where
  expected := by
    intro _ u C D _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      F _ _ _ _ _ _ β S _ s w L hu hs hw hl A p Q hq I _ _ _ J ht hc hshear ε hε
    have : FreeUl u := .of_nat hu
    have hr := ProbeTheorem.valid hu hs hw I
    have hlaw : MeasurePreserving Prod.snd J.law (L.power I).law :=
      ⟨measurable_snd, by rw [←ht, Label.snd, Label.law_map _ measurable_snd]⟩
    have hg : GradeLaw (Fintype.card I * (β : ℝ)⁻¹) (L.power I).law
        (fun x => ∑ i, x i) := by
      rw [Label.law_power]
      exact hl.coupled.grade.gradeLaw.piSum I
    refine ChamberTheorem.claim (hg.comp hlaw) ?_ ?_ hr.symm ?_ ?_
    · let a : PairChannel I := (Channel.ofInt ε, 0)
      have hm := (hc.theta ones fstDir ⟨1,0,by simp⟩ (FreeAbelianGroup.of a)).integrable
      simpa [a, zipChannel] using! hm
    · exact hc.mass.mono fun x hx => hx.nonneg _ _
    · refine (integral_from_law hlaw (hg.integrable_q β)).trans ?_ |>.symm
      simpa only [GVal.g, Prod.fst_sum] using! hl.euler I
    · intro pos
      filter_upwards [PassageTheorem.passage hu hs hw hl hq ht hc hshear hr ε hε pos]
        with n hn
      intro T htT hT
      obtain ⟨_,hp⟩ := hn htT hT
      exact CorridorTheorem.outcome htT hr hp

end OAI.NumberTheory.BSD.RADCOM.C11.Moment
