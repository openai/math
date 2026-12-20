module
public import OAI.NumberTheory.BSD.RADCOM.C11.Build.Split
import OAI.NumberTheory.BSD.RADCOM.C11.World.Neutral
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg

/-!
# Stage B₀ to C₀: assembly

Uncentered and centered planes use the **same** carrier link at
the limit.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C11.Build
open Sheet Diag

private theorem valid {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length]
    [C.Linear KB] [C.Complete] {X : C.Ob} {β : Beta} {v : Plane β X}
    (hv : v.WithGood 0) (hn : v.words.Nonpos) : v.Valid where
  toLaw := hv.toLaw
  nonpos := hn
  ei q A := by
    simpa [Energy.Euler.amp, Energy.Euler.word] using hv.ei q A

public theorem bToC
    [SequenceTask] [VerticalTask] [HorizontalTask] [SealTask] :
    BToC := by
  constructor
  intro _ G hG W T D D' _ _ _ _ _ _ _ _ _ _ _ Φ _ hpad F _ _
      ι U _ L _ _ R u hu M _ _ reps hr N _ _ R' ν hf β S _ s hs hst hg
  obtain ⟨⟨E, hE⟩, hz, rr, rr0⟩ := SequenceTask.grade hG hpad hu hs hst hg
  have fit : UP.Fits u (fun i => (s i).fil.gr) :=
    ⟨1, .of_forall fun i => (hE.unc.stage i).rk.le⟩
  let l := M.g.upLink fit
  obtain ⟨v, hv⟩ := VerticalTask.exists_vertical hu hr hE.unc (l := l) rfl
  obtain ⟨w, hw⟩ := VerticalTask.exists_vertical hu hr hE.cen (l := l) rfl
  obtain ⟨_, hvv, hva, _⟩ :=
    HorizontalTask.realize hG hpad hu hr hf hE.unc hv False rr False.elim
  obtain ⟨r, hwv, hwa, hfinal⟩ :=
    HorizontalTask.realize hG hpad hu hr hf hE.cen hw True rr0 (fun _ => ⟨rfl, hz⟩)
  have h1 := SealTask.finish (M := M) hu hE.unc hv hvv hva
  have h2 := SealTask.finish (M := M) hu hE.cen hw hwv hwa
  exact ⟨⟨l, v, w, E⟩,
    ⟨hE, h1, valid h2 (hfinal trivial).1.nonpos, hv.cx, hw.cx, hv.toLink, hw.toLink⟩,
    r, hfinal trivial⟩

end OAI.NumberTheory.BSD.RADCOM.C11.Build
