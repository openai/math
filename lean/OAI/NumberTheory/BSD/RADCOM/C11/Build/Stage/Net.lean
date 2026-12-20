module
public import OAI.NumberTheory.BSD.RADCOM.C11.Build.Stage.Dominance
public import OAI.NumberTheory.BSD.RADCOM.C11.Build.Stage.Zero
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Boundary

/-!
# World nets
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C11
open Energy Sheet Filter Topology

variable {β : Beta} {C : Sheet} [C.Tensor] [C.Length] [C.Complete]
    {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {u : Ultrafilter ℕ}

namespace Plane

theorem tight_iff {X : ℕ → C.Ob} {w : ∀ i, Plane β (X i)}
    {q : ℕ → I → UQuat} {A : ∀ i, ((X i).word I).Col} :
    Deg.EITight u (fun i => ((w i).phase (q i)).lat (A i)) ↔
      ∀ x, SLaw.UI2 (fun i => (w i).spectrumLaw (PProbe.arr (q i) x) (A i)) u := by
  simp_rw [spectrumLaw, ← test_arr]
  exact ⟨fun h x => h (β.probe x), fun h => by rintro ⟨_,x⟩; exact h x⟩

theorem net_of_tight [C.Rectangle] [C.Linear KB]
    {X : ℕ → C.Ob} {w : ∀ i, Plane β (X i)} {e E}
    (hw : ∀ i, (w i).WithEI (e i))
    (he : Tendsto e u (𝓝 E))
    (ht : ∀ {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
      (q : ℕ → I → UQuat) {A : ∀ i, ((X i).word I).Col} {n : ℕ},
      (∀ i, Nat.card (A i).I = n) →
        Deg.EITight u (fun i => ((w i).phase (q i)).lat (A i))) :
    Net u w e E where
  stage := hw
  tendsto_e := he
  tight := ht
  net q _ _ ha := (ht q ha).eiNet
    (Eventually.of_forall fun i => (hw i).ei _ _) (tendsto_amp he ha)

end Plane

private theorem ui_mix {a b : ℕ → SLaw} (ha : SLaw.UI2 a u) (hb : SLaw.UI2 b u) (n : ℕ) :
    SLaw.UI2 (fun i => mixLaw n (a i) (b i)) u :=
  ((ha.add (hb.scale (Eventually.of_forall fun _ => le_rfl))).dilate
    (Eventually.of_forall fun _ => le_rfl)).scale (Eventually.of_forall fun _ => le_rfl)

namespace Sample.ValidSeq

variable [C.Rectangle] [C.Linear KB]
    [C.Ab] [C.Biexact] [C.PureRects] [C.ProductLength] [C.Compatible KB]
    [PowerService] [PowerGradeService] [GradedEI.{1}]
    {S : Finset TBin} {s : ℕ → Sample C β}
    (h : ValidSeq u S s)
include h

theorem tight_unc (q : ℕ → I → UQuat) {A : ∀ i, ((s i).gr.word I).Col} {n : ℕ}
    (ha : ∀ i, Nat.card (A i).I = n) :
    Deg.EITight u (fun i => ((s i).unc.phase (q i)).lat (A i)) := by
  refine Plane.tight_iff.mpr fun x =>
    (ui_mix (Plane.tight_iff.mp (h.tight_cen q ha) x) (h.drift_ui x) n).of_dom
      (Eventually.of_forall fun i => ?_)
  rw [← ha i]
  exact (h.valid i).unc_dom _ _

theorem tight_plane (q : ℕ → I → UQuat) {A : ∀ i, ((s i).W.word I).Col} {n : ℕ}
    (ha : ∀ i, Nat.card (A i).I = n) :
    Deg.EITight u (fun i => ((s i).plane.phase (q i)).lat (A i)) :=
  let t := h.tight_unc q (A := fun i => ((s i).gr.word I).colsCol (A i).I) ha
  Plane.tight_iff.mpr fun x => (Plane.tight_iff.mp t x).of_dom
    (Eventually.of_forall fun i => (h.valid i).plane_dom _ _ _ rfl)

theorem world : ∃ E, WorldSeq u s E := by
  obtain ⟨E,hE⟩ := h.exists_tendsto_e
  exact ⟨E, fun i => (h.valid i).graded,
    Plane.net_of_tight (fun i => (h.valid i).plane) hE h.tight_plane,
    Plane.net_of_tight (fun i => (h.valid i).unc) hE h.tight_unc,
    Plane.net_of_tight (fun i => (h.valid i).cen) h.tendsto_centeredE h.tight_cen⟩

end Sample.ValidSeq
end OAI.NumberTheory.BSD.RADCOM.C11
