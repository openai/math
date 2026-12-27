module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.InkSlot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Wavelet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.GermCenter

/-! Reflection of wavelet prices. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.InkCat
open _root_.CategoryTheory CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P3.Vol

variable {I : Type} {C : Context}

universe w

lemma pmU_reflects (C : Context) : (U_preserves.{w} C).pmoment.Reflects where
  good h := (PMWeight.map_iff (fun _ => U C)).mp h.pmweight

lemma center_U {X Y : EntCat (InkCat C)} (f : X ⟶ Y) (z r : ℂ) :
    ((entU C).map f).mat.center z r =
    (f.mat.center z r).map (Formal.map (U C)) := by
  apply Mat.ext; intro y x; funext n
  exact (IsEntire.hasSum_center (f.entireEntries y x) z r n |>.map
    (U C).mapAddHom ((U_preserves.{0} C).continuous ..)).tsum_eq

variable {X Y : I → EntCat (InkCat C)}
  {u v a b : I → ℝ} {η : ℝ}

lemma wavelet_U (f : ∀ i, X i ⟶ Y i)
    (h : Wavelet u v a b η (fun i => ((entU C).map (f i)).mat)) :
    Wavelet u v a b η (fun i => (f i).mat) := by
  refine ⟨(pmU_reflects _).dRuns h.ticks, ?_⟩
  intro _ e _ _ _ w
  obtain ⟨_,l,t⟩ := h.view e w
  exact ⟨_,l,(pmU_reflects _).dWt (t.congr (fun _ => center_U ..))⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.InkCat
