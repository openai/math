module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Shift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.AQSupport
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.Route
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Constants

/-!
# Uniform tameness and support of pool changes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
open _root_.CategoryTheory CategoryTheory Log P3.Vol Module Filter

variable (C : Context) (X : Primary)


variable {I : Type} (P Q : I → Pool C)

lemma shows_shiftD :
    C.R.W.plotAQ.Shows (.basic 0) (fun i => C.R.paletteAQ.live ((P i).supp ∪ (Q i).supp))
      (fun i => ((P i).shiftD (Q i) X).hom) := by
  obtain ⟨f,h,g⟩ := Double.route X P Q
  exact h.congr fun i => changeD_unique _ _ _ default (f i) ((g i).jet default)

private lemma via {U V : Pool C → Raw C.R.A} {f : ∀ R, U R ⟶ V R} (h : Shows C f)
    {s : I → Set ℝ} (l : ∀ i, (P i).supp ⊆ s i) :
    C.R.W.plotAQ.Shows (.basic 0) (fun i => C.R.paletteAQ.live (s i))
      (fun i => (f (P i)).rational) :=
  (h.reindex P).map C.R.W.aAQHom
    (fun i _ g => C.R.paletteAQ.live.mono (l i) (C.R.aAQ_mem_aqSupport.mpr g))

lemma shows_shiftF :
    C.R.W.plotAQ.Shows (.basic 0) (fun i => C.R.paletteAQ.live ((P i).supp ∪ (Q i).supp))
      (fun i => ((P i).shiftF (Q i) X).hom) :=
  (via C P (shows_incF C X) (fun _ => Set.subset_union_left)).comp
    ((shows_shiftD C X P Q).comp (via C Q (shows_projF C X) (fun _ => Set.subset_union_right)))

lemma shows_shiftJ :
    C.R.W.plotAQ.Shows (.basic 0) (fun i => C.R.paletteAQ.live ((P i).supp ∪ (Q i).supp))
      (fun i => ((P i).shiftJ (Q i) X).hom) :=
  (via C P (shows_incJ C X) (fun _ => Set.subset_union_left)).comp
    ((shows_shiftD C X P Q).comp (via C Q (shows_projJ C X) (fun _ => Set.subset_union_right)))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
