module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Pages
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.PlotShows

/-!
# Plotted page and pane readings
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead

open _root_.CategoryTheory CategoryTheory Log P2 P3 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {C : Context}

lemma pane_fits (Q : Width) (h : ℝ) (hq : Q infinity ≤ h) (n : ℕ) :
    (pane h n).Fits (totalPole Q) := by
  intro x _
  simp [pane,totalPole]
  simp only [PlaceOver.lab, Pole.uniform_inl]
  rwa [x.prop]

variable {I : Type} (B : I → Bead C) {b : Budget I}

variable {Q : I → Width} {n : I → ℕ}

lemma shows_wireSec
    (hq : WidthOK b (fun i => totalPole (Q i))) :
    C.R.plot.ShowsObj b (fun i => C.R.palette {(B i).axis})
      (fun i => (B i).wireSec (Q i)) where
  over _ := Proj.raw_over _
  good := (C.R.tidy_sWire b (fun i => (B i).axis)).id hq

lemma widthOK_pane (h : I → ℝ)
    (hn : ScaledModerate b.v b.T (fun i => (n i : ℝ))) :
    WidthOK b (fun i => (pane (h i) (n i)).τ) := by
  unfold pane
  rw [WidthOK.band_iff]
  simpa

lemma shows_paneObj (h : I → ℝ)
    (hn : ScaledModerate b.v b.T (fun i => (n i : ℝ))) :
    C.R.plot.ShowsObj b (fun i => C.R.palette {(B i).axis})
      (fun i => (B i).paneObj (h i) (n i)) where
  over _ := Proj.raw_over _
  good := (C.R.tidy_sWire b (fun i => (B i).axis)).id (widthOK_pane h hn)

lemma shows_expandS
    (hq : WidthOK b (fun i => totalPole (Q i))) (h : I → ℝ)
    (hh : ∀ i, Q i infinity ≤ h i)
    (hn : ScaledModerate b.v b.T (fun i => (n i : ℝ))) :
    C.R.plot.Shows b (fun i => C.R.palette {(B i).axis})
      (fun i => (B i).expandS (Q i) (h i) (n i)) where
  over _ := Proj.Hom.raw_over _
  good := (C.R.tidy_sWire b (fun i => (B i).axis)).pane_read hq
    (widthOK_pane h hn) (fun i => pane_fits _ _ (hh i) _)

lemma shows_paneCrop (h : I → ℝ) {m : I → ℕ}
    (hn : ScaledModerate b.v b.T (fun i => (n i : ℝ)))
    (hm : ScaledModerate b.v b.T (fun i => (m i : ℝ))) :
    C.R.plot.Shows b (fun i => C.R.palette {(B i).axis})
      (fun i => (B i).paneCrop (h i) (n i) (m i)) where
  over _ := Proj.Hom.raw_over _
  good := (C.R.tidy_sWire b (fun i => (B i).axis)).crop
    (widthOK_pane h hn) (widthOK_pane h hm)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead
