module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Port.Haven
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Pace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Setting.Routes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Wavelet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PhasePath

/-!
# Waves on original tag formulas

The long-window recurrence uses a special expression (two turns).
Each wild phase is priced with the usual type plus an **arbitrarily small** positive
fraction of the slope height divided by the gain
(choosing η in the path theorem).
Here we price the whole formula at once, and also give separate
estimates on all its parts. The punctures and horizon can vary;
the coefficient (primary) is fixed.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort
open _root_.CategoryTheory CategoryTheory Rope P3.Vol Depth BSD.Bound P5.Long

variable {I : Type}

abbrev CrewPonds (B : Basin) (d : I → Port) :=
  ∀ i, ((d i).setting B).Brine (PMCat (Ban ℝ B.R.P.up))

structure Listen (B : Basin) (u v : I → ℝ) (d : I → Port) (n : I → ℤ)
    (X : CrewPonds B d) : Prop where
  elevated : ExpLin v u
  guide : Setting.Guide u v (fun i => (d i).setting B) n
  sails : Pond.Sails (pmSys _) u v X
  edge {J : Type} (r : J → I)
    {a b : ∀ j, ((d (r j)).setting B).Test}
    (_ : Slice.Test.Control (u ∘ r) (v ∘ r) a)
    (_ : Slice.Test.Control (u ∘ r) (v ∘ r) b)
    (e : ∀ j, ((d (r j)).setting B).Step (a j) (b j)) (_ : ∀ j, (e j).Simple)
    {η : ℝ} (_ : 0 < η) :
    Wavelet (u ∘ r) (v ∘ r)
      (fun j => (e j).lo) (fun j => (e j).upper) η
      (fun j => ((beam _).map ((X (r j)).step (e j))).mat)

namespace Listen
variable (B : Basin) {u v : I → ℝ} {d : I → Port} {n : I → ℤ}

section
variable (hp : Poly u v) (he : ExpLin v u)
    (hd : Lin v (fun i => (d i).T)) (hn : Poly u (fun i => n i))
include hp he hd hn

lemma pmY {Y : Primary} (y : ∀ i, Entry (d i).S Y) :
    Listen B u v d n (fun i => ((d i).cove B).pmY ⟨Y,y i⟩) where
  elevated := he
  guide := ⟨hp,hd,hn⟩
  sails := (Port.cove_control B hd).sailsY hp he y
  edge r _ _ ha hb e hs _ hη :=
    (Port.cove_control B (hd.comp r)).turnY (hp.comp r) (he.comp r)
      (fun j => y (r j)) ha hb e hs hη

lemma pmL (Y : Primary) {p : I → Place ℚ} (h : ExpLin v (fun i => (p i).size)) :
    Listen B u v d n (fun i => ((d i).cove B).pmL Y (p i)) where
  elevated := he
  guide := ⟨hp,hd,hn⟩
  sails := (Port.cove_control B hd).sailsL hp he Y h
  edge r _ _ ha hb e hs _ hη :=
    (Port.cove_control B (hd.comp r)).turnL (hp.comp r) (he.comp r)
      Y (h.comp r) ha hb e hs hη

end

variable {B} {X : CrewPonds B d} (h : Listen B u v d n X)
include h

lemma reindex {J : Type} (r : J → I) :
    Listen B (u ∘ r) (v ∘ r) (d ∘ r) (n ∘ r) (fun j => X (r j)) where
  elevated := h.elevated.comp r
  guide := h.guide.comp r
  sails := h.sails.reindex r
  edge t := h.edge (r ∘ t)

variable {η : ℝ}

section
variable {a b : ∀ i, ((d i).setting B).Test}
    (e : ∀ i, ((d i).setting B).Step (a i) (b i))
    (he : ∀ i, ((d i).setting B).Turn (n i) (e i))
include he

lemma turn (hs : ∀ i, (e i).Simple) (hη : 0 < η) :
    Wavelet u v (fun i => (e i).lo) (fun i => (e i).upper) η
      (fun i => ((beam _).map ((X i).step (e i))).mat) :=
  h.edge id (h.guide.control fun i => (he i).src)
    (h.guide.control fun i => (he i).dst)
    e hs hη

lemma turn_lin : Lin v (fun i => (e i).lo) :=
  (Pond.Step.lin_range e (h.guide.control fun i => (he i).dst)).1

end

section
variable {s t : ∀ i, Center (n i)}
    {p : ∀ i, ((d i).setting B).Taste (n i) (s i) (t i)}
    (q : ∀ i, (p i).Quality)
include q

lemma pre : Ticks u v 0 0 (fun i => ((beam _).map
    ((p i).pre.eval (((d i).setting B).localize _ (X i)).val)).mat) := by
  have H := (h.sails.route (h.guide.pre q)).beam
  simp only [Setting.eval_cast] at H
  exact H

lemma middle : Ticks u v 0 0 (fun i => ((beam _).map
    ((p i).middle.eval (((d i).setting B).localize _ (X i)).val)).mat) := by
  have H := (h.sails.route (h.guide.middle q)).beam
  simp only [Setting.eval_cast] at H
  exact H

lemma post : Ticks u v 0 0 (fun i => ((beam _).map
    ((p i).post.eval (((d i).setting B).localize _ (X i)).val)).mat) := by
  have H := (h.sails.route (h.guide.post q)).beam
  simp only [Setting.eval_cast] at H
  exact H

lemma enter (hη : 0 < η) :
    Wavelet u v (fun i => (p i).enter.lo) (fun i => (p i).enter.upper) η
      (fun i => ((beam _).map ((X i).arr (p i).entrance)).mat) :=
  h.turn _ (fun i => (q i).enter) (fun _ => Pond.Step.simple_arr _) hη

lemma leave (hη : 0 < η) :
    Wavelet u v (fun i => (p i).leave.lo) (fun i => (p i).leave.upper) η
      (fun i => ((beam _).map ((X i).arr (p i).exit)).mat) :=
  h.turn _ (fun i => (q i).leave) (fun _ => Pond.Step.simple_arr _) hη

end

lemma whole (s t : ∀ i, Center (n i)) (hη : 0 < η) :
    Wavelet u v (fun i => 0.08 * (d i).T) (fun i => 2 * (d i).T) η
      (fun i => ((beam _).map
        ((((d i).setting B).whole (n i) (s i) (t i)).eval (X i).val)).mat) := by
  exact (h.guide.whole s t).wavelet X hη.le h.elevated
    (fun r _ _ e ha hb hs => h.edge r ha hb e hs hη)

end Listen
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort
