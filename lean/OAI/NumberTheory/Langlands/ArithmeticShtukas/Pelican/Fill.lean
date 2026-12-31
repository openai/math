module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel.Drive

/-!
# Playing a script with finite profile

`ReadyRaw` and `Fill` are the priced targets for raw action and extended
action respectively. Stable under finite triangles.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

set_option backward.isDefEq.lazyProjDelta false
open _root_.CategoryTheory DG DG.seq Carousel
open DGCat.Obj (comp_assoc)

variable {R K X Y Z : DGCat.{0}}
variable [Stable Y] (P : Price Y.triCat)
  (S : Diag seq R → Prop) (j : Enh R K)

/-- Playable raw sequence. -/
def ReadyRaw (G : Enh R Y) : Prop :=
  (∀ W, S W → P.FiniteProfile (G.comp W)) ∧ RespectsNull S j G

lemma stable_pre {B : Diag seq Y → Prop} (W : Diag seq R)
    (h : (seq ⤇ Y).triCat.Stable B) :
    (R ⇉ Y).triCat.Stable (fun F => B (F.comp W)) := by
  have := h.comap (W.pre Y).exact
  exact this

theorem stable_readyRaw : (R ⇉ Y).triCat.Stable (ReadyRaw P S j) := by
  unfold ReadyRaw RespectsNull
  apply TriCat.Stable.and
  · refine TriCat.stable_forall fun W => TriCat.stable_forall fun _ => ?_
    exact stable_pre W P.stable_finiteProfile
  · refine TriCat.stable_forall fun W => TriCat.stable_forall fun _ => TriCat.stable_forall fun _ => ?_
    exact stable_pre W stable_isNull

/-- Playing scripts through to the apex. -/
def Fill (G : Enh K Y) : Prop :=
  ∀ W, S W → ∀ V (u : j.comp W ⟶ V), IsColim u →
    P.ProfileConv ((G.post seq).h.map u)

variable {P S j} {G : Enh K Y}

lemma Fill.realizes (h : Fill P S j G) (c : P.DirectComplete) :
    Realizes S j G :=
  fun W w V u d => (h W w V u d).isColim c

lemma Fill.finite (h : Fill P S j G) (a : Admits S j) W (w : S W) :
    P.FiniteProfile (G.comp (j.comp W)) := by
  obtain ⟨_,_,d⟩ := a W w
  exact (h W w _ _ d).finite

lemma Fill.ready [Stable K] (h : Fill P S j G) (a : Admits S j)
    (c : P.DirectComplete) : ReadyRaw P S j (G.comp j) :=
  ⟨fun W w => by rw [comp_assoc]; exact h.finite a W w,
   (h.realizes c).respects a⟩

variable [Stable K]

lemma fill_iff :
    Fill P S j G ↔
      ∀ W, S W → ∀ V (u : j.comp W ⟶ V), IsColim u →
        P.NullProfile (G.comp ((seq ⤇ K).triCat.coneObj u)) := by
  unfold Fill
  refine forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun u => forall_congr' fun d => ?_
  have t := (G.post seq).exact ((seq ⤇ K).triCat.coneObj_tri u).choose_spec
  exact (Price.profileConv_iff t).trans (and_iff_right (d.isConst.comp G))

theorem stable_fill (P : Price Y.triCat) (S : Diag seq R → Prop) (j : Enh R K) :
    (K ⇉ Y).triCat.Stable (Fill P S j) := by
  rw [show Fill P S j = _ from funext fun G => propext (fill_iff (G := G))]
  refine TriCat.stable_forall fun W => TriCat.stable_forall fun _ => TriCat.stable_forall fun V =>
    TriCat.stable_forall fun u => TriCat.stable_forall fun _ => ?_
  exact stable_pre _ P.stable_nullProfile

lemma Fill.post {Z : DGCat.{0}} [Stable Z] {Q : Price Z.triCat} {f : Enh Y Z}
    (h : Fill P S j G) (m : P.MapBounded Q f.h) :
    Fill Q S j (f.comp G) := by
  refine fill_iff.mpr (fun W w V u d => ?_)
  rw [comp_assoc]
  exact (fill_iff.mp h W w V u d).comp m

omit [Stable K] in
lemma ReadyRaw.admits {F : Enh R Y} (h : ReadyRaw P S j F)
    (c : P.DirectComplete) : Admits S F := by
  intro W w
  obtain ⟨_,_,d⟩ := (h.1 W w).exists_conv c
  exact ⟨_,_,d.isColim c⟩

open DG.Brand

section Column
variable {A B : DGCat.{0}}

/-- Column at a fixed second input. -/
abbrev col (H : Act A X B) (x) := (vert B x).enh.comp H

lemma col_comp {T : DGCat.{0}} (H : Act A X B) (i : Enh T A) (x) :
    col (H.comp i) x = (col H x).comp i :=
  (comp_assoc _ _ _).symm

abbrev column (x : X.Obj) : Brand (Act A X B) →* Brand (Enh A B) :=
  post (vert B x).enh

lemma fits_column {H H' : Act A X B} {w} (h : Fits w H H') (x) :
    (column x w).Fits (col H x) (col H' x) := h.post _

end Column

def FullRun (P : Price Y.triCat) (S : Diag seq R → Prop) (j : Enh R K) (H : Act K X Y) : Prop :=
  ∀ x, Fill P S j (col H x)

omit [Stable K] in
lemma FullRun.runner {H : Act K X Y} (h : FullRun P S j H)
    (a : Admits S j) (c : P.DirectComplete) : Runner S j P H :=
  ⟨fun x => (h x).realizes c, fun x => (h x).finite a⟩

omit [Stable K] in
lemma FullRun.compare {H H' : Act K X Y} (h : FullRun P S j H)
    (h' : FullRun P S j H') (r : Route S j) (c : P.DirectComplete)
    {w} (e : Fits w (H.comp j) (H'.comp j)) :
    ∃ a, Fits a H H' ∧ pre j a = w :=
  r.compare (fun x => (h x).realizes c) (fun x => (h' x).realizes c) e

omit [Stable K] in
theorem play {F : Act R X Y} (r : Route S j) (c : P.DirectComplete)
    (h : ∀ x, ReadyRaw P S j (col F x)) :
    ∃ H w, FullRun P S j H ∧ Fits w (H.comp j) F := by
  obtain ⟨H,g,⟨e⟩⟩ := (r.up _).pointwise F (fun x => (h x).admits c) (fun x => (h x).2)
  refine ⟨H,_,fun x => ?_, fits e⟩
  have b : ReadyRaw P S j ((col H x).comp j) := by
    rw [← col_comp]
    exact (stable_readyRaw ..).via_iso (fits_column (fits e) x).symm.iso (h x)
  intro W w V u d
  have t := b.1 W w
  rw [comp_assoc] at t
  exact (t.conv_iff c).mpr (g x W w V u d)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
