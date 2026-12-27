module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Action
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.TidyMotion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Plot.Shows

/-!
# Estimates for motion action with fixed fee

Use the action on scalar pages, over widths chosen once to pay the fee.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead

open _root_.CategoryTheory CategoryTheory Log SharedCat P2 P3
variable {C : Context} {I : Type} {P Q : Width}

lemma ride_over (B : Bead C) (m P Q) :
    (B.ride m P Q).over (C.R.palette.live B.support) :=
  Proj.Hom.overMono (C.R.live_of_mem (C.model.mem_pool _)) (m.app _ _).raw_over

lemma shows_ride {b : Budget I} (B : I → Bead C) {m : ∀ i, (B i).Move}
    (t : TidyMotion C.R.plot b m) (h : ∀ i, (B i).Pays (m i) P Q) :
    C.R.plot.Shows b (fun i => C.R.palette.live (B i).support)
      (fun i => (B i).ride (m i) P Q) := by
  refine ⟨fun i => ride_over _ _ _ _, ?_⟩
  have a := t.repr (C.R.tidy_sWire ..) (.const ..) h
  exact (a.app (.const _ (totalPole P)) (.const _ (totalPole Q)) (fun _ => (add_sub_cancel ..).le)).congr
    (fun i => ((m i).app_eq_repr (h i)).symm)

namespace Book

variable {s : Spec} {w : Wrd Unit} (A : Book C s w)

lemma shows_restrict (P τ) :
    C.R.W.plotAQ.Shows (.basic 0) (fun x : C.model.axes => C.R.paletteAQ.live (C.model.pool x))
      (A.restrict P τ).raw :=
  (A.restrict P τ).shows
    ((Glass.rat C.R).map.isConcrete _ (A.concrete P))
    ((Glass.rat C.R).map.isConcrete _ ((family C s).word_concrete ..))

lemma shows_split (P τ) :
    C.R.plot.Shows (.basic 0) (fun x : C.model.axes => C.R.palette.live (C.model.pool x)) (A.split P τ).raw :=
  (A.split P τ).shows ((family C s).word_concrete ..) (A.concrete P)
end Book

variable {τ : ℕ}

lemma act_formula (B : Bead C) (hp : B.roofS ≤ P) (hq : B.roofS ≤ Q)
    (ht : Small τ) {m} (h : B.Pays m P Q) :
    B.enact m τ = (B.splitS P τ).rational ≫ (B.ride m P Q).rational ≫ B.restrictS Q τ := by
  rw [← B.restrict_act hp hq ht h, ← Category.assoc, B.split_restrict hp ht, Category.id_comp]

lemma act_over (B : Bead C) (ht : Small τ) {m} (hm : B.Fit m) :
    (B.enact m τ).over (C.R.paletteAQ.live B.support) := by
  obtain ⟨Q,hq,h⟩ := (hm.wide B.roofS).exists
  rw [B.act_formula le_rfl hq ht h]
  refine ((B.bookS.shows_split _ _).rational.over B.x).comp
    (Proj.Hom.over.comp ?_ ((B.bookS.shows_restrict _ _).over B.x))
  exact fun i j => B.ride_over m _ _ i j

namespace Spec

variable (s : Spec) (x : I → C.model.axes)

abbrev peak (s : Spec) (C : Context) : Width := eaves C s 1

abbrev viewed {V W : I → Raw C.R.AQ} (f : ∀ i, V i ⟶ W i) :=
  C.R.W.plotAQ.Shows (.basic 0) (fun i => C.R.paletteAQ.live (C.model.pool (x i))) f

lemma shows_act (ht : Small τ) {m : ∀ i, (s.on C (x i)).Move}
    (t : TidyMotion C.R.plot (.basic 0) m)
    {e : Pole} (he : e.IsPin) (h : ∀ i, (m i).Admits e) :
    viewed x (fun i => (s.on C (x i)).enact (m i) τ) := by
  let R := s.peak C
  let Q := R ⊔ (R + e.baseMax)
  have hp (i) : (s.on C (x i)).Pays (m i) R Q := by
    apply (h i).mono
    apply (Pole.le_uniform_baseMax he).trans
    rw [fee, totalPole, ← Pole.uniform_sub, Pole.uniform_le]
    change e.baseMax ≤ Q - R
    exact le_sub_iff_add_le'.mpr le_sup_right
  have sp := ((wireBook C s).shows_split R τ).rational.reindex x
  have r := (shows_ride _ t hp).rational
  have z := ((wireBook C s).shows_restrict Q τ).reindex x
  exact (sp.comp (r.comp z)).congr (fun i =>
    ((s.on C (x i)).act_formula le_rfl le_sup_left ht (hp i)).symm)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Spec
