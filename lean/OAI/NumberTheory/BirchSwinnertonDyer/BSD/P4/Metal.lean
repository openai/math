module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Forge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rational
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wrd.Unary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Over

/-!
# Supported interval properties

Here `shop` is the AQ subring supported on this ribbon's axes.
All four properties hold over that block, not just globally.

This also gives `Ribbon.mu_over` on the integral Wide.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open _root_.CategoryTheory CategoryTheory Log

variable {C : Context} {X : Ribbon} {q r t : ℝ}
  {d : Wide.Pole (Place ℚ)}

theorem Ribbon.mu_over (v : X.Valid C) (h : q ≤ r) (n : ℕ) :
    (X.mu C q r n).Over (C.inBlock (X.axes C)) :=
  unary_arrow_over v (Wrd.Unary.mu X.coeff h n) (WW.muMat_equivariant _ _ _ _ n)

namespace Forge
open Ribbon

abbrev shop (C : Context) (X : Ribbon) := C.inBlockQ (X.axes C)

variable (a : Forge) (v : X.Valid C) (n : ℕ)

include v in
lemma E_over (ht : a.High C X t d) :
    (((a.on X t).wideQ C).E d).over (shop C X) :=
  (a.valid v t).over_E ht

lemma alphaQ_over (h : q ≤ r) (hq : a.High C X q d) (hr : a.High C X r d) :
    (a.alphaQ v h hq hr).over (shop C X) :=
  (rise_over v (a.rises h)).onE hq hr _

lemma muQ_over (h : q ≤ r) (mt : (a.minus q r n).High C X t d) (ht : a.High C X t d) :
    (a.muQ v n h mt ht).over (shop C X) :=
  (Ribbon.mu_over (a.valid v _) h n).onE mt ht _

abbrev E (ht : a.High C X t d) : RawOver (shop C X) :=
  RawOver.lift _ (a.E_over v ht)

abbrev alphaOver (h : q ≤ r) (hq : a.High C X q d) (hr : a.High C X r d) :
    a.E v hq ⟶ a.E v hr :=
  RawOver.liftHom _ (a.alphaQ_over v h hq hr)

abbrev muOver (h : q ≤ r) (mt : (a.minus q r n).High C X t d) (ht : a.High C X t d) :
    (a.minus q r n).E v mt ⟶ a.E v ht :=
  RawOver.liftHom _ (a.muQ_over v n h mt ht)

structure Metal : Prop where
  alpha_split {q r : ℝ} (h : q ≤ r) {d : Wide.Pole (Place ℚ)} (hq : a.High C X q d) (hr : a.High C X r d) :
    IsSplitMono (a.alphaOver v h hq hr)
  mu_split (n : ℕ) {q r : ℝ} (h : q ≤ r) {t : ℝ} {d : Wide.Pole (Place ℚ)} (mt : (a.minus q r n).High C X t d) (ht : a.High C X t d) :
    IsSplitMono (a.muOver v n h mt ht)
  factors {n : ℕ} (hn : a.height ≤ n) {q r : ℝ} (h : q ≤ r) {d : Wide.Pole (Place ℚ)} (mr : (a.minus q r n).High C X r d)
      (hq : a.High C X q d) (hr : a.High C X r d) :
    ∃ f, f ≫ a.alphaOver v h hq hr = a.muOver v n h mr hr
  mv (n : ℕ) {q r t : ℝ} (h : q ≤ r) (k : r ≤ t) {d : Wide.Pole (Place ℚ)}
      (mr : (a.minus q r n).High C X r d) (mt : (a.minus q r n).High C X t d)
      (hr : a.High C X r d) (ht : a.High C X t d) :
    SharedCat.SplitMV
      (a.muOver v n h mr hr) ((a.minus q r n).alphaOver v k mr mt)
      (a.alphaOver v k hr ht) (a.muOver v n h mt ht)

lemma Metal.sound {a : Forge} {v : X.Valid C} (g : a.Metal v) : a.Sound v where
  alpha_split h _ hq hr := by
    have := g.alpha_split h hq hr
    exact inferInstanceAs (IsSplitMono ((RawOver.forget _).map (a.alphaOver v h hq hr)))
  mu_split n _ _ h _ _ mt ht := by
    have := g.mu_split n h mt ht
    exact inferInstanceAs (IsSplitMono ((RawOver.forget _).map (a.muOver v n h mt ht)))
  factors hn _ _ h _ mr hq hr := by
    obtain ⟨f,e⟩ := g.factors hn h mr hq hr
    exact ⟨f.raw, ((RawOver.forget _).map_comp _ _).symm.trans (congrArg _ e)⟩
  mv n _ _ _ h k _ mr mt hr ht :=
    (g.mv n h k mr mt hr ht).map (RawOver.forget _)

end Forge
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
