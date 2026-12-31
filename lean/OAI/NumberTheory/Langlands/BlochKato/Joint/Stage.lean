module

public import OAI.NumberTheory.Langlands.BlochKato.Joint.Statement
public import OAI.NumberTheory.Langlands.BlochKato.Joint.Sheet

/-!
# Contract for steps on a page
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Joint

open Filter MeasureTheory Topology
open scoped ENNReal

open Section
open scoped NNReal

variable {D : DivSys} {F : Fam D} {x y : F.Generic}

/-- Contract relating a normalized lot to any raw tablet on the whole
space, restricted to the interval. -/
structure Echo {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    (T : Raw.Tablet L) {x y : L} {h : x ≤ y} {S : House (RankIcc h)} (A : Lot S) : Prop where
  good (z) : S.good z ↔ T.good z.val
  bill (z) : A.bill z = T.bill z.val - T.bill x

namespace Echo

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    {T : Raw.Tablet L} {x y : L} {h : x ≤ y} {S : House (RankIcc h)}
    {A : Lot S} (e : Echo T A)
include e

lemma ask (t z) : A.ask t z = T.ask x t z.val := by
  rw [Lot.ask,e.bill,RankIcc.rk_eq]
  rfl

lemma call (t) : A.call.A t = T.call x y t := by
  change sSup (_ '' _) = _
  rw [Raw.Tablet.call]
  apply congrArg sSup
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨z,g,rfl⟩
    exact ⟨z.val,⟨(e.good _).mp g,z.lower,z.upper⟩,(e.ask ..).symm⟩
  · rintro _ ⟨z,⟨g,l,u⟩,rfl⟩
    exact ⟨⟨z,l,u⟩,(e.good _).mpr g,e.ask ..⟩

lemma total : A.call.total = T.bill y - T.bill x := e.bill ⊤

lemma energy : A.call.energy = T.energy x y := by
  simp only [Raw.Tablet.energy, Call.energy, Call.density, Call.L, e.call, e.total, RankIcc.rk_eq]
  rfl

end Echo

namespace Page

variable (P : Page x y)

structure Stages (W : Sheet (RankIcc P.le)) : Prop where
  seats (i a b) : W.seats ⊥ i a b = P.hilb (wp i a b)
  axis (i) : Echo (P.axis i) (W.lot i)

namespace Stages

variable {P} {W : Sheet (RankIcc P.le)} (e : P.Stages W)
include e

lemma combo {l : ℝ≥0} (hl : 0 < l) : Echo (P.combo l) (W.D l (NNReal.coe_pos.mpr hl)) where
  good := (e.axis false).good
  bill z := by
    change l * (W.lot false).bill z + (W.lot true).bill z = _
    rw [(e.axis _).bill,(e.axis _).bill]
    simp only [Page.axis,Page.combo,Raw.polar,NNReal.coe_one]
    ring

lemma total (i) : (W.A i).total = P.totals i := (e.axis i).total

lemma square {l : ℝ≥0} (hl : 0 < l) : (W.D l (NNReal.coe_pos.mpr hl)).call.energy = P.square l :=
  (e.combo hl).energy

lemma G : W.G.energy = P.square 1 := e.square zero_lt_one

lemma energy (i) : (W.A i).energy = P.energy i := (e.axis i).energy

lemma bill : W.budget P.chi.toReal = P.budget := by rw [Sheet.budget,Call.E,e.G]; rfl

lemma mild (h : P.mild) : W.Mild := by
  change W.G.energy ≠ ∞
  rw [e.G]; exact h.ne

lemma finite (h : P.mild) (w : Width) : P.hilb w < ∞ := by
  rw [← wp_eta false w, ← e.seats]
  exact ((e.mild h).finite _ _ _).lt_top

lemma H (w : Width) : W.H false (w false) (w true) = (P.hilb w).toReal := by
  rw [Sheet.H,e.seats]
  exact congrArg (fun w => (P.hilb w).toReal) (wp_eta false w)

lemma residue_of (w : Width) (f : P.hilb w < ∞) :
    P.resid w = ↑(W.R false (w false) (w true)) := by
  have m : P.M.poly x y w =
      rk (⊤ : RankIcc P.le) * w false * w true +
        P.totals false * w true + P.totals true * w false := by
    simp only [Fam.Model.poly,quad,polar,RankIcc.rk_eq,RankIcc.val_top,totals]
    ring
  rw [Sheet.R,e.H,e.total,e.total,Bool.not_false,← m,EReal.coe_sub]
  rw [EReal.coe_ennreal_toReal f.ne]
  rfl

lemma residue (h : P.mild) (w : Width) :
    P.resid w = ↑(W.R false (w false) (w true)) := e.residue_of w (e.finite h w)

lemma diag (h : P.mild) (t) : P.resid (fun _ => t) = ↑(W.diag t) := e.residue h _

theorem estimate (h : P.mild) : P.Estimate := by
  obtain ⟨z,u,l⟩ := (e.mild h).converges
  have lim := l.congr fun t => (e.diag h t).symm
  have eq : P.chi = z := lim.liminf_eq
  rw [← eq] at lim u
  rw [Call.E,e.G] at u
  exact ⟨e.finite h,lim,u⟩

lemma chi_exact (h : P.mild) (f : P.chi ≠ ⊥) : ↑P.chi.toReal = P.chi :=
  EReal.coe_toReal ((e.estimate h).upper.trans_lt (EReal.coe_lt_top _)).ne f

lemma sunny (h : P.mild) (f : P.chi ≠ ⊥) : W.Sunny P.chi.toReal := by
  refine ⟨e.mild h,EReal.tendsto_coe.mp ?_⟩
  rw [e.chi_exact h f]
  exact (e.estimate h).limit.congr (e.diag h)

end Stages
end Page
end OAI.NumberTheory.Langlands.BlochKato.Joint
