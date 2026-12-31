module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Carrier.Array
public import OAI.NumberTheory.Langlands.LatticeModifications.CrateJacket

/-!
# Read a jacket through passive-column flags

Here the annual carrier is simply the Crate jacket (and our page
identifications are identities). We prove that the high and low labels in
all grades read off those of individual cells. This also relates our ambient
echo to the unload used in Ketch.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open Filter LatticeModifications
open scoped Ac

open Supply Dust

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script}
variable {x : Costume E S} {a : S.Record} {T : Tray}

def hang (j : x.Jacket a T) : Carrier x a (E.ambient T).v where
  c := j.coat
  page _ := .refl _

namespace hang

def file (E : Costumer K) (T : Tray) (g) :
    Mor (E.collect T g) ((E.ambient T).v g) := by
  classical
  exact if h : E.collect T g = (E.ambient T).v g then
    castArrow rfl h (aid _)
  else 0

def tab (E : Costumer K) (T : Tray) (g) :
    Mor ((E.ambient T).v g) (E.collect T g) := by
  classical
  exact if h : E.collect T g = (E.ambient T).v g then
    castArrow h rfl (aid _)
  else 0

abbrev cell (T : Tray) (g) := T.cell (T.voucher g)

section
variable (j : x.Jacket a T)

lemma π_eq (g) : ((hang j).leg g).π = j.π.app g := Mor.aid_seq _
lemma σ_eq (g) : ((hang j).leg g).σ = j.σ g := Mor.seq_aid _

end

lemma spec {g : PIT.Grade} (hg : IsDeg T.kit.tokens g) :
    T.voucher g ⊆ T.kit.tokens ∧ deg (T.voucher g) = g := by
  rw [Tray.voucher, dite_eq_left hg]
  exact hg.choose_spec

lemma collect_eq (hc : (E.columns T).Valid T.kit.tokens)
    {g} (hg : IsDeg T.kit.tokens g) :
    E.collect T g = (E.ambient T).v g := by
  nth_rw 2 [← (spec hg).2]
  exact ((Book.grade_spec hc).2.obj (spec hg).1).symm

private lemma minus {C : Ac} {X Y : C} {f : Mor X X} {g : Mor Y Y}
    (h : ArrowEq f g) : ArrowEq (aid _ - f) (aid _ - g) := by
  cases h
  exact .rfl

variable (j : x.Jacket a a.tray) (v : x.View) {g : PIT.Grade}

section valid
variable (d : IsDeg a.tray.kit.tokens g)
include d

lemma leg_spec :
    ArrowEq ((hang j).leg g).π ((x.chart a).col (cell a.tray g)).down ∧
    ArrowEq ((hang j).leg g).stop ((x.chart a).cob (cell a.tray g)) ∧
    ArrowEq ((hang j).leg g).lift ((x.chart a).stow (cell a.tray g)) := by
  obtain ⟨h,hg⟩ := spec d
  unfold cell
  generalize a.tray.voucher g = A at *
  subst g
  rw [Leg.stop, π_eq, Leg.lift, σ_eq]
  exact ⟨j.π_deg h, (j.π_deg h).seq (minus ((j.ρ_deg h).seq (j.i_deg h))),
    (j.i_deg h).seq (j.σ_deg h)⟩

include j in
lemma deposit_spec :
    ArrowEq (x.deposit a a.tray g) ((x.chart a).stow (cell a.tray g)) := by
  have h : x.DepositOK a a.tray g :=
    ⟨rfl,d,(leg_spec j d).2.2.src.symm⟩
  unfold Costume.deposit
  dsimp only
  rw [dite_eq_left h]
  exact castArrow_arrowEq ..

end valid

private lemma reker {C : Ac} (P : PP C) {X Y Z : C} {f : Mor X Y} {g : Mor X Z}
    (h : ArrowEq f g) : P.pre f ⊥ = P.pre g ⊥ := by
  cases h; rfl

private lemma read_cell
    (hc : (E.columns T).Valid T.kit.tokens)
    {Y Z} (p : Mor (x.wire ((E.ambient T).v g)) Y)
    (q : Mor (x.wire (E.collect T g)) Z)
    (h : IsDeg T.kit.tokens g → ArrowEq p q) :
    (x.a.port v).sys.pre p ⊥ =
      (tags x v).pre (tab E T g) ((x.a.port v).sys.pre q ⊥) := by
  change _ = (x.a.port v).sys.pre (x.wire.map (tab E T g)) _
  rw [← PP.pre_seq]
  by_cases d : IsDeg T.kit.tokens g
  · have e := (castArrow_arrowEq (collect_eq hc d) rfl (aid _)).map x.wire.toAF
    rw [x.wire.toAF.map_aid] at e
    have e' := e.seq (.refl q)
    rw [Mor.aid_seq] at e'
    rw [tab, dite_eq_left (collect_eq hc d)]
    exact reker _ ((h d).trans e'.symm)
  · have o : IsZeroA (x.wire ((E.ambient _).v g)) := x.wire.toAF.map_isZero ((Book.grade_spec hc).1 _ d)
    rw [o.eq_from p, o.eq_from (_ ≫ₐ q), PP.pre_zero, PP.pre_zero]

lemma hi_lo (k : x.Jacket a T) (hc : (E.columns T).Valid T.kit.tokens)
    (hx : a.tray = T) (g) :
    (hang k).hi v g = (tags x v).pre (tab E T g)
      (high x v {a with tray := T} (cell T g)) ∧
    (hang k).lo v g = (tags x v).pre (tab E T g)
      (low x v {a with tray := T} (cell T g)) := by
  subst T
  exact ⟨read_cell v hc _ _ (fun d => (leg_spec k d).2.1),
    read_cell v hc _ _ (fun d => (leg_spec k d).1)⟩

lemma files (k : x.Jacket a T) (hc : (E.columns T).Valid T.kit.tokens)
    (hx : a.tray = T) : (hang k).Files T (file E T) := by
  subst T
  intro g
  by_cases d : IsDeg a.tray.kit.tokens g
  · have e := (castArrow_arrowEq rfl (collect_eq hc d) (aid _)).map x.wire.toAF
    rw [x.wire.toAF.map_aid] at e
    have e' := (deposit_spec k d).seq e
    erw [Mor.seq_aid] at e'
    rw [file, dite_eq_left (collect_eq hc d)]
    exact (e'.trans (leg_spec k d).2.2.symm).eq
  · have o : IsZeroA (x.wire ((E.ambient _).v g)) := x.wire.toAF.map_isZero ((Book.grade_spec hc).1 _ d)
    exact (o.eq_to _).trans (o.eq_to _).symm

lemma fits (n : T.Names) (g) : (cell T g).Fits T.badges :=
  n.fits (by
    rw [Tray.voucher]
    split
    · rename_i h
      exact h.choose_spec.1
    · exact Finset.empty_subset _)

end hang

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus
