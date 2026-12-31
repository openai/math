module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wide
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Expansion
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Threshold
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Depot.Threshold.ThresholdWalk
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# Transporting wages

Ops across eligible palette changes. These are elementary consequences
of the travel laws and coherence on payroll.

We give criteria with minimal context to reduce dependency load:
supply ground and opening properties at eligible extensions, and a raw
entry threshold for a change of visibility.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Supply Emission

variable {F : Type} [Field F] [NumberField F]
    {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
    {L : Ac.{0}} [Tensor L] {R : RGov g K L}
    [Serre.Available.{0}] {D : Depot L} {Ξ : Galaxy g K}


open _root_.CategoryTheory

namespace Gov

abbrev lineGround (R : RGov g K L) (v : Vista g K) (x xy : Palette g.clock mainU) :=
  (R.years MainIdx).Ground (⊤ : TempoBand mainU) (R.coupon _) g.dimensions
    (R.plainPatch v xy) x.shape xy.shape

/-- Era criteria. -/
structure Breezy (R : RGov g K L) (v : Vista g K) : Prop where
  wind {xy z : Palette g.clock mainU} :
    (County.absolute v.plain).district.Eligible mainU xy.toRamp →
    (County.absolute v.plain).district.Eligible mainU z.toRamp →
    xy ≤ z → ∀ {c : Face}, c.Nonempty → c ⊆ xy.shape →
    (R.years MainIdx).Stretch (⊤ : TempoBand mainU) (R.coupon _) g.dimensions
      (R.plainPatch v xy) (R.plainPatch v z) c xy.shape z.shape

abbrev stairsOpen (R : RGov g K L) (D : Depot L) (v : Vista g K)
    (x y xy : Palette g.clock mainU) :=
  D.Threshold (R.years MainIdx) (⊤ : TempoBand mainU) (R.coupon _) g.dimensions
    (R.plainPatch v xy) x.shape y.shape xy.shape

abbrev door (R : RGov g K L) (D : Depot L) (x y : Palette g.clock mainU) (k : R.Pad mainU) :=
  D.enter mainU (R.years MainIdx) x.shape y.shape k.data

abbrev ascent (R : RGov g K L) (D : Depot L) (v : Vista g K)
    (x y xy : Palette g.clock mainU) (i k : R.Pad mainU) :=
  R.line D v x xy i k ≫ R.door D x y k

omit [Serre.Available] in
private lemma slotEligible {v : Vista g K} {n : ℕ} {x : Palette g.clock mainU}
    (h : (County.absolute v.plain).district.Pal n x) :
    (County.absolute v.plain).district.Eligible mainU x.toRamp :=
  District.Pal.eligible h

variable {v : Vista g K} {n : ℕ} {x y xy z : Palette g.clock mainU}
    {i j k r : R.Pad mainU}

namespace Exercise

variable (h : R.Exercise v n x xy i j) (w : R.Breezy v)
include h w

omit [Serre.Available]

lemma ground : R.lineGround v x xy :=
  (w.wind h.eligible h.eligible le_rfl (slotEligible h.paid.pal).nonempty h.le.1).left

lemma end_fits :
    (R.plainPatch v xy).Fits (⊤ : TempoBand mainU) x.shape xy.shape j :=
  (w.wind (slotEligible h.paid.pal) h.eligible h.le
    (slotEligible h.paid.pal).nonempty le_rfl).fits h.paid.apt

lemma extend (hz : (County.absolute v.plain).district.Eligible mainU z.toRamp)
    (le : xy ≤ z) :
    R.Exercise v n x z i j where
  paid := h.paid
  le := h.le.trans le
  eligible := hz
  apt := (w.wind h.eligible hz le (slotEligible h.paid.pal).nonempty h.le.1).fits h.apt
  tempo := h.tempo

omit w in
lemma outer : (County.absolute v.plain).district.Eligible mainU x.toRamp :=
  slotEligible h.paid.pal

end Exercise

variable [Theme.GrowLaw] (w : R.Breezy v) (l : D.BasicLaw)
include w l

lemma extend_line (h : R.Exercise v n x xy i j)
    (hz : (County.absolute v.plain).district.Eligible mainU z.toRamp) (le : xy ≤ z) :
    R.line D v x z i j = R.line D v x xy i j :=
  ((w.wind h.eligible hz le h.outer.nonempty h.le.1).walk l h.apt (h.end_fits w)
    (h.tempo.trans h.paid.tempo.symm).le).symm

lemma passport_line (h : R.Exercise v n x xy i j) :
    (R.hub D x.shape i).Passport (R.hub D x.shape j) (.id _) 1 (R.line D v x xy i j) :=
  (h.ground w).passport l h.apt (h.end_fits w) (h.tempo.trans h.paid.tempo.symm).le

/-- The diagram after climbing from x to y, on one campaign. -/
lemma ladder (h : R.Exercise v n x xy i j) (a : R.Exercise v n y xy k r)
    (le : x ≤ y) (t : R.stairsOpen D v x y xy) :
    R.line D v x xy i j ≫ R.absInc D v.plain x y j r =
      R.ascent D v x y xy i k ≫ R.line D v y xy k r := by
  have ij := (h.tempo.trans h.paid.tempo.symm).le
  have ik := (h.tempo.trans a.tempo.symm).le
  have jr := (h.paid.tempo.trans a.paid.tempo.symm).le
  have kr := (a.tempo.trans a.paid.tempo.symm).le
  have jfits := (w.wind h.outer a.outer le h.outer.nonempty le_rfl).fits h.paid.apt
  have rfits := a.end_fits w
  have change_walk := (w.wind a.outer a.eligible a.le h.outer.nonempty le.1).walk
    l jfits (fits_narrow le.1 a.paid.apt) jr
  unfold ascent line door
  change _ ≫ (D.walk _ (R.plainPatch v y) _ _ _ _ ≫ _) = _
  rw [change_walk, (t.small.tracks l).comp_assoc h.apt (h.end_fits w)
    (fits_narrow le.1 rfits) ij jr,
    ← (t.small.tracks l).comp_assoc h.apt (fits_narrow le.1 a.apt)
      (fits_narrow le.1 rfits) ik kr,
    t.walk l a.apt rfits kr,Category.assoc]

end Gov

namespace Payroll

variable {v : Vista g K} {n : ℕ} {x y xy z : Palette g.clock mainU}
    {i j k r : R.Pad mainU}

variable [Theme.GrowLaw] (w : R.Breezy v) (l : D.BasicLaw)
include w l

lemma wide_expand (o : Payroll D R Ξ) (h : R.Exercise v n x xy i j)
    (hz : (County.absolute v.plain).district.Eligible mainU z.toRamp)
    (le : xy ≤ z) (c d hd A) :
    o.wide v c x z i j d hd A = o.wide v c x xy i j d hd A :=
  congrArg (fun f => DG.DMap.pull f _) (Gov.extend_line w l h hz le)

lemma wide_climb {o : Payroll D R Ξ} (fair : o.Fair)
    (h : R.Exercise v n x xy i j) (a : R.Exercise v n y z k r)
    (m : xy ≤ z) (le : x ≤ y) (t : R.stairsOpen D v x y z) (c d hd A) :
    o.wide v c x xy i j d hd A =
      (R.ascent D v x y z i k).pull (o.wide v c y z k r d hd A) := by
  rw [← wide_expand w l o h a.eligible m]
  let b := h.extend w a.eligible m
  change (R.line ..).pull (o.pay v c x j d hd A) =
    (R.ascent ..).pull ((R.line ..).pull (o.pay v c y r d hd A))
  rw [← (fair.charge a.paid c d hd A).pull_comp,
      ← Gov.ladder w l b a le t,
      (fair.charge a.paid c d hd A).pull_comp, fair.inc h.paid a.paid le]

lemma wide_change {o : Payroll D R Ξ} (fair : o.Fair)
    (h : R.Exercise v n x xy i j) (a : R.Exercise v n x z k r)
    (m : xy ≤ z) (c d hd A) :
    o.wide v c x xy i j d hd A =
      (R.line D v x z i k).pull (o.wide v c x z k r d hd A) := by
  have g := a.ground w
  have t : R.stairsOpen D v x x z := by
    refine ⟨g,le_rfl,g.ne,fun over cov ok => ?_⟩
    have b := (g.age over ok g.ne cov).grown
    refine ⟨le_rfl,rfl,b,b,?_⟩
    rw [Face.route_self]
    exact Lab.Chart.admits _ (Lab.Route.enters_id _)
  rw [wide_climb w l fair h a m le_rfl t]
  unfold Gov.ascent Gov.door
  rw [l.base.enter_id (g.grown a.apt), Category.comp_id]

lemma wide_eq_of_exercises {o : Payroll D R Ξ} (fair : o.Fair)
    (h : R.Exercise v n x xy i j) (a : R.Exercise v n x z i r)
    (m : xy ≤ z) (c d hd A) :
    o.wide v c x xy i j d hd A = o.wide v c x z i r d hd A := by
  rw [wide_change w l fair h a m, Gov.line, ((a.ground w).tracks l).id a.apt,
    (wide_charge fair a ..).pull_id]

lemma funds_wide (o : Payroll D R Ξ) (h : R.Exercise v n x xy i j)
    {z : x.shape → ℂ} (hz : z ∈ (orth x.shape).ctube) {M c d hd A}
    (k : (R.hub D x.shape j).Funds z M (o.pay v c x j d hd A)) :
    (R.hub D x.shape i).Funds z M (o.wide v c x xy i j d hd A) := by
  have t := k.pull_quotes ((Gov.passport_line w l h).quotes hz)
  rw [mul_one] at t
  exact t

end Payroll
end OAI.NumberTheory.Langlands.ArithmeticShtukas
