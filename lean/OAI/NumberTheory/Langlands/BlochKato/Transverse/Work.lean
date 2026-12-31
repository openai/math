module

public import OAI.NumberTheory.Langlands.BlochKato.Gauge.Billing
public import OAI.NumberTheory.Langlands.BlochKato.Transverse.ScanOps
public import OAI.NumberTheory.Langlands.BlochKato.Radar.JetLaws
public import OAI.NumberTheory.Langlands.BlochKato.Surface.Focal
public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Reduction
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model.Prefix
public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Move
public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Transversal
public import OAI.Analysis.Langlands.Age.Valid

/-!
# Envelope workspace

Hypotheses at this stage. Notation for axial rates of model changes.
We relate prefix rates to whole rates using splicing.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse

open Analysis.Langlands

open Section Fam Model _root_.MeasureTheory _root_.Filter
open scoped ENNReal

local notation "e+" => ENNReal.ofReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}


structure Deck (c : Corners F) (R : Radar F) : Prop where
  adm : F.AdmFacts
  survey : R.Surveyed c
  jet : R.JetLaws
  cal : R.Calibrated c
  rich : Age.Rich G

variable {p : Nat.Primes}

/-- Rate on whole model. -/
def toll (j : PhasePair G p → Gap F) (i : Bool) (M N : F.Model) z :=
  rate (j z) i p M.val N.val

variable {j : PhasePair G p → Gap F} {J : Gap F} {M N : F.Model} {i : Bool} {d : B.D}
local notation "ν" => legMeasure G p

lemma Scan.toll_meas (s : Scan J j) (i M N) : AEMeasurable (toll j i M N) ν := s.meas ..

namespace Scan

variable [F.Sound] [AxisAPI]
variable (s : Scan J j) (h : Step d M N) (off : B.strip (!i) p d = 0)

include s h off

lemma regular_tip (x z) : RegularRed (j z) i p (M.tip x) (N.tip x) := by
  rw [← sect_tip,← sect_tip]
  apply regularRed (s.cut z)
  exact fun a ha => transversal_meet h.le h.near (B.inf_pole _ _ h.nonneg off ha) _ _

lemma regular (z) : RegularRed (j z) i p M.val N.val := by
  simpa using s.regular_tip h off ⊤ z

lemma cok_toll (z) {r t} (hr : 0 < r) (ht : 0 ≤ t) :
    cok (j z) p r M.val N.val t ≤ e+ (t/r) * (e+ (factor i r) * toll j i M N z) :=
  (s.regular h off z).cok_le hr ht

/-- The prefix rate agrees with the rate of the splice. -/
lemma rate_tip [RRAPI] (hm : M.FiniteChi) (hn : N.FiniteChi)
    {x} (hx : F.Regular x) :
    ∀ᵐ z ∂ν, rate (j z) i p (M.tip x) (N.tip x) = toll j i M (M.spec N x) z := by
  filter_upwards [s.finite (stamp_spec_loss h.le hx hm hn)] with z hz
  have e (a) (ha : 0 ≤ a) :
      reduction (j z) (B.pole (!i) p a) (M.tip x) (N.tip x) =
        reduction (j z) (B.pole (!i) p a) M.val (M.val ⊔ N.tip x) := by
    rw [← reduction_shift _ (B.pole_nonneg _ _ ha), tip, tip, ← inf_assoc,
        inf_eq_left.mpr (show M.val ≤ N.val from h.le)]
  refine (e _ zero_le_one).trans ?_
  exact RegularRed.ext (s.cut z) ((s.regular_tip h off x z).congr (fun a ha => (e a ha).symm))
    (s.regular (h.first (le_spec ..) (spec_le h.le)) off z)
    le_rfl (F.le_bd _) (by simp) hz

lemma tip_bound [RRAPI] (hm : M.FiniteChi) (hn : N.FiniteChi)
    {x} (hx : F.Regular x) :
    ∀ᵐ z ∂ν, ∀ {r}, 0 < r → ∀ {t}, 0 ≤ t →
      cok (j z) p r (M.tip x) (N.tip x) t ≤ e+ (t/r) *
        (e+ (factor i r) * toll j i M (M.spec N x) z) := by
  filter_upwards [s.rate_tip h off hm hn hx] with z hz r hr t ht
  rw [← hz]
  exact (s.regular_tip h off x z).cok_le hr ht

end Scan

lemma Deck.scan {c : Corners F} {R : Radar F} (k : Deck c R) (hp : p ∈ B.good) :
    Scan R.J (R.j p) := k.survey.scan hp

end OAI.NumberTheory.Langlands.BlochKato.Transverse
