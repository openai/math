module

public import OAI.NumberTheory.Langlands.BUP.Tempo
public import OAI.NumberTheory.Langlands.BUPSlide
public import OAI.NumberTheory.Langlands.Calibration.Optimal
public import OAI.NumberTheory.Langlands.Calibration.Floor
import OAI.NumberTheory.Langlands.Hatch
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.Price.D
import OAI.NumberTheory.Langlands.DG.Exact

/-!
# Lit prices on bounded ultraproducts
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Calibration

open scoped ZeroObject
open _root_.CategoryTheory Limits Filter Topology Law DG BUP

variable {A : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
    [Law.Calc] [EnvelopeAPI]

public lemma Probe.descend {C D : TriCat.{0}} {S : ActionA C.ac A} {T : ActionA D.ac A}
    {q : C ⥤ D} {neg} (f : Fractions neg q) (e : TriCat.Exact q) (s : S.Slide T e.af)
    {w : D → ℝ} (h : Probe S (w ∘ q.obj))
    (b : Bounded w) (iso : ∀ ⦃x y⦄, (x ≅ y) → w x = w y) (z : w 0 = 0) :
    Probe T w := by
  obtain ⟨E, _, _, R, i, r, _, k, l⟩ := h.model
  obtain ⟨G,g,⟨a⟩⟩ := f.cohomDesc e k (fun X u => (len_faithful E) _ <|
    (l X).trans ((iso (u.iso (isZero_zero _))).trans z))
  have m : S.Slide R i.toAF := ⟨i.movement⟩
  have t := (m.iso a.symm).unpre s (f.hatch e).toRafter
  refine ⟨b,R.law.pull G,r.compatible.pull G t.some,(cohom_pull_iff R _).mpr g,fun X => ?_⟩
  rw [TLaw.pull_mass, R.law_mass]
  obtain ⟨x,⟨u⟩⟩ := f.essSurj.mem_essImage X
  exact ((len E).iso ((G.sampleIso u).symm.trans (a.app (C.pack x)))).trans ((l x).trans (iso u))

variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}} [∀ i, Stable (C i)] {K : BUP U C}
    [Stable K.pre] {s : ∀ i, ActionA (C i).triCat.ac A} {t : ActionA K.cat.triCat.ac A}

public lemma Probe.ultra (v : K.Valid) (m : K.SeriesMove s t)
    {w : ∀ i, (C i).triCat → ℝ} (h : ∀ i, Probe (s i) (w i))
    {r : K.cat.triCat → ℝ} (b : Bounded r)
    (iso : ∀ ⦃x y⦄, (x ≅ y) → r x = r y) (z : r 0 = 0)
    (l : ∀ x, Tendsto (fun i => w i (x.1 i)) U.f (𝓝 (r (K.ob x)))) :
    Probe t r := by
  refine Probe.descend v.verdier.toFractions K.q.exact m.quot ?_ b iso z
  apply Probe.limit (F := U.f) (fun i => (h i).pull (K.eval i).exact (m.eval i)) _ l
  intro X
  apply (b (K.ob X)).subset
  intro n hn a
  exact hn ((iso (K.q.exact.shift X n).some).trans a)

public lemma Lit.ultra [BUP.Law] [U.CI] {P : Prices C}
    (h : K.MatchesNow P) (m : K.SeriesMove s t) (l : ∀ i, Lit (s i) (P i)) :
    Lit t h.fare :=
  fun p => Probe.ultra h.valid m (fun i => l i p) (floor_supported _ _).bounded
    (fun _ _ => h.fare.r_iso _) (h.fare.r_low (h.fare.low_zero _ (isZero_zero _)))
    (fun x => (h.stamp x).tendsto_r _)

end OAI.NumberTheory.Langlands.Calibration
