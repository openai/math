module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PV.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.ArcCat.Recurrence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fold.Parity

/-! # Marked recurrence on a closed disk -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PV

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open TopologicalSpace Filter
open Vol ArcCat Germ

variable {S : Probe} [S.Saturated] {U : Opens ℂ}

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Paired P4.Fold
open scoped ENNReal Topology

variable {A B : Ban ℂ S}

/-- Single-series recurrence bound with marker for displacements. -/
def Marked (f : Series A B) : Prop :=
  ∃ p : Growth, ∀ r : ℝ, 0 ≤ r →
    (∑' k : ℕ, (k+1:ℝ≥0∞) * ocost (f k) (-r - 2 * Real.log (k+1))) ≤ ENNReal.ofReal (p r)

lemma le_mark (k : ℕ) (x : ℝ≥0∞) : x ≤ (k+1:ℝ≥0∞) * x :=
  le_mul_of_one_le_left bot_le le_add_self

lemma Marked.recurs {f : Series A B} (h : Marked f) : Recurrence f :=
  ⟨h.choose, fun r hr => (ENNReal.tsum_le_tsum fun k => le_mark k _).trans (h.choose_spec r hr)⟩

variable {X Y : Ban ℂ S} {a b : Series X Y}

lemma Marked.add (ha : Marked a) (hb : Marked b) : Marked (a+b) := by
  obtain ⟨p,hp⟩ := ha
  obtain ⟨q,hq⟩ := hb
  refine ⟨(p+q).comp (Growth.id+1), fun r hr => ?_⟩
  simp [hr, ENNReal.ofReal_add (Growth.nonneg ..) (Growth.nonneg ..)]
  refine le_trans ?_ (add_le_add (hp (r+1) (by positivity)) (hq (r+1) (by positivity)))
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun k => ?_
  rw [← mul_add, show -(r+1)-_ = -r-2*Real.log (k+1)-1 by ring]
  refine mul_le_mul' le_rfl (ocost_add _ _ ?_)
  rw [Real.exp_sub]
  field_simp
  nlinarith [Real.add_one_le_exp 1, Real.exp_pos (-r-2*Real.log (k+1))]


lemma Marked.mono {f : Series A B} (ha : Marked a)
    (hf : ∀ k t, ocost (f k) t ≤ ocost (a k) t) :
    Marked f :=
  ⟨ha.choose, fun r hr => (ENNReal.tsum_le_tsum fun k =>
    mul_le_mul' le_rfl (hf k _)).trans (ha.choose_spec r hr)⟩

/-- Closed unit disk at c. -/
structure Meter (c : ℂ) (a : Series X Y) (f : ℂ → (X ⟶ Y)) : Prop where
  marked : Marked a
  agrees {z : ℂ} (hz : ‖z‖ ≤ 1) : HasSum (fun k => z^k • a k) (f (c+z))

namespace Meter

variable {c : ℂ} {f g : ℂ → (X ⟶ Y)} (h : Meter c a f)
include h

lemma add (h' : Meter c b g) : Meter c (a+b) (fun z => f z + g z) :=
  ⟨h.marked.add h'.marked, fun hz => by simpa [smul_add] using (h.agrees hz).add (h'.agrees hz)⟩

lemma pre {e : A ⟶ X} (he : ocost e 0 = 0) :
    Meter c (Formal.const e ≫ a) (fun z => e ≫ f z) :=
  ⟨h.marked.mono (fun k t => by simpa [he] using ocost_comp e (a k) 0 t),
    fun hz => by simpa using (h.agrees hz).pre e⟩

lemma post {e : Y ⟶ A} (he : ocost e 0 = 0) :
    Meter c (a ≫ Formal.const e) (fun z => f z ≫ e) :=
  ⟨h.marked.mono (fun k t => by simpa [he] using ocost_comp (a k) e t 0),
    fun hz => by simpa using (h.agrees hz).post e⟩

lemma nuclear {z : ℂ} (hz : z ∈ Metric.closedBall c 1) : Det.Nuclear (f z) := by
  rw [Metric.mem_closedBall,dist_eq_norm] at hz
  simpa [(h.agrees hz).tsum_eq] using (h.marked.recurs.scale hz).nuclear

lemma continuousOn : ContinuousOn f (Metric.closedBall c 1) :=
  ((h.marked.recurs.continuousOn).comp (f := fun z => z-c) (by fun_prop)
    (fun z hz => by simpa [dist_eq_norm] using hz)).congr
      (fun z hz => by rw [Metric.mem_closedBall,dist_eq_norm] at hz; simp [(h.agrees hz).tsum_eq])

end Meter

variable {I : Type} [AddCommGroup I] [One I] {R : I → Ban ℂ S}

structure Crew (R : I → Ban ℂ S) where
  d : ℂ → Blocks R
  diff (z : ℂ) : IsDiff (d z)

abbrev Crew.ev (F : Crew R) (z : ℂ) : Pair (Ban ℂ S) I :=
  ⟨R,F.d z,F.diff z⟩

abbrev Notes (R : I → Ban ℂ S) := Blocks (Formal.of ∘ R)

/-- Marked expansions of all differences from the reference differential. -/
structure Tune (F : Crew R) (c : ℂ) (b : Notes R) : Prop where
  diff : IsDiff (b + .basic _)
  meter (t : Tag) (i : I) : Meter c (b.get t i) (fun z => (F.d z - .basic _).get t i)

def Tuned (F : Crew R) (c : ℂ) := ∃ b : Notes R, Tune F c b

variable {F : Crew R} {c : ℂ}

lemma Tuned.pivot (h : Tuned F c) {z : ℂ} (hz : z ∈ Metric.closedBall c 1) (i : I) :
    Det.Pivot ((F.d z).p i) := (h.choose_spec.meter .p i).nuclear hz

lemma Tuned.continuousAt (h : Tuned F c) (t : Tag) (i : I) :
    ContinuousAt (fun z => (F.d z).get t i) c := by
  simpa only [Blocks.sub_get, sub_add_cancel] using
    ((h.choose_spec.meter t i).continuousOn.continuousAt
      (Metric.closedBall_mem_nhds _ zero_lt_one)).add_const ((Blocks.basic _).get t i)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PV
