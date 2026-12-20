module

public import OAI.NumberTheory.BSD.C12.Action.Form
public import OAI.NumberTheory.BSD.C12.Recover.Scores
public import OAI.NumberTheory.BSD.C12.Amp.LineDegree
public import OAI.NumberTheory.BSD.C12.Amp.VB
public import OAI.NumberTheory.BSD.AG.Curve.Theta
import OAI.NumberTheory.BSD.C12.Amp.BLex
import OAI.NumberTheory.BSD.C12.Amp.ThetaDegree
import OAI.NumberTheory.BSD.Prob.Degree.SplitsDensity

/-!
# Event scoring of an integral action

A primed experiment: exact arithmetic form with neutral base, acted
on by a label, on a space with enough lines. The event restrictions
are primed again. Each event's payoff is a degree function on lines.
Hence theta payoffs have PSD scores (densities).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD

open AG AG.Curve MeasureTheory
open RankCircuits.EC (Geo)

variable {S : LexChart} {A : AC} {F : LexMod S A.G}
  {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {m : BLex.Form A F} {x : Label F.base.Cut α}

namespace BLex.Form

structure Primed (m : Form A F) (x : Label F.base.Cut α) : Prop where
  lines : S.X.HasLines
  exact : m.Exact
  neutral : m.base.bundle.Neutral
  act : m.Act x

variable [Nonempty α]

def payoff (m : Form A F) (x : Label F.base.Cut α) (L : Line S.X) (s : Set α) : ℝ :=
  (m.sec L).bundle.price ((F.label x (.ofVB L.vb)).ev s)

namespace Primed

variable (h : m.Primed x) (s : Set α)
include h

omit [Nonempty α] in
lemma mass_zero : m.base.mass = 0 :=
  h.neutral.1.trans (zero_mul _)

omit [Nonempty α] in
lemma sec_degree : Line.IsDegree (fun L => (m.sec L).mass) := by
  have e : m.toBLex.delta = (fun L => (m.sec L).mass) :=
    funext fun _ => sub_eq_self.mpr h.mass_zero
  rw [← e]
  exact BLex.Exact.isDegree h.exact h.lines

lemma event : (h.act.event s).Primed (F.sublabel x s) where
  lines := h.lines
  exact := h.act.event_exact s h.exact
  neutral := h.act.event_neutral s h.neutral
  act := h.act.event_act s

lemma event_mass (L : Line S.X) :
    ((h.act.event s).sec L).mass = m.payoff x L s :=
  h.act.event_mass ..

omit [Nonempty α] in
lemma event_rank (L : Line S.X) :
    ((h.act.event s).sec L).bundle.rank = x.mass.real s :=
  (BLex.Exact.rank_sec (h.act.event_exact s h.exact) h.lines L).trans
    (h.act.event_base_rank s)

lemma degree : Line.IsDegree (fun L => m.payoff x L s) := by
  simp only [← h.event_mass]
  exact (h.event s).sec_degree

lemma map [Nonempty β] {f : α → β} (hf : Measurable f) :
    m.Primed (x.map f) where
  lines := h.lines
  exact := h.exact
  neutral := h.neutral
  act := h.act.map hf

lemma label_mass (L : Line S.X) :
    (F.label x (.ofVB L.vb)).mass = x.mass :=
  h.act.gen.label_mass_of_rank_one h.act.rank (by change L.vb.rank = 1; simp)

lemma payoff_map [Nonempty β] {f : α → β} (hf : Measurable f)
    (L : Line S.X) {t : Set β} (ht : MeasurableSet t) :
    m.payoff (x.map f) L t = m.payoff x L (f ⁻¹' t) := by
  rw [payoff, payoff, h.act.gen.label_map h.act.rank hf, Label.ev_map _ hf ht]

lemma exists_density (L : Line S.X) :
    ∃ f, Integrable f x.mass ∧ ∀ s, MeasurableSet s →
      m.payoff x L s = ∫ a in s, f a ∂x.mass := by
  rw [← h.label_mass L]
  obtain ⟨f, -, hi, he⟩ := (m.sec L).bundle.closed_D.regularUSC.exists_density
    (x := F.label x (.ofVB L.vb)) (h.act.label _)
  exact ⟨f, hi, he⟩

lemma theta_scores [CubeAPI] {E : Geo} {ι : Type*} [Fintype ι]
    (p : (ι → ℤ) →+ AG.Hom S.X (Curve E)) :
    ∃ q, C12.Scores x.mass (fun t => m.payoff x ((θ E).pull (p t))) q := by
  apply C12.Scores.exists_of_parLaw
  · intro s _ t u
    simpa only [two_smul, two_mul] using
      (((h.degree s).isQuad E).precomp p).parallelogram t u
  · exact fun t s _ => (h.degree s).θ_nonneg (p t)
  · exact fun t => h.exists_density _

end Primed
end BLex.Form
end OAI.NumberTheory.BSD
