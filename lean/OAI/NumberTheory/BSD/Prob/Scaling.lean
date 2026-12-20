module

public import OAI.NumberTheory.BSD.Prob.Label.Map
public import OAI.NumberTheory.ShaFiniteness.Flags.Maps
import OAI.NumberTheory.ShaFiniteness.Flags.Push

/-!
# Labels through monotone rank-scaling maps

Such a map `f`, e.g. specialization, need not be a lattice homomorphism.
But a complementary pair whose images are still complementary retains
the decomposition of any compatible cut. Consequently a label all
of whose cells specialize in this sense specializes to a label.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR MeasureTheory OAI.NumberTheory.BSD
open scoped ENNReal

variable {L M : Type*} [RankLat L] [RankLat M]

namespace OAI.NumberTheory.BSD
/-- Cell stays split under the map. -/
def Cell.Adapted (f : L → M) (p : Cell L) : Prop :=
  f p.yes ⊓ f p.no = ⊥ ∧ f p.yes ⊔ f p.no = ⊤


end OAI.NumberTheory.BSD
namespace OAI.NumberTheory.ShaFiniteness.Grade

variable {f : L → M} {a : ℝ} (sf : ShaFiniteness.Grade a f)

include sf

theorem inf_le (x y : L) : f (x ⊓ y) ≤ f x ⊓ f y :=
  le_inf (sf.mono inf_le_left) (sf.mono inf_le_right)
theorem sup_le (x y : L) : f x ⊔ f y ≤ f (x ⊔ y) :=
  _root_.sup_le (sf.mono le_sup_left) (sf.mono le_sup_right)

theorem inf_iff_sup {x y : L} :
    f (x ⊓ y) = f x ⊓ f y ↔ f (x ⊔ y) = f x ⊔ f y := by
  have h : len (f (x ⊓ y)) + len (f (x ⊔ y)) = len (f x ⊓ f y) + len (f x ⊔ f y) := by
    rw [len_val, sf.len_eq, sf.len_eq, sf.len_eq, sf.len_eq, ← mul_add, len_val, mul_add]
  constructor <;> intro e <;> rw [e] at h
  · exact (eq_of_len_eq (sf.sup_le ..) (add_left_cancel h).symm).symm
  · exact eq_of_len_eq (sf.inf_le ..) (add_right_cancel h)

theorem continuous : Continuous f := sf.toPush.lipschitz.continuous

theorem nontrivial (h : Nontrivial M) : Nontrivial L := by
  refine ⟨⊥, ⊤, fun e => bot_ne_top (α := M) ?_⟩
  rw [← sf.bot, ← sf.top, e]

theorem adapted_top : (⊤ : Cell L).Adapted f := by
  simp [Cell.Adapted, sf.top, sf.bot]

theorem adapted_bot : (⊥ : Cell L).Adapted f := by
  simp [Cell.Adapted, sf.top, sf.bot]

theorem adapted_iff_inf (p : Cell L) :
    p.Adapted f ↔ f p.yes ⊓ f p.no = ⊥ :=
  ⟨And.left, fun h => ⟨h, (sf.inf_iff_sup.mp (by rw [p.inf_eq_bot, sf.bot, h])).symm.trans
    (by rw [p.sup_eq_top, sf.top])⟩⟩

theorem adapted_iff_sup (p : Cell L) :
    p.Adapted f ↔ f p.yes ⊔ f p.no = ⊤ :=
  ⟨And.right, fun h => ⟨(sf.inf_iff_sup.mpr (by rw [p.sup_eq_top, sf.top, h])).symm.trans
    (by rw [p.inf_eq_bot, sf.bot]), h⟩⟩

end OAI.NumberTheory.ShaFiniteness.Grade

namespace OAI.NumberTheory.BSD.Cell.Adapted

variable {f : L → M} {p q : Cell L} (hf : p.Adapted f)

include hf

theorem compl : (pᶜ).Adapted f :=
  ⟨(inf_comm ..).trans hf.1, (sup_comm ..).trans hf.2⟩

theorem yes : (p.push f).yes = f p.yes := by
  unfold Adapted at hf
  unfold push split
  rw [dite_eq_left hf]

theorem no : (p.push f).no = f p.no := by
  unfold Adapted at hf
  unfold push split
  rw [dite_eq_left hf]

theorem push_compl : pᶜ.push f = (p.push f)ᶜ := by
  ext <;> simp only [yes_compl, no_compl, hf.yes, hf.no, hf.compl.yes, hf.compl.no]

variable {a : ℝ} (sf : ShaFiniteness.Grade a f)
include sf

private theorem split_eq {x : L} (hx : p.Preserves x) :
    f (x ⊓ p.yes) ⊔ f (x ⊓ p.no) = f x := by
  have e : f ((x ⊓ p.yes) ⊓ (x ⊓ p.no)) = f (x ⊓ p.yes) ⊓ f (x ⊓ p.no) := by
    apply (sf.inf_le ..).antisymm
    exact (inf_le_inf (sf.mono inf_le_right) (sf.mono inf_le_right)).trans
      (hf.1.le.trans bot_le)
  exact (sf.inf_iff_sup.mp e).symm.trans (congrArg f hx)

theorem inf_yes {x : L} (hx : p.Preserves x) :
    f (x ⊓ p.yes) = f x ⊓ f p.yes := by
  have h : f (x ⊓ p.no) ⊓ f p.yes = ⊥ := by
    rw [inf_comm]
    exact le_bot_iff.mp ((inf_le_inf_left _ (sf.mono inf_le_right)).trans hf.1.le)
  rw [← hf.split_eq sf hx, sup_inf_assoc_of_le _ (sf.mono inf_le_right), h, sup_bot_eq]

theorem inf_no {x : L} (hx : p.Preserves x) :
    f (x ⊓ p.no) = f x ⊓ f p.no :=
  hf.compl.inf_yes sf ((sup_comm ..).trans hx)

theorem sup_yes {x : L} (hx : p.Preserves x) :
    f (x ⊔ p.yes) = f x ⊔ f p.yes := sf.inf_iff_sup.mp (hf.inf_yes sf hx)

theorem sup_no {x : L} (hx : p.Preserves x) :
    f (x ⊔ p.no) = f x ⊔ f p.no := sf.inf_iff_sup.mp (hf.inf_no sf hx)

theorem preserves {x : L} (hx : p.Preserves x) :
    (p.push f).Preserves (f x) := by
  rw [Preserves, hf.yes, hf.no, ← hf.inf_yes sf hx, ← hf.inf_no sf hx]
  exact hf.split_eq sf hx

theorem comm (hq : q.Adapted f) (h : p.Comm q) :
    (p.push f).Comm (q.push f) := by
  rw [Comm, hq.yes, hq.no]
  exact ⟨hf.preserves sf h.1, hf.preserves sf h.2⟩

theorem le (hq : q.Adapted f) (h : p ≤ q) : p.push f ≤ q.push f := by
  constructor
  · rw [hf.yes, hq.yes]
    exact sf.mono h.1
  · rw [hf.no, hq.no]
    exact sf.mono h.2

end OAI.NumberTheory.BSD.Cell.Adapted

namespace OAI.NumberTheory.ShaFiniteness.Grade
variable {f : L → M} {a : ℝ} (sf : ShaFiniteness.Grade a f)
include sf

theorem push_top : Cell.push ⊤ f = ⊤ :=
  Cell.ext (sf.adapted_top.yes.trans sf.top) (sf.adapted_top.no.trans sf.bot)

theorem push_bot : Cell.push ⊥ f = ⊥ :=
  Cell.ext (sf.adapted_bot.yes.trans sf.bot) (sf.adapted_bot.no.trans sf.top)

abbrev label {α : Type*} [MeasurableSpace α] (x : Label L α) : Label M α :=
  x.push' f fun h => letI := sf.nontrivial h; x.nonempty_value

theorem adapted_closed : Cell.Closed (Cell.Adapted f) where
  top := sf.adapted_top
  compl := fun hp => hp.compl
  meet := by
    intro p q h hp hq
    have h' := hp.comm sf hq h
    rw [sf.adapted_iff_inf, h.yes_meet, h.no_meet,
      hq.inf_yes sf h.symm.1, hq.sup_no sf h.symm.2,
      ← hp.yes, ← hq.yes, ← hp.no, ← hq.no,
      ← h'.yes_meet, ← h'.no_meet, Cell.inf_eq_bot]
  isClosed := by
    simp only [sf.adapted_iff_inf]
    exact isClosed_eq ((sf.continuous.comp Cell.continuous_yes).inf
      (sf.continuous.comp Cell.continuous_no)) continuous_const

theorem push_label {α : Type*} [MeasurableSpace α] {x : Label L α}
    (h : x.All (Cell.Adapted f)) : x.Push f (sf.label x) := by
  let y : Label M α :=
    { mass := ENNReal.ofReal a • x.mass
      raw := fun s _ => (x.cell s).push f
      len_raw := fun {s} _ => by
        rw [(h s).yes, x.yes_cell, sf.len_eq, ENNReal.ofReal_mul sf.nonneg, x.ofReal_len_ev]
        rfl
      raw_mono := fun H => (h _).le sf (h _) (x.cell_mono H)
      raw_univ := by rw [x.cell_univ, sf.push_top]
      raw_compl := fun hs => by rw [x.cell_compl hs, (h _).push_compl] }
  apply Label.choose_spec
  refine ⟨y, fun s hs => ?_⟩
  rw [Label.ev, ← y.raw_eq hs]
  exact (h s).yes

end OAI.NumberTheory.ShaFiniteness.Grade

namespace OAI.NumberTheory.BSD.Label.Push

variable {f : L → M} {α : Type*} [MeasurableSpace α] {x : Label L α} {x' : Label M α}
  (h : x.Push f x')

include h

theorem adapted : x.All (Cell.Adapted f) := by
  intro s
  have hy : (x'.cell s).yes = f (x.cell s).yes := h.ev s
  rw [Cell.Adapted, ← hy, ← h.no]
  exact ⟨Cell.inf_eq_bot _, Cell.sup_eq_top _⟩

variable {a : ℝ} (sf : ShaFiniteness.Grade a f)

include sf

theorem mass_grade : x'.mass = ENNReal.ofReal a • x.mass := by
  ext s hs
  rw [← x'.ofReal_len_ev, h.ev, sf.len_eq, ENNReal.ofReal_mul sf.nonneg, x.ofReal_len_ev]
  rfl

theorem comm_grade {β : Type*} [MeasurableSpace β] {y : Label L β} {y' : Label M β}
    (hy : y.Push f y') (hxy : x.Comm y) : x'.Comm y' := by
  intro s t
  rw [h.cell, hy.cell]
  exact (h.adapted s).comm sf (hy.adapted t) (hxy s t)

theorem preserves_grade {u : L} (hu : x.Preserves u) : x'.Preserves (f u) := by
  intro s
  rw [h.cell]
  exact (h.adapted s).preserves sf (hu s)

theorem inf_ev_grade {u : L} (hu : x.Preserves u) (s : Set α) :
    f (u ⊓ x.ev s) = f u ⊓ x'.ev s := by
  rw [h.ev]
  exact (h.adapted s).inf_yes sf (hu s)
end OAI.NumberTheory.BSD.Label.Push
