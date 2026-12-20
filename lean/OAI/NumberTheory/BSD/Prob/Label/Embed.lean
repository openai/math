module

public import OAI.NumberTheory.BSD.Prob.Label.Construct
public import OAI.NumberTheory.ShaFiniteness.Flags.Maps
import OAI.NumberTheory.ShaFiniteness.Flags.Push

/-! Pushing by scaling embeddings. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter OAI.NumberTheory.HeckeWeil.AR
open scoped ENNReal Topology

namespace OAI.NumberTheory.BSD

variable {L M : Type*} [RankLat L] [RankLat M]
variable {α : Type*} [MeasurableSpace α]

variable {f : L → M} {c : ℝ}

lemma _root_.OAI.NumberTheory.ShaFiniteness.Embed.isCutHom (h : ShaFiniteness.Embed c f) : IsCutHom f where
  continuous := h.toPush.continuous
  bot := h.toGrade.bot
  top := h.top
  sup := h.sup
  inf := h.inf

namespace Label

variable {x : Label L α} {y : Label M α}

lemma Push.mass_of_grade (h : x.Push f y) (hf : ShaFiniteness.Grade c f) :
    y.mass = ENNReal.ofReal c • x.mass := by
  ext s
  rw [Measure.smul_apply, smul_eq_mul, ← ofReal_len_ev, ← ofReal_len_ev,
    h.ev, hf.len_eq, ENNReal.ofReal_mul hf.nonneg]

lemma Push.law_of_grade (h : x.Push f y) (hf : ShaFiniteness.Grade c f) (hc : 0 < c) :
    y.law = x.law := by
  ext s
  rw [law_apply, law_apply, h.mass_of_grade hf, Measure.smul_apply, smul_eq_mul,
    hf.total_eq, ENNReal.ofReal_mul hf.nonneg,
    ENNReal.mul_div_mul_left _ _ (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top]

abbrev embed (x : Label L α) (h : ShaFiniteness.Embed c f) : Label M α :=
  h.isCutHom.label x

variable (x) (h : ShaFiniteness.Embed c f)

lemma embed_spec : x.Push f (x.embed h) := h.isCutHom.spec x

lemma ev_embed (s : Set α) : (x.embed h).ev s = f (x.ev s) := (x.embed_spec h).ev s

lemma cell_embed (s : Set α) : (x.embed h).cell s = (x.cell s).push f :=
  (x.embed_spec h).cell s

lemma mass_embed : (x.embed h).mass = ENNReal.ofReal c • x.mass :=
  (x.embed_spec h).mass_of_grade h.toGrade

lemma law_embed (hc : 0 < c) : (x.embed h).law = x.law :=
  (x.embed_spec h).law_of_grade h.toGrade hc

variable {β : Type*} [MeasurableSpace β]

lemma map_embed' {g : α → β} (hg : AEMeasurable g x.mass) :
    (x.embed h).map g = (x.map g).embed h :=
  h.isCutHom.map' x hg

lemma map_embed {g : α → β} (hg : Measurable g) :
    (x.embed h).map g = (x.map g).embed h :=
  x.map_embed' h hg.aemeasurable

lemma embed_injective (hc : 0 < c) :
    Function.Injective (fun x : Label L α => x.embed h) :=
  h.isCutHom.label_injective (h.injective hc)

variable {x} {z : Label L β} {u : L}

lemma Comm.embed (hx : x.Comm z) : (x.embed h).Comm (z.embed h) :=
  h.isCutHom.comm hx

lemma comm_embed_iff (hc : 0 < c) : (x.embed h).Comm (z.embed h) ↔ x.Comm z :=
  h.isCutHom.comm_iff (h.injective hc)

lemma Preserves.embed (hx : x.Preserves u) : (x.embed h).Preserves (f u) :=
  h.isCutHom.preserves hx

lemma preserves_embed_iff (hc : 0 < c) : (x.embed h).Preserves (f u) ↔ x.Preserves u :=
  h.isCutHom.preserves_iff (h.injective hc)

lemma Preserves.massOn_embed (hx : x.Preserves u) :
    (x.embed h).massOn (f u) = ENNReal.ofReal c • x.massOn u := by
  ext s
  rw [(hx.embed h).massOn_apply, Measure.smul_apply, smul_eq_mul, hx.massOn_apply,
    ev_embed, ← h.inf, h.len_eq, ENNReal.ofReal_mul h.nonneg]

lemma massBetween_embed {d n : L} (hd : x.Preserves d) (hn : x.Preserves n) :
    (x.embed h).massBetween (f d) (f n) = ENNReal.ofReal c • x.massBetween d n := by
  ext s
  rw [massBetween_apply (hd.embed h) (hn.embed h), Measure.smul_apply, smul_eq_mul,
    massBetween_apply hd hn, ev_embed, ← h.inf, h.gap_eq, ENNReal.ofReal_mul h.nonneg]

lemma exists_embed (hc : 0 < c) (hy : ∀ s, MeasurableSet s → y.ev s ∈ range f) :
    ∃ x : Label L α, x.embed h = y :=
  h.isCutHom.exists_label (h.injective hc) y hy

end Label
end OAI.NumberTheory.BSD
