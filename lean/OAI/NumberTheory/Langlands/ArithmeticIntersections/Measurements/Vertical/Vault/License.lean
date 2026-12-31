module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Vault.Backing
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.DeckAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Process
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.BillOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Stock

/-!
# Licensing in the kit-backed reserve
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {N L L' : Type}

namespace Vault

open Template

variable [Finite L] {c : LocalScene p N}
variable {d : Cap c.s p N L} {z : d.Signal}
variable {cash fund : Probe c.D.data L}

namespace Backing

variable [Helpers] [Process] {e : Backing c d}

lemma Cert.price (h : e.Cert z cash fund)
    {g : d.Pack} (hgate : (deckGate g e.actual).Legal e.K.osc) :
    d.Valid c.frame z g ∧
    d.read c.reader z g =
      c.frame.capGate c.reader e.K.osc noPenalty e.caps e.stamp (deckGate g e.actual) := by
  obtain ⟨hv,hcap⟩ := Frame.capGate_flat noPenalty e.caps c.readerLaw
    h.good.toValid h.legal hgate rfl
  rw [← hcap]
  refine Helpers.gauge c.readerLaw hv (e.src.pair (.refl _)) (e.dst.pair (.refl _))
    (g := d.extract z g) ?_
  rintro l ⟨t,u⟩
  filter_upwards with i b a
  let G := deckGate g e.actual
  change _ =
    (e.dst.factor i b.1 * 1) * (e.src.factor i a.1 * 1) *
    c.frame.entriesGate₀ e.K.osc e.caps e.stamp G l (t,u) i
      (e.dst.row i b.1, b.2) (e.src.row i a.1, a.2)
  rw [mul_one, mul_one]
  exact h.agrees l t i b.1 a.1 (g.val u i b.2 a.2)

end Backing

variable [Helpers] [Process]

lemma license [DeckAPI] [Nontrivial N]
    (h : (reserve c).accept d z cash fund)
    {g : d.Pack} (hg : g.Legal c.frame d.weight) :
    d.Valid c.frame z g ∧ cash * d.read c.reader z g ≤ fund := by
  obtain ⟨e,h⟩ := h
  obtain ⟨hl,hb⟩ := DeckAPI.bound c h.good h.live h.supply hg h.legal
  obtain ⟨hv,hp⟩ := h.price hl
  refine ⟨hv, le_trans ?_ h.bound⟩
  rw [hp]
  apply mul_le_mul_right
  apply le_trans _ hb
  exact le_iSup (fun a => c.frame.capGate c.reader e.K.osc noPenalty a e.stamp
    (deckGate g e.actual)) _

omit [Helpers] in
lemma relabel [Finite L'] (h : (reserve c).accept d z cash fund) (f : L' → L) :
    (reserve c).accept (d.pull f) z (cash.pull f) (fund.pull f) := by
  obtain ⟨e,h⟩ := h
  let u : Backing c (d.pull f) :=
    { K := e.K.pull f
      stampVal := fun l => e.stampVal (f l)
      caps := e.caps
      src := e.src
      dst := e.dst
      actual := fun j l => e.actual j (f l) }
  have eq : u.stamp = e.stamp.pull f :=
    congrArg (Stamp.mk u.stamp.tag u.stamp.val) (Rack.pull_nil f).symm
  refine ⟨u, h.good.pull _, by rw [eq]; exact h.legal.pull f, fun j => (h.live j).pull f, ?_,
    fun l t => h.agrees (f l) t, ?_⟩
  · intro j
    have k := (h.supply j).pull f
    rw [Probe.pull_one] at k
    exact k
  · rw [eq]
    exact (total_pull h.good h.legal f).trans_le (Probe.pull_mono f h.bound)

end Vault

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
