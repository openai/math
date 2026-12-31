module

public import OAI.NumberTheory.Langlands.Shutter.Board
public import OAI.NumberTheory.Langlands.Shutter.Line

/-!
# Matching axes: combinatorial setup

A single pair of axes with prefixes at each finite site, complemented
by packets at infinity (tails). Also an age filtration and a band shutter
with frequencies in a closed interval. For use in §16 P2.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open Shutter
variable {C : Ac} [Abel C] {X : C}

/-- Age, band and maximum frequency (charging vertical and age depths). -/
structure BaseGeo (X : C) where
  age : ℝ → Sb X
  mono : Monotone age
  freq : Strip
  positive : 0 < freq.lo
  band : Line X freq
  keeps (x u) : (band.pre x).Keeps (age u)

/-- Upper bound; set equal actual upper endpoint. -/
def BaseGeo.L (b : BaseGeo X) := b.freq.hi

lemma BaseGeo.pos (b : BaseGeo X) : 0 < b.L := b.positive.trans_le b.freq.ok

/-- Binary packet axis of width `span.hi`. -/
structure Spool (b : BaseGeo X) (σ : Type*) where
  span : Strip
  lo : span.lo = 0
  line : σ → Line X span
  tail (p q x) : (line p |>.pre x).dim = (line q |>.pre x).dim
  keeps (p x u) : ((line p).pre x).Keeps (b.age u)
  band (p x t) : ((line p).pre x).Compat (b.band.pre t)

variable {σ : Type*} {b : BaseGeo X}

namespace Spool
variable (s : Spool b σ)

abbrev pre (p x) := (s.line p).pre x
abbrev pkt (p x) := (s.pre p x).lit

lemma mono (p) : Monotone (s.pkt p) := fun _ _ h => ((s.line p).mono h).1

lemma pkt_bot (p) {x} (h : x ≤ 0) : s.pkt p x = ⊥ := by
  simp [pkt,pre,(s.line p).bot_of (h.trans s.lo.ge)]

lemma pkt_top (p) {x} (h : s.span.hi ≤ x) : s.pkt p x = ⊤ := by
  simp [pkt,pre,(s.line p).top_of h]

end Spool

structure Reel (b : BaseGeo X) (σ : Type*) where
  v : Spool b σ
  h : Spool b σ
  cross (p y q z) : (v.pre p y).Compat (h.pre q z)

/-- Rectangle code. -/
structure Stamp (σ : Type*) where
  p : σ
  y : ℝ
  z : ℝ

/-- We allow depths out of range; negative ones give zero stamp. -/
def Stamp.cost (s : Stamp σ) (L : ℝ) := L * s.y + s.z

namespace Reel
variable (r : Reel b σ)

def panel : Panel X where
  fixed U :=
    (∀ p x, (r.v.pre p x).Keeps U) ∧
    (∀ p x, (r.h.pre p x).Keeps U) ∧
    (∀ t, (b.band.pre t).Keeps U)

lemma fixed (u) : r.panel.fixed (b.age u) :=
  ⟨fun _ _ => r.v.keeps .., fun _ _ => r.h.keeps .., fun _ => b.keeps ..⟩

def stamp (s : Stamp σ) : r.panel.Ticket :=
  ⟨(r.cross s.p s.y s.p s.z).both,
    fun _ k => Compat.both_keeps _ (k.1 ..) (k.2.1 ..)⟩

/-- Packet times age prefix. Age argument is in cost units (already charged at L). -/
def rect (u) (s : Stamp σ) := (r.stamp s).1.lit ⊓ b.age u

lemma rect_eq (u s) :
    r.rect u s = (r.v.pkt s.p s.y ⊓ r.h.pkt s.p s.z) ⊓ b.age u := rfl

lemma rect_pos {u s} (hn : r.rect u s ≠ ⊥) : 0 < s.y ∧ 0 < s.z := by
  constructor <;> by_contra! h
  · simp [rect_eq,r.v.pkt_bot _ h] at hn
  · simp [rect_eq,r.h.pkt_bot _ h] at hn

lemma rect_mono {p y y' z z' u u'} (hu : u ≤ u') (hy : y ≤ y') (hz : z ≤ z') :
    r.rect u ⟨p,y,z⟩ ≤ r.rect u' ⟨p,y',z'⟩ :=
  inf_le_inf (inf_le_inf (r.v.mono _ hy) (r.h.mono _ hz)) (b.mono hu)

lemma band_stamp (t s) : (r.stamp s).1.Compat (b.band.pre t) :=
  Compat.both_compat (r.cross ..) (r.v.band ..) (r.h.band ..)

lemma band_rect (t u s) : (b.band.pre t).Keeps (r.rect u s) :=
  (r.band_stamp t s).symm.1.inf (b.keeps ..)

variable [Measured C] [LengthComplete C]

/-- Open single-pair diagonal at threshold e. -/
def diag (e) := ⨆ u, ⨆ (_ : 0 ≤ u), ⨆ s : Stamp σ, ⨆ (_ : u + s.cost b.L < e), r.rect u s

lemma diag_le {e W}
    (h : ∀ u, 0 ≤ u → ∀ s : Stamp σ, u + s.cost b.L < e → r.rect u s ≤ W) :
    r.diag e ≤ W :=
  iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => h _ ‹_› _ ‹_›

lemma rect_diag {u e} (hu : 0 ≤ u) {s : Stamp σ} (h : u + s.cost b.L < e) :
    r.rect u s ≤ r.diag e :=
  le_iSup_of_le u (le_iSup_of_le hu (le_iSup_of_le s (le_iSup_of_le h le_rfl)))

lemma diag_bot {e} (he : e ≤ 0) : r.diag e = ⊥ := by
  refine le_bot_iff.mp (r.diag_le fun u hu s h => ?_)
  by_contra hn
  obtain ⟨hy,hz⟩ := r.rect_pos (mt le_bot_iff.mpr hn)
  exact not_lt_of_ge (he.trans (add_nonneg hu (add_nonneg
    (mul_nonneg b.pos.le hy.le) hz.le))) h

lemma band_diag (t e) : (b.band.pre t).Keeps (r.diag e) :=
  keeps_iSup fun _ => keeps_iSup fun _ => keeps_iSup fun _ => keeps_iSup fun _ => r.band_rect ..

lemma diag_left (e) : r.diag e = ⨆ e' : {x // x < e}, r.diag e' := by
  apply le_antisymm
  · refine r.diag_le fun u hu s h => ?_
    obtain ⟨x,k,hx⟩ := exists_between h
    exact le_iSup_of_le ⟨x,hx⟩ (r.rect_diag hu k)
  · exact iSup_le fun x => r.diag_le fun u hu s h => r.rect_diag hu (h.trans x.2)

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Reel
