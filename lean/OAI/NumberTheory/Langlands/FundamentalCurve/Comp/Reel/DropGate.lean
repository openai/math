module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Reel.Weight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Drop gates

Refine a target stamp (y,z) to pieces in a low weight shutter
intersected with a band tail (a beam), and also in a horizontal tail.
Increasing the horizontal tail on a beam forces a vertical depth drop.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open Shutter
variable {C : Ac} [Abel C] {X : C}
variable {σ : Type*} {b : BaseGeo X}
namespace Reel

variable [Measured C] [LengthComplete C] (r : Reel b σ)

/-- Left continuity + tiny vertical filling on age prefixes. -/
structure Spreads : Prop where
  left (p y) : r.v.pkt p y ≤ ⨆ t : {t // t < y}, r.v.pkt p t
  fill (δ : ℝ) : 0 < δ → ∀ u, b.age u ≤ ⨆ p, r.v.pkt p δ ⊓ b.age u

/-- Beam cut. -/
structure Threshold (b : BaseGeo X) (z : ℝ) where
  x : ℝ
  lo : ℝ
  range : x ∈ Set.Icc b.freq.lo b.freq.hi
  le : lo ≤ z

variable (s : Stamp σ) (g : Threshold b s.z)

def beam :=
  (wall_band (r.weight_wall s.p (g.x * s.y + g.lo)) g.x).compl_right.both

lemma beam_wall : (r.wall s.p).allows (r.beam s g) := by
  unfold beam
  intro U k
  exact Compat.both_keeps _ (r.weight_wall _ _ U k) (k.2.2 _).compl

lemma beam_diag (h : r.Homogeneous) (e) : (r.beam s g).Keeps (r.diag e) := by
  unfold beam
  exact Compat.both_keeps _ (h ..) (r.band_diag ..).compl

lemma beam_drop {d z B} (hb : g.x ≤ B) (hd : d ≤ s.y) (hz : B * (s.y - d) ≤ z - g.lo) :
    (r.beam s g).lit ⊓ (r.h.pre s.p z).dim ≤ r.v.pkt s.p d := by
  have k := mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hd)
  apply r.low_vertical _ (b.positive.le.trans g.range.1)
  linarith

lemma beam_horizontal {B} (hb : g.x ≤ B) (hy : 0 ≤ s.y) :
    (r.beam s g).lit ≤ r.h.pkt s.p (s.cost B) :=
  inf_le_left.trans <| (r.weight_h _ _).trans <|
    r.h.mono _ (add_le_add (mul_le_mul_of_nonneg_right hb hy) g.le)

def gate : r.panel.Ticket :=
  ⟨(wall_hor (r.beam_wall s g) g.lo).compl_right.both, fun _ k =>
    Compat.both_keeps _ (wall_panel (r.beam_wall s g) _ k) (k.2.1 ..).compl⟩

lemma gate_lit : (r.gate s g).1.lit = (r.beam s g).lit ⊓ (r.h.pre s.p g.lo).dim := rfl

variable {r}

lemma Spreads.shrink (h : r.Spreads) {u W}
    (k : ∀ t : ℝ, 0 ≤ t → t < s.y → r.rect u {s with y := t} ≤ W) :
    r.rect u s ≤ W := by
  let f (t : {t // t < s.y}) := r.v.pre s.p t
  have hf : Cohere f := fun _ _ => (r.v.line _).compat ..
  let U := r.h.pkt s.p s.z ⊓ b.age u
  have ku t : (f t).Keeps U := (r.cross ..).1.inf (r.v.keeps ..)
  rw [rect_eq,inf_assoc,inf_comm]
  refine (inf_le_inf (le_refl U) (h.left s.p s.y)).trans ?_
  change U ⊓ (⨆ t, (f t).lit) ≤ W
  rw [inf_iSup_lit hf ku]
  refine iSup_le fun t => ?_
  change (_ ⊓ _ : Sb X) ⊓ r.v.pkt s.p t ≤ W
  rcases le_total t.val 0 with ht|ht
  · simp [r.v.pkt_bot _ ht]
  rw [inf_comm,← inf_assoc]
  exact k t ht t.2

lemma Spreads.gates (h : r.Spreads) {u W}
    (k : ∀ g, (r.gate s g).1.lit ⊓ b.age u ≤ W) :
    r.rect u s ≤ W := by
  apply h.shrink s
  intro t ht hy
  let A := r.rect u {s with y := t}
  let e := b.freq.lo * (s.y - t) / (t+1)
  have he : 0 < e :=
    div_pos (mul_pos b.positive (sub_pos.mpr hy)) (by positivity)
  apply b.band.narrow he (r.band_rect · u _)
  intro i hi wi
  have keeps x : (r.h.pre s.p x).Keeps A :=
    ((r.cross ..).symm.1.inf ((r.h.line _).compat ..).1).inf (r.h.keeps ..)
  apply (r.h.line s.p).narrow he (fun x =>
    ((b.band.bin_compat (fun _ => (r.h.band ..).symm) i).symm.1).inf (keeps x))
  intro j _ wj
  rintro a ⟨⟨az,atail⟩,⟨ab,alo⟩,⟨av,ah⟩,au⟩
  by_cases jl : j.lo ≤ s.z
  swap
  · have : a ∈ (r.h.pre s.p j.lo).lit ⊓ (r.h.pre s.p j.lo).dim :=
      ⟨r.h.mono _ (le_of_not_ge jl) ah,atail⟩
    rw [lit_inf_dim,Sb.mem_bot] at this
    exact this ▸ W.zero_mem
  specialize k ⟨i.lo,j.lo,⟨hi.1,i.ok.trans hi.2⟩,jl⟩
  have test : i.hi * t + j.hi < i.lo * s.y + j.lo := by
    have ee : e * (t+1) = b.freq.lo * (s.y - t) := div_mul_cancel₀ _ (by positivity)
    have k1 := mul_le_mul_of_nonneg_right wi.le ht
    have k2 := mul_le_mul_of_nonneg_right hi.1 (sub_nonneg.mpr hy.le)
    unfold Strip.width at k1 wj
    linarith only [ee,k1,k2,wj]
  exact k ⟨⟨⟨r.head_weight s.p ht test ⟨⟨av,az⟩,ab⟩,alo⟩,atail⟩,au⟩

variable (r)
structure Seed (σ : Type*) (z : ℝ) where
  p : σ
  t : ℝ
  le : z ≤ t

def Seed.stamp {z} (j : Seed σ z) (δ : ℝ) : Stamp σ :=
  ⟨j.p,δ,j.t+δ⟩

def seed {z} (δ : ℝ) (j : Seed σ z) : r.panel.Ticket :=
  let a := (r.cross j.p δ j.p (j.t+δ)).both
  have k : a.Compat (r.h.pre j.p j.t) :=
    (r.cross ..).both_compat (r.cross ..) ((r.h.line _).compat ..)
  ⟨k.compl_right.both, fun _ h => k.compl_right.both_keeps
    ((r.stamp (j.stamp δ)).2 _ h) (h.2.1 ..).compl⟩

omit [Measured C] [LengthComplete C] in
lemma seed_lit {z} (δ) (j : Seed σ z) :
    (r.seed δ j).1.lit =
      (r.stamp (j.stamp δ)).1.lit ⊓ (r.h.pre j.p j.t).dim := rfl

variable {r}

lemma Spreads.seeds (h : r.Spreads) (p : σ) {z u δ} (hδ : 0 < δ) {W}
    (k : ∀ j : Seed σ z, (r.seed δ j).1.lit ⊓ b.age u ≤ W) :
    (r.h.pre p z).dim ⊓ b.age u ≤ W := by
  let a := (r.h.pre p z)ᶜ
  refine (a.inf_cast _).trans ((a.cast_mono (h.fill _ hδ u)).trans ?_)
  rw [cast_iSup]
  refine iSup_le fun q => ?_
  rw [((r.cross q δ p z).symm.1.inf (r.h.keeps _ _ u)).compl.cast_eq]
  rw [lit_compl,r.h.tail p q]
  apply (r.h.line q).narrow hδ (fun x =>
    ((r.h.line _).compat ..).2.inf ((r.cross ..).symm.1.inf (r.h.keeps ..)))
  intro i _ hi
  rcases le_total z i.lo with hz|hz
  · rintro _ ⟨⟨hi',lo⟩,_,hv,hu⟩
    have top : i.hi ≤ i.lo+δ := by unfold Strip.width at hi; linarith
    exact k ⟨q,_,hz⟩ ⟨⟨⟨hv,r.h.mono _ top hi'⟩,lo⟩,hu⟩
  · rintro _ ⟨⟨hi',_⟩,lo,hv,hu⟩
    have top : i.hi ≤ z+δ := by unfold Strip.width at hi; linarith
    exact k ⟨q,_,le_rfl⟩ ⟨⟨⟨hv,r.h.mono _ top hi'⟩,lo⟩,hu⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Reel
