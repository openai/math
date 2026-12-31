module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Band
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Outpost
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Gazette.Lever
public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Reversal

/-!
# Positive levers

Integrating Armor reversal and backwards-priced moves.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ENNReal Classical
open TP
open Studio Scale
open scoped DC
open Twist
open Local Fabric

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc


open ENV

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {p : ℕ} [Fact p.Prime]

open Armor

variable {x z : ℕ}

theorem off (x z) (e : Seam K) :
    ({seam z x e.flip} : Set (Paint K)) ⊆ {seam x z e} := by rw [Seam.seam_flip]

section Reversal

variable {R : Type} [Ring R]
    {F G : Fabric R (Paint K)} (s : F.Spokes G Unit)
    {e : Seam K} {d d' : Paint K}
    {f : Matrix Unit Unit (F.Op F {seam x z e} d)}
    {g : Matrix Unit Unit (F.Op F {seam z x e.flip} d')}
    {ρ : AbsGal ℚ → Matrix Unit Unit ℤ_[p]}
    {m : ℕ} {D : Finset (Place ℚ)}

theorem reverse (hf : Tinted m ρ f) (hg : Tinted m ρ g)
    (hr : Sound ρ D) (hc : Clips (p^m) F) (hs : Spark F)
    (ne : x ≠ z) (he : Neat e)
    (h : d.2 = 0) (h' : d'.2 = 0) :
    (((s.block s g).whisper hush).cut (off x z e)).comp
      ((s.block s f).whisper hush) = Ghost.id hush G _ := by
  have hh := add_nonneg (hf () ()).nn (hg () ()).nn
  have eqn : ((s.block s g).cut (off x z e)).comp (s.block s f) = (Op.id G _).pay hh := by
    apply s.ext_entry s
    rintro ⟨⟩ ⟨⟩
    rw [s.entry_comp s]
    simp only [s.entry_cut,s.entry_block,s.entry_pay,s.entry_id,ite_eq_left]
    exact hf.reverse hg hr hc hs ne he () ()
  rw [← Ghost.whisper_cut, ← Ghost.whisper_comp, eqn, ←Ghost.whisper_id]
  exact Ghost.whisper_pay _ (.hush hh (by simp [h,h']))

end Reversal


variable {s : Theater K p} {k : ℕ}
    {ρ : AbsGal ℚ →* Matrix Unit Unit ℤ_[p]}
    {t : s.g.Medium MonoT}

abbrev Up (s : Theater K p) (k : ℕ) := Band s (Shader.plus p k)

/-- Positive-band assumptions to sound the lever. -/
structure Drum (b : Up s k) (ρ : AbsGal ℚ →* Matrix Unit Unit ℤ_[p])
    (t : s.g.Medium MonoT) : Prop extends b.Plays ρ where
  tarnish : s.g.Tarnish ρ (s.g.small t)
  sound : Armor.Sound ρ s.D
  clips (m) : Clips (p^m) (s.g.W.F m)
  spark (m) : Spark (s.g.W.F m)


namespace Up

variable (b : Up s k) (x z : ℕ) (r v : ℝ) (P : Outpost K)

/-- Movement for a particular outpost, with budget at x. -/
abbrev move := b.staff.move z x P.e.flip v 0 r 0
  (tack K x (dye s.D (P.bump s.D b.coat.c)))

abbrev lever : s.g.Lever x z where
  seam0 := P.e
  bump := P.bump s.D b.coat.c
  pos := b.hall z v 0
  raise := b.rise z v 0
  leg m := (((b.move x z r v P).op m).cut (off ..)).putR
    (((b.rise x r 0).cut (empty_subset _)).op m)

end Up

namespace Drum
variable {b : Up s k} (h : Drum b ρ t)
include h

theorem price (ne : x ≠ z) {r v} {P : Outpost K} (ok : P.Ready r v) :
    b.coat.Price s.D z x P.e.flip v 0 r 0 (-P.h) (-P.l) P.revB
      (tack K x (dye s.D (P.bump s.D b.coat.c))) := by
  obtain ⟨_,rep⟩ := h.repair z v 0
  exact P.price _ _ ne ok rep.loom (h.chord _ _ _) h.crew.pos.le

theorem sounds (ne : x ≠ z) {r v} (hr : 0 ≤ r) (hv : 0 ≤ v)
    {P : Outpost K} (ok : P.Ready r v) :
    (b.lever x z r v P).Sound t where
  card := P.card
  bump := P.nonneg ..
  pos := h.toPlays.lit ..
  raise := h.toPlays.rise_view z ⟨fun _ => hv,fun _ => le_rfl⟩
  whistle := by
    filter_upwards [h.tarnish x z ne P.e P.card,h.tarnish z x ne.symm P.e.flip P.card.flip]
      with n hf hg
    let m := height p n
    let i := off x z P.e
    have view := h.toPlays.move_view (h.price ne ok) (hg () ()).nn rfl hg
    have hide := (view.cut i).hides (h.toPlays.lit ..) (h.toPlays.lit ..)
    have raise := h.toPlays.rise_view x ⟨fun _ => hr,fun _ => le_refl (0 : ℝ)⟩
    have hz := reverse ((s.g.W.F m).powSpokes Unit) hf hg h.sound (h.clips _) (h.spark _)
      ne ⟨_,_,_,P.sash⟩ rfl rfl
    change (Op.whisper hush ((Op.cut _ i).putR _)).comp _ = _
    rw [hush_putR,raise.cut,hide,Ghost.assoc]
    unfold Gazette.pip Gazette.hatch car
    rw [hz,Ghost.comp_id]

end Drum

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc
