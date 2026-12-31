module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Spotlight
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Coupon
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.BladeAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Showtime
import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Marquee
import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Faceplate

/-! Assembly of criteria. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN
open Studio CMP Local ENV BKF

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Stabilizers K] [SecondCountableTopology K] [HasContact K]
  {A : Stage K} {p : ℕ} [Fact p.Prime]
  {I : Type} [Fintype I] [DecidableEq I]
  {F : Festival A p I}

open scoped NNReal
namespace Festival.Hyp
variable (h : F.Hyp)
  {b : Board} {D : ℝ≥0} (g : (F.bench b D).Cool (F.pass b))

local notation "Q" => F.bench b D

open Lab Bench

include g in
lemma applause (n : b.Fine) (thin : 16*b.τ < F.h)
    (pl : (panel p b).Placed b) (played : F.band.Played b)
    (t : Tempo F b D) (j : Office F) :
    (Q).Sounding ((h.signal.exams F.J).L p) h.reflect F.kit.Tate := by
  obtain ⟨o, _, v⟩ := h.letter g n
  obtain ⟨a, r⟩ := played.eye (h.trio g o) v
  obtain ⟨s, active, match', play', _⟩ := h.encore g o n pl t played
  obtain ⟨works, strong⟩ := FIN.showtime active match' r
  refine ⟨_, g, h.crossing g n,
    ⟨Setlist.audience («Q» := (Q)) (h.trio g o).pilot, (h.net j b D).wire,
    h.pitch j, h.μ g j o a, s.showtime a⟩, F.h, ?_⟩
  have right' := (h.right g j thin).retune
    (T' := Setlist.audience («Q» := (Q)) (h.trio g o).pilot) h.renameNom
  refine ⟨h.complete g j n thin, right', works, h.air g, strong, ?_⟩
  intro t
  dsimp only [Console.beta]
  funext e
  have w := s.play_period a e t
  rw [play'] at w
  have k := h.shines_link g j o n thin pl v r e t _ w
  exact k

open Filter
variable [Fabric.ForestTheorem]

include h
lemma soundstage (rc : Pixel.ReceiptAPI K) (fr : Fabric.FrostTheorem)
    (plays : F.band.Plays) (j : Office F) :
    ∀ᶠ b in boards, ∀ᶠ D in atTop,
      (F.bench b D).Sounding ((h.signal.exams F.J).L p) h.reflect F.kit.Tate := by
  have thin : ∀ᶠ b in boards, 16*b.τ < F.h := by
    have l := (boards_τ.mono_right nhdsWithin_le_nhds).const_mul 16
    exact l.eventually (gt_mem_nhds (by rw [mul_zero]; exact h.scene.pos))
  unfold BandSet.Plays at plays
  filter_upwards [Board.nimble p, thin, panel_placed p, plays] with b n th pl pd
  filter_upwards [h.cool n rc fr, tempo F b] with D g t
  exact h.applause g n.toFine th pl pd t j

theorem ovation [BladeAPI] (rc : Pixel.ReceiptAPI K) (fr : Fabric.FrostTheorem)
    (plays : F.band.Plays) (j : Office F) : F.Conclusions := by
  have both := criteria F.tier F.J h.checked h.scene F.v h.ink ⟨arch,h.infinity⟩ F.kit.Tate
    (h.soundstage rc fr plays j)
  exact ⟨both.1,both.2⟩

end Festival.Hyp

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
