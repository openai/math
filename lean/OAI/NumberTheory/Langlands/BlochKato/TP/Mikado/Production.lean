module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Mikado.FromConsole
public import OAI.NumberTheory.Langlands.BlochKato.TP.Mikado.Screen
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Festival.Hyp.Ovation
import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Showtime

/-!
# Producing a projection on Screen

Reprise of `../FIN/Festival/Hyp/Ovation` with the extra face (`Screen`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Mikado

open scoped NNReal
open FIN Studio CMP Local Festival.Hyp Lab Tower

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Stabilizers K] [SecondCountableTopology K] [HasContact K]
  {A : Stage K} {p : ℕ} [Fact p.Prime]
  {I : Type} [Fintype I] [DecidableEq I] {F : Festival A p I}
  (h : F.Hyp) (b : Board) (D : ℝ≥0)

local notation "Q" => F.bench b D
local notation "Ω" => L (h.signal.exams F.J) p

open Filter

structure Production (w : VPlace) (t t' : ℝ≥0) (le : t ≤ t') : Prop where
  screen : Nonempty (Screen h b D w t t' le)
  thin : (pi (Q).melt).Thin p
  projects (s : Screen h b D w t t' le) :
    ∃ f : Projection h b D,
      (∀ e, h.reflect e → (Q).raze.L p (f e) = 0) ∧
      s.Prints f

def Season : Prop :=
  ∀ᶠ b in boards, ∀ᶠ D in atTop, ∀ w, w ∈ F.S → w ≠ arch →
    ∀ᶠ t in atTop, ∀ᶠ t' in atTop, ∀ le : t ≤ t',
      Production h b D w t t' le

variable {h b D}

open Bench

private structure Cue (F : Festival A p I) (b : Board) (D : ℝ≥0) : Prop where
  fine : b.Fine
  thin : 16*b.τ < F.h
  pl : (panel p b).Placed b
  pd : F.band.Played b
  tempo : Tempo F b D

section
variable (c : Curtain h b D)
local notation "Θ" => Setlist.audience («Q» := Q) (Trio.pilot (h.trio c.g c.o))

private def setup (info : Report c.g Θ) : Console c.g Ω where
  T := Θ
  P := (h.net c.j b D).wire
  pitch := h.pitch c.j
  μ := h.μ c.g c.j c.o c.i
  info := info

private lemma tune (x : Cue F b D) :
    ∃ info, (setup c info).Tuned F.h h.reflect F.kit.Tate := by
  -- As in FIN Ovation.applause
  obtain ⟨s,active,match',play',-⟩ := h.encore c.g c.o x.fine x.pl x.tempo x.pd
  obtain ⟨works,strong⟩ := FIN.showtime active match' c.reads
  have pitchRight := (h.right c.g c.j x.thin).retune (T' := Θ) h.renameNom
  refine ⟨s.showtime c.i,
    h.complete c.g c.j x.fine x.thin, pitchRight, works, h.air c.g, strong, ?_⟩
  intro t
  funext e
  have w := s.play_period c.i e t
  rw [play'] at w
  exact h.shines_link c.g c.j c.o x.fine x.thin x.pl c.valid c.reads e t _ w
end

private lemma production {w : VPlace} {t t' : ℝ≥0} {le : t ≤ t'}
    (x : Cue F b D) (tour : (Q).Tour (F.pass b))
    (hw : w ∈ F.S) (hne : w ≠ arch) (hot : (Q).Hot w t)
    (trip : LongTrip (Q).toRoute (F.pass b) w t t')
    (s : Screen h b D w t t' le) : Production h b D w t t' le where
  screen := ⟨s⟩
  thin := thin_melt tour
  projects S := by
    obtain ⟨info,k⟩ := tune S.toCurtain x
    obtain ⟨f,cf,qf,a,fml⟩ := console _ S.ready tour ⟨hw,hne.symm⟩ hne hot trip k
    have ff : ∀ e a, S.Tags e a ↔ S.ready.hilT.o a = f e := fml
    exact ⟨f,qf, fun e => (a e).imp fun _ => (ff ..).mpr, ff, cf⟩

lemma season [Fabric.ForestTheorem] (rc : Pixel.ReceiptAPI K) (fr : Fabric.FrostTheorem)
    (plays : F.band.Plays) (j : Office F) : Season h := by
  -- As in FIN Ovation.soundstage
  have thin : ∀ᶠ b in boards, 16*b.τ < F.h := by
    have l := (boards_τ.mono_right nhdsWithin_le_nhds).const_mul 16
    exact l.eventually (gt_mem_nhds (by rw [mul_zero]; exact h.scene.pos))
  unfold BandSet.Plays at plays
  unfold Season
  filter_upwards [Board.nimble p, thin, panel_placed p, plays] with b n th pl pd
  filter_upwards [h.cool n rc fr, tempo F b] with D g t w hw hne
  have tour := g.tour (h.crossing g n.toFine)
  filter_upwards [ready_eventually tour hw hne] with t ht
  filter_upwards [ht] with t' ht' le
  obtain ⟨hot,-,trip,_,ready⟩ := ht'
  obtain ⟨o, -, v⟩ := h.letter g n.toFine
  obtain ⟨i, r⟩ := pd.eye (h.trio g o) v
  exact production ⟨n.toFine,th,pl,pd,‹Tempo F b D›⟩ tour hw hne hot trip
    ⟨⟨g,j,o,v,i,r⟩, ready⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Mikado
