module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Track.Track
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.HeardAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Widths

/-!
# Ordinary runway conditions from track hypotheses
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo

open Studio Scale _root_.Filter

variable [Burst]

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable {J : Type} {I : ℕ → Type} (A : Aura K) (r : Radar K J)

structure Range (x y p : ℕ) (e : Seam K) (b v : Paint K) : Prop where
  ne : x ≠ y
  read : r.Reads p e (r.comb p e)
  pay : b.1 + Finsupp.single x (Pole.pin K (sticker r.S p)) ≤ v.1
  rect : v.2 = 0
  high : (A.P.bar A.b).High v
  hx : r.span p e < (A.P.bed A.b).w v x
  hy : r.span p e < (A.P.bed A.b).w v y

variable {A r}

lemma Track.OK.range {T : Track K I} (ok : T.OK r A) (hear : Heard r T.toDial) :
    ∀ᶠ n in uf.f, ∀ k, Range A r T.x T.y (T.p n) (T.e n k) (T.br n k) (T.vr n k) := by
  obtain ⟨_, span, hx, hy⟩ := ok.room
  have fee := (((ok.draw.pow cost).stamp (K := K) r.S).mark T.x)
  have tab := ok.vTab.draw
  filter_upwards [hear.reads,
    ((ok.bTab.draw.add fee).le tab).mp ok.bPay,
    (tab.snd.eq draw_zero).mp ok.vTab.rect,
    (tab.high _ _).mp ok.vTab.high,
    ((span.add HB.draw_one).le (tab.w _ _ _)).mp hx,
    ((span.add HB.draw_one).le (tab.w _ _ _)).mp hy] with n rd pay rect high x y k
  exact ⟨ok.ne, rd k, (pay k).1, rect k, high k,
    (lt_add_one _).trans_le (x k), (lt_add_one _).trans_le (y k)⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo
