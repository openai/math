module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Spill
import OAI.NumberTheory.Langlands.BlochKato.TP.BellInto

/-!
# Wall-refinement input
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Pad ED Slot Filter
open scoped NNReal

variable {K V : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [AddCommGroup V]
variable [Division] [TorsionData] [Code.Phases]
variable {h : V → ℝ} {w : Widths} {W : World (Chart.little K) w h}
variable {S : Type} [SMul ℝ≥0 S] {c : Catalog S (Pole K)} {μ : Mix S V}

def louder (g : Turn V) (k : ℕ) : Turn V :=
  { g with u := k • g.u, v := k • g.v, w := k • g.w }

/-- Compatible plugs: when the marker points too are related by the
multiple, branch inclusion over reduction implies refinement. -/
def Overtone (W : World (Chart.little K) w h) : Prop :=
  ∀ {r M s N} [NeZero M] [NeZero N] (d : M ∣ N)
    (C : Cue V r M) (F : Cue V s N),
    C.g = louder F.g (N/M) →
    Paint h s F.g.w →
    (∀ i, ∃ j, C.f.point j = F.tip d i) →
    Finer W C F d

theorem overtone_of_refinement
    (step : ∀ g : Turn V, 0 < h g.w → ∀ k : ℕ, 0 < k → ∀ t,
      (((louder g k).wall W.m).shape W.B (k • t)).Dominated ((g.wall W.m).shape W.B t)) :
    Overtone W := by
  intro r M s N _ _ d C F turn hit refs i
  obtain ⟨j,eq⟩ := refs i
  refine ⟨j,eq,fun _ _ => Shape.slot_le (Shape.Dominated.pulse_le ?_ _ _)⟩
  change (((C.g).wall W.m).shape W.B (J.into M (C.f.point j))).Dominated _
  rw [turn,eq,Cue.tip,into_bellPair]
  exact step _ hit.pos _ (Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) d) (NeZero.pos M)) _

variable [RadAPI] {m n : ℕ} [NeZero m] [NeZero n]

abbrev Trestle.Full (T : Trestle W) (g : Turn V) (x : Pulse W.B (ZMod m)) :=
  T.Responds (TurnCue m g) (dvd_refl m) x

theorem Trestle.Firm.louder {T : Trestle W}
    (o : T.Firm) (yard : Yard W c μ) (over : Overtone W)
    (d : m ∣ n) {f g : Turn V} (eq : f = louder g (n/m))
    (pr : T.Primed (TurnCue n g)) {x y y'}
    (hc : T.Full f (drip W d x) y) (hf : T.Full g x y') :
    spill W d y' - y ∈ T.plug m :=
  o.compare yard pr d (over d _ _ eq pr.hit (fun _ => ⟨_,rfl⟩)) hc hf

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
