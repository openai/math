module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.RedStem
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Vocal
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Radio
import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Flash

/-!
# Comparison at a unary pin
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

variable (W)
variable {m n : ℕ}

def chirp (x : ℕ) (v : Place ℚ) (b : ℝ) : Trestle W :=
  ⟨radio W x v b, 0, wing K x v, perch K x v b, fun _ => ⊥⟩

variable [RadAPI] {x : ℕ} {v : Place ℚ} {b : ℝ}

omit [Code.Phases] [RadAPI] in
private theorem chirp_wide (t) :
    (chirp W x v b).wide t = t • wing K x v := zero_add _

omit [Code.Phases] in
private theorem chirp_core (hb : 0 ≤ b) (m D) :
    (chirp W x v b).core m D = W.B.slot W.E _ (D - b • tack K x v) := by
  change (horn W x v b).slot .. ⊔ (Shape.sharp W.B).slot .. = _
  rw [frozen_slot W _ _ zero_lt_one, sup_bot_eq, horn_slot W hb zero_le_one, one_mul]

omit [Code.Phases] in
private theorem chirp_firm (hx : w.b x = 1) (hb : 0 ≤ b) :
    (chirp W x v b).Firm where
  halves := radio_halves W hb
  nn := wing_nonneg ..
  split m _ := by
    filter_upwards [eventually_ge_atTop (b-1)] with t ht
    rw [chirp_core W hb, chirp_wide]
    have p := perch_seat (v := v) (screen_slot W.excellent (J m)).toDock hx hb ht
    exact ⟨p.1, le_bot_iff.mp p.2⟩

open Cap hiding Cost
variable {W} [Quartic] [Package] [ActorLaws]

theorem Vocal.full {g : Turn V} (y : g.v = 0)
    {F : stage W m} (f : Vocal W g.z g.w g.x g.u v b F) (l : dial W m) :
    (chirp W g.x v b).Full g l.val (F l) := by
  refine ⟨f.mem l, ?_⟩
  have hb := zero_le_one.trans f.pin
  filter_upwards [f.sector l] with t ht i
  rw [Trestle.row_k, Cue.tip_self, chirp_core W hb, chirp_wide]
  have eq : flute W (TurnCue m g).g (TurnCue m g).f = ch1 W g.z g.w m g.x g.u := by
    change ch2 W g.z g.w m g.x g.y g.u g.v = _
    rw [y,ch2_root]
  rw [eq]
  exact ht i

theorem Yard.red_vocal [NeZero m] [NeZero n] (yard : Yard W c μ) (over : Overtone W)
    (d : m ∣ n) {z : ℕ} (hx : w.b x = 1) (hz : w.b z = 1) (ne : x ≠ z)
    {p u : V} (hit : Paint h n p)
    {F : stage W m} (hc : Vocal W z ((n/m) • p) x ((n/m) • u) v b F)
    {G : stage W n} (hf : Vocal W z p x u v b G) (l : dial W n) :
    spill W d (G l) = F (dripDial W d l) := by
  obtain ⟨g,rfl,rfl,rfl,rfl,sg⟩ := exists_singleTurn hx hz ne u p
  have hb := zero_le_one.trans hf.pin
  apply sub_eq_zero.mp
  exact (chirp_firm W (v := v) hx hb).louder yard over d (g := g) rfl
    ⟨hit, _, _, yard.radio_hoist sg hit hb _ _ (dock true)⟩
    (Vocal.full (g := louder g (n/m))
      (by simp [louder, sg.v]) hc (dripDial W d l))
    (hf.full sg.v l)

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
