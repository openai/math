module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.YardHoist
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Bid
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Offer
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Voices
import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Consequence

/-!
# Tray estimates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Pad ED Slot Filter
open scoped NNReal
open Cap hiding Cost

variable {K V : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [AddCommGroup V]
variable [Division] [TorsionData] [Code.Phases]
variable {h : V → ℝ} {w : Widths}
variable (W : World (Chart.little K) w h)
variable {S : Type} [SMul ℝ≥0 S] {c : Catalog S (Pole K)} {μ : Mix S V}

variable [Quartic] [Package] [ActorLaws]

def note (g : Turn V) :=
  hum W g.x g.u + hum W g.y g.v + hum W g.z g.w

abbrev Rolling (P : Prism W.B) (g : Turn V) {m M : ℕ} (f : Fiber m M)
    (d a : Costs K) (v : Place ℚ) (val : ℝ) : Prop :=
  (stall W P g f).Opened W.E f.point m (wallLoc (g.wall W.m)) d a
    (tack K g.z v) val

variable {W} [W.B.Scalar] {m M : ℕ} [NeZero M] {P : Prism W.B} {g : Turn V} {f : Fiber m M}
  {d a : Costs K} {v : Place ℚ} {vol : ℝ → ℝ}

theorem Yard.opens [RadAPI] [NeZero m] (yard : Yard W c μ)
    (hp : Halves W P) (hit : Paint h m g.w) (ha : 0 ≤ a)
    (sx : Sailed W.B a (W.m g.x g.u)) (sy : Sailed W.B a (W.m g.y g.v))
    (ho : Hoist W P g f d a v vol)
    (stay : ∀ q, 0 < q → (stall W P g f).Stays W.E (J M) d a q) :
    Rolling W P g f d a v (vol 1) := by

  have sc := hp.left.triangle W.excellent.radial hp.right
  have pos := ho.nonneg zero_lt_one
  have L := tack_nonneg K g.z v
  have sg := yard.stall_sound (f := f) hp hit
  refine ⟨⟨sg,ha,L,pos, ?_, fun p t _ => ho.reel.pier ho.doubles sg sc p t⟩, ?_⟩
  · intro q hq
    have gt := zero_lt_one.trans_le hq
    exact yard.ripe hp hit ha ho gt (stay _ gt)
  · obtain ⟨_,tz⟩ := spare_ticket W g.z g.w v hit.mpos hit.norm
    obtain ⟨t,ht,all⟩ := floating L ha (yard.column g hit.pos) hit.mpos sx sy tz
    exact ⟨t,ht,fun _ => all _⟩

/-- A paid input at modulus M. -/
structure Request (W : World (Chart.little K) w h) (M : ℕ) where
  p : Fare
  t : Label W.B.Trunc ℤ
  mod : p.m = M
  input : Label.Meas (W.B.ear 0) t
  tiny : ∀ s, |(t s : ℝ)| ≤ p.T

def Request.color (r : Request W M) : Pulse W.B (ZMod M) :=
  Color.intOf _ _ r.t

variable [SMulCommClass K0 W.E.R W.R]

theorem Rolling.bid {val : ℝ}
    (roll : Rolling W P g (Fiber.full M) 0 a v val)
    (r : Request W M) {x : Pulse W.B (J M)}
    (hx : (stall W P g (Fiber.full M)).Picks W.E id 0 a r.color x) :
    Bid W.E P.score a (tack K g.z v) r.t (val*r.p.price) r.p.loss x (note W g) := by
  refine ⟨sq_nonneg _, (roll.deal W.excellent.radial.closed r.p r.mod r.tiny r.input hx).imp
    (fun n hn => ?_)⟩
  have note_eq : map W.B.truncateAlg (wallLoc (g.wall W.m)) = note W g := by
    rw [wallLoc,map_add,map_add]
    rfl
  unfold Port.Bargain at hn
  rw [map_zap,note_eq,note,map_add,map_add (Cap.map _),hum_fixed,hum_fixed,hum_fixed] at hn
  exact hn

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
