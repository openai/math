module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Sparks

/-!
# Linear operator from an unlit turn

Read off both the inverse sector condition and the bid at any choice
of spare pin, without changing the operator.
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

/-- Source and collection of response maps. -/
abbrev dial (M : ℕ) := W.B.slot W.E (ZMod M) 0
abbrev stage (M : ℕ) := dial W M →ₗ[W.E.R] Pulse W.B (J M)

variable [Quartic] [Package] [ActorLaws] {M : ℕ}

def Request.inputKey (r : Request W M) : dial W M :=
  ⟨r.color, integer_slot W.E W.excellent.radial.closed r.input⟩

structure Stem (z : ℕ) (p : V) (F : stage W M) : Prop where
  mem (x) : F x ∈ W.B.slot W.E _ 0
  sector (x) (i) : F x - offer W.B W.E i x ∈ (ch0 W z p M i).slot W.E (J M) 0 1
  bid (r : Request W M) (v : Place ℚ) :
    Bid W.E (Shape.sharp W.B) 0 (tack K z v) r.t r.p.price r.p.loss
      (F r.inputKey) (hum W z p)

variable {W} [W.B.Scalar] [SMulCommClass K0 W.E.R W.R]
  [RadAPI] [NeZero M]

omit [Quartic] [Package] [ActorLaws] [W.B.Scalar] [SMulCommClass K0 W.E.R W.R] [NeZero M] in
private theorem listens {g : Turn V} (unlit : Unlit g w (0 : Costs K))
    {x : Pulse W.B (ZMod M)} {y : Pulse W.B (J M)}
    (hy : (stall W (ice W) g (Fiber.full M)).Picks W.E id 0 0 x y) (i : J M) :
    y - offer W.B W.E i x ∈ (ch0 W g.z g.w M i).slot W.E (J M) 0 1 := by
  obtain ⟨t,ht⟩ := hy.exists
  have h := ht i
  rw [Port.row,smul_zero,add_zero] at h
  change _ ∈ ((stall W (ice W) g (Fiber.full M)).booth W.E _ 0 1 1).L ⊔
    (ch2 W g.z g.w M g.x g.y g.u g.v i).slot .. at h
  rw [ice_bot W _ _ _ _ zero_lt_one,bot_sup_eq,unlit.v,ch2_root,unlit.u,ch1_zero] at h
  exact h

theorem Yard.stem (yard : Yard W c μ) {z : ℕ} {p : V} (hz : w.b z = 1)
    (hit : Paint h M p) :
    ∃ F : stage W M, Stem W z p F := by
  obtain ⟨g,rfl,rfl,unlit⟩ :=
    exists_unlit (d := 0) (z := z) (w := w)
      (((Chart.little K).wide_zero w (.inl z)).trans hz) p
  have b := yard.ice_blank unlit hit (Fiber.full M) (dock true)
  obtain ⟨F,hF⟩ := b.choose_map W.excellent.radial.closed b.pew (dial W M).subtype
    (fun x => x.2)
  refine ⟨F,fun x => (hF x).1, ?_, ?_⟩
  · intro x i
    exact listens unlit (hF x).2 i
  · intro r v
    have eq : note W g = hum W g.z g.w := by simp [note,unlit.u,unlit.v]
    have val : (Chart.little K).vol w 0 * r.p.price = r.p.price := by rw [Chart.vol_zero,one_mul]
    rw [← eq,← ice_score,← val]
    exact Rolling.bid (yard.ice_roll unlit hit (Fiber.full M) v) r (hF r.inputKey).2

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
