module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Vocal
import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Radio
import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Flash

/-!
# Obtaining the raw unary solution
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

variable [RadAPI] {M : ℕ} {g : Turn V} {b : ℝ}

private abbrev bc (W : World (Chart.little K) w h) (g : Turn V) (M : ℕ) (v : Place ℚ) (b : ℝ) :=
  stall W (radio W g.x v b) g (Fiber.full M)

private theorem stays (g : Turn V) (hb : 0 ≤ b) (v) (q) (hq : 0 < q) :
    (bc W g M v b).Stays W.E (J M) 0 (wing K g.x v) q := by
  refine Eventually.of_forall fun t => (eventually_ge_atTop t).mono ?_
  intro u le
  dsimp only [bc,Port.row]
  rw [radio_base W hb hq, radio_base W hb hq, zero_add, zero_add]
  change W.B.slot W.E _ _ ⊓ _ ≤ _
  rw [← Budget.slot_inf W.excellent.radial.closed, wing_pull K (mul_nonneg hq.le hb) le]

private theorem bc_base (g : Turn V) (hb : 0 ≤ b) (v t) :
    ((bc W g M v b).row W.E (J M) 0 (wing K g.x v) 1 t).L =
    W.B.slot W.E _ (t • wing K g.x v - b • tack K g.x v) := by
  rw [bc,Port.row,radio_base W hb zero_lt_one,one_mul,zero_add]

private theorem bc_kernel (sg : SingleTurn w g) (hb : 0 ≤ b) (v t) (i) :
    ((bc W g M v b).row W.E (J M) 0 (wing K g.x v) 1 t).K i =
    W.B.slot W.E _ (t • wing K g.x v - b • tack K g.x v) ⊔
      (ch1 W g.z g.w M g.x g.u i).slot W.E (J M) (t • wing K g.x v) 1 := by
  have e : flute W g (Fiber.full M) = ch1 W g.z g.w M g.x g.u := by
    unfold flute Turn.wall
    rw [sg.v,W.scroll.zero]
    rfl
  rw [← bc_base W g hb,← e,Port.row,zero_add]
  rfl

variable {W} [Quartic] [Package] [ActorLaws] [W.B.Scalar]
variable [SMulCommClass K0 W.E.R W.R] [NeZero M]

theorem Yard.vocal (yard : Yard W c μ)
    {x z : ℕ} (hx : w.b x = 1) (hz : w.b z = 1) (ne : x ≠ z)
    {p : V} (hit : Paint h M p) (u : V) (v : Place ℚ) (hb : 1 ≤ b) :
    ∃ G : stage W M, Vocal W z p x u v b G := by
  obtain ⟨g,rfl,rfl,rfl,rfl,sg⟩ := exists_singleTurn hx hz ne u p
  have b₀ : 0 ≤ b := zero_le_one.trans hb
  let wing₀ := wing K g.x v
  have roll : Rolling W (radio W g.x v b) g (Fiber.full M) 0 wing₀ (dock false) b := by
    have sails := mark_sailed W g.x g.u (a := wing₀) (berth v) le_rfl
    have sails' : Sailed W.B wing₀ (W.m g.y g.v) := by
      rw [sg.v,W.scroll.zero]
      exact .zero _
    simpa using yard.opens (radio_halves W b₀) hit (wing_nonneg ..) sails sails'
      (yard.radio_hoist sg hit b₀ (.full M) v (dock false)) (stays W g b₀ v)
  have pew : Pew ((bc W g M v b).row W.E (J M) 0 wing₀ 1)
      (W.B.slot W.E _ (perch K g.x v b)) := by
    refine ⟨roll.ripe _ le_rfl, (eventually_ge_atTop (b-1)).mono ?_⟩
    intro t ht
    rw [bc_base W g b₀,Port.row, zero_add]
    exact perch_seat (screen_slot W.excellent _).toDock hx b₀ ht
  obtain ⟨G,hG⟩ := roll.choose_map W.excellent.radial.closed pew
    (dial W M).subtype (fun l => l.property)

  refine ⟨G,hb,fun l => (hG l).1,?_,?_,?_⟩
  · intro l
    refine Eventually.mono (hG l).2 ?_
    intro t ht i
    dsimp only
    rw [← bc_kernel W sg b₀]
    exact ht i
  · filter_upwards [pew.detect] with t ht
    unfold Booth.Detect at ht
    unfold wing₀ at ht
    simp_rw [bc_kernel W sg b₀,bc_base W g b₀] at ht
    exact ht
  · intro r
    have bid := Rolling.bid roll r (hG r.inputKey).2
    rwa [radio_score W b₀,note,sg.v,map_zero,add_zero] at bid

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
