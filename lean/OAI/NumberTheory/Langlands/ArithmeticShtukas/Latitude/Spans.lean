module

public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Fuel
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Latitude.Climate
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Palette
import OAI.NumberTheory.Langlands.LatticeModifications.FuelTheory

/-!
# Stable native velocity near the hub
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Latitude

open LatticeModifications Clearance Supply
open Filter Topology

variable {Leg : Type}

theorem spans_next [Finite Leg] {c : ClockData Leg} {p ord t w}
    (h : c.Spans p ord t w) : ∀ᶠ x in 𝓝 t, c.Spans p ord x w := by
  have stable (i : c.Panel) (z : ℝ) :
      ∀ᶠ x in 𝓝 t, c.reach t w i < z → c.reach x w i < z := by
    by_cases ht : c.reach t w i < z
    · have con : Continuous (fun x => c.reach x w i) :=
        continuous_const.mul (((c.continuous_extraTime _ _).sub
          (c.continuous_extraTime _ _)).rexp)
      filter_upwards [con.continuousAt.eventually (gt_mem_nhds ht)] with x hx _ using hx
    · exact Eventually.of_forall fun _ h => (ht h).elim
  have all (f : Leg → ℝ) :
      ∀ᶠ x in 𝓝 t, ∀ i j, c.reach t w (.inl j) < f i →
        c.reach x w (.inl j) < f i :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => stable _ _
  filter_upwards [all (fun i => w (.inl i)), all (fun i => p * w (.inl i))]
    with x pw ratio
  exact ⟨h.native, h.pairwise.imp (fun {_ _} => pw _ _),
    fun i j => ratio i j (h.ratio i j)⟩

variable {n : ℕ} {P : PanelData} {D : Domain (P.clock n Leg)} {p : ℕ} {ord : List Leg}
variable {t : (P.clock n Leg).Color}

theorem Balmy.spans (b : Balmy D t) (s : D.Strict p ord) (pos : 0 < p) :
    (P.clock n Leg).Spans p ord t ((P.clock n Leg).speed t) :=
  (s _ b.mem).1.spans_speed pos (s _ b.mem).2

theorem Balmy.spans_along [Finite Leg] (b : Balmy D t) (s : D.Strict p ord)
    (pos : 0 < p) {I : Type*} {u : I → (P.clock n Leg).Color} {l}
    (tends : Tendsto u l (𝓝 t)) :
    ∀ᶠ i in l, (P.clock n Leg).Spans p ord (u i) ((P.clock n Leg).speed t) :=
  tends.eventually (spans_next (b.spans s pos))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Latitude
