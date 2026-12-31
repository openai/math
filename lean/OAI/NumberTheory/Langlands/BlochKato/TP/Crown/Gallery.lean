module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Vial
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Board
import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Price

/-!
# Exhibiting tests

Across a cofinal collection (parametrized by FIN boards and auxiliary
witnesses such as probe places), exhibits a family of tests with
comparisons.

At saturation we're rewarded with a **treaty** on display: exact
rank recovery and splitting, as discussed there.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Crown

open FIN Filter
open scoped NNReal

abbrev Depth := ℝ≥0 × ℝ≥0 × ℝ≥0

/-- Increasing depths: iterated eventuality. `D` is the cold depth
(important for the raw test), while the remaining parameters
`t ≤ t'` shape the refined test. -/
def depths : Filter Depth := atTop.curry (atTop.curry atTop)

instance : depths.NeBot := by
  refine ⟨fun h ↦ ?_⟩
  have a : ∀ᶠ i in depths, False := by simp [h]
  change ∀ᶠ _ : ℝ≥0 in atTop, ∀ᶠ _ : ℝ≥0 in atTop, ∀ᶠ _ : ℝ≥0 in atTop, False at a
  simp only [eventually_const] at a

lemma deeper : Tendsto Prod.fst depths atTop := by
  intro s hs
  change ∀ᶠ d in atTop, ∀ᶠ _ in (atTop.curry atTop : Filter (ℝ≥0 × ℝ≥0)), d ∈ s
  exact (eventually_mem_set.mpr hs).mono fun _ hd ↦ .of_forall fun _ ↦ hd

def Vial.Lit {E : Point} (v : Vial E) (F : Submodule E.R v.full)
    (exam : Ob E.R) (r : ℕ) (z : ℝ) : Prop :=
  v.raw ≤ F ∧
    (E.length (v.fill F).H ≤ ENNReal.ofReal z ∧ r ≤ E.length (v.fill F).hem) ∧
    ∃ (P : Submodule E.R exam) (f : P →ₗ[E.R] (v.fill F).H), Function.Surjective f

structure Gallery (E : Point) where
  Pin : Type
  first : Pin
  exam : Ob E.R
  vial : Board → ℝ≥0 → Vial E
  test : ∀ b : Board, Pin → ∀ i : Depth, Submodule E.R (vial b i.1).full

namespace Gallery

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]
  (G : Gallery E)

abbrev display (b : Board) (p : G.Pin) (i : Depth) : Scroll E :=
  (G.vial b i.1).fill (G.test b p i)

/-- What we play for. -/
structure Prize (acute : Prop) (g : Gaze E X) (Δ : Type) (r : ℕ) (z : ℝ) (w : ℕ) : Prop where
  mass : g.mass = w
  rate : 2 * (z - r) = w
  shows : ∀ᶠ b in boards, ∀ p, Throughout acute depths (fun l ↦
    Treaty g Δ l (G.display b p) w r ∧ Honor G.exam l (G.display b p) w r)

/-- FIN caps, reflection and thermalization. -/
structure Value (r : ℕ) (z : ℝ) : Prop where
  nonneg : 0 ≤ z
  grade : E.length G.exam = ENNReal.ofReal z
  good : ∀ᶠ b in boards, ∀ p, ∀ᶠ i in depths,
    (G.vial b i.1).Lit (G.test b p i) G.exam r z

/-- Arch projection. -/
def Sends (acute : Prop) (g : Gaze E X) (Δ : Type) : Prop :=
  ∀ᶠ b in boards, Dispatch g Δ acute atTop (G.vial b)

structure Offer (acute : Prop) (g : Gaze E X) (Δ : Type) (r : ℕ) (z : ℝ) : Prop
    extends G.Value r z where
  sends : G.Sends acute g Δ

variable {G} {acute : Prop} {g : Gaze E X} {Δ : Type} {r w : ℕ} {z : ℝ}
  (o : G.Offer acute g Δ r z)

include o

namespace Offer

theorem value :
    ∀ᶠ b in boards, ∀ p, Throughout acute depths (fun l ↦
      Charter g Δ l (G.display b p) r z ∧ Diplomatic G.exam l (G.display b p)) := by
  filter_upwards [o.good, o.sends] with b hb disp
  intro p
  have ok := hb p
  obtain ⟨q, sends, sharp⟩ := disp.unload deeper (G.test b p) (ok.mono fun _ ↦ And.left)
  constructor
  · exact ⟨⟨ok.mono fun _ h ↦ h.2.1, q, sends⟩, ok.mono fun _ h ↦ h.2.2⟩
  · intro a
    filter_upwards [ok, sharp a] with i hi qi
    exact ⟨⟨eventually_pure.mpr hi.2.1, q, qi⟩, eventually_pure.mpr hi.2.2⟩

variable [Fintype Δ] [Nonempty Δ]

theorem earns (h : w ≤ g.mass) : (w : ℝ) ≤ 2 * (z - r) := by
  obtain ⟨b, board⟩ := o.value.exists
  exact ((board G.first).1.1.price o.nonneg).earns h

theorem prize (h : w ≤ g.mass) (cap : 2 * (z - r) ≤ w) :
    G.Prize acute g Δ r z w := by
  obtain ⟨b, board⟩ := o.value.exists
  obtain ⟨t, rate⟩ := (board G.first).1.1.saturated o.nonneg h cap
  refine ⟨t.rank, rate, ?_⟩
  filter_upwards [o.value] with b hb
  intro p
  refine (hb p).climb fun l _ mem ↦
    ⟨(mem.1.saturated o.nonneg h cap).1, mem.2, o.grade.trans ?_⟩
  rw [show z = w / 2 + r by linarith, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast]

end Offer
end Gallery
end OAI.NumberTheory.Langlands.BlochKato.TP.Crown
