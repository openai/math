module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Gimbal.Ascent
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Gimbal.Skyline
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Ranks
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Runway
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Arena.Fleet
import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat

/-!
# Cruise clearance

Consume yearly tickets on the skyline.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream

open LatticeModifications PIT Supply Cube Filter
open scoped Ac Topology

variable {I D ι : Type} {M : Machine I} {n : ℕ} {i : I}


variable {C : I → Ac.{0}} [∀ i, Abel (C i)]
namespace Gimbal
variable (p : Gimbal M D C)


/-- Lift zero by zero. -/
@[expose]
def Zeroes (i : I) := ∀ x y : Atom (M.N i) Grade,
  p.takes (0 : Ent (M.R i) (M.bench i).A x y) 0

variable (t : Train M D n)

private abbrev pieces (i) := ∀ j, p.Arrow (direct (t.car i j) (p.mask i))

@[instance_reducible]
private def rise (i) (g : p.pieces t i) :=
  Arena.fleet (fun j => p.assay _ (fun v => (t.tag v).yaw) (g j))

private theorem rise_takes (z : p.Zeroes i) (g : p.pieces t i) (h : ∀ j, p.Flies _ (g j))
    (v w) (d : Edge v w) :
    p.Takes (t.board.map d.le i (p.mask i)) ((p.rise t i g).edge v w d) := by
  intro j k
  dsimp only [rise,Arena.fleet,Train.board]
  by_cases e : j = k
  · subst k
    erw [Mat.rows_same, bipro.entry_map]
    exact h j ..
  rw [Mat.rows_ne _ _ e, bipro.entry_map_ne]
  exact z ..
  exact Ne.symm e


variable [∀ i, Measured (C i)] [Serre.Available.{0}]

omit [Serre.Available] in
private theorem flight {Y : I → Type} [∀ i, Nonempty (Y i)] {P : ∀ i, Y i → Prop}
    {u : Filter I} (h : ∀ᶠ i in u, ∃ y, P i y) :
    ∃ g : ∀ i, Y i, ∀ᶠ i in u, P i (g i) := by
  classical
  choose! g w using (fun i (s : ∃ y, P i y) => s)
  exact ⟨g,h.mono w⟩

variable {p t}
variable {e : Edict M D ι} {l : Passage M D}
  {m : Bulk e.st.U C} {r : Reader M D}

theorem Skyline.rank
    (s : p.Skyline e l m r)
    (ready : ∀ᶠ i in e.st.U.f, p.Ready i)
    (zero : ∀ᶠ i in e.st.U.f, p.Zeroes i)
    {k} (h : Called e l t.board k)
    (paid : Paid (p.dose m.factor) e.st.U t k) :
    fullRank r t.board k := by
  classical
  obtain ⟨price,tickets,tiny⟩ := paid
  have hopes : ∀ᶠ i in e.st.U.f, ∃ g : p.pieces t i,
      (∀ j, p.Flies _ (g j)) ∧
      m.factor i * (p.rise t i g).cost (len _) k ≤ ∑ j, price i j := by
    filter_upwards [tickets, ready] with i tick rise
    have quotes := fun j => quote_ticket rise (tick j)
    simp only [route_zero] at quotes
    unfold Quote at quotes
    choose g fly cost using quotes
    refine ⟨g,fly,?_⟩
    refine (mul_le_mul_of_nonneg_left (Arena.fleet_cost ..) (m.nonneg _)).trans ?_
    rw [Finset.mul_sum]
    exact (Finset.sum_congr rfl fun j _ => cost j).le
  let : ∀ i, Nonempty (p.pieces t i) :=
    fun _ => ⟨fun _ _ _ _ => 0⟩
  obtain ⟨g,hg⟩ := flight hopes
  let d : Landing m r t.board k s.F (fun i => p.rise t i (g i)) := {
    clip v pv := s.pic _ (h.live v pv.1 pv.2)
    hi _ _ := s.high _ _
    lo _ _ := s.low _ _
    square v w pv pw a := by
      have on : level v = k ∨ level w = k := by
        have := a.level
        have := pv.1
        have := pw.2
        omega
      obtain ⟨pass,ok⟩ := h.pass a on
      refine s.actuator _ _ _ _ _ pass ok _ ?_
      filter_upwards [zero, hg] with i z hz
      exact rise_takes p t z _ hz.1 v w a
  }
  refine d.land s.exactF s.length
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tiny ?_
      (hg.mono fun _ h => h.2))
  exact Eventually.of_forall fun i => mul_nonneg (m.nonneg i) (Arena.cost_nonneg ..)

end Gimbal
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream
