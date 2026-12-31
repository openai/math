module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.SailFare
public import OAI.NumberTheory.Langlands.BlochKato.World.Exchange
import OAI.NumberTheory.Langlands.BTMetric

/-!
# Paired shelves: realizing catalysts by fares
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace World.Booth

open scoped Pointwise
open Descent Section Fam

open ArithmeticIntersections Packet Mark Section

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} {W : World C k B E r s} [HaveMarker]
  {T : Surface (C.G k)}

local notation "G" => C.G k
local notation "A" => W.stage.slots
local notation "J" => Chart G Early

open _root_.Filter _root_.Topology

variable [LMS.CompletionTheory.{0}]

variable [BasicAPI]

variable {b : W.Booth T} {i : Bool}
  {x : Shelf b.F i} {z : W.Basket T}
  [b.F.Sound] [AxisAPI] [OrdinaryAPI] [Scope.RoomAPI]

private theorem centered (p : T.Bad) (f : b.Fare i p) {u} (c : ℝ)
    (e : (b.F.farScope i p).pt f.model = shift u c) :
    f.cup.note = shift u (-rk u) := by
  have n : BT.mass (b.F.farScope i p).Room = 1 :=
    (b.F.valid_axisScope (T.far_nonneg i p) b.F.free (T.deg_far_pos i p)).fm.mass
  have d : rk u + c = -f.cup.debt := by
    simpa [show f.cup.model = f.model from rfl, e, rk_shift, n] using f.cup.rk_model
  rw [Cup.note_shift, show f.cup.model = f.model from rfl, e, shift_shift]
  congr 1
  linarith
theorem Paired.approx (h : b.Paired i x z) :
    ∃ (f : ℕ → ∀ p, b.Fare i p) (t : ℕ → T.Bad → ℝ),
      Tendsto (fun n => fun p => (f n p).cup.note) atTop (𝓝 x) ∧
      Tendsto (fun n => fun p => shift (f n p).z (t n p)) atTop (𝓝 z) := by
  have atP (p : T.Bad) : ∃ (f : ℕ → b.Fare i p) (t : ℕ → ℝ),
      Tendsto (fun n => (f n).cup.note) atTop (𝓝 (x p)) ∧
      Tendsto (fun n => shift (f n).z (t n)) atTop (𝓝 (z p)) := by
    obtain ⟨u,k,l⟩ := mem_closure_iff_seq_limit.mp (h.grove p)
    have r (n) : ∃ (f : b.Fare i p) (t : ℝ),
        f.cup.note = shift (u n).1 (-rk (u n).1) ∧ shift f.z t = (u n).2 := by
      obtain ⟨t,M,⟨s,d,v,y,f,e⟩,g⟩ := Filter.Eventually.exists (k n)
      refine ⟨⟨s,d,M,v,y,f,_,e⟩,-(logPrime p.val*t),centered p _ _ g,?_⟩
      simp
    choose f t e g using r
    refine ⟨f,t,?_,?_⟩
    · have c : Continuous (fun x : b.Room i p × W.Visit p.val =>
          shift x.1 (-rk x.1)) :=
        BTMetric.continuous_shift.comp (continuous_fst.prodMk
          (BTMetric.continuous_rk.comp continuous_fst).neg)
      simp only [e]
      simpa [h.zero, Function.comp_def] using (c.tendsto _).comp l
    · simp only [g]
      exact (continuous_snd.tendsto _).comp l
  choose f t e g using atP
  exact ⟨fun n p => f p n, fun n p => t p n,
    tendsto_pi_nhds.mpr e, tendsto_pi_nhds.mpr g⟩

end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
