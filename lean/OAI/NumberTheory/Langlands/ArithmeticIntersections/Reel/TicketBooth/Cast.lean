module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.RampAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.TicketBooth
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Relative.Schedule
public import OAI.NumberTheory.Langlands.Jensen.Stile
import OAI.NumberTheory.Langlands.JointJensenOnCurves
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.SnapshotClosure

/-!
# Relative adapter in the scalar sample

In the Delivery context (or any ticket booth containing the ramps),
make a good relative stage on the schedule and take the ramp track in
that sample. Apply the Relative Track rules there, using physical and
literal Jensen in the very same theaters.

The closure ingredients for stage goodness from this ticket are
`snapshotAPI` and `rich`.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

namespace TicketBooth

open CategoryTheory.Langlands

open Arith Relative BLine Set

variable [LMS.RevalueAPI.{0}] {B : Base} {p : Nat.Primes}
  [(B.prime p).Central] [SlopeTensor B.R] [IsAlgClosed (Ground p)]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] [Subsingleton (Eval C)] [LMS.CompletionTheory.{0}]
  {m : Marking B}
  {F : STFun (B.prime p).Tors C} {h : F.LocalTensor}
  {e : (B.prime p).Eval} {k : ∀ X, len C (F X) = e.length X}
  {d : Shelf p (BF C)}
  (b : TicketBooth m h e k d)
  {a : Beta.Params p} {D : Beta.Chamber a} (P : Schedule D)

/-- Enlarged roster for the whole line. Closed under local marking.
In particular allows thermal inputs, see ThermalDelivery. -/
@[expose] def Playlist (_b : TicketBooth m h e k d)
    (g : Region p → Rack.Gens (FB.system C) (Ground p)) : Prop :=
  Jensen.Stile.Closed univ g ∧ ∀ U,
    (d.screen m h e k (Study.line _) U).gens U ≤ g U

theorem playlist (line : Study.LineFacts (Ground p)) (s : m.SoundAt p) :
    ∃ g, b.Playlist g := by
  have dom {U} (o : IsOpen U) : (Study.line (Ground p)).Domain U :=
    { adm := line.admissible, isOpen := o, sub := subset_univ _ }
  have z : Jensen.Stile univ (fun U => (d.screen m h e k (Study.line _) U).gens U) := by
    constructor
    · intro U V o _ o' i
      exact sup_le_sup (d.literals_anti _ i)
        (Jensen.graphed_mono _ i (s.anti e (dom o) (dom o') i))
    · intro U o _
      exact (b.valid (dom o)).joint _ o Subset.rfl
  obtain ⟨g,i,c⟩ := z.extend
  exact ⟨g,c,i⟩

variable (g : Region p → Rack.Gens (FB.system C) (Ground p))

/-- The stage at a chosen perturbation schedule, in a sample. -/
@[expose] def castStage (_b : TicketBooth m h e k d) (P : Schedule D)
    (g : Region p → Rack.Gens (FB.system C) (Ground p)) :=
  P.stage (fun n => d.theater (Study.line _) (P.U n) (g (P.U n)))

theorem height : Height (b.castStage P g) (fun _ => D.H) :=
  P.height _ fun _ => rfl

variable {g} (q : b.Playlist g)
include q

theorem cast_gens (n : ℕ) :
    let T := (b.castStage P g).T n
    T.gens T.U = g (P.U n) :=
  sup_eq_right.mpr (le_trans le_sup_left (q.2 (P.U n)))

variable [LengthComplete C] (line : Study.LineFacts (Ground p))
include line

theorem good : (b.castStage P g).Good := by
  have tie (n) : d.Tie (Study.line _) (P.U n) (g (P.U n)) := by
    intro V o i
    apply (q.1.onOpen o (subset_univ V)).of_le
    exact sup_le (le_trans le_sup_left (q.2 V))
      (q.1.anti (P.isOpen n) (subset_univ _) o i)
  have v := fun n => (tie n).valid b.conv line.admissible (P.isOpen n) (subset_univ _)
  exact P.good _ (fun _ => rfl) v (fun _ _ => line.expandable _)
    (fun n => snapshotAPI.rules (v n))
    (fun n => rich b.ready (v n))

theorem input (n) {A x} (hx : x ∈ m p e (Study.line _) (P.U n) A) :
    let T := (b.castStage P g).T n
    Jensen.MarkOn (FB.system C) T.U (T.gens T.U) (A := (h.rows e k).row A)
      (fun z => h.emb e k (x z)) := by
  intro T
  have v : T.Valid := (b.good P q line).valid n
  exact (v.joint _ v.isOpen Subset.rfl).markOn
    (Or.inr (q.2 _ _ (Shelf.screen_mem _ h e k d hx)))

open Mixed

variable {s : Spindle B.R} {T : PlaceTower} {r : Flow B s}
  (w : Beta.RampWorks r T p)
  (inc : Beta.ramps r T p e ≤ m p e)
  {L : Beta.Belt p s}
include w inc

theorem ramp (fits : L.Fits a) (pick : e.Picks (B.place L.b.F (.finite L.b.v)))
    (hx : 0 < L.X.rank) (rate : ℝ) :
    let A := (h.rows e k).row (L.X.row hx)
    let R := D.frozen (fun j t => show FB.system C A from h.emb e k (L.static e hx j t))
    (∀ q, A.dim * (displacement 0 (R q)).real (Ioi 0) ≤ rate) →
      Track (b.castStage P g) R (b.castStage P g).H rate 0 := by
  obtain ⟨ι, hi⟩ := w.allows fits pick
  let f := h.emb e k
  intro A R mass
  let j (x : e.system (L.X.row hx)) : FB.system C A := f x
  exact P.track _ (b.good P q line) (fun _ => rfl) ((w.returns hi D hx).map j)
    (fun l hl => ((f.isometry _).continuous).comp_continuousOn (w.continuous fits e hx l hl))
    (fun z t ht => by
      have m' : L.ramp r e ι hx z t ∈ Icc 0 (shift 0 t) := Beta.Belt.ramp_bounds ht hx
      have l := (f.monotone _) m'.1
      have u := (f.monotone _) m'.2
      rw [f.map_zero] at l
      rw [f.map_shift, f.map_zero] at u
      exact ⟨l, u⟩)
    (fun n => b.input P q line n <| inc _ _ _ <| hi.ramp_mem r D hx
      (Ioc_subset_Icc_self (P.small n)) (P.upper n)
      (fun _ _ hz => w.reg D _ _ _ (P.upper n hz)))
    mass

end TicketBooth

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
