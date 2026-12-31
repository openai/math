module

public import OAI.NumberTheory.Langlands.BlochKato.Sheets.Product

/-!
# Compiling relay blocks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Sheets

open Section _root_.MeasureTheory Topology Filter
open scoped ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {p : Nat.Primes}
  {m : Mesh} {E : Type} [CompleteLattice E] [Ranked E]
  {P Q U : Part E}

namespace Tale.Relay

variable (b : Relay B p m P) (a : Nib B) (c : ℝ)

def high (s : m.Index) := if s < b.r then c else 0

def correction (z : PhasePair G p) (w : b.W.I) (s : m.Index) :=
  if s ≤ b.r then a.foot z s.val - b.score z s w else 0

def before : Stage B p m P :=
  Stage.simple b.d (fun _ _ => b.high c)

def wall : Stage B p m P where
  d := ⟨b.W, b.d.ok.push b.π, fun _ => a⟩
  h _ _ := b.high c
  c := b.correction a

def after : Stage B p m P where
  d := ⟨b.cross.pair, (b.d.ok.push b.π).pair b.ok _, fun _ => a⟩
  h z i := b.h z i.2
  c z i := b.correction a z i.1

def door : (b.before c).Door (b.after a) :=
  ⟨b.wall a c,b.π,b.cross.left⟩

open Classical in
def plan : Script B p m P :=
  ⟨fun s => if b.r ∈ s then b.after a else b.before c⟩

lemma last : (b.plan a c).last = b.after a := ite_eq_left (Set.mem_univ _)

lemma first : (b.plan a c).first = b.before c := ite_eq_right (Set.notMem_empty _)

lemma color (z s) :
    ((b.plan a c).post s).color z s = b.tale.color z s := by
  simp only [Script.post, plan, Set.mem_Ici, tale]
  split
  · next l =>
    apply mark
    intro i
    simp only [Stage.diff, after, Pi.sub_apply, correction, ite_eq_left l]
    abel
  · next l =>
    rw [before, Stage.simple_color]
    apply mark
    intro i
    simp [high, (lt_of_not_ge (show ¬ s ≤ b.r from l)).not_gt]

lemma price (z) : Tale.price (b.after a).h z = b.tale.twice z :=
  b.cross.right.move (fun i => ‖tune m (b.h z i)‖^2)


lemma light [SecondCountableTopology G] (w) (s) : Light (fun z => b.correction a z w s) := by
  by_cases l : s ≤ b.r
  · simp only [correction, ite_eq_left l]
    exact (a.light s.pos.le).sub (Nib.light _ s.pos.le)
  · simp only [correction, ite_eq_right l]
    exact Light.const _

namespace Valid

variable {b a} {H : Set (PhasePair G p)} (v : b.Valid H a)
include v

lemma value (z) (hz : z ∈ H) (s) (l : s ≤ b.r) (i) :
    b.score z s (b.π.cell i) = (b.d.val i).foot z s.val :=
  let e := (b.π.onto (b.π.cell i)).choose_spec
  le_antisymm (v.ordered z hz s l e.ge) (v.ordered z hz s l e.le)

lemma mono (z) (hz : z ∈ H) :
    Monotone (b.correction a z) := by
  intro i j k s
  by_cases l : s ≤ b.r
  · rw [correction, correction, ite_eq_left l, ite_eq_left l]
    exact sub_le_sub le_rfl (v.ordered z hz s l
      (((b.π.onto i).choose_spec.trans_le k).trans (b.π.onto j).choose_spec.ge))
  · simp [correction,l]

lemma through (z) (hz : z ∈ H) (w) : Through b.r (b.correction a z w) := by
  obtain ⟨t,h⟩ := v.linear z hz (b.π.onto w).choose
  exact ⟨t,fun s l => by rw [correction, ite_eq_left l]; exact h s l⟩

lemma center (z) (hz : z ∈ H) (s) :
    (b.after a).S.avg (fun i => (b.after a).h z i s) = 0 :=
  (b.cross.right.move (fun i => b.h z i s)).trans (v.even.center z hz s)

lemma mean (z) (hz : z ∈ H) (s) :
    (b.tale.color z s).mean = (b.tale.start.original z s).mean := by
  dsimp only [tale]
  split
  · next l =>
    refine (b.cross.avg (b.score z s) (fun i => b.h z i s)).trans ?_
    rw [v.even.center z hz s, add_zero, ← b.π.move]
    exact b.d.s.avg_congr (v.value z hz s l)
  · rfl

lemma reach (z) (hz : z ∈ H) (i s) :
    ((b.before c).color z s).val i ≤ ((b.wall a c).color z s).val (b.π.cell i) := by
  change (b.d.val i).foot z s.val - (0 - b.high c s) ≤
    a.foot z s.val - (b.correction a z (b.π.cell i) s - b.high c s)
  rw [correction]
  split
  · next l =>
    rw [v.value z hz s l]
    exact le_of_eq (by abel)
  · exact sub_le_sub (Nib.mono z s.pos.le (v.upper i)) le_rfl

lemma before : (b.before c).Valid H :=
  Stage.simple_valid b.d _ v.split (fun _ _ => Light.const _)

variable [SecondCountableTopology G]

lemma after : (b.after a).Valid H where
  const _ := rfl
  mono z hz _ _ l := sub_le_sub (v.mono z hz l.1) (v.anti z hz l.2)
  light i := v.even.light i.2
  cash i := b.light a i.1

lemma wall : (b.wall a c).Valid H where
  const _ := rfl
  mono z hz _ _ l := sub_le_sub (v.mono z hz l) le_rfl
  light _ _ := Light.const _
  cash := b.light a

section
variable {c} (bound : ∀ i s z, b.h z i s ≤ c)
include bound

lemma door : (b.door a c).Valid H b.r where
  wall := v.wall c
  enlarge := v.upper
  new _ := rfl
  old _ _ _ := rfl
  reach := v.reach c
  exact _ _ _ := rfl
  shrink z hz j s := by
    change b.h z j.2 s ≤ b.high c s
    rw [high]
    split
    · exact bound _ _ _
    · next l => exact (v.stopped z hz _ _ (le_of_not_gt l)).le
  stop z hz j s l := (v.stopped z hz j.2 s l).trans
    (show 0 = b.high c s by rw [high, ite_eq_right l.not_gt])
  linear z hz j := v.through z hz j.1

lemma prints : (b.plan a c).Prints H b.tale where
  valid _ := by
    dsimp only [plan]
    split
    · exact v.after
    · exact v.before c
  door r := by
    have hit (s) (l : b.r ∈ s) : (b.plan a c).up s = b.after a := ite_eq_left l
    have miss (s) (l : b.r ∉ s) : (b.plan a c).up s = b.before c := ite_eq_right l
    unfold Script.pre Script.post
    rcases lt_trichotomy r b.r with l|rfl|l
    · rw [hit (Set.Ioi r) l, hit (Set.Ici r) l.le]
      exact ⟨_, .id v.after (fun z hz j => Through.mono l.le (v.through z hz j.1))⟩
    · rw [miss (Set.Ioi b.r) (lt_irrefl b.r), hit (Set.Ici b.r) (le_refl b.r)]
      exact ⟨_,v.door bound⟩
    · rw [miss (Set.Ioi r) l.not_gt,miss (Set.Ici r) l.not_ge]
      exact ⟨_, .id (v.before c) (fun _ _ _ => Through.zero)⟩
  start := by rw [first]; rfl
  color z _ := b.color a c z
  twice z _ := by rw [last, price]
  split := by rw [first]; exact v.split
  init := by rw [first]; intros; rfl
  center := by rw [last]; exact v.center
  mean := v.mean

end

lemma runs : b.tale.Runs H := by
  have h : ∀ᶠ c in atTop, ∀ i s z, b.h z i s ≤ c :=
    eventually_all.mpr fun i => eventually_all.mpr fun s => (v.even.light i s).above
  obtain ⟨c,h⟩ := h.exists
  exact ⟨_,v.prints h⟩

end Valid
end Tale.Relay

theorem Tale.Built.runs [SecondCountableTopology G]
    {H} {T : Tale B p m P} (h : T.Built H) : T.Runs H := by
  induction h with
  | diag d sp v => exact .diag d sp v
  | relay v => exact v.runs
  | prod w _ _ x y => exact x.product w y

end OAI.NumberTheory.Langlands.BlochKato.Sheets
