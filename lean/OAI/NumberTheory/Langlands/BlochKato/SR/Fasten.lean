module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Sky
public import OAI.NumberTheory.Langlands.BlochKato.SR.MarkerFork

/-!
# Exact meter-factor formulas on the screen
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Probability.Langlands

open Cal EN Lab _root_.Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}

namespace Screen

variable (T : Screen B S) (i : T.I) {a b c : T.R}

abbrev letter := B.D.W (T.k i)
abbrev wireLab (a : T.R) := (markers B (T.k i) a).lab
abbrev clip (j : Join a b c) : Tack (T.wireLab i a) (T.wireLab i b) (T.wireLab i c) :=
  fork _ j.equiv
abbrev insert (j : Join a b c) := (T.clip i j).tack (T.Y i).lab

theorem insert_gate (j : Join a b c) : (T.insert i j).gate.symm = T.pack i j := rfl

theorem ins_eq (j : Join a b c) (y Q) :
    T.ins i j y Q = (T.insert i j).merge y (T.chart i b Q) := rfl

theorem clip_merge (j : Join a b c) (P Q) :
    (T.clip i j).merge (T.chart i a P) (T.chart i b Q) =
      T.chart i c ((P.prod Q).reindex j.equiv) := by
  have : NeZero n := ⟨T.cast.n_pos.ne'⟩
  unfold chart
  rw [← j.stack,(T.loom i).reindex,(T.loom i).split,← push_trans]
  rfl

omit T i in
theorem split_diag {κ : Type} {E : κ → Type} {a b c : Rack E}
    (j : Join a b c) (f : c.ι → ℝ) :
    ((Cov.diag (f ∘ j.left)).prod (Cov.diag (f ∘ j.right))).reindex j.equiv = Cov.diag f := by
  apply Cov.Point.ext
  ext x y
  obtain ⟨u,rfl⟩ := j.equiv.surjective x
  obtain ⟨v,rfl⟩ := j.equiv.surjective y
  cases u <;> cases v <;> simp [Matrix.diagonal_apply] <;> rfl

theorem clip_diag (j : Join a b c) (f : c.ι → ℝ) :
    (T.clip i j).merge (T.chart i a (Cov.diag (f ∘ j.left)))
      (T.chart i b (Cov.diag (f ∘ j.right))) = T.chart i c (Cov.diag f) := by
  rw [clip_merge, split_diag]

/-- Pieces and arrays at ordinary log radii (baseline). -/
def piece (M : Meter T.top) : State (T.E i).X (T.wireLab i (M.kit n)) :=
  T.chart i (M.kit n) (Cov.diag (fun _ => M.r))

@[instance_reducible] def batch : Batch.Pattern (T.letter i) n T.top (T.E i).X where
  piece := T.piece i
  list M := T.chart i (meterKit n M) (Cov.diag (fun x => (M x.1).r))
  split M d := by
    exact T.clip_diag i (Batch.pop M d) (fun x => (M x.1).r)

end Screen

namespace Render

variable (r : Render a)

def radius (t : r.Tag → ℝ) (x : r.kit.ι) := (r.meter x.1).r - t x.1

abbrev tuned (d : r.Tag) (s : ℝ) : Meter T.top :=
  { r.meter d with r := (r.meter d).r - s }

theorem tuned_zero (d) : r.tuned d 0 = r.meter d := by simp [tuned]

theorem ins_batch (i y) :
    r.ins i y 0 = y ⊗ₑ (T.batch i).list r.meter := by
  unfold ins cov
  simp only [Pi.zero_apply,sub_zero]
  rfl

/-- Any join separating a single meter. -/
structure Pick (d : r.Tag) where
  left : T.R
  j : Join left ((r.meter d).kit n) r.kit
  right x : j.right x = (d,x)

def pick (d : r.Tag) : r.Pick d := ⟨_,Batch.pop _ d,fun _ => rfl⟩

namespace Pick

variable {r} {d : r.Tag} (p : r.Pick d) (i : T.I)

/-- Residue. -/
abbrev rest := T.wireLab i p.left

/-- Tack where the singled meter is active (and residue passive). -/
abbrev use : Tack (T.plus i a).lab (p.rest i) (r.full i).lab :=
  (T.clip i p.j).swap.tack (T.reg i a).lab

theorem get (x) : (p.use i).l x = r.take i d x :=
  Prod.ext rfl (funext fun y => congrArg x.2 (p.right y))

/-- The other tack, discarding the meter. -/
abbrev skip : Tack ((T.reg i a).lab.prod (p.rest i))
    (block B (T.k i)).lab (r.full i).lab :=
  (T.clip i p.j).tack (T.reg i a).lab


def seat (t : r.Tag → ℝ) : State (T.E i).X (p.rest i) :=
  T.chart i p.left (Cov.diag (r.radius t ∘ p.j.left))

theorem combine (t) :
    (T.clip i p.j).merge (p.seat i t) (T.piece i (r.tuned d (t d))) =
      T.chart i r.kit (r.cov t) := by
  have e : r.radius t ∘ p.j.right = (fun _ => (r.tuned d (t d)).r) := by
    funext x
    rw [Function.comp_apply,p.right]; rfl
  rw [seat,Screen.piece]
  change (T.clip i p.j).merge _
    (T.chart i ((r.meter d).kit n) (Cov.diag (fun _ => (r.tuned d (t d)).r))) = _
  rw [← e,T.clip_merge,Screen.split_diag]
  rfl

theorem use_ins (y t) :
    (p.use i).merge (T.meter i y (r.tuned d (t d))) (p.seat i t) = r.ins i y t := by
  have := ((T.clip i p.j).swap.tack_assoc (T.reg i a).lab).merge y
    (T.piece i (r.tuned d (t d))) (p.seat i t)
  rw [Tack.merge_swap,p.combine,Tack.merge_prod,Tack.merge_prod] at this
  exact this

theorem skip_ins (y t) :
    (p.skip i).merge (y ⊗ₑ p.seat i t) (T.piece i (r.tuned d (t d))) = r.ins i y t := by
  have := ((T.clip i p.j).tack_assoc (T.reg i a).lab).merge y
    (p.seat i t) (T.piece i (r.tuned d (t d)))
  rw [p.combine,Tack.merge_prod,Tack.merge_prod] at this
  exact this

abbrev lesser := (T.reg i a).prod (markers B (T.k i) p.left)

/-- Readers on a different meter survive on the residue side. -/
theorem survive {d' : r.Tag} (ne : d' ≠ d) :
    ∃ π : p.lesser i →+ T.plus i a, Function.Surjective π ∧
      ∀ x, r.take i d' x = π ((p.skip i).l x) := by
  have (l : Entries n) : ∃ j, p.j.left j = (d',l) := by
    obtain ⟨x|x,e⟩ := p.j.equiv.surjective (d',l)
    · exact ⟨_,e⟩
    · change p.j.right x = _ at e
      rw [p.right] at e
      exact (ne (congrArg (fun w : r.kit.ι => w.1) e.symm)).elim
  choose j hj using this
  let π : p.lesser i →+ T.plus i a :=
    ⟨⟨fun x => (x.1,x.2 ∘ j),rfl⟩, fun _ _ => rfl⟩
  have e (x) : r.take i d' x = π ((p.skip i).l x) :=
    Prod.ext rfl (funext fun l => congrArg x.2 (hj l).symm)
  exact ⟨π, fun z => ⟨_,(e (z.1,fun k => z.2 k.2)).symm⟩,e⟩

end Pick

end Render
end OAI.NumberTheory.Langlands.BlochKato.SR
