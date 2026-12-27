module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ScalarLocal

/-! Stages of extension and their layouts. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect

open Log


inductive Stage where
  | rect | neg | pos | full

variable {A P S : Type*} [AddCommGroup P]
  [AddCommGroup S] [PartialOrder S] [SeamFlip S] [Nulls S]
  {r : P}
variable {I J : Type*}

namespace Stage

/-- The allowed seams at a stage. -/
@[instance_reducible] def Ok : Stage → SeamTuple I S → Prop
  | rect, s => s = 0
  | neg, s => s.Null ∧ s ≤ 0
  | pos, s => s.Null ∧ 0 ≤ s
  | full, s => s.Null

abbrev Rows (d : Stage) (I S : Type*) [AddCommGroup S] [PartialOrder S]
    [SeamFlip S] [Nulls S] := {s : SeamTuple I S // d.Ok s}

variable {d : Stage} {s : SeamTuple I S}

theorem ok_zero (d : Stage) : d.Ok (0 : SeamTuple I S) := by
  have h : (0 : SeamTuple I S).Null := fun _ _ => (nulls S).zero_mem
  cases d
  · rfl
  · exact ⟨h,le_rfl⟩
  · exact ⟨h,le_rfl⟩
  · exact h

theorem Ok.null (hs : d.Ok s) : s.Null := by
  cases d
  · change s = 0 at hs; rw [hs]; exact ok_zero full
  · exact hs.1
  · exact hs.1
  · exact hs

/-- Restriction along an arbitrary label map. -/
theorem Ok.restrict (hs : d.Ok s) (e : J → I) : d.Ok (s.restrict e) := by
  have n : (s.restrict e).Null := fun _ _ => hs.null ..
  cases d
  · change s = 0 at hs; rw [hs]; rfl
  · exact ⟨n,fun _ _ => hs.2 ..⟩
  · exact ⟨n,fun _ _ => hs.2 ..⟩
  · exact n

def Allows : Stage → S → Prop
  | rect, p => p = 0
  | neg, p => p ∈ nulls S ∧ p ≤ 0
  | pos, p => p ∈ nulls S ∧ 0 ≤ p
  | full, p => p ∈ nulls S

omit [SeamFlip S] in
theorem allows_zero : d.Allows (0 : S) := by cases d <;> simp [Allows]

theorem ok_iff : d.Ok s ↔ ∀ i j, d.Allows (s i j) := by
  cases d
  · exact ⟨fun h i j => (congrArg (fun v : SeamTuple I S => v i j) h),
      fun h => SeamTuple.ext <| funext fun i => funext (h i)⟩
  · simp only [Allows,forall_and]; rfl
  · simp only [Allows,forall_and]; rfl
  · rfl

theorem Ok.extend (hs : d.Ok s) (e : I ↪ J) : d.Ok (s.extend e) := by
  refine ok_iff.mpr fun i j => ?_
  dsimp only [SeamTuple.extend]
  split
  · split
    · exact ok_iff.mp hs ..
    · exact allows_zero
  · exact allows_zero

variable [Controls S] {ι : Type} {u : ι → ℝ}

omit [SeamFlip S] in
theorem allows_ctrl (p : Ctrl u S) : d.Allows p ↔ ∀ i, d.Allows (p i) := by
  cases d
  · exact ⟨fun h i => (congrArg (fun v : Ctrl u S => v i) h), fun h => Ctrl.ext (funext h)⟩
  · simp only [Allows,forall_and]; rfl
  · simp only [Allows,forall_and]; rfl
  · rfl

variable [IsOrderedAddMonoid S] [Controls P]

/-- Corresponding layout. -/
@[instance_reducible]
def layout (d : Stage) (A S : Type*) [AddCommGroup S] [PartialOrder S]
    [IsOrderedAddMonoid S] [SeamFlip S] [Controls S] [Nulls S]
    (r : P) : Layout A P S r :=
  match d with
  | rect => RectLayout A S r
  | neg => NegLayout A S r
  | pos => PosLayout A S r
  | full => NullLayout A S r

theorem good_iff {D : Twist A P S} :
    (d.layout A S r).Good D ↔ (D.live r).Finite ∧ d.Ok D.seam := by cases d <;> rfl

theorem fam_iff {b : Budget ι} {D : ι → Twist A P S} :
    (d.layout A S r).Fam b D ↔ (LocalLayout A S r).Fam b D ∧ ∀ i, d.Ok (D i).seam := by
  cases d <;> rfl

end Stage
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect
