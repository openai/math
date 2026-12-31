module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Square.High
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Places
public import OAI.NumberTheory.Langlands.Row.FBLMSCellOps
public import OAI.NumberTheory.Langlands.LMSPull
import OAI.NumberTheory.Langlands.LMS.Embedding

/-!
# Local blade primitive criterion

Operate over any LMS embedding into local cells,
for both ordinary and sampled measurements.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Square

open CategoryTheory.Langlands

open scoped Ac
open LForm

variable [GenericKit.{0}] {C : Ac} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]
  {P Q R : FG C} {L : LForm P} {M : LForm Q}

open Rack

variable {p : ℕ} [Fact p.Prime] {a : Params p} (D : Chamber a)

def ends : Finset D.Site :=
  Finset.univ.map ⟨some, Option.some_injective _⟩

omit [GenericKit] in
lemma ends_ne : (ends D).Nonempty := by
  classical
  let v : D.box.bd := ⟨_, Finset.mem_insert_self ..⟩
  exact ⟨some v, by simp [ends]⟩

variable [IsAlgClosed (Beta.C p)] [LMS.CompletionTheory.{0}]
  {C₀ : Ac} [Tensor C₀] [Rows C₀] {T : LMS C₀}
  {ρ : RowFun C₀ (FB C)} (f : T.Embedding ((FB.system C).pull ρ)) (g : Gens T D.Site)

def Word (x : D.Site → Cell L) : Prop :=
  ∃ A : Row C₀, ∃ y : D.Site → T A, In D.test T g y ∧
    Reads none (ends_ne D) x (fun i => (ρ.row A).asCell (f (y i)))

structure Input (x : D.Site → Cell L) : Prop where
  rank : D.test.source (fun i => rk (x i)) = rk (x none)
  word : Word D f g x

variable {g}

lemma input (h : Joint D.test T g) {A} {y : D.Site → T A}
    (hy : y ∈ g A) :
    Input D f g (fun i => (ρ.row A).asCell (f (y i))) := by
  refine ⟨?_, _, y, .var hy, .refl _⟩
  simp_rw [Row.rk_asCell, f.rk_map, Mean.const_mul]
  rw [h.rank hy]
  rfl

variable {D f} {x : D.Site → Cell L}

lemma Input.restrict (hx : Input D f g x)
    {j : Mor Q P} {q : Mor P R} (s : ShortExactA j q)
    (hx0 : ∀ i, 0 ≤ x i) (proj : ∀ i, Cell.project s.epic (x i) = 0) :
    Input D f g (fun i => Cell.restrict s.monic (x i)) := by
  obtain ⟨r,A,y,hy,read⟩ := hx
  refine ⟨?_, _, y, hy, (Reads.restrict s hx0 proj).trans read⟩
  simpa only [Cell.rk_restrict_project s (x _), proj, EBT.Cell.rk_zero, add_zero] using r

lemma Word.mul (hx : Word D f g x) {w : D.Site → Cell M}
    (hw : Word D f g w) :
    Word D f g (tensor x w) := by
  obtain ⟨A,y,hy,r⟩ := hx
  obtain ⟨B,z,hz,s⟩ := hw
  refine ⟨_, _, .mul hy hz, (r.mul s).trans (Reads.of_reframe ?e ?_)⟩
  case e => exact (gen C).iso (ρ.mulIso A B).toIsoA
  intro i
  rw [f.map_mul, LMS.pull_mul, Row.val_asCell_act, Row.val_asCell_mul]
  rfl

lemma Word.high (hx : Word D f g x) (h : Joint D.test T g)
    {r} (hr : r ∈ D.test.h) :
    High none (ends_ne D) (fun i => shift (x i) (r i)) := by
  obtain ⟨A,y,hy,read⟩ := hx
  apply read.shift
  have ho : High none (ends_ne D) (fun i => shift (y i) (r i)) :=
    D.order h (.shift hr hy) _ (fun v => Finset.le_sup' (fun i => shift (y i) (r i)) (by simp [ends]))
  refine (high_map_iff _ _ (fun t => (ρ.row A).asCell (f t)) ?_ ?_ ?_).mp ho
  · intro _ _
    rw [f.map_sup]
    exact Row.asCell_sup ..
  · simp
  · intro _
    rw [f.map_shift]
    exact Row.asCell_shift ..

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Square
