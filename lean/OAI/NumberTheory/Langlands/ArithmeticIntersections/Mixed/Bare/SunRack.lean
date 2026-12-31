module

public import OAI.NumberTheory.Langlands.Rack.Maximal
public import OAI.NumberTheory.Langlands.Rack.DeleteAPI.Delete
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalSections
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveSys
import OAI.NumberTheory.Langlands.LMS.Centered

/-!
# Cancel pad in paired finite Jensen statement
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Bare
open Arith
open scoped Ac

open Rack

variable {Ω : Type} (J : JensenTest Ω) [HaveSys] {R : Arith} {v : R.Place}

def readRack (g : Gens v.system Ω) (e : v.Eval) : Gens e.system Ω :=
  fun A => (fun x i => v.sections.rep (x i) e) '' g A

structure Fair (g : Gens v.system Ω) : Prop where
  good {A x} : x ∈ g A → ∀ i, v.sections.Good (x i)
  sys : Joint J v.system g
  eval e : Joint J _ (readRack g e)

def over (g : Gens v.system Ω) : Gens v.system Ω :=
  fun _ => { x | (∀ i, v.sections.Good (x i)) ∧ Mark J _ g x ∧
    ∀ e, Mark J _ (readRack g e) (fun i => v.sections.rep (x i) e) }

variable {J} {g : Gens v.system Ω}

theorem Fair.le (h : Fair J g) : g ≤ over J g :=
  fun _ _ hx => ⟨h.good hx, .of_mem hx, fun _ => .of_mem ⟨_,hx,rfl⟩⟩

theorem Fair.above (h : Fair J g) : Fair J (over J g) where
  good hx := hx.1
  sys := h.sys.of_mark fun hx => hx.2.1
  eval e := (h.eval e).of_mark (by rintro A _ ⟨_,hx,rfl⟩; exact hx.2.2 e)

variable [DeleteAPI.{0,0}]

omit [HaveSys] in
private theorem mark_pad {C : Ac.{0}} [Tensor C] [Rows C] {S : LMS C} {g : Gens S Ω}
    {Z A} {x : Ω → S A} (h : (fun i => S.mul 0 (x i)) ∈ g (Z*A)) : Mark J _ g x := by
  have hm := (Mark.of_mem (J := J) h).act (.mulComm ..)
  simp only [LMS.act_mulComm] at hm
  intro m le max
  exact DeleteAPI.left max (hm le max) (.const _) (fun _ => S.centered_zero _)

theorem mem_over {A Z} {x : Ω → v.system A} (hx : ∀ i, v.sections.Good (x i))
    (h : (fun i => v.system.mul 0 (x i)) ∈ g (Z * A)) : x ∈ over J g A := by
  refine ⟨hx, mark_pad h, fun e => mark_pad (Z := Z) ⟨_,h,?_⟩⟩
  funext i
  simp only [(v.sections.good_zero Z).rep_mul (hx i), v.sections.rep_zero_exact]

end Bare

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
