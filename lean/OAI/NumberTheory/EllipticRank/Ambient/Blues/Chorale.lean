module
public import OAI.NumberTheory.EllipticRank.Ambient.Blues.Chair

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square Gate Gems FQ
set_option synthInstance.maxSize 4096

open NSA HX Growth ScaleSeq
open scoped Performance
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi
namespace Run
variable (z : Run)

namespace Bench
open Filter
variable {z} (b : z.Bench)
variable {I : NSA.Obj.{0}} [z.G.Small I]

local instance : (⊤ : Obs z.G).q.Small I := inferInstanceAs (z.G.Small I)
local instance : z.feed.knobs.Ar I := ⟨inferInstance⟩

/-- Joint acquisition. -/
lemma tickets {k : I → z.Ticket} (lk : Legal k)
    {a : I → z.C.Pin ⊤ z.Sock} (la : Legal a) (h : ∀ i, a i ∈ₕ z.cable (k i)) :
    ∀ᶠ b : z.Bench in atTop, ∃ g : I → z.Via b.R z.Sock, Legal g ∧
      ∀ i, z.Projects b.x (z.lot (k i)) (g i) ∧ z.C.act (g i) b.a = a i := by
  have feed := fun i => z.feed_lot (k i)
  have m : Pin.pi a ∈ₕ z.rc (z.gather (fun i => z.lot (k i))) := by
    rw [z.rc_gather feed]
    change _ ∈ₕ Zone.pi (fun i => z.cable (k i))
    rw [Zone.mem_pi]
    intro i; rw [Pin.eval_pi]; exact h i
  filter_upwards [eventually_ge_atTop
    (⟨_,_,z.feed_gather feed,_,m⟩ : z.Bench)]
    with b acq
  obtain ⟨f,pr,e⟩ := acq
  change z.C.act f b.a = Pin.pi a at e
  refine ⟨fun i => (Knobs.eval (K := z.feed.knobs) (fun _ => z.Sock) i).comp f,
    by legal, fun i => ⟨pr.trans (z.projects_eval _ i),?_⟩⟩
  rw [HX.act_comp,e,Pin.act_eval,Pin.eval_pi]

lemma pairs {k : I → z.Ticket} (lk : Legal k)
    (a c : z.C.Pin ⊤ z.String)
    (h : ∀ i, a.pair c ∈ₕ (z.cable (k i)).image z.both) :
    ∀ᶠ b : z.Bench in atTop, ∃ g : I → z.Via b.R z.Sock, Legal g ∧
      ∀ i, z.Projects b.x (z.lot (k i)) (g i) ∧
        z.C.act (z.pull.comp (g i)) b.a = a ∧ z.C.act (z.push.comp (g i)) b.a = c := by
  obtain ⟨m,lm,t⟩ := Zone.lift_image (fun i => z.cable (k i)) (fun _ => z.both) _ h
  filter_upwards [tickets lk lm (fun i => (t i).1)] with b q
  obtain ⟨g,l,r⟩ := q
  refine ⟨g,l,fun i => ⟨(r i).1,?_⟩⟩
  rw [HX.act_comp,HX.act_comp,(r i).2]
  simpa [both] using (t i).2

/-- Joint silence. -/
lemma off_all {R : z.feed.sig.Wire} (g : I → z.Via b.R R)
    (lg : Legal g) (h : ∀ i, b.ZeroCue (g i)) :
    ∀ᶠ d in b.rows, ∀ i, b.Off d (g i) := by
  have := z.feed.sig.coherent
  have p : b.ZeroCue (Knobs.tuple g) := by
    refine Pin.pi_ext ?_
    intro i
    rw [Pin.eval_act_tuple,Pin.eval_zero]
    exact h i
  filter_upwards [b.off p] with d e i
  rw [←Knobs.Coherent.eval_tuple (by legal) lg]
  exact b.off_comp _ _ _ e
