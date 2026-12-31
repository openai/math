module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeUltra

/-!
# Linear maps on the gauges

Linearity and boundedness predicates for passing linear estimates between
the pieces of the PRS exactness argument.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact

set_option autoImplicit false

@[expose] public section

open Ultra

variable {E F G : Type*} [AddCommGroup E] [Module ℝ E]
variable [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]

/-- Linear on the finite subspace of `p`. -/
structure GLin (p : Gauge E) (L : E → F) : Prop where
  add {x y} : p.mem x → p.mem y → L (x + y) = L x + L y
  smul (a : ℝ) {x} : p.mem x → L (a • x) = a • L x

namespace GLin

variable {p : Gauge E} {q : Gauge F} {L : E → F} {x y : E}

theorem zero (h : GLin p L) (hp : p.Valid) : L 0 = 0 := by
  simpa only [zero_smul] using h.smul 0 hp.zero_mem

theorem neg (h : GLin p L) (hx : p.mem x) : L (-x) = - L x := by
  simpa only [neg_one_smul] using h.smul (-1) hx

theorem sub (h : GLin p L) (hp : p.Valid) (hx : p.mem x) (hy : p.mem y) :
    L (x - y) = L x - L y := by
  rw [sub_eq_add_neg, h.add hx (hp.neg_mem hy), h.neg hy, sub_eq_add_neg]

theorem comp {M : F → G} (h₂ : GLin q M) (h₁ : GLin p L) (h : ∀ x, p.mem x → q.mem (L x)) :
    GLin p (fun x => M (L x)) where
  add hx hy := (congrArg M (h₁.add hx hy)).trans (h₂.add (h _ hx) (h _ hy))
  smul a _ hx := (congrArg M (h₁.smul a hx)).trans (h₂.smul a (h _ hx))

theorem of_mem {p' : Gauge E} (h : GLin p L) (h' : ∀ x, p'.mem x → p.mem x) :
    GLin p' L where
  add hx hy := h.add (h' _ hx) (h' _ hy)
  smul a _ hx := h.smul a (h' _ hx)

end GLin

/-- Linear operator bounded at price `B`, between the indicated gauges. -/
structure Runs (B : Budget) (p : Hy (Gauge E)) (q : Hy (Gauge F))
    (L : Hy (E → F)) : Prop where
  linear : Ev (GLin p L)
  bound {x : Hy E} {a : Hy ℝ} : x ≲g[B, p] a → L x ≲g[B, q] a

namespace Runs
open scoped FilterAll

variable {B : Budget} {p : Hy (Gauge E)} {q : Hy (Gauge F)} {r : Hy (Gauge G)}
variable {L : Hy (E → F)}

theorem pass {R : Hy ℝ → Hy ℝ → Prop} [GRel R B] {x : Hy E} {a : Hy ℝ}
    (h : Runs B p q L) (hx : GBound R p x a) : GBound R q (L x) a :=
  let ⟨_, hs, ha⟩ := hx
  (h.bound (.of_ball hs)).trans_rel ha

theorem maps (h : Runs B p q L) : Ev (∀ x, p.mem x → q.mem (L x)) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  obtain ⟨_, hb⟩ := ev_exists.mp hx
  exact (h.bound (.of_ball hb)).mem

theorem op (h : Runs B p q L) (hp : EvValid p) (hq : EvValid q) :
    L ≲g[B, p.op q] 1 :=
  (hp.op_iff hq).mpr fun _ _ hx => by simpa only [one_mul] using h.bound hx

theorem comp {M : Hy (F → G)} (h₂ : Runs B q r M) (h₁ : Runs B p q L) :
    Runs B p r (fun x => M (L x)) where
  linear := filter_all _ => GLin.comp ¡(h₂.linear) ¡(h₁.linear) ¡(h₁.maps)
  bound hx := h₂.bound (h₁.bound hx)

theorem of_unit (hp : EvValid p) (hq : EvValid q)
    (hl : Ev (GLin p L)) (h : ∀ x : Hy E, Ev (p x 1) → L x ≲g[B, q] 1) :
    Runs B p q L where
  linear := hl
  bound hx := by
    have ho := hp.op_of_unit hq (hl.mono fun h a _ => h.smul a) h
    simpa only [one_mul] using ho.apply hx

end Runs

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact
