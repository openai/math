module

public import OAI.NumberTheory.Langlands.DG.Anchor
public import OAI.NumberTheory.Langlands.DG.Cord.CordIso

/-!
# Reading diagrams externally

If `M` is a diagram category on `K` in `A`, then any diagram on a parameter shape
`P` in `M` expands to a diagram on `P ⊗ K` in `A`. Say the original diagram *reads*
a diagram on `P₀` in `A` along a shape map `r : P ⊗ K ⟶ P₀` if this expansion
is the pullback of ascribed data along `r`. Likewise for diagram arrows.

For example, take `P = M.bar`. The identity enhanced operation reads the
identity on `A` along the universal evaluation. More generally an enhanced
operation on diagram categories can be defined uniquely by asking it to read
a given operation on coefficients, along a given rule such as a tensor
combination of universal evaluations. Likewise for arrows.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.Anchor

variable {M A : DGCat.{0}} {K P Q P₀ Q₀ : Shape} (a : Anchor M K A)

@[instance_reducible]
def thread (x : Cord (P ⤇ M)) : Cord (P.tensor K ⤇ A) :=
  (a.expand P).hom.wire x

theorem thread_injective : Function.Injective (a.thread (P := P)) :=
  (a.expand P).inject_wire

theorem out_act (r : Q.Hom P) (X : Diag P M) :
    a.out (r.act X) = (r.tensor (.id K)).act (a.out X) :=
  a.out_pull ..

theorem thread_walk (r : Q.Hom P) (x : Cord (P ⤇ M)) :
    a.thread (r.walk x) = (r.tensor (.id K)).walk (a.thread x) := by
  unfold thread Shape.Hom.walk
  rw [← Strict.comp_wire, expand_pull, Strict.comp_wire]

theorem inr_out_act (i : P.Obj) (X : Diag P M) :
    (K.inr i).act (a.out X) = a.atObj (X.ob i) :=
  a.inr_out ..

theorem inr_thread (i : P.Obj) (x : Cord (P ⤇ M)) :
    (K.inr i).walk (a.thread x) = a.hom.wire (x.tip i) := by
  unfold thread Shape.Hom.walk Cord.tip
  rw [← Strict.comp_wire, inr_expand, Strict.comp_wire]

/-- Reading a diagram. -/
def Reads (r : (P.tensor K).Hom P₀) (X : Diag P M) (X₀ : Diag P₀ A) : Prop :=
  a.out X = r.act X₀

/-- Reading a diagram transformation. -/
def Threads (r : (P.tensor K).Hom P₀) (x : Cord (P ⤇ M)) (x₀ : Cord (P₀ ⤇ A)) : Prop :=
  a.thread x = r.walk x₀

@[instance_reducible]
def extend (r : (P.tensor K).Hom P₀) (X₀ : Diag P₀ A) : Diag P M :=
  a.pack (r.act X₀)

theorem reads_extend (r : (P.tensor K).Hom P₀) (X₀ : Diag P₀ A) :
    a.Reads r (a.extend r X₀) X₀ :=
  a.out_pack _

@[instance_reducible]
def weave (r : (P.tensor K).Hom P₀) (x₀ : Cord (P₀ ⤇ A)) : Cord (P ⤇ M) :=
  (a.expand _).inv.wire (r.walk x₀)

theorem threads_weave (r : (P.tensor K).Hom P₀) (x₀ : Cord (P₀ ⤇ A)) :
    a.Threads r (a.weave r x₀) x₀ :=
  (a.expand _).right_wire _

theorem reads_eta : a.Reads a.eval M.eta A.eta :=
  (DGCat.Obj.pull_eta _).symm

variable {a} {r : (P.tensor K).Hom P₀} {X Y : Diag P M} {X₀ Y₀ : Diag P₀ A}
  {x y : Cord (P ⤇ M)} {x₀ y₀ : Cord (P₀ ⤇ A)}

namespace Reads

theorem eq (h : a.Reads r X X₀) : a.out X = r.act X₀ := h

theorem unique (h : a.Reads r X X₀) (k : a.Reads r Y X₀) : X = Y :=
  a.out_injective (h.eq.trans k.eq.symm)

/-- Reading implies a commutative square of shape maps. -/
theorem square (h : a.Reads r X X₀) :
    a.eval.comp (X.barMap.tensor (.id K)) = X₀.barMap.comp r := by
  rw [← out_barMap, h.eq, Shape.Hom.act_barMap]

theorem vertex (h : a.Reads r X X₀) (i : P.Obj) :
    a.atObj (X.ob i) = (r.comp (K.inr i)).act X₀ := by
  rw [← inr_out_act, h.eq, Shape.Hom.comp_act]

theorem act (h : a.Reads r X X₀)
    {t : (Q.tensor K).Hom Q₀} (s : Q.Hom P) (s₀ : Q₀.Hom P₀)
    (w : r.comp (s.tensor (.id K)) = s₀.comp t) :
    a.Reads t (s.act X) (s₀.act X₀) := by
  unfold Reads
  rw [out_act, h.eq, ← Shape.Hom.comp_act, w, Shape.Hom.comp_act]

end Reads

namespace Threads

theorem eq (h : a.Threads r x x₀) : a.thread x = r.walk x₀ := h

theorem unique (h : a.Threads r x x₀) (k : a.Threads r y x₀) : x = y :=
  a.thread_injective (h.eq.trans k.eq.symm)

theorem src (h : a.Threads r x x₀) : a.Reads r x.src x₀.src := congrArg Cord.src h.eq
theorem tgt (h : a.Threads r x x₀) : a.Reads r x.tgt x₀.tgt := congrArg Cord.tgt h.eq

theorem links (h : a.Threads r x x₀)
    (l : a.Reads r X X₀) (m : a.Reads r Y Y₀) (k : x₀.Links X₀ Y₀) :
    x.Links X Y := by
  apply Cord.Links.of_wire (a.expand P)
  change (a.thread x).Links (a.out X) (a.out Y)
  rw [h.eq, l.eq, m.eq]
  exact k.walk _

theorem vertex (h : a.Threads r x x₀) (i : P.Obj) :
    a.hom.wire (x.tip i) = (r.comp (K.inr i)).walk x₀ := by
  rw [← inr_thread, h.eq, Shape.Hom.comp_walk]

end Threads

end OAI.NumberTheory.Langlands.DG.Anchor
