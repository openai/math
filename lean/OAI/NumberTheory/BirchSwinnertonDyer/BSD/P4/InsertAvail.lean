module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sem
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOpAxes

/-!
# Availability of operations

`f.Avail` means that `f` is ready in every sensor, even after reindexing axes
(injectively) and putting in any tensor context. We also use
`f.AvailAt p` when working with a fixed coefficient prime.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P2 SharedCat

variable {R : Realization} [R.World] {p : Nat.Primes} {I J : Type}
  {x y z u v : Wrd I}
variable {f : WOp x y} {g : WOp y z} {l : WOp u v} {a : WAtom x y}

section

variable [Finite I] [LinearOrder I] {S : Sense R p I}

namespace WAtom

structure Stable (S : Sense R p I)
    (P : ∀ {x y : Wrd I}, WAtom x y → Prop) : Prop where
  ready {x y : Wrd I} {a : WAtom x y} : P a → a.Ready S
  left {x y : Wrd I} {a : WAtom x y} : P a → ∀ w, P (a.left w)
  right {x y : Wrd I} {a : WAtom x y} : P a → ∀ w, P (a.right w)

/-- The largest tensor-context stable subset of `Ready`. -/
def Robust (a : WAtom x y) (S : Sense R p I) : Prop :=
  ∃ P : (∀ {x y : Wrd I}, WAtom x y → Prop), Stable S P ∧ P a

lemma Stable.robust {P : ∀ {x y : Wrd I}, WAtom x y → Prop}
    (h : Stable S P) (ha : P a) : a.Robust S :=
  ⟨_,h,ha⟩

lemma Robust.ready (h : a.Robust S) : a.Ready S :=
  let ⟨_,hp,h⟩ := h
  hp.ready h

lemma Robust.left (h : a.Robust S) (w : Wrd I) : (a.left w).Robust S :=
  let ⟨_,hp,h⟩ := h
  hp.robust (hp.left h w)

lemma Robust.right (h : a.Robust S) (w : Wrd I) : (a.right w).Robust S :=
  let ⟨_,hp,h⟩ := h
  hp.robust (hp.right h w)

lemma stable_robust : Stable S (fun a => a.Robust S) where
  ready := Robust.ready
  left := Robust.left
  right := Robust.right

end WAtom

namespace WOp

def Robust (f : WOp x y) (S : Sense R p I) : Prop :=
  f.All (fun a => a.Robust S)

@[simp] lemma robust_atom : (atom a).Robust S ↔ a.Robust S := Iff.rfl
@[simp] lemma robust_id : (id x).Robust S := trivial
@[simp] lemma robust_comp : (f.comp g).Robust S ↔ f.Robust S ∧ g.Robust S := Iff.rfl

lemma Robust.ready (hf : f.Robust S) : f.Ready S :=
  All.imp hf fun _ ha => ha.ready

lemma Robust.comp (hf : f.Robust S) (hg : g.Robust S) : (f.comp g).Robust S :=
  robust_comp.mpr ⟨hf,hg⟩

lemma Robust.left (hf : f.Robust S) (w : Wrd I) : (f.left w).Robust S := by
  rw [WOp.Robust, all_left]
  exact All.imp hf fun _ ha => ha.left w

lemma Robust.right (hf : f.Robust S) (w : Wrd I) : (f.right w).Robust S := by
  rw [WOp.Robust, all_right]
  exact All.imp hf fun _ ha => ha.right w

lemma Robust.tensor (hf : f.Robust S) (hl : l.Robust S) : (f.tensor l).Robust S :=
  (hf.right u).comp (hl.left y)

lemma Robust.of_box_eq (hf : f.Robust S) (h : l.box = f.box) : l.Robust S :=
  (congrArg (fun m => m.op.Robust S) h).mpr hf

end WOp
end

namespace WOp

/-- Ready at prime p in any sensor, even after reindexing by any injection
and tensoring with identities. Also keeps a WF requirement for infinite
axes (convenient at the syntax level even if no semantics is used there). -/
structure AvailAt (f : WOp x y) (p : Nat.Primes) : Prop where
  wfAt : f.WFAt p
  all {J : Type} [Finite J] [LinearOrder J] {R : Realization} [R.World]
    (S : Sense R p J) {σ : I → J} (hσ : Function.Injective σ) :
    (f.reaxis σ).Robust S

def Avail (f : WOp x y) : Prop :=
  ∀ p, f.AvailAt p

@[simp] lemma availAt_id : (id x).AvailAt p where
  wfAt := trivial
  all _ _ _ := trivial

namespace AvailAt

lemma robust [Finite I] [LinearOrder I] (hf : f.AvailAt p) (S : Sense R p I) : f.Robust S :=
  (hf.all S Function.injective_id).of_box_eq f.box_reaxis_id.symm

lemma ready [Finite I] [LinearOrder I] (hf : f.AvailAt p) (S : Sense R p I) : f.Ready S :=
  (hf.robust S).ready

lemma wf (hf : f.AvailAt p) : f.WF := hf.wfAt.wf

lemma admits [Finite I] [LinearOrder I] (hf : f.AvailAt p) (S : Sense R p I) :
    f.Admits S (f.scuts p) :=
  (hf.ready S).admits

lemma comp (hf : f.AvailAt p) (hg : g.AvailAt p) : (f.comp g).AvailAt p where
  wfAt := hf.wfAt.comp hg.wfAt
  all S _ hs := (hf.all S hs).comp (hg.all S hs)

lemma left (hf : f.AvailAt p) (w : Wrd I) : (f.left w).AvailAt p where
  wfAt := hf.wfAt.left _
  all S σ hs := by
    rw [reaxis_left]
    exact (hf.all S hs).left _

lemma right (hf : f.AvailAt p) (w : Wrd I) : (f.right w).AvailAt p where
  wfAt := hf.wfAt.right _
  all S σ hs := by
    rw [reaxis_right]
    exact (hf.all S hs).right _

lemma tensor (hf : f.AvailAt p) (hl : l.AvailAt p) : (f.tensor l).AvailAt p :=
  (hf.right u).comp (hl.left y)

lemma reaxis (hf : f.AvailAt p) {σ : I → J} (hσ : Function.Injective σ) :
    (f.reaxis σ).AvailAt p where
  wfAt := hf.wfAt.reaxis hσ
  all S _ hs := (hf.all S (hs.comp hσ)).of_box_eq (f.box_reaxis_reaxis ..)

lemma of_box_eq (hf : f.AvailAt p) (h : l.box = f.box) : l.AvailAt p :=
  (congrArg (fun m => m.op.AvailAt p) h).mpr hf

end AvailAt

@[simp] lemma availAt_comp :
    (f.comp g).AvailAt p ↔ f.AvailAt p ∧ g.AvailAt p := by
  constructor
  · intro h
    obtain ⟨hf,hg⟩ := (wfAt_comp ..).mp h.wfAt
    exact ⟨⟨hf,fun S _ hs => (robust_comp.mp (h.all S hs)).1⟩,
      ⟨hg,fun S _ hs => (robust_comp.mp (h.all S hs)).2⟩⟩
  · exact fun h => h.1.comp h.2

@[simp] lemma avail_id : (id x).Avail := fun _ => availAt_id

@[simp] lemma avail_comp : (f.comp g).Avail ↔ f.Avail ∧ g.Avail := by
  simp [Avail, forall_and]

namespace Avail

lemma availAt (hf : f.Avail) (p : Nat.Primes) : f.AvailAt p := hf p

lemma robust [Finite I] [LinearOrder I] (hf : f.Avail) (S : Sense R p I) : f.Robust S :=
  (hf p).robust S

lemma ready [Finite I] [LinearOrder I] (hf : f.Avail) (S : Sense R p I) : f.Ready S :=
  (hf p).ready S

lemma wfAt (hf : f.Avail) (p : Nat.Primes) : f.WFAt p := (hf p).wfAt

lemma wf (hf : f.Avail) : f.WF := (hf default).wf

lemma admits [Finite I] [LinearOrder I] (hf : f.Avail) (S : Sense R p I) :
    f.Admits S (f.scuts p) :=
  (hf p).admits S

lemma comp (hf : f.Avail) (hg : g.Avail) : (f.comp g).Avail :=
  avail_comp.mpr ⟨hf,hg⟩

lemma left (hf : f.Avail) (w : Wrd I) : (f.left w).Avail :=
  fun p => (hf p).left w

lemma right (hf : f.Avail) (w : Wrd I) : (f.right w).Avail :=
  fun p => (hf p).right w

lemma tensor (hf : f.Avail) (hl : l.Avail) : (f.tensor l).Avail :=
  fun p => (hf p).tensor (hl p)

lemma reaxis (hf : f.Avail) {σ : I → J} (hσ : Function.Injective σ) :
    (f.reaxis σ).Avail :=
  fun p => (hf p).reaxis hσ

lemma of_box_eq (hf : f.Avail) (h : l.box = f.box) : l.Avail :=
  fun p => (hf p).of_box_eq h

end Avail

lemma availAt_iff_all : f.AvailAt p ↔ f.All (fun a => (atom a).AvailAt p) := by
  induction f <;> simp_all

lemma avail_iff_all : f.Avail ↔ f.All (fun a => (atom a).Avail) := by
  induction f <;> simp_all

end WOp
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
