module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Switch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WrdCtrl

/-!
# Parsing a bare tree

A controlled family can be partitioned into finitely many subfamilies
with fixed bare tree. Then `Script` parses all the words simultaneously
with fixed tree, letters, linear cutoffs.
`Duet` parses matching pairs of unary words.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

namespace WW

private inductive Head (L : Type)
| base (s : Shape)
| atom (a : Letter) (l : L)
| pair (x y : WW L)

private def head {L : Type} (x : WW L) : Head L :=
  WW.ind (motive := fun _ => _) Head.base Head.atom (fun x y _ _ => Head.pair x y) x

variable {L : Type}

lemma atom_inj {a b} {x y : L} (h : atom a x = atom b y) : a = b ∧ x = y :=
  Head.atom.inj (congrArg head h)

lemma prod_inj {x y x' y' : WW L} (h : x*y=x'*y') : x=x' ∧ y=y' :=
  Head.pair.inj (congrArg head h)

private lemma encoded {x y : WW L} (h : x = y) : head x = head y := congrArg _ h

lemma eq_base_of_bare_eq {x : WW L} {s} (h : x.bare = base s) : x = base s := by
  induction x with
  | base a =>
    obtain rfl : a = s := Head.base.inj (encoded h)
    rfl
  | atom => cases encoded h
  | mul => cases encoded h

lemma atom_of_bare_eq {x : WW L} {a} (h : x.bare = atom a ()) :
    ∃ l, x = atom a l := by
  induction x with
  | base => cases encoded h
  | atom =>
    rw [bare_atom] at h
    obtain ⟨rfl,_⟩ := atom_inj h
    exact ⟨_,rfl⟩
  | mul => cases encoded h

lemma prod_of_bare_eq {x : WW L} {s t} (h : x.bare = s * t) :
    ∃ y z, x = y * z ∧ y.bare = s ∧ z.bare = t := by
  induction x with
  | base => cases encoded h
  | atom => cases encoded h
  | mul =>
    rw [bare_mul] at h
    exact ⟨_,_,rfl,prod_inj h⟩

end WW

variable {α I : Type} {u : α → ℝ}

/-- A fixed tree. -/
inductive WrdCtrl.Script (u : α → ℝ) : (α → Wrd I) → Prop
  | base (s) : Script u (fun _ => .base s)
  | ins (a : Letter) (i : α → I) {c : α → ℝ}
    (lin : Lin u c) : Script u (fun k => .ins a (i k) (c k))
  | mul {x y} (hx : Script u x) (hy : Script u y) : Script u (fun k => x k * y k)

namespace WrdCtrl

variable {x : α → Wrd I}

lemma Script.ctrl (h : Script u x) : WrdCtrl u x := by
  induction h with
  | base => exact .const ..
  | ins a i lin => exact .ins a i lin
  | mul _ _ hx hy => exact hx.mul hy

lemma script_of_bare
    (rad : Lin u (fun k => (x k).radius))
    {s} (b : ∀ k, (x k).bare = s) : Script u x := by
  induction s generalizing x with
  | base t =>
    obtain rfl : x = _ := funext fun k => WW.eq_base_of_bare_eq (b k)
    exact .base _
  | atom a e =>
    cases e
    choose p hp using fun k => WW.atom_of_bare_eq (b k)
    obtain rfl : x = _ := funext hp
    exact Script.ins a (fun k => (p k).1) (rad.of_le (by simp))
  | mul s t ih ih' =>
    choose y z eq hy hz using fun k => WW.prod_of_bare_eq (b k)
    obtain rfl : x = _ := funext eq
    refine Script.mul (ih (rad.of_le ?_) hy) (ih' (rad.of_le ?_) hz) <;>
      intro k <;> rw [abs_of_nonneg (WW.radius_nonneg _)] <;>
      exact le_trans (by simp) (le_abs_self _)

lemma script (h : WrdCtrl u x) {s} (b : ∀ k, (x k).bare = s) : Script u x :=
  script_of_bare h.radius b

lemma cover_script (h : WrdCtrl u x) :
    ∃ (K : Type) (_ : Finite K) (A : K → Set α), (∀ k, ∃ j, k ∈ A j) ∧
      ∀ j, Script (fun k : A j => u k) (fun k => x k) := by
  refine ⟨_,h.bare,fun s => {k | (x k).bare = s.val},fun k => ⟨⟨_, k, rfl⟩,rfl⟩,fun s => ?_⟩
  exact (h.comp Subtype.val).script (s := s.val) (fun k => k.2)

end WrdCtrl

namespace Wrd.Match

open WW
variable {r : Letter → ℝ → ℝ → Prop}
variable {x y : Wrd Unit}

lemma ins_out {a : Letter} {c} (h : Match r (.ins a () c) y) :
    ∃ d, y = .ins a () d ∧ r a c d := by
  generalize e : Wrd.ins a () c = x at h
  cases h with
  | base => cases encoded e
  | ins he =>
    obtain ⟨rfl,t⟩ := atom_inj e
    cases t
    exact ⟨_,rfl,he⟩
  | mul => cases encoded e

lemma mul_out {z} (h : Match r (x*y) z) :
    ∃ x' y', z = x'*y' ∧ Match r x x' ∧ Match r y y' := by
  generalize e : x*y = t at h
  cases h with
  | base => cases encoded e
  | ins => cases encoded e
  | mul h h' =>
    obtain ⟨rfl,rfl⟩ := prod_inj e
    exact ⟨_,_,rfl,h,h'⟩

end Wrd.Match

namespace WrdCtrl

variable {x y : α → Wrd Unit} {r : α → Letter → ℝ → ℝ → Prop}

inductive Duet (u : α → ℝ) (r : α → Letter → ℝ → ℝ → Prop) :
    (α → Wrd Unit) → (α → Wrd Unit) → Prop
  | base (s) : Duet u r (fun _ => .base s) (fun _ => .base s)
  | ins (a : Letter) {c d : α → ℝ} (hc : Lin u c) (hd : Lin u d)
    (ok : ∀ k, r k a (c k) (d k)) :
    Duet u r (fun k => .ins a () (c k)) (fun k => .ins a () (d k))
  | mul {x y x' y'} (h : Duet u r x y) (h' : Duet u r x' y') :
    Duet u r (fun k => x k * x' k) (fun k => y k * y' k)

lemma Duet.src (h : Duet u r x y) : WrdCtrl u x := by
  induction h with
  | base => exact .const ..
  | ins _ hc => exact .ins _ _ hc
  | mul _ _ hx hy => exact hx.mul hy

lemma Duet.tgt (h : Duet u r x y) : WrdCtrl u y := by
  induction h with
  | base => exact .const ..
  | ins _ _ hd => exact .ins _ _ hd
  | mul _ _ hx hy => exact hx.mul hy

lemma Duet.matches_ (h : Duet u r x y) (k) : Wrd.Match (r k) (x k) (y k) := by
  induction h with
  | base => exact .base _
  | ins _ _ _ ok => exact .ins (ok k)
  | mul _ _ hx hy => exact hx.mul hy

lemma Script.duet_of_radius (hx : Script u x) (rad : Lin u (fun k => (y k).radius))
    (m : ∀ k, Wrd.Match (r k) (x k) (y k)) :
    Duet u r x y := by
  induction hx generalizing y with
  | base t =>
    obtain rfl : y = _ := funext fun k => WW.eq_base_of_bare_eq
      ((m k).bare_eq.symm.trans (WW.bare_base t))
    exact .base _
  | ins a i hc =>
    choose d eq ok using fun k => (m k).ins_out
    obtain rfl : y = _ := funext eq
    exact .ins a hc (rad.of_le (by simp)) ok
  | mul _ _ ih ih' =>
    choose z w eq hz hw using fun k => (m k).mul_out
    obtain rfl : y = _ := funext eq
    refine .mul (ih (rad.of_le ?_) hz) (ih' (rad.of_le ?_) hw) <;>
      intro k <;> rw [abs_of_nonneg (WW.radius_nonneg _)] <;>
      exact le_trans (by simp) (le_abs_self _)

lemma Script.duet (hx : Script u x) (hy : WrdCtrl u y)
    (m : ∀ k, Wrd.Match (r k) (x k) (y k)) :
    Duet u r x y :=
  hx.duet_of_radius hy.radius m

end WrdCtrl
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
