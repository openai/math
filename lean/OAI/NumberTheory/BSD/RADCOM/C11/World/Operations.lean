module
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Letter
public import OAI.NumberTheory.BSD.RADCOM.C11.Word.Equiv
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.UnivLaws

/-!
# Operations on scalar word families

* `pull`: reparametrize probes.
* `group`: replace the letter by a word;
  word charts transported via `Chart.repart`.

Both preserve all word laws. For coherence under grouping we use
column box compatibility of repartitioning and tensor identities for
the relevant arrows.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet C11.Word

variable {C : Sheet} [C.Tensor] {W : C.Ob}

section
variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Sheet.Ob.Col

theorem rename_flatten (A : ((W.word J).word I).Col)
    (e : I × J ≃ K) (a : K ≃ L) :
    (A.flatten e).rename a = A.flatten (e.trans a) := by
  rw [rename, flatten, repart_repart]
  exact repart_congr _ (groupTen_reTen (fun _ => W) a e)

theorem flatten_rename (A : ((W.word J).word K).Col)
    (a : K ≃ I) (e : I × J ≃ L) :
    (A.rename a).flatten e = A.flatten ((renameCoord a J).trans e) := by
  rw [rename, flatten, repart_repart]
  exact repart_congr _ (reTen_groupTen (fun _ => W) e a)

theorem flatten_rename_refl (A : ((W.word J).word K).Col) (a : K ≃ I) :
    (A.rename a).flatten (.refl _) = (A.flatten (.refl _)).rename (renameCoord a J) := by
  rw [flatten_rename, rename_flatten]

theorem flatten_box (A : ((W.word J).word K).Col)
    (B : ((W.word J).word L).Col) (e : K ⊕ L ≃ I) :
    flatten (((W.word J).wordBox e).box A B) (.refl _) =
      (W.wordBox (splitCoord e J)).box (A.flatten (.refl _)) (B.flatten (.refl _)) := by
  apply repart_columnBox
  exact splitTen_groupTen (fun _ => W) (.refl _) e (splitCoord e J) (.refl _) (.refl _)
    (fun _ _ => rfl) (fun _ _ => rfl)

theorem flatten_asWord (A : (W.word J).Col) :
    A.asWord.flatten (.refl _) = A.rename (unaryCoord J) :=
  -- stack part transport uses different bases that are equal;
  -- compare by inclusions
  eq_of_inc rfl rfl fun i => congrArg (A.inc i ⊚ ·)
    (groupTen_unique_left (fun _ => W) (.refl _) () (unaryCoord J) (fun _ => rfl))

end Sheet.Ob.Col
end

namespace C11
variable {U V : Type}

def Corr.pull (c : Corr U) (f : V → U) : Corr V where
  val p := c.val (f ∘ p)

namespace Words

theorem ext {w v : Words W U}
    (h : ∀ {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (p : I → U),
      w.chart p = v.chart p) : w = v := by
  cases w; cases v
  congr
  funext _ _ _ _ p; exact h p

def pull (w : Words W U) (f : V → U) : Words W V where
  chart p := w.chart (f ∘ p)

theorem pull_letter (w : Words W U) (f : V → U) (p : V) :
    (w.pull f).letter p = w.letter (f p) := rfl

variable {w : Words W U}

theorem ZeroTotal.pull (h : w.ZeroTotal) (f : V → U) :
    (w.pull f).ZeroTotal :=
  fun p => h (f ∘ p)

theorem Nonpos.pull (h : w.Nonpos) (f : V → U) :
    (w.pull f).Nonpos :=
  fun p => h (f ∘ p)

theorem Scalars.pull {K : Type*} [Field K] [C.Linear K]
    (h : w.Scalars K) (f : V → U) :
    (w.pull f).Scalars K :=
  fun p => h (f ∘ p)

variable [C.Length] [C.Rectangle]

theorem Law.pull (h : w.Law) (f : V → U) : (w.pull f).Law where
  law p := h.law (f ∘ p)
  columns p := h.columns (f ∘ p)
  reg p q := h.reg (f ∘ p) (f ∘ q)
  rename' e p := h.rename' e (f ∘ p)
  boxed' e p := h.boxed' e (f ∘ p)

theorem Spectator.pull [Zero U] [Zero V] (h : w.Spectator)
    (f : V → U) (hz : f 0 = 0) : (w.pull f).Spectator where
  zero {I} _ _ _ := by
    rw [show (w.pull f).chart (I := I) 0 = w.chart 0 from
      congrArg (w.chart (I := I)) (show f ∘ (0 : I → V) = 0 from funext (fun _ => hz))]
    exact h.zero
  cyl' {_} _ _ _ {_} _ _ _ {K} _ _ _ e p hi hp := by
    rw [show (w.pull f).chart (I := K) 0 = w.chart 0 from
      congrArg (w.chart (I := K)) (show f ∘ (0 : K → V) = 0 from funext (fun _ => hz))]
    exact h.cyl' e (f ∘ p) hi (funext fun k => (congrArg f (congrFun hp k)).trans hz)

end Words

theorem Vis.Valid.pull {v : Vis W} {w : Words W U}
    (h : v.Valid w) (f : V → U) : v.Valid (w.pull f) :=
  ⟨fun {_ _ _ _ p} => h.reg (p := f ∘ p), h.le, h.inf, h.sup⟩

variable (J : Type) [Fintype J] [DecidableEq J] [Nonempty J]

def Corr.group (c : Corr U) : Corr (J → U) where
  val p := c.val (Function.uncurry p)

def Vis.group (v : Vis W) : Vis (W.word J) where
  mem A := v.mem (A.flatten (.refl _))

namespace Words

def group (w : Words W U) : Words (W.word J) (J → U) where
  chart p := (w.chart (Function.uncurry p)).repart
    (W.wordGroup_on (.refl _)) (W.wordGroup_iso (.refl _))

variable {J}

theorem group_D (w : Words W U) {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (p : I → J → U) (A : ((W.word J).word I).Col) :
    ((w.group J).chart p).D A =
      (w.chart (Function.uncurry p)).D (A.flatten (.refl _)) := rfl

theorem restriction_group (w : Words W U) {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (p : I → J → U) :
    ((w.group J).chart p).Restriction (w.chart (Function.uncurry p))
      (fun A => Ob.Col.flatten A (.refl _)) :=
  Chart.restriction_repart ..

variable {w : Words W U} (J)

theorem ZeroTotal.group (h : w.ZeroTotal) : (w.group J).ZeroTotal :=
  fun p A => h (Function.uncurry p) (A.flatten (.refl _))

theorem Nonpos.group (h : w.Nonpos) : (w.group J).Nonpos :=
  fun {_ _ _ _} p {A} => h (Function.uncurry p) (A := A.flatten (.refl _))

theorem Scalars.group {K : Type*} [Field K] [C.Linear K]
    (h : w.Scalars K) : (w.group J).Scalars K :=
  fun {_ _ _ _} p {_} _ a => (w.restriction_group p).integral.mp (h _ trivial a)

variable [C.Length] [C.Rectangle]

theorem Law.group (h : w.Law) : (w.group J).Law where
  law p := (w.restriction_group p).law (h.law _)
  columns p := (h.columns (Function.uncurry p)).repart (h.law _) _ _
  reg p q A := h.reg (Function.uncurry p) (Function.uncurry q) (A.flatten (.refl _))
  rename' e p A _ := by
    change (((w.group J).chart p).D (A.rename e)).Same _
    rw [group_D, group_D, Ob.Col.flatten_rename_refl]
    exact h.rename _ _ _
  boxed' e p _ :=
    (w.restriction_group _).boxed (w.restriction_group _) (w.restriction_group p)
      (fun A B => Ob.Col.flatten_box A B e)
      (h.boxed (splitCoord e J) (Function.uncurry p))

theorem Spectator.group [Zero U] (h : w.Spectator) : (w.group J).Spectator where
  zero {_} _ _ _ {A} := h.zero (A := A.flatten (.refl _))
  cyl' e p _ hp := by
    change Chart.Cyl _ _ _ ((W.word J).wordBox e)
    intro A B a a' b b' ha ha' le hb hb' le' t
    rw [group_D, Ob.Col.flatten_box]
    exact h.cyl (splitCoord e J) (Function.uncurry p)
      (funext fun ij => congrFun (congrFun hp ij.1) ij.2)
      ha ha' le hb hb' le' t

theorem Law.group_letter (h : w.Law) (p : J → U) :
    ((w.group J).letter p).Same (w.chart p) := by
  intro A
  unfold Words.letter
  rw [Chart.unword_D, group_D, Ob.Col.flatten_asWord]
  exact h.rename ..

end Words

theorem Vis.Valid.group {v : Vis W} {w : Words W U}
    (h : v.Valid w) : (v.group J).Valid (w.group J) where
  reg {_} _ _ _ {p A} :=
    h.reg (p := Function.uncurry p) (A := A.flatten (.refl _))
  le {_} _ _ _ {A} := h.le (A := A.flatten (.refl _))
  inf {_} _ _ _ {A} := h.inf (A := A.flatten (.refl _))
  sup {_} _ _ _ {A} := h.sup (A := A.flatten (.refl _))

end C11
end OAI.NumberTheory.BSD.RADCOM
