module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SpinShape

/-!
# Cutoff compatibility for moving a word of coefficients across an edge

All cutoff variables are **logs** in physical units.

* `Spoke.CanShift w l a b`: moving a letter across `w` (leaf→root);
  `CanSwitch` for positives, `CanReverse` (in the opposite direction)
  for negatives. `Spoke.Switch w x y`: moving a word.
* `Wrd.Rise x y`: monotone cutoff change (for a dual letter this means
  cutoff **decreases**).
* `Aster.Switch A B x y`: moving across an arrow A to B
  (use with A ≤ B). Same-root case is `Wrd.Rise`.
* All word switches here are specializations of
  `Wrd.Match r x y`: pointwise matching.
* `s.stage a`: place a given word at given cutoffs.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4

namespace WW

variable {L : Type}

/-- Unary word obtained by specifying cutoffs in a word. -/
@[instance_reducible] def stage (s : WW L) (a : L → ℝ) : Wrd Unit :=
  s.map fun t => ((),a t)

variable (s t : WW L) (a : L → ℝ)

@[simp] lemma stage_base (k) : (base k).stage a = base k := rfl

@[simp] lemma stage_atom (l m) : (atom l m).stage a = .ins l () (a m) := rfl

@[simp] lemma stage_mul : (s * t).stage a = s.stage a * t.stage a := rfl

@[simp] lemma stage_one : (1 : WW L).stage a = 1 := rfl

@[simp] lemma stage_map {M : Type} (f : M → L) (u : WW M) :
    (u.map f).stage a = u.stage (a ∘ f) := map_map ..

@[simp] lemma bare_stage : (s.stage a).bare = s.bare := bare_map ..

lemma reaxis_stage {I : Type} (i : I) :
    (s.stage a).reaxis (fun _ => i) = s.map (fun t => (i,a t)) := map_map ..

end WW
namespace Wrd

/-- Same word shape with related cutoffs. -/
inductive Match (r : Letter → ℝ → ℝ → Prop) : Wrd Unit → Wrd Unit → Prop where
  | base (s) : Match r (.base s) (.base s)
  | ins {l : Letter} {a b : ℝ} :
      r l a b → Match r (.ins l () a) (.ins l () b)
  | mul {x y x' y'} :
      Match r x y → Match r x' y' → Match r (x*x') (y*y')

namespace Match

variable {r q : Letter → ℝ → ℝ → Prop} {x y : Wrd Unit}

@[simp] lemma one : Match r 1 1 := .base _

lemma imp (h : Match r x y) (hr : ∀ l a b, r l a b → q l a b) : Match q x y := by
  induction h with
  | base s => exact .base s
  | ins h => exact .ins (hr _ _ _ h)
  | mul _ _ ih ih' => exact .mul ih ih'

lemma bare_eq (h : Match r x y) : x.bare = y.bare := by
  induction h <;> simp_all

lemma shape_eq (h : Match r x y) : x.ι = y.ι := congrArg (@WW.ι Unit) h.bare_eq

lemma stage {L : Type} (s : WW L) (a b : L → ℝ)
    (h : s.All fun l m => r l (a m) (b m)) :
    Match r (s.stage a) (s.stage b) := by
  induction s with
  | base => exact .base _
  | atom =>
    rw [WW.all_atom] at h
    exact .ins h
  | mul _ _ ih ih' =>
    rw [WW.all_mul] at h
    exact .mul (ih h.1) (ih' h.2)

lemma exists_word (h : Match r x y) :
    ∃ s : WW (ℝ × ℝ), (s.All fun l t => r l t.1 t.2) ∧
      x = s.stage Prod.fst ∧ y = s.stage Prod.snd := by
  induction h with
  | base a => exact ⟨.base a, by simp,rfl,rfl⟩
  | @ins l a b h => exact ⟨.atom l (a,b),by simpa,rfl,rfl⟩
  | mul _ _ ih ih' =>
    obtain ⟨s,hs,rfl,rfl⟩ := ih
    obtain ⟨t,ht,rfl,rfl⟩ := ih'
    exact ⟨s*t,by rw [WW.all_mul]; exact ⟨hs,ht⟩,rfl,rfl⟩

end Match
end Wrd

/-- Monotone cutoff change according to sign. -/
def Letter.CanRise (l : Letter) (a b : ℝ) : Prop :=
  if l.neg then b ≤ a else a ≤ b

namespace Wrd

abbrev Rise (x y : Wrd Unit) := Match Letter.CanRise x y

lemma rise_refl (x : Wrd Unit) : Rise x x := by
  induction x with
  | base => exact .base _
  | ins => exact .ins (by simp [Letter.CanRise])
  | mul _ _ hx hy => exact .mul hx hy

end Wrd

namespace Spoke

/-- Cutoff condition for moving a single letter across a spoke. -/
def CanShift (w : Spoke) (l : Letter) (a b : ℝ) : Prop :=
  if l.neg then w.CanReverse b a else w.CanSwitch a b

/-- Word cutoff condition for changing root across a spoke (leaf→root). -/
abbrev Switch (w : Spoke) (x y : Wrd Unit) := Wrd.Match w.CanShift x y

variable {w w' : Spoke} {a b : ℝ} {l : Letter} {x y : Wrd Unit}

lemma CanShift.shrink (h : w.CanShift l a b) (hw : w' ≤ w) : w'.CanShift l a b := by
  unfold CanShift at *
  split at h <;> simp_all
  · exact h.shrink hw
  · exact h.shrink hw

lemma Switch.shrink (h : w.Switch x y) (hw : w' ≤ w) : w'.Switch x y :=
  h.imp fun _ _ _ h => h.shrink hw

end Spoke
end BSD.P4

namespace BSD.P3.Stars.Aster
open P4 P2

variable {ι G : Type}

/-- Cutoff condition for moving a single letter. For positives agrees with
`CanSwitch`. -/
structure CanShift (A B : Aster ι G) (l : Letter) (a b : ℝ) : Prop where
  same : A.root = B.root → l.CanRise a b
  move : A.root ≠ B.root → ∀ g t, 0 < B.wind A.root g t →
    if l.neg then B.wind A.root g t ≤ Real.exp a ∧ b - t ≤ a
    else Real.exp t * B.wind A.root g t ≤ Real.exp b ∧ a + t ≤ b

/-- Word cutoff condition for moving from `A` to `B`. -/
abbrev Switch (A B : Aster ι G) (x y : Wrd Unit) := Wrd.Match (A.CanShift B) x y

variable {A B : Aster ι G} {l : Letter} {a b : ℝ} {x y : Wrd Unit}

@[simp] lemma canShift_plus (P : Primary) :
    A.CanShift B (.plus P) a b ↔ A.CanSwitch B a b :=
  ⟨fun h => ⟨h.same,h.move⟩,fun h => ⟨h.same,h.move⟩⟩

lemma canShift_same (e : A.root = B.root) :
    A.CanShift B l a b ↔ l.CanRise a b :=
  ⟨fun h => h.same e,fun h => ⟨fun _ => h, fun n => (n e).elim⟩⟩

lemma switch_same (e : A.root = B.root) :
    A.Switch B x y ↔ Wrd.Rise x y :=
  ⟨fun h => h.imp fun _ _ _ => (canShift_same e).mp,
   fun h => h.imp fun _ _ _ => (canShift_same e).mpr⟩

lemma CanSwitch.plus (h : A.CanSwitch B a b) (P : Primary) :
    A.Switch B (.ins (.plus P) () a) (.ins (.plus P) () b) :=
  .ins ((canShift_plus _).mpr h)

variable {A B : Aster ι GQ}

lemma canShift_move (ne : A.root ≠ B.root) :
    A.CanShift B l a b ↔ (B.spoke A.root).CanShift l a b := by
  constructor
  · intro h
    have h := h.move ne
    unfold Spoke.CanShift
    split <;> simp_all only [ite_true] <;> exact h
  · intro h
    refine ⟨fun e => (ne e).elim, ?_⟩
    intro _ g t hp
    unfold Spoke.CanShift at h
    split <;> simp_all only [ite_true] <;> exact h g t hp

lemma switch_move (ne : A.root ≠ B.root) :
    A.Switch B x y ↔ (B.spoke A.root).Switch x y :=
  ⟨fun h => h.imp fun _ _ _ => (canShift_move ne).mp,
   fun h => h.imp fun _ _ _ => (canShift_move ne).mpr⟩

variable {A B : Aster ι Unit}

@[simp] lemma canShift_uniform :
    A.uniform.CanShift B.uniform l a b ↔ A.CanShift B l a b :=
  ⟨fun h => ⟨h.same,fun n _ => h.move n 1⟩,
   fun h => ⟨h.same,fun n _ => h.move n ()⟩⟩

@[simp] lemma switch_uniform :
    A.uniform.Switch B.uniform x y ↔ A.Switch B x y :=
  ⟨fun h => h.imp fun _ _ _ => canShift_uniform.mp,
   fun h => h.imp fun _ _ _ => canShift_uniform.mpr⟩

end BSD.P3.Stars.Aster

end OAI.NumberTheory.BirchSwinnertonDyer
