module

public import OAI.NumberTheory.EllipticRank.IPC.Beam
public import OAI.NumberTheory.EllipticRank.LEX.Skim

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems _root_.OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

def Mist {A : Type} [AddCommGroup A] (x y : E.Ω → A) : Prop :=
  ∀ (τ : E.Trace) (d : ℝ), τ.May (tap (x-y) d) 0

namespace Mist

variable {A : Type} [AddCommGroup A] {x y z v : E.Ω → A}

lemma refl (x : E.Ω → A) : Mist x x :=
  fun _ _ => .le (Test.exact_le.mpr (by rw [sub_self]; exact fun _ _ _ => rfl))

lemma symm (h : Mist x y) : Mist y x :=
  fun τ d => (h τ d).down (by
    rw [← neg_sub]
    exact Test.exact_le.mpr fun _ _ a => congrArg Neg.neg (a.eq le_rfl))

lemma trans (h : Mist x y) (j : Mist y z) : Mist x z := by
  intro τ d
  have p := (h τ d).add (j τ d)
  rw [add_zero] at p
  exact p.down (by rw [show x-z = (x-y)+(y-z) by abel]; exact Test.tap_add Test.fst_le Test.snd_le)

lemma add (h : Mist x y) (j : Mist z v) : Mist (x+z) (y+v) := by
  intro τ d
  have p := (h τ d).add (j τ d)
  rw [add_zero] at p
  exact p.down (by
    rw [show x+z-(y+v) = (x-y)+(z-v) by abel]; exact Test.tap_add Test.fst_le Test.snd_le)

lemma sub (h : Mist x y) (j : Mist z v) : Mist (x-z) (y-v) := by
  intro τ d
  have p := (h τ d).add (j τ d)

  rw [add_zero] at p
  exact p.down (by
    rw [show x-z-(y-v) = (x-y)-(z-v) by abel]; exact Test.tap_sub Test.fst_le Test.snd_le)

lemma may (h : Mist x y) (τ : E.Trace) (d) : τ.May (tap x d) (tap y d) :=
  ((h τ d).up Test.nonneg).keep.down (Test.tap_of_sub _ Test.snd_le Test.fst_le)

lemma H (h : Mist x y) {τ : E.Trace} {G} (g : τ.Good G)
    (lx : τ.Live G x) (ly : τ.Live G y) : τ.H G x = τ.H G y :=
  le_antisymm
    (by simpa using g.H_compare lx ly ((h.may τ 1).up Test.snd_le))
    (by simpa using g.H_compare ly lx ((h.symm.may τ 1).up Test.snd_le))

lemma tap (h : Mist x y) {τ : E.Trace} {d e : ℝ} {G}
    (p : τ.May (tap y d) G e) : τ.May (tap x d) G e := by simpa using (h.may τ d).trans p

end Mist

variable {α β γ : Shape P.g}

namespace Ready

lemma typed_zip (R : D.Ready) {x y} (hx : D.machine.Typed α x) (hy : D.machine.Typed β y) :
    D.machine.Typed (α.prod β) (zip x y) := by
  let c : Bool → Shape P.g := fun b => cond b β α
  let z : ∀ b, E.Ω → (c b).Label
    | false => x
    | true => y
  exact R.works.typed_map (R.works.typed_pi (α := c) (x := z)
    (by rintro (_|_); exact hx; exact hy))
    (β := α.prod β) ((LinearMap.proj false).prod (LinearMap.proj true))

lemma T_map (R : D.Ready) (f) {x} (hx : D.machine.Typed α x) (a : α.Hom β) :
    Mist (D.machine.T f β (fun w r => a (x w r)))
      (fun w r => a (D.machine.T f α x w r)) :=
  fun τ d => R.works.linearity f hx a d τ

lemma T_left (R : D.Ready) (f) {x} (h : D.machine.Typed (α.prod β) x) :
    Mist (D.machine.T f _ (left x)) (left (D.machine.T f _ x)) :=
  R.T_map f h (β := α) (LinearMap.fst ..)

lemma T_right (R : D.Ready) (f) {x} (h : D.machine.Typed (α.prod β) x) :
    Mist (D.machine.T f _ (right x)) (right (D.machine.T f _ x)) :=
  R.T_map f h (β := β) (LinearMap.snd ..)

variable {x y : E.Ω → α.Label}

lemma typed_add (R : D.Ready) (hx : D.machine.Typed α x) (hy : D.machine.Typed α y) :
    D.machine.Typed α (x + y) :=
  R.works.typed_map (R.typed_zip hx hy) (β := α) (LinearMap.fst .. + LinearMap.snd ..)

lemma typed_sub (R : D.Ready) (hx : D.machine.Typed α x) (hy : D.machine.Typed α y) :
    D.machine.Typed α (x - y) :=
  R.works.typed_map (R.typed_zip hx hy) (β := α) (LinearMap.fst .. - LinearMap.snd ..)

lemma T_add (R : D.Ready) (f) (hx : D.machine.Typed α x) (hy : D.machine.Typed α y) :
    Mist (D.machine.T f α (x + y)) (D.machine.T f α x + D.machine.T f α y) := by
  have h := R.typed_zip hx hy
  let a : (α.prod α).Hom α := LinearMap.fst .. + LinearMap.snd ..
  have i := R.T_map f h a
  have eq (z : E.Ω → (α.prod α).Label) :
      (fun w r => a (z w r)) = left z + right z := rfl
  rw [eq,eq] at i
  exact i.trans (((R.T_left f h).add (R.T_right f h)).symm)

lemma T_sub (R : D.Ready) (f) (hx : D.machine.Typed α x) (hy : D.machine.Typed α y) :
    Mist (D.machine.T f α (x - y)) (D.machine.T f α x - D.machine.T f α y) := by
  have h := R.typed_zip hx hy
  let a : (α.prod α).Hom α := LinearMap.fst .. - LinearMap.snd ..
  have i := R.T_map f h a
  have eq (z : E.Ω → (α.prod α).Label) :
      (fun w r => a (z w r)) = left z - right z := rfl
  rw [eq,eq] at i
  exact i.trans (((R.T_left f h).sub (R.T_right f h)).symm)

end Ready
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
