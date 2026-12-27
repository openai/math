module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Reel
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Split

/-!
# Operations on a vertical axis
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Timepiece.Escapement

open Refinement Cast Ramp P2
open Category

variable {R : Realization} {p c : Nat.Primes} {z : ℝ} {n : ℕ}
variable {I : Type}
variable [R.World] [Fintype I] [LinearOrder I]
variable (A : Drama R z c p n) (B : Block z I)

namespace Drama

variable {s t : Act → State p I} {i : I} {w : Wet R p} {r r' : Act}
variable (v : Vertical s i w)

abbrev runOn (f : Hop (Cinema R) r r') : A.obj B (s r) ⟶ A.obj B (s r') :=
  (A.player B v).play f

@[reassoc]
theorem runOn_push (v' : Vertical t i w) (h : s ≤ t) (f : Hop (Cinema R) r r') :
    A.runOn B v f ≫ A.arr B (h r') = A.arr B (h r) ≫ A.runOn B v' f :=
  (A.player B v).nat (A.player B v') (fun x => A.arr B (h x))
    (fun g => (A.arr_comp B (v.mono g) _).trans (A.arr_comp B _ (v'.mono g)).symm) f

def batten (a : Seg) (lo hi : ℝ) : Subobject (A.obj B (s (win a))) :=
  imageSubobject (A.runOn B v (streak a lo hi))

theorem batten_push (v' : Vertical t i w) (h : s ≤ t) (a : Seg) (lo hi : ℝ) :
    (A.batten B v a lo hi).push (A.arr B (h _)) ≤ A.batten B v' a lo hi := by
  rw [batten, ← Subobject.image_comp, runOn_push _ _ _ v' h, Subobject.image_comp]
  exact Subobject.push_le_image ..

private theorem split_compl {C : Type*} [Category* C] [Abelian C] {X Y : C}
    {f : X ⟶ Y} {g : Y ⟶ X} (h : g ≫ f = 𝟙 _) :
    IsCompl (imageSubobject (f ≫ g)) (kernelSubobject f) := by
  have m : (f ≫ g) ≫ f = f := by rw [assoc, h, comp_id]
  have k : kernelSubobject f = kernelSubobject (f ≫ g) := by
    apply le_antisymm
    · rw [Subobject.kernel_comp]; exact Subobject.kernel_le_pull ..
    rw [show kernelSubobject f = kernelSubobject ((f ≫ g) ≫ f) by rw [m],
      Subobject.kernel_comp (f ≫ g)]
    exact Subobject.kernel_le_pull ..
  rw [k]
  exact Subobject.isCompl_image_kernel (by rw [← assoc, m])

theorem batten_compl {a b : Seg} (h : b.Pre a) :
    IsCompl (A.batten B v a b.lo b.hi)
      (kernelSubobject (A.arr B (v.mono (win_anti h.le)))) := by
  let V := A.player B v
  change IsCompl (imageSubobject (V.play (streak a b.lo b.hi)))
    (kernelSubobject (V.play (step (win_anti h.le))))
  rw [← clip_round, V.play_comp, ← clip_eq_step h.le]
  exact split_compl (by rw [← V.play_comp, Within.clip_back ⟨h.1.ge, h.2⟩, V.play_id])

variable (weights : I → Wet R p)

/-- Pass from arbitrary vertical variation to cube operations. -/
theorem lone_transfer (f : Hop (Cinema R) r r')
    (P : ∀ x y : State p I, (A.obj B x ⟶ A.obj B y) → Prop)
    (h : ∀ {l} (u : Vertical l i (weights i)), P _ _ (A.runOn B u f))
    {x y : I → Act} {g : Dance (Cinema R) x y} (q : Lone i f g) :
    P _ _ ((A.production B weights).fire g) := by
  refine Lone.elim ?_ q
  intro a
  rw [Stage.fire_solo]
  exact h (State.mount_vertical weights a i)

theorem pane_transfer (box : I → Seg) (lo hi : ℝ)
    (P : ∀ x : State p I, Subobject (A.obj B x) → Prop)
    (h : ∀ {l} (u : Vertical l i (weights i)), P _ (A.batten B u (box i) lo hi)) :
    P _ (imageSubobject (A.pane B weights box i lo hi)) := by
  let P' : ∀ x y : State p I, (A.obj B x ⟶ A.obj B y) → Prop :=
    fun _ y f => P y (imageSubobject f)
  exact A.lone_transfer B weights (streak (box i) lo hi) P' (fun u => h u)
    (solo_spin (x := screen box) (i := i) _)

end Drama

end BSD.P3.Timepiece.Escapement

end OAI.NumberTheory.BirchSwinnertonDyer
