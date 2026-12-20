module

public import OAI.NumberTheory.BSD.C02.PriceSpace.Defs

/-!
# Products of row models; constructing realizers

Ordinary products realize a separating family of tests in a single model.
Another use will be to realize completions by sequences in a dense subalgebra.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02

universe u
variable {I : Type u} {K S : Type} [Field K]
variable {a : Atmos I K} {c : Catalog S}
variable {A B : Row I} {R : Rack c} {J : Type (max 1 u)}

namespace RowModel
variable (F : J → RowModel a)

/-- Product row model. -/
def pi : RowModel a where
  V A := ∀ j, (F j).V A
  map m :=
    { toFun := fun x j => (F j).map m (x j)
      map_zero' := funext (fun _ => map_zero _)
      map_add' := fun _ _ => funext (fun _ => map_add ..) }
  one_map x := funext (fun j => (F j).one_map (x j))
  mul_map _ _ x := funext (fun j => (F j).mul_map _ _ (x j))
  add_map _ _ x := funext (fun j => (F j).add_map _ _ (x j))

def piSub (X : ∀ j, (F j).Sub A) : (pi F).Sub A where
  carrier := {x | ∀ j, x j ∈ X j}
  zero_mem' j := (X j).zero_mem
  add_mem' hx hy j := (X j).add_mem (hx j) (hy j)
  neg_mem' hx j := (X j).neg_mem (hx j)

theorem mem_piSub (X : ∀ j, (F j).Sub A) (x : (pi F).V A) :
    x ∈ piSub F X ↔ ∀ j, x j ∈ X j := Iff.rfl

theorem piSub_le {X Y : ∀ j, (F j).Sub A} :
    piSub F X ≤ piSub F Y ↔ ∀ j, X j ≤ Y j := by
  classical
  constructor
  · intro h j x hx
    let y := Function.update (fun j => (0 : (F j).V A)) j x
    have hy : y ∈ piSub F X := by
      intro i
      by_cases e : i = j
      · subst i; simpa [y]
      · simp [y, e]
    simpa [y] using (h hy j)
  · exact fun h _ hx j => h j (hx j)

theorem inf_piSub (X Y : ∀ j, (F j).Sub A) :
    piSub F X ⊓ piSub F Y = piSub F (fun j => X j ⊓ Y j) := by
  ext
  simp only [AddSubgroup.mem_inf, mem_piSub, forall_and]

theorem sup_piSub (X Y : ∀ j, (F j).Sub A) :
    piSub F X ⊔ piSub F Y = piSub F (fun j => X j ⊔ Y j) := by
  apply le_antisymm
  · exact sup_le ((piSub_le F).mpr (fun _ => le_sup_left))
      ((piSub_le F).mpr (fun _ => le_sup_right))
  · intro z hz
    choose x hx y hy e using fun j => AddSubgroup.mem_sup.mp (hz j)
    exact AddSubgroup.mem_sup.mpr ⟨x, hx, y, hy, funext e⟩

theorem im_piSub (m : Mat a B A) (X : ∀ j, (F j).Sub A) :
    (pi F).im m (piSub F X) = piSub F (fun j => (F j).im m (X j)) := by
  ext y
  rw [mem_im, mem_piSub]
  constructor
  · rintro ⟨x,hx,rfl⟩ j
    exact ⟨_, hx j, rfl⟩
  · intro h
    choose x hx he using fun j => ((F j).mem_im ..).mp (h j)
    exact ⟨x, hx, funext he⟩

theorem pre_piSub (m : Mat a B A) (Y : ∀ j, (F j).Sub B) :
    (pi F).pre m (piSub F Y) = piSub F (fun j => (F j).pre m (Y j)) := rfl

theorem sum_piSub (X : ∀ j, (F j).Sub A) (Y : ∀ j, (F j).Sub B) :
    (pi F).sum (piSub F X) (piSub F Y) = piSub F (fun j => (F j).sum (X j) (Y j)) := by
  unfold sum
  rw [pre_piSub, pre_piSub, inf_piSub]

theorem act_piSub (g : Change a A B) (X : ∀ j, (F j).Sub A) :
    (pi F).act g (piSub F X) = piSub F (fun j => (F j).act g (X j)) :=
  im_piSub ..

theorem pr_piSub (X : ∀ j, (F j).Sub (A+B)) :
    (pi F).pr (piSub F X) = piSub F (fun j => (F j).pr (X j)) :=
  im_piSub ..

theorem res_piSub (X : ∀ j, (F j).Sub (A+B)) :
    (pi F).res (piSub F X) = piSub F (fun j => (F j).res (X j)) := rfl

theorem stable_piSub {X : ∀ j, (F j).Sub A} (h : ∀ j, (F j).Stable (X j)) :
    (pi F).Stable (piSub F X) := by
  intro _ hc
  rw [im_piSub, piSub_le]
  exact fun j => h j hc

end RowModel

namespace WOps

variable [CharZero K] [a.Air]

/-- A test of the row algebra by subgroups in a model. -/
structure Tester (W : WOps a c) (R : Rack c) where
  F : RowModel a
  eval {A : Row I} : W R A → F.Sub A
  stable {A : Row I} (x : W R A) : F.Stable (eval x)
  zero_im {A B : Row I} (m : Mat a B A) : m.Integral → F.im m (eval 0) ≤ eval 0
  inf {A : Row I} (x y : W R A) : eval (x ⊓ y) = eval x ⊓ eval y
  sup {A : Row I} (x y : W R A) : eval (x ⊔ y) = eval x ⊔ eval y
  act {A B : Row I} (g : Change a A B) (x : W R A) : eval (W.act g x) = F.act g (eval x)
  sum {A B : Row I} (h : Row.Match a.U A B) (x : W R A) (y : W R B) :
    eval (W.sum h x y) = F.sum (eval x) (eval y)
  pr {A B : Row I} (h : Row.Match a.U A B) (z : W R (A+B)) : eval (W.pr h z) = F.pr (eval z)
  res {A B : Row I} (h : Row.Match a.U A B) (z : W R (A+B)) : eval (W.res h z) = F.res (eval z)

variable {W : WOps a c}

namespace Tester

open RowModel in
def piTest (t : J → W.Tester R) : W.Tester R where
  F := RowModel.pi (fun j => (t j).F)
  eval x := piSub _ (fun j => (t j).eval x)
  stable x := stable_piSub _ (fun j => (t j).stable x)
  zero_im m hm := by
    rw [im_piSub, piSub_le]
    exact fun j => (t j).zero_im m hm
  inf x y := by simp only [Tester.inf, inf_piSub]
  sup x y := by simp only [Tester.sup, sup_piSub]
  act g x := by simp only [Tester.act, act_piSub]
  sum h x y := by simp only [Tester.sum, sum_piSub]
  pr h z := by simp only [Tester.pr, pr_piSub]
  res h z := by simp only [Tester.res, res_piSub]

def realizer (t : W.Tester R) (h : ∀ {A : Row I} (x y : W R A), t.eval x ≤ t.eval y → x ≤ y) :
    W.Realizer R where
  F := t.F
  Rel x X := t.eval x = X
  total x := ⟨_,rfl⟩
  sep hx hy hk := h _ _ (by rwa [hx, hy])
  orig _ := t.eval 0
  orig_im := t.zero_im
  stable hx := by rw [← hx]; exact t.stable _
  rel_zero _ := rfl
  rel_inf hx hy := by rw [t.inf, hx, hy]
  rel_sup hx hy := by rw [t.sup, hx, hy]
  rel_act _ _ _ hx := by rw [t.act, hx]
  rel_sum _ _ _ _ _ hx hy := by rw [t.sum, hx, hy]
  rel_pr _ _ _ hz := by rw [t.pr, hz]
  rel_res _ _ _ hz := by rw [t.res, hz]

end Tester

theorem Realizer.of_tests
    (h : ∀ {A : Row I} (x y : W R A), (∀ t : W.Tester R, t.eval x ≤ t.eval y) → x ≤ y) :
    Nonempty (W.Realizer R) := by
  -- restrict to a small family
  let D := Σ A : Row I, {p : W R A × W R A // ¬ p.1 ≤ p.2}
  have key (p : D) : ∃ t : W.Tester R, ¬ t.eval p.2.val.1 ≤ t.eval p.2.val.2 := by
    exact not_forall.mp (mt (h _ _) p.2.property)
  choose t ht using key
  refine ⟨(Tester.piTest t).realizer ?_⟩
  intro A x y hxy
  by_contra n
  let p : D := ⟨A, ⟨(x,y), n⟩⟩
  exact ht p ((RowModel.piSub_le _).mp hxy p)

end WOps
end OAI.NumberTheory.BSD.C02
