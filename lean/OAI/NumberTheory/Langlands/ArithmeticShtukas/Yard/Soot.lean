module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Boat.Dish.Ash
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Fleet.Mess

/-!
# Action on clearance quotient
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard

open scoped Ac
open LatticeModifications Coat Cloud

variable [Wires.ExtensionKit.{0,0}]

namespace Boat.Pier

variable {q : Boat} {w : Height} {ι : Type} [Fintype ι]
variable {x : ι → q.Dish w} (p : Pier x)

lemma ash_proj (j) : (p.bp.proj j).push p.gather.ash ≤ (x j).ash :=
  Dish.reads_ash (p.projD j) (p.projA j)

lemma ash_incl (j) : (p.bp.incl j).push (x j).ash ≤ p.gather.ash :=
  Dish.reads_ash (p.inclD j) (p.inclA j)

omit [Wires.ExtensionKit] in
lemma decompose {C : Ac.{0}} [Abel C] {X : ι → C} (b : BiproData X)
    {s : Sb b.obj} {t : ∀ j, Sb (X j)}
    (proj : ∀ j, (b.proj j).push s ≤ t j)
    (incl : ∀ j, (b.incl j).push (t j) ≤ s)
    (y) : y ∈ s ↔ ∀ j, b.proj j y ∈ t j := by
  refine ⟨fun h j => proj j ⟨_,h,rfl⟩, fun h => ?_⟩
  rw [← Mor.aid_apply y, ← b.total, Mor.sum_apply]
  exact s.sum_mem (fun j _ => incl j ⟨_,h j,by rw [Mor.seq_apply]⟩)

lemma ash_mem (y) :
    y ∈ p.gather.ash ↔ ∀ j, p.bp.proj j y ∈ (x j).ash :=
  decompose p.bp p.ash_proj p.ash_incl y

end Boat.Pier

namespace Fleet

variable (q : Fleet) (w : Height)

abbrev JM (a : q.PP) : Sb (q.Hall w a) := (q.table w a).ash

lemma JM_mem (a) (x) :
    x ∈ q.JM w a ↔ ∀ j, (q.racks w a).proj j x ∈
      q.J w (a.term j).aux (a.term j).g :=
  (q.pier w a).ash_mem x

variable {a b : q.PP}

omit [Wires.ExtensionKit] in
private lemma step {C : Ac.{0}} [Abel C] {X Y Z : C} {s : Sb Z}
    {g : Mor X Y} {u v : Mor Y Z} {x x'}
    (h : u (g x) - v (g x') ∈ s) : (g ≫ₐ u) x - (g ≫ₐ v) x' ∈ s := by
  rwa [Mor.seq_apply, Mor.seq_apply]

lemma NearM.action {q : Fleet} {w : Height} {a b : q.PP} {c d : q.EMat w a b}
    (p : q.NearM w c d) {x x'} (h : x - x' ∈ q.JM w a) :
    q.action w c x - q.action w d x' ∈ q.JM w b := by
  apply (q.JM_mem ..).mpr
  intro k
  erw [Mor.map_sub, ← Mor.seq_apply, ← Mor.seq_apply,
    q.action_proj, q.action_proj, Mor.sum_apply, Mor.sum_apply, ← Finset.sum_sub_distrib]
  apply Sb.sum_mem
  intro j _
  have hj := (q.JM_mem ..).mp h j
  erw [Mor.map_sub] at hj
  exact step ((p j k).act (add_sub_cancel (a.term j).g (b.term k).g) hj)

lemma action_JM (c : q.EMat w a b) :
    (q.action w c).push (q.JM w a) ≤ q.JM w b := by
  rintro _ ⟨x,h,rfl⟩
  simpa using (q.nearM_refl w a b c).action (x := x) (x' := 0) (by simpa)

variable {q w}

lemma NearM.range {c d : q.EMat w a b} (p : q.NearM w c d) :
    (q.action w c - q.action w d).range ≤ q.JM w b := by
  rintro _ ⟨x,rfl⟩
  rw [Mor.sub_apply]
  exact p.action (by simp)

end Fleet
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
