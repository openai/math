module

public import OAI.NumberTheory.Langlands.DG.Curry.Differential
public import OAI.NumberTheory.Langlands.DG.Shape.Equation.ValCycle
public import OAI.NumberTheory.Langlands.DG.Pointwise

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Curry

open Shape Shape.Box Diag

variable {K L : Shape} {D : DGCat} {f g h : K.Obj → Diag L D}


open CategoryTheory

abbrev InD (f : K.Obj → Diag L D) := MCData K (L ⤇ D) f
abbrev OutD (f : K.Obj → Diag L D) := MCData (K.tensor L) D (vertices f)

def Matches (x : InD f) (X : OutD f) : Prop := X.tau = total x.tau

theorem total_ker (p : Two f f) {i k j l} (a : K.edge i k) (ha : K.eps a = 0)
    (x : L.edge j l) : val (total p) (pair K L a x) = eval (val p a) x := by
  rw [total,flat_pair,map_add,LinearMap.add_apply,offset_ker _ ha,zero_add]

theorem total_point (p : Two f f) (i) {j l} (x : L.edge j l) :
    val (total p) (pair K L (K.point i) x) =
      (f i).on x + eval (val p (K.point i)) x := by
  rw [total,flat_pair,map_add,LinearMap.add_apply,offset_pt,map_add,LinearMap.add_apply,
      eval_eq,co_shiftElem]
  rfl

theorem total_pt (p : InD f) (i) {j l} (x : L.edge j l) :
    val (total p.tau) (pair K L (K.point i) x) = (f i).on x := by
  rw [total_point,p.point,map_zero,LinearMap.zero_apply,add_zero]

theorem exists_out (p : InD f) : ∃ X : OutD f, Matches p X := by
  refine ⟨⟨total p.tau,total_deg.mpr p.deg,(total_equation p.deg).mpr p.eqn,?_,?_⟩,rfl⟩
  · rintro ⟨i,j⟩
    exact (total_pt p i (L.point j)).trans ((f i).on_point j)

  intro _ _ b hb
  cases hb with
  | @left i k a j h =>
    rw [total_ker _ a (K.arrow h).eps]
    obtain ⟨z,e,hz⟩ := p.mark a h
    rw [← e]
    refine ⟨(vert D j).zmap z, rfl, ?_⟩
    rw [← atV_π]
    infer_instance
  | @right _ _ x i h =>
    rw [total_pt]
    exact (f i).mark x h

theorem exists_in (X : OutD f)
    (pt : ∀ i {j l} (x : L.edge j l), val X.tau (pair K L (K.point i) x) = (f i).on x) :
    ∃ p : InD f, Matches p X := by
  obtain ⟨t,e⟩ : ∃ t : Two f f, X.tau = total t :=
    ⟨-offset f + flat.symm X.tau, by rw [total,add_neg_cancel_left, LinearEquiv.apply_symm_apply]⟩
  have ht : Deg 1 t := total_deg.mp (e ▸ X.deg)
  have eq : Equation t := (total_equation ht).mp (e ▸ X.eqn)
  have zero (i) : val t (K.point i) = 0 := by
    refine hom_ext fun x => ?_
    have s := pt i x
    rw [e,total_point,add_eq_left] at s
    rw [s,map_zero,LinearMap.zero_apply]
  refine ⟨⟨t,ht,eq,zero,?_⟩,e⟩
  intro i k a h
  obtain ⟨z,ez⟩ := eq.val_cycle ht zero (K.arrow h)
  refine ⟨z,ez,isIso_of_atV _ ?_⟩
  intro j
  rw [atV_π]
  obtain ⟨y,s,hy⟩ := X.mark _ (Mark.left j h)

  rw [e,total_ker _ _ (K.arrow h).eps,← ez] at s
  have : (vert D j).zmap z = y := Subtype.ext s.symm
  rw [this]
  exact hy

end Curry
end OAI.NumberTheory.Langlands.DG
