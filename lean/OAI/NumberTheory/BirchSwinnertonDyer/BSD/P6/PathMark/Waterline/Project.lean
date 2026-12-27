module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VB.Vector
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric.DoublePatch.Projection

/-!
# Double-patch projection in K

In the image descent we will use this and degrees
rather than a general transfer GRR.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark
open CategoryTheory Common Sch Plate Filter Topology

namespace Waterline
open Fabric Fabric.DoublePatch

variable {C : Type 1} [Category.{0} C] {A : Aces C}
  {X Z : QP ℚ} {q : X ⟶ Z} {ℓ : X ⟶ Plane} {j : X ⟶ X}
  {d : ℤ}

theorem keeps_ok {G E} (hg : A.OK (VB.aces X) G) (h : Keeps G E) :
    A.OK (VB.aces Z) E := fun _ _ _ _ _ s => h (hg s)

theorem link_add {F G H} (hf : A.OK (VB.aces X) F) (hg : A.OK (VB.aces X) G)
    (hh : A.OK (VB.aces X) H) (h : Link F G H) (x : A.K d) :
    hg.map x = hf.map x + hh.map x :=
  let ⟨i,p,s⟩ := h
  Aces.additivity (VB.null X) hf hg hh i p s x

theorem twistOK (s : Scale X) : (VB.aces X).OK (VB.aces X) (VB.twisting s) :=
  fun _ _ _ _ _ h => VB.Short.twist h s

theorem twist_eq (s : Scale X) :
    VB.K.twist s.line (d := d) = (twistOK s).map :=
  Aces.OK.iso (VB.leftOK _) _ (VB.tensorTwisting s)

def raised (q : X ⟶ Z) (ℓ : X ⟶ Plane) (m : ℤ) :
    VB.K Z d →ₗ[ℚ] VB.K X d :=
  (VB.K.twist (twistLine ℓ ^ m).line).comp (VB.K.pull q)

theorem raised_mul (m : ℤ) (y : VB.K Z d) :
    raised q ℓ m y =
    VB.K.mul (zero_add d)
      (VB.K.pull ℓ (VB.K.obj (hyper ^ m).line)) (VB.K.pull q y) := by
  rw [VB.K.pull_obj, Scale.pull_line, Scale.pull_zpow,VB.K.obj_mul]
  rfl

/-- Projection relation in K via two functorial SES. -/
theorem project (w : DoublePatch q ℓ j) (z : VB.K X d) :
    ∃ m v y,
    VB.K.twist (twistLine ℓ).line z +
      VB.K.pull j (VB.K.twist ((twistLine ℓ)⁻¹).line z) =
      raised q ℓ m v - raised q ℓ (m-1) y := by
  obtain ⟨J,_,B,few,G,hg,x,rfl⟩ := Aces.density z
  have := few.1
  obtain ⟨m,E,E',F,e,o,r,h,k⟩ := w.bind G
  have hv := keeps_ok hg e
  have hy := keeps_ok hg o
  have hf := keeps_ok hg r
  have a := link_add hf (hv.comp ((VB.pullOK q).comp (twistOK _)))
    (hg.comp (twistOK _)) h x
  have b := link_add (hy.comp ((VB.pullOK q).comp (twistOK _))) hf
    (hg.comp ((twistOK _).comp (VB.pullOK j))) k x
  refine ⟨m,hv.map x,hy.map x,?_⟩
  simp only [raised,LinearMap.comp_apply,twist_eq, VB.K.pull]
  repeat rw [Aces.OK.map_map]
  rw [a,b]
  abel

theorem koszul (ℓ : X ⟶ Plane) (z : VB.K X d) :
    VB.K.twist (twistLine ℓ).line z +
    VB.K.twist ((twistLine ℓ)⁻¹).line z = z + z := by
  have nz (x) : u ℓ false x ≠ 0 ∨ u ℓ true x ≠ 0 := by
    obtain ⟨_|_,h⟩ := psVal_cover (ℓ.hom.allApp x)
    · exact .inl h
    · exact .inr h
  have h := Scale.koszul (u_reg ℓ false) (u_reg ℓ true) nz
  rw [add_comm, ←VB.K.twist_short h, VB.K.twist_short (VB.short_prod _ _),
    VB.K.twist_one]

variable (q ℓ) in
theorem raised_zero (v : VB.K Z d) : raised q ℓ 0 v = VB.K.pull q v := by
  rw [raised, zpow_zero, VB.K.twist_iso (Scale.lineOne _), LinearMap.comp_apply, VB.K.twist_one]

variable (q ℓ) in
theorem raised_step (v : VB.K Z d) (m : ℤ) :
    raised q ℓ (m+1) v + raised q ℓ (m-1) v = raised q ℓ m v + raised q ℓ m v := by
  simp only [raised,LinearMap.comp_apply]
  rw [add_comm m 1,zpow_add,zpow_one,VB.K.twist_iso (Scale.lineMul ..),←VB.K.twist_twist,
    show m-1 = -1+m by omega,zpow_add,zpow_neg,zpow_one,
    VB.K.twist_iso (Scale.lineMul ..),←VB.K.twist_twist]
  exact koszul ℓ _

private theorem recurrence {A : Type*} [AddCommGroup A] [Module ℚ A] (V : Submodule ℚ A)
    (f : ℤ → A) (s : ∀ m, f (m+1) + f (m-1) = f m + f m)
    (h0 : f 0 ∈ V) (h1 : f 1 ∈ V) (m : ℤ) :
    f m ∈ V := by
  suffices f m ∈ V ∧ f (m+1) ∈ V from this.1
  induction m using Int.induction_on with
  | zero => exact ⟨h0,h1⟩
  | succ i ih =>
    refine ⟨ih.2, ?_⟩
    rw [← add_mem_cancel_right (show f ((i:ℤ)+1-1) ∈ V by simpa using ih.1),s]
    exact add_mem ih.2 ih.2
  | pred i ih =>
    refine ⟨?_, by simpa using ih.1⟩
    rw [← add_mem_cancel_left ih.2,s]
    exact add_mem ih.1 ih.1

/-- A descent along one elliptic factor: in notation z(i) for twist by O(i),

    z(1) + j* z(−1) = q* v + (q* y)(1).

It's y we keep. -/
def Drop (q : X ⟶ Z) (ℓ : X ⟶ Plane) (j : X ⟶ X)
    (z : VB.K X d) (y : VB.K Z d) : Prop :=
  ∃ v,
    VB.K.twist (twistLine ℓ).line z +
      VB.K.pull j (VB.K.twist ((twistLine ℓ)⁻¹).line z) =
      VB.K.pull q v + raised q ℓ 1 y

theorem drop_exists (w : DoublePatch q ℓ j) (z : VB.K X d) :
    ∃ y, Drop q ℓ j z y := by
  let V : Submodule ℚ (VB.K X d) := (VB.K.pull q).range ⊔ (raised q ℓ 1).range
  have h (m) (v) : raised q ℓ m v ∈ V :=
    recurrence V (fun m => raised q ℓ m v) (raised_step q ℓ v)
      (Submodule.mem_sup_left ⟨v,(raised_zero q ℓ v).symm⟩)
      (Submodule.mem_sup_right ⟨v,rfl⟩) m
  obtain ⟨m,v,y,r⟩ := project w z
  obtain ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,k⟩ :=
    Submodule.mem_sup.mp (sub_mem (h m v) (h (m-1) y))
  exact ⟨b,a,r.trans k.symm⟩

end Waterline


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark
