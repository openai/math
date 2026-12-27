module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric.FiniteStill
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VB.FiniteEval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric.Diagonal.FiniteSpec
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.PushQP

/-!
# Finite push splits over test sheets
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate BSD.Common BSD.Common.Sch CategoryTheory Filter _root_.Topology Topology

namespace BSD.P6.PathMark

namespace VB

universe u v
variable {X Y : QP ℚ} {F G H : Fabric X} {E : VB X}
variable {C : Type u} [Category.{v} C] {D A : C ⥤ Fabric X} {V : C ⥤ VB X}

open AlgebraicGeometry

variable {W : QP ℚ} (p : X ⟶ Y) [IsFinite p.hom.scheme.left] [Flat p.hom.scheme.left]
variable {ι : Type} [Fintype ι] {u : ℚ →+* ℂ} {o : W ⟶ Y} {e : ι → (W ⟶ X)}

open Fabric

private theorem field_unwrap {a : Y.space.AffChart} {y x}
    (e : p.hom.allApp x = y) (s : ((finitePush p).obj E).fabric.Sect a) :
    (finiteUnwrap p E).atPt y (s.val y) ⟨x,e⟩ =
      ((finiteUnwrap p E).sect a s).field x := by
  subst y; rfl

theorem finite_sheets (h : QP.TestSheets u p o e) (E : VB X) (w : W.space.All) :
    Function.Bijective (LinearMap.pi (fun i => ((finiteEval p (h.comm i)).app E).atPt w)) := by
  obtain rfl : u = w.r := Subsingleton.elim _ _
  let y := o.hom.allApp w
  let x i := (e i).hom.allApp w
  have xy i : p.hom.allApp (x i) = y :=
    congrArg (fun f : W ⟶ Y => f.hom.allApp w) (h.comm i)
  obtain ⟨a,hy,_⟩ := AffChart.exists_region (x := y) (P := fun _ => True) (by simp)
  obtain ⟨b,m,n,-⟩ := finite_chart p a
  have hx i : x i ∈ b.region := n (show _ ∈ a.region by rw [xy]; exact hy)
  let f := E.fabric.localizeAt m ∘ₛₗ (finiteUnwrap p E).sect a
  let z : ι → X.space.pt w.r := fun i => (x i).pt
  have : Module.Finite ℂ (((finitePush p).obj E).fabric.fiber y) :=
    inferInstanceAs (Module.Finite ℂ (((finitePush p).obj E).fiber y))
  refine Diagonal.specialize (((finitePush p).obj E).ribbon.special hy)
    (fun i => E.ribbon.special (hx i))
    (still_tangent m hy (fun v hv => (h.tangent w.pt v hv).1))
    (lift_injective z hx (h.inj w.pt)) (lift_cover z hx m hy (h.surj w.pt))
    f ?_ (fun i => ((finiteEval p (h.comm i)).app E).atPt w) ?_
  · have k : Clean (finiteUnwrap p E) := clean_unwrap _
    exact (local_bijective _ m n).comp (k.sect a)
  · intro i s
    exact (finite_eval p (h.comm i) E w _).trans ((field_unwrap p (xy i) s).trans
      (val_local m _ (hx i)).symm)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VB
