module

public import OAI.NumberTheory.Langlands.DG.Pi
public import OAI.NumberTheory.Langlands.DG.Restrict

/-!
# Product universal property in diagrams

We give the comparison on diagram objects (strict bijection for every source shape).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.Diag

open Shape DGCat

universe u

variable {K : Shape} {I : Type} {C : I → DGCat.{u}}

theorem pi_ext {a b : Diag K (pi C)}
    (h : ∀ i, ((piProj C i).post K).obj a = ((piProj C i).post K).obj b) : a = b := by
  have ob : a.ob = b.ob := funext fun x => funext fun i =>
    congrArg (fun d : Diag K (C i) => d.ob x) (h i)
  have key {X Y X' Y' : (pi C).Obj} (hx : X=X') (hy : Y=Y') (f : (pi C).hom X Y)
      (g : (pi C).hom X' Y')
      (k : ∀ i, (piProj C i).map f ≍ (piProj C i).map g) : f ≍ g := by
    subst X' Y'
    exact heq_of_eq (DGCat.pi_ext fun i => eq_of_heq (k i))
  refine Diag.ext ob fun z => key (congrFun ob _) (congrFun ob _) _ _ fun i => ?_
  rw [← Strict.post_on,← Strict.post_on]
  have aux {x y : Diag K (C i)} (e : x=y) : x.on z ≍ y.on z := by rw [e]
  exact aux (h i)

namespace Pi

variable (d : ∀ i, Diag K (C i))

def ob (x : K.Obj) : (pi C).Obj := fun i => (d i).ob x

def vals (x y) : K.edge x y →ₗ[ℚ] (pi C).hom (ob d x) (ob d y) :=
  Gr.family (fun i => (d i).on) 1 fun i => (d i).deg_on

theorem vals_deg (x y) : OfDeg 1 (vals d x y) :=
  fun {_ _} h => Gr.deg_pi_iff.mpr fun i => (d i).deg_on h

def tau : K.Co (pi C) (ob d) (ob d) :=
  mkCo (fun {_ _} => vals d _ _) 1 (vals_deg d)

theorem proj (i) {x y} (a : K.edge x y) :
    (piProj C i).map (val (tau d) a) = (d i).on a := rfl

theorem proj_tau (i) : coBoth K.rid (piProj C i) (tau d) = (d i).tau :=
  ext_co fun _ _ _ => rfl

theorem co_ext {x y : K.Co (pi C) (ob d) (ob d)}
    (h : ∀ i, coBoth K.rid (piProj C i) x = coBoth K.rid (piProj C i) y) :
    x = y :=
  ext_co fun _ _ a => DGCat.pi_ext fun i => congrArg (fun t => val t a) (h i)

theorem eqn : Equation (tau d) := by
  apply co_ext d
  intro i
  rw [LinearMap.map_add,LinearMap.map_zero,both_d,both_conv,proj_tau]
  exact (d i).eqn

end Pi

/-- Assemble diagrams in a product. -/
def pi (d : ∀ i, Diag K (C i)) : Diag K (DGCat.pi C) where
  obj := Pi.ob d
  tau := Pi.tau d
  deg := Shape.deg_co.mpr fun {_ _} => Pi.vals_deg d _ _
  eqn := Pi.eqn d
  point _ := DGCat.pi_ext fun _ => by rw [Pi.proj,Obj.on_point,LinearMap.map_zero]; rfl
  mark a h := by
    choose u e k using fun i => (d i).mark a h
    refine ⟨piCycle u, DGCat.pi_ext (fun i => e i), isIso_pi.mpr ?_⟩
    intro i
    rw [Strict.h_map_π]
    exact k i

@[simp] theorem proj_pi (d : ∀ i, Diag K (C i)) (i) :
    ((piProj C i).post K).obj (pi d) = d i := by
  refine Diag.ext rfl fun a => ?_
  rw [Strict.post_on]
  exact heq_of_eq (Pi.proj d i a)

end OAI.NumberTheory.Langlands.DG.Diag
