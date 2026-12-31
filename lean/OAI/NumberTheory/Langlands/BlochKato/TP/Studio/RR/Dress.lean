module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.PathBook.Pages
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Leaf
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Jacket

/-!
# Producing a jacket
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

open Pebble

variable {E : Point}

private theorem via {A F : Type} [AddCommGroup A] [Module E.R A]
    [AddCommGroup F] [Module E.R F] [Clear E F] {ι : Type*}
    {W : ι → Pebble E A} {V : ι → Pebble E F} {j : A →ₗ[E.R] F}
    (inj : Function.Injective j) (eq : ∀ i, send j (W i) = V i) :
    DrawsIso (inks W) (inks V) j where
  draws := .of_lin (fun i x m => by rw [inks,← eq]; exact ⟨x,m,rfl⟩)
  inj _ := inj.injOn
  surj i := by
    intro y m
    rw [inks,← eq] at m
    exact m

variable {R : Rates K} [Fine K] [HaveEdgeGeometry] [Mirror R]

variable {P : Packets K} (f : P.Feasible R)
include f

private theorem dress (X : Tray K E) (h : X.showPlate.OK (coin R)) :
    ∃ J : Jacket P X.showPlate, J.OK (coin R) := by
  obtain ⟨Y,j,price,fill,inj,eq⟩ := crop (X.price h)
  have mo : Monotone (inks Y.W) := price.toRect.mono
  obtain ⟨g,hg,-⟩ := (via inj eq).inverse mo.directed_le
  obtain ⟨a⟩ := stalk P
  obtain ⟨C,w,i,path,ii,z,all⟩ := pathBook a f Y price fill
  obtain ⟨v,p,r⟩ := path.pages f
  let S : Signed P E := ⟨C.A, fun d => (v d.2 d.1).sub,X.t⟩
  let : Clear E S.A := C.sep
  have pr : Printed S v := fun _ _ _ => rfl
  refine ⟨⟨S, i ∘ g⟩,h,pr.ok f p,rfl,?_,?_⟩
  · have b : v 0 = w 0 := by rw [← r,a.base]
    change DrawsIso (inks X.W) (inks (v 0)) (i ∘ g)
    exact (via ii (fun B => by rw [b,z])).comp hg
  · intro x
    obtain ⟨n,B,m⟩ := all x
    exact ⟨⟨(B,a.s n),a.plain n⟩,
      show x ∈ (v (a.s n) B).sub from by rwa [r]⟩

theorem jacket (X : Rectangular K E) (h : X.OK (coin R)) :
    ∃ J : Jacket P X, J.OK (coin R) :=
  dress f (Tray.fromPlate X h.toRect) h

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
