module

public import OAI.NumberTheory.Langlands.AG.Equivariant
public import OAI.NumberTheory.Langlands.AG.GD.CanNet
public import OAI.NumberTheory.Langlands.AG.Mesh.Cap

/-! # The net (geometry mesh on flat points) -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space Mesh BComplex

variable {k : Type} [CommRing k] {X : Space k} {G : GD X}

namespace GD

/-- Net. All flat points, all arrows (not necessarily over flat ring maps). -/
def net (G : GD X) : Mesh k where
  pt A := {x : X A // Flat (ofPoint x)}
  arr φ x y := G.Step φ x.val y.val
  comp := Step.trans

def toMesh (G : GD X) : G.net.Map G.mesh where
  app x := x.val
  arr a := a
  comp _ _ := rfl

end GD

namespace Mesh

variable {L : Mesh k}

def MD.Wet (M : MD L) :=
  ∀ ⦃A B⦄ ⦃φ : A ⟶ B⦄ ⦃x y⦄ (a : L.arr φ x y), (ring φ).Flat → IsBC (M.map a)

def CD.Wet (P : CD L) :=
  ∀ ⦃A B⦄ ⦃φ : A ⟶ B⦄ ⦃x y⦄ (a : L.arr φ x y), (ring φ).Flat → (P.map a).IsCart

def CD.HRel {P Q : CD L} (f g : P ⟶ Q) := ∀ ⦃A⦄ (x : L.pt A), f.app x ≈ₕ g.app x

abbrev MD.net (M : MD G.mesh) : MD G.net := M.pull G.toMesh

abbrev CD.net (P : CD G.mesh) : CD G.net := P.pull G.toMesh

abbrev MD.Hom.net {M N : MD G.mesh} (f : M ⟶ N) : M.net ⟶ N.net := f.pull _

abbrev CD.Hom.net {P Q : CD G.mesh} (f : P ⟶ Q) : P.net ⟶ Q.net := f.pull _

def MD.NetSupp (M : MD G.net) (s : Set X.Pt) :=
  ∀ ⦃A : CommAlgCat.{0} k⦄ [IsLocalRing A] (x : G.net.pt A),
    point x.val (IsLocalRing.closedPoint A) ∉ s → Subsingleton (M.obj x)

end Mesh

abbrev EQC.net (M : EQC G) : MD G.net := M.md.net

abbrev WPerf.net (P : WPerf X G.steps) : CD G.net := P.cd.net

lemma WPerf.perf_net (P : WPerf X G.steps) : P.net.Perf := fun _ _ => P.perf _

lemma WPerf.cart_net (P : WPerf X G.steps) : P.net.Cart :=
  fun _ _ _ _ _ a => P.cart (G.toMesh.arr a)

lemma EQC.cart_net (M : EQC G) : M.net.Cart :=
  fun _ _ _ _ _ a => M.cart_md (G.toMesh.arr a)

variable (k) in
class MeshFlatAPI : Prop where
  h_bc {A B : CommAlgCat.{0} k} {φ : A ⟶ B} (flat : (ring φ).Flat)
    {P : BComplex A} {Q : BComplex B} {a : BComplex.Map (ring φ) P Q}
    (h : a.IsCart) (n : ℤ) : IsBC (a.H n)
  cart_of_h {A B : CommAlgCat.{0} k} {φ : A ⟶ B} (flat : (ring φ).Flat)
    {P : BComplex A} {Q : BComplex B} {a : BComplex.Map (ring φ) P Q}
    (p : P.IsPerf) (q : Q.IsPerf) (h : ∀ n, IsBC (a.H n)) : a.IsCart

variable (k) in
class MeshAPI : Prop extends MeshFlatAPI k where
  cart_md {X : Space k} {G : GD X} (h : G.CanNet) {M : MD G.net} (w : M.Wet) :
    M.Cart

  cart_cd {X : Space k} {G : GD X} (h : G.CanNet) {P : CD G.net} (p : P.Perf)
    (w : P.Wet) : P.Cart

  md_ext {X : Space k} {G : GD X} (h : G.CanNet) {M : MD G.net} (c : M.Cart) :
    ∃ N : EQC G, ∃ f : N.net ⟶ M, MD.Bij f

  md_hom {X : Space k} {G : GD X} (h : G.CanNet) {M N : MD G.mesh}
    (m : M.Cart) (n : N.Wet) :
    Function.Bijective (MD.Hom.net : (M ⟶ N) → _)

  cd_ext {X : Space k} {G : GD X} (h : G.CanNet) {P : CD G.net} (p : P.Perf) (c : P.Cart) :
    ∃ Q : WPerf X G.steps, ∃ f : Q.net ⟶ P, CD.Eqv f

  cd_hom {X : Space k} {G : GD X} (h : G.CanNet) {P Q : CD G.mesh}
    (p : P.Perf) (c : P.Cart) (w : Q.Wet) :
    (∀ f : P.net ⟶ Q.net, ∃ g : P ⟶ Q, CD.HRel g.net f) ∧
    ∀ f g : P ⟶ Q, CD.HRel f.net g.net → CD.HRel f g

  triangle {X : Space k} {G : GD X} (h : G.CanNet) {P Q R : WPerf X G.steps}
    (t : CD.Triangle P.net Q.net R.net) :
    WPerf.Triangle P Q R

  bounded {X : Space k} {G : GD X} (h : G.CanNet) {P : CD G.net}
    (w : ∀ n, (P.H n).Wet) : P.Bounded

  support {X : Space k} {G : GD X} (h : G.CanNet) (P : WPerf X G.steps) (s : Set X.Pt) :
    P.Supp s ↔ ∀ n, (P.net.H n).NetSupp s

end OAI.NumberTheory.Langlands.AG
