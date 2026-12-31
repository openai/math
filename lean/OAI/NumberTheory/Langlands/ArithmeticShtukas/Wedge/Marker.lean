module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Board
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Challenge
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Recorder
public import OAI.NumberTheory.Langlands.DG.StableDiag
public import OAI.NumberTheory.Langlands.DG.DGCat.Biprod
public import OAI.NumberTheory.Langlands.BUP.UltraDef

/-!
# Mesh pricing principle API

A marker values individual tester representations across enhanced coefficients.
Require compatibility with operations on coefficients, as well as triangle
estimates. The pricing principle then values Challenge expressions on
positive grids in accordance with the Recorder axioms.

We specify exactly which records are priced: the diagrams realized by some
mint. No opacity/witness choice in the recorder.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge

open _root_.CategoryTheory DG LatticeModifications

open Limits Filter Topology

structure Marker (K : Shape) where
  val (M : Metal) (h : M.Good) : Diag K M.C → Weight

namespace Marker

variable {K : Shape} (v : Marker K)

/-- Axioms of a marker, at constants k and c. -/
structure OK (k c : ℝ) : Prop where
  k_nn : 0 ≤ k
  c_nn : 0 ≤ c
  nn (M h X) : 0 ≤ (v.val M h X).1
  iso (M h) {X Y} (i : X ≅ Y) : v.val M h X = v.val M h Y
  bip (M h X Y) : v.val M h (X ⊞ Y) = v.val M h X + v.val M h Y
  tri (M h) {X Y Z} {f : X ⟶ Y} {g : Y ⟶ Z} :
    (K ⤇ M.C).triCat.tri f g → Rebate k c (v.val M h X) (v.val M h Y) (v.val M h Z)
  display (M h N g) (F : Enh M.C N.C) (u) :
    (DMap.mk F).Shows M.price N.price u →
    ∀ X, v.val N g (F.comp X) = u • v.val M h X
  limit {I : Type} {U : UFrame I} [U.CI] (M : I → Metal) (h : ∀ i, (M i).Good)
    (L : BUP U (fun i => (M i).C)) (a : L.MatchesNow (fun i => (M i).price)) :
    let N : Metal := { C := L.cat, price := L.nowPrice (fun i => (M i).price) a.priced }
    ∀ (g : N.Good) (X : Diag K L.pre),
      Tendsto (fun i => v.val (M i) (h i) ((L.eval i).enh.comp X))
        U.f (𝓝 (v.val N g (L.q.comp X)))

variable {G : DG.Graph} (q : Challenge G) {T : Type} [SmallCategory T] [Preadditive T]
    (p : Sheet G T) (r : Rees.Curtain T K)

/-- Price exactly the diagrams that can be drawn. -/
def recorder : Recorder p.Q where
  has H Y w :=
    ∃ (A : Mint H) (u : ℝ) (a : A.Good u) (x : G.Rep (Diag K A.metal.C)),
      p.Draw r Y A x ∧ v.val A.metal a.metal (q.val x) = u • w

lemma record {H : Heart} {A : Mint H} {u : ℝ} (a : A.Good u)
    {x : G.Rep (Diag K A.metal.C)} {Y : p.Q.cat H.C} (d : p.Draw r Y A x) :
    (v.recorder q p r).has H Y (u⁻¹ • v.val A.metal a.metal (q.val x)) :=
  ⟨A,u,a,x,d,(smul_inv_smul₀ a.pos.ne' _).symm⟩

end Marker

class MarkerLaw : Prop where
  ok {G : DG.Graph} {T : Type} [SmallCategory T] [Preadditive T]
    [Linear ℚ T] {K : Shape} {p : Sheet G T} {r : Rees.Curtain T K}
    (hp : p.Clear r)
    {v : Marker K} {k c : ℝ} (hv : v.OK k c)
    {q : Challenge G} (hq : q.OK) :
    (v.recorder q p r).OK k c

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge
