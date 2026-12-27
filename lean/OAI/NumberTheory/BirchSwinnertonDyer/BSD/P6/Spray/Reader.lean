module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Spin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.IsFiniteCover.Transfer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Low
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Cone
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DGFiber

/-!
# Čech-to-Betti comparison: interface

A `Readout` assigns a comparison map to every finite surjective cover:
from the cohomology of the net to that of the space. We record compatibility
with operations, low-degree properties, and compatibility with Galois
over QP. Finally `Readout.rel` compares also fibers for formal combinations
of pullbacks, without requiring naturality for maps between such fibers.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Plate

open CategoryTheory Common
open scoped Analytic

/-- Surjective finite cover. -/
structure Net.Full {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (p : Y → X) : Prop where
  cov : IsFiniteCover p
  surj : Function.Surjective p

section
variable {k : Type} [Field k] {B : Vista k}
variable {X X' : QP k} {P : Canopy B X} {Q : Canopy B X'}
variable {f : Dia.of X ⟶ᵈ Dia.of X'}

lemma Canopy.full (P : Canopy B X) : Net.Full P.map := ⟨P.top, P.surj⟩

/-- A finite linear combination of squares. -/
structure Panel (P : Canopy B X) (Q : Canopy B X') (f : Dia.of X ⟶ᵈ Dia.of X') where
  I : Type
  [finite : Fintype I]
  weight : I → ℤ
  bot : I → (X ⟶ X')
  total : f = ∑ i, weight i • Dia.ofHom (bot i)
  top : I → (P.Y ⟶ Q.Y)
  w (i) : top i ≫ Q.p = P.p ≫ bot i

attribute [instance] Panel.finite

namespace Panel
variable (u : Panel P Q f)

abbrev lift (i : u.I) : P.Lift Q (u.bot i) := .alg (u.top i) (u.w i)

variable (A : Type) [CommRing A]

def pull : (Q.net A).Hom (P.net A) :=
  ∑ i, u.weight i • (u.lift i).pull A

lemma pull_apply (a) : u.pull A a = ∑ i, u.weight i • (u.lift i).pull A a := by
  simp [pull]

lemma pull_linear : (u.pull A).Linear A := by
  intro r a
  rw [pull_apply, pull_apply, RingHom.id_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_comm r]
  exact congrArg _ (Net.linear_pull _ r a)

lemma act_pull (g) (a) :
    P.act A g (u.pull A a) = u.pull A (Q.act A g a) := by
  simp only [pull_apply, map_sum, map_zsmul, Canopy.Lift.act_pull]

abbrev fiber := (u.pull A).Fiber

instance : (u.fiber A).Linear A := (u.pull_linear A).fiber

def fiberAct (g : GalAbs k) : (u.fiber A).Hom (u.fiber A) :=
  (u.pull A).fiberMap _ (Q.act A g) (P.act A g) (fun a => (u.act_pull A g a).symm)

lemma fiberAct_apply (g x) :
    u.fiberAct A g x = (Q.act A g x.1, P.act A g x.2) := by
  simp [fiberAct]

end Panel
end

open Sing

structure Readout where
  read {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {p : Y → X}
      (hp : Net.Full p) (A : Type) [CommRing A] : (Net p A).H.Hom (Betti X A)
  linear {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {p : Y → X}
      (hp : Net.Full p) (A : Type) [CommRing A] :
      (read hp A).Linear A
  coeff {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {p : Y → X}
      (hp : Net.Full p) (A : Type) [CommRing A]
      {A' : Type} [CommRing A'] (φ : A →+* A') (a) :
      read hp A' ((Net.coeff p φ).H a) = bCoeff _ φ.toAddMonoidHom (read hp A a)
  cup {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {p : Y → X}
      (hp : Net.Full p) (A : Type) [CommRing A] (a b) :
      read hp A ((Net.cup p A).H a b) = bCup _ A (read hp A a) (read hp A b)
  pull {X Y X' Y' : Type} [TopologicalSpace X] [TopologicalSpace Y]
      [TopologicalSpace X'] [TopologicalSpace Y'] {p : Y → X} {q : Y' → X'}
      (hp : Net.Full p) (hq : Net.Full q) (A : Type) [CommRing A] (s : Boxed p q) (a) :
      read hp A ((Net.pull s A).H a) = bPull s.cf A (read hq A a)
  traceNet {X Y X' Y' : Type} [TopologicalSpace X] [TopologicalSpace Y]
      [TopologicalSpace X'] [TopologicalSpace Y'] {p : Y → X} {q : Y' → X'}
      (hp : Net.Full p) (hq : Net.Full q) (A : Type) [CommRing A]
      {f : X → X'} {g : Y → Y'} (sq : TopPB g p q f) (hf : IsFiniteCover f) (a) :
      read hq A ((Net.trace sq hf A).H a) = hf.bTransfer A (read hp A a)

  at_zero {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {p : Y → X}
      (hp : Net.Full p) (A : Type) [CommRing A]
      (a) (ha : (Net p A).Cycle a) (da : (Net p A).Deg 0 a) (x : Tuple p 0) :
      bAtPt x.x (read hp A ((Net p A).cl a ha)) = Net.val a 0 x
  at_loop {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {p : Y → X}
      (hp : Net.Full p) (A : Type) [CommRing A]
      (a) (ha : (Net p A).Cycle a) (da : (Net p A).Deg 1 a)
      {y z : Y} {x : X} (γ : PathQ y z) (hy : p y = x) (hz : p z = x) :
      evalLoop ((γ.push hp.cov.continuous).cast hy.symm hz.symm)
        (read hp A ((Net p A).cl a ha)) = -Net.val a 1 (.pair y z (hy.trans hz.symm))
  inj_one {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {p : Y → X}
      (hp : Net.Full p) (A : Type) [CommRing A]
      (a) (da : (Net p A).H.Deg 1 a) (e : read hp A a = 0) :
      a = 0
  image_one {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {p : Y → X}
      (hp : Net.Full p) (A : Type) [CommRing A]
      (b) (db : (Betti X A).Deg 1 b) :
      (∃ a, (Net p A).H.Deg 1 a ∧ read hp A a = b) ↔
       bPull hp.cov.continuous A b = 0
  kill_two {X Y X' Y' : Type} [TopologicalSpace X] [TopologicalSpace Y]
      [TopologicalSpace X'] [TopologicalSpace Y'] {p : Y → X} {q : Y' → X'}
      (hp : Net.Full p) (hq : Net.Full q) (A : Type) [CommRing A] (s : Boxed p q)
      (h : ∀ b, (Betti Y' A).Deg 1 b → bPull s.cg A b = 0)
      (a) (da : (Net q A).H.Deg 2 a) (e : read hq A a = 0) :
      (Net.pull s A).H a = 0
  action {k : Type} [Field k] {B : Vista k} {X : QP k} (P : Canopy B X)
      (A : Type) [CommRing A] [Finite A] (g a) :
      read P.full A ((P.act A g).H a) = B.act X A g (read P.full A a)
  rel {k : Type} [Field k] {B : Vista k} {X X' : QP k}
      {P : Canopy B X} {Q : Canopy B X'}
      {f : Dia.of X ⟶ᵈ Dia.of X'}
      (u : Panel P Q f)
      (A : Type) [CommRing A] [Finite A] :
      ∃ r : (u.fiber A).H.Hom ((f.cone.pt B.emb).B A),
        r.Linear A ∧
        (∀ a, (f.ι.pt B.emb).B A (r a) = read Q.full A ((u.pull A).fiberFst.H a)) ∧
        (∀ b, r ((u.pull A).fiberIn.H b) = (f.π.pt B.emb).B A (read P.full A b)) ∧
        (∀ g a, r ((u.fiberAct A g).H a) = B.ga f.cone A g (r a))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray
