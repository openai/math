module

public import OAI.Analysis.AsymptoticField.GaugeSpace.DifferentialLayer.StackedCells
import OAI.Analysis.AsymptoticField.GaugeSpace.DifferentialAlgebra
import OAI.Algebra.BigOperators.SumPair

/-!
# Naturality and locality of layer operations

Here is the mechanism behind support, angular prefix dependence,
restriction, and mapping through projections of algebras.

* `Rel0`, `Rel`: respect for arbitrary closed relations preserved by
  the basic operations. (Including 1 for `Rel`.)
* `Inv`, `Inv1`: closure of invariant subalgebras.
* `Ideal`: for support, also consider a non-compact background,
  e.g. a deformation that isn't itself in the ideal.
* `Hom`: mapping through cell homomorphisms.

Relations work across algebras. For Taylor operations, we typically
use convergence on both sides (`Cell.Converges`).

We use suffixes V M S D for vectors, matrices, states and deformations.
-/

open OAI.Algebra.BigOperators OAI.LinearAlgebra.CrossProduct

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section

namespace GaugeSpace.DifferentialLayer

open Matrix

variable {A B : Type}

namespace Cell

-- Helpers so elaboration infers both sets of arguments in the unary API.
section
variable {P : A → Prop}

private theorem ofV {x} (h : VRel (fun a _ => P a) x x) : VPred P x := h
private theorem ofM {x} (h : MRel (fun a _ => P a) x x) : MPred P x := h
private theorem ofS {x} (h : SRel (fun a _ => P a) x x) : SPred P x := h
private theorem ofD {x} (h : DRel (fun a _ => P a) x x) : DPred P x := h

end

/-! ## Relations -/

section

variable [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
variable [TopologicalSpace A] [TopologicalSpace B]
variable {c : Cell A} {c' : Cell B} {r : A → B → Prop} {P : A → Prop}
variable ⦃a b : A⦄
variable ⦃v w m : Vec A⦄
variable ⦃M N S K L : Mat3 A⦄
variable ⦃F G : Defo A⦄
variable ⦃X Y : State A⦄
variable ⦃a' b' : B⦄
variable ⦃v' w' m' : Vec B⦄
variable ⦃M' N' S' K' L' : Mat3 B⦄
variable ⦃F' G' : Defo B⦄
variable ⦃X' Y' : State B⦄

namespace Rel0

variable (H : c.Rel0 c' r)
include H

theorem sub (ha : r a a') (hb : r b b') : r (a - b) (a' - b') := by
  simpa only [sub_eq_add_neg] using H.add ha (H.neg hb)

theorem sum {ι : Type*} {f : ι → A} {g : ι → B}
    (s : Finset ι) (hf : ∀ i ∈ s, r (f i) (g i)) :
    r (∑ i ∈ s, f i) (∑ i ∈ s, g i) :=
  sum_induction₂ r H.zero (fun ha hb => H.add ha hb) hf

theorem zeroV : VRel r 0 0 :=
  fun _ => H.zero

theorem addV (hv : VRel r v v') (hw : VRel r w w') : VRel r (v + w) (v' + w') :=
  fun i => H.add (hv i) (hw i)

theorem subV (hv : VRel r v v') (hw : VRel r w w') : VRel r (v - w) (v' - w') :=
  fun i => H.sub (hv i) (hw i)

theorem negV (hv : VRel r v v') : VRel r (-v) (-v') :=
  fun i => H.neg (hv i)

theorem smulV (ha : r a a') (hv : VRel r v v') : VRel r (a • v) (a' • v') :=
  fun i => H.mul ha (hv i)

theorem zeroM : MRel r 0 0 :=
  fun _ _ => H.zero

theorem addM (hM : MRel r M M') (hN : MRel r N N') : MRel r (M + N) (M' + N') :=
  fun i j => H.add (hM i j) (hN i j)

theorem subM (hM : MRel r M M') (hN : MRel r N N') : MRel r (M - N) (M' - N') :=
  fun i j => H.sub (hM i j) (hN i j)

theorem smulM (ha : r a a') (hM : MRel r M M') : MRel r (a • M) (a' • M') :=
  fun i j => H.mul ha (hM i j)

theorem zeroS : SRel r 0 0 :=
  ⟨H.zeroV, H.zero⟩

theorem addS (hX : SRel r X X') (hY : SRel r Y Y') : SRel r (X + Y) (X' + Y') :=
  ⟨H.addV hX.1 hY.1, H.add hX.2 hY.2⟩

theorem subS (hX : SRel r X X') (hY : SRel r Y Y') : SRel r (X - Y) (X' - Y') :=
  ⟨H.subV hX.1 hY.1, H.sub hX.2 hY.2⟩

theorem negS (hX : SRel r X X') : SRel r (-X) (-X') :=
  ⟨H.negV hX.1, H.neg hX.2⟩

theorem zeroD : DRel r 0 0 :=
  ⟨H.zeroM, H.zeroM⟩

theorem addD (hF : DRel r F F') (hG : DRel r G G') : DRel r (F + G) (F' + G') :=
  ⟨H.addM hF.1 hG.1, H.addM hF.2 hG.2⟩

theorem subD (hF : DRel r F F') (hG : DRel r G G') : DRel r (F - G) (F' - G') :=
  ⟨H.subM hF.1 hG.1, H.subM hF.2 hG.2⟩

-- Keep H in the API for uniformity
omit [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
  [TopologicalSpace A] [TopologicalSpace B] H in
theorem transpose (hM : MRel r M M') : MRel r (Mᵀ) (M'ᵀ) :=
  fun i j => hM j i

theorem dotProduct (hv : VRel r v v') (hw : VRel r w w') : r (v ⬝ᵥ w) (v' ⬝ᵥ w') :=
  H.sum _ fun i _ => H.mul (hv i) (hw i)

theorem vecMulVec (hv : VRel r v v') (hw : VRel r w w') :
    MRel r (vecMulVec v w) (vecMulVec v' w') :=
  fun i j => H.mul (hv i) (hw j)

theorem mulVec (hM : MRel r M M') (hv : VRel r v v') : VRel r (M *ᵥ v) (M' *ᵥ v') :=
  fun i => H.dotProduct (hM i) hv

theorem matMul (hM : MRel r M M') (hN : MRel r N N') : MRel r (M * N) (M' * N') :=
  fun i j => H.dotProduct (hM i) (fun k => hN k j)

theorem trace (hM : MRel r M M') : r M.trace M'.trace :=
  H.sum _ fun i _ => hM i i

theorem grad (ha : r a a') : VRel r (grad c.d a) (grad c'.d a') :=
  fun i => H.d i ha

theorem jacobian (hv : VRel r v v') : MRel r (jacobian c.d v) (jacobian c'.d v') :=
  fun i j => H.d j (hv i)

theorem adjugate (hM : MRel r M M') : MRel r M.adjugate M'.adjugate := by
  intro i j
  rw [adjugate_entry, adjugate_entry]
  exact H.sub (H.mul (hM ..) (hM ..)) (H.mul (hM ..) (hM ..))

theorem det (hM : MRel r M M') : r M.det M'.det := by
  simpa [mul_adjugate] using H.matMul hM (H.adjugate hM) 0 0

theorem frozen : c.frozen.Rel0 c'.frozen r :=
  { H with d := H.b }

theorem tsum {ι : Type*} {f : ι → A} {g : ι → B}
    (hf : Summable f) (hg : Summable g) (hr : ∀ i, r (f i) (g i)) :
    r (∑' i, f i) (∑' i, g i) := by
  refine H.closed.mem_of_tendsto (hf.hasSum.prodMk_nhds hg.hasSum) ?_
  exact Filter.Eventually.of_forall fun _ => H.sum _ (fun i _ => hr i)

theorem sumM {ι : Type*} {f : ι → Mat3 A} {g : ι → Mat3 B}
    (s : Finset ι) (hr : ∀ i ∈ s, MRel r (f i) (g i)) :
    MRel r (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  intro i j
  rw [Matrix.sum_apply, Matrix.sum_apply]
  exact H.sum _ (fun k hk => hr k hk i j)

theorem gram (hF : DRel r F F') : MRel r (gram F) (gram F') :=
  H.matMul (Rel0.transpose hF.1) hF.1

theorem beta (hF : DRel r F F') : MRel r (beta F) (beta F') :=
  H.subM (H.matMul (Rel0.transpose hF.1) hF.2) (H.matMul (Rel0.transpose hF.2) hF.1)

theorem odot (hv : VRel r v v') (hw : VRel r w w') : MRel r (odot v w) (odot v' w') :=
  H.addM (H.vecMulVec hv hw) (H.vecMulVec hw hv)

theorem ladj (hM : MRel r M M') (hN : MRel r N N') : MRel r (ladj M N) (ladj M' N') :=
  H.subM (H.subM (H.adjugate (H.addM hM hN)) (H.adjugate hM)) (H.adjugate hN)

theorem div (hM : MRel r M M') (hN : MRel r N N') : VRel r (div c.d M N) (div c'.d M' N') :=
  fun i => H.sum _ fun j _ => H.sum _ fun k _ =>
    H.mul (H.adjugate hM k j) (H.d k (hN i j))

theorem force (hM : MRel r M M') (hN : MRel r N N') : VRel r (force c.d M N) (force c'.d M' N') :=
  H.mulVec (Rel0.transpose hM) (H.div hM hN)

theorem linGram (hF : DRel r F F') (hG : DRel r G G') : MRel r (linGram F G) (linGram F' G') :=
  H.addM (H.matMul (Rel0.transpose hG.1) hF.1) (H.matMul (Rel0.transpose hF.1) hG.1)

theorem linBeta (hF : DRel r F F') (hG : DRel r G G') : MRel r (linBeta F G) (linBeta F' G') :=
  H.subM (H.subM (H.beta (H.addD hF hG)) (H.beta hF)) (H.beta hG)

theorem ratV (q : ℚ) (hv : VRel r v v') : VRel r (q • v) (q • v') :=
  fun i => H.rat q (hv i)

theorem osc (ha : r a a') : r (c.osc a) (c'.osc a') :=
  H.sub ha (H.avg ha)

theorem oscV (hv : VRel r v v') : VRel r (c.osc ∘ v) (c'.osc ∘ v') :=
  fun i => H.osc (hv i)

theorem avgV (hv : VRel r v v') : VRel r (c.avg ∘ v) (c'.avg ∘ v') :=
  fun i => H.avg (hv i)

theorem avgM (hM : MRel r M M') : MRel r (M.map c.avg) (M'.map c'.avg) :=
  fun i j => H.avg (hM i j)

theorem h (hv : VRel r v v') : VRel r (c.h v) (c'.h v') :=
  fun i => H.prim (hv i)

theorem velocity (hv : VRel r v v') : VRel r (c.velocity v) (c'.velocity v') :=
  fun i => H.dt (hv i)

theorem deform (hv : VRel r v v') : DRel r (c.deform v) (c'.deform v') :=
  ⟨H.jacobian hv, H.jacobian (H.velocity hv)⟩

theorem initV (hv : VRel r v v') : VRel r (c.init ∘ v) (c'.init ∘ v') :=
  fun i => H.init (hv i)

theorem pack (hv : VRel r v v') (hw : VRel r w w') (ha : r a a') (hb : r b b') :
    SRel r (c.pack v w a b) (c'.pack v' w' a' b') :=
  ⟨H.addV hv (H.oscV (H.subV hw (H.grad hb))), H.add (H.osc ha) (H.avg hb)⟩

theorem parent (hF : DRel r F F') : DRel r (c.parent F) (c'.parent F') :=
  ⟨H.avgM hF.1, H.avgM hF.2⟩

theorem fSlip (hF : DRel r F F') (hv : VRel r v v') : VRel r (c.fSlip F v) (c'.fSlip F' v') :=
  H.mulVec (H.parent hF).1 hv

theorem fStress (hF : DRel r F F') (hS : MRel r S S') (hv : VRel r v v') :
    MRel r (c.fStress F S v) (c'.fStress F' S' v') :=
  H.avgM (H.addM hS (H.vecMulVec (H.fSlip hF hv) (H.fSlip hF hv)))

theorem linStress (hF : DRel r F F') (hv : VRel r v v') (hG : DRel r G G') (hS : MRel r S S')
    (hw : VRel r w w') :
    MRel r (c.linStress F v G S w) (c'.linStress F' v' G' S' w') :=
  H.avgM (H.addM hS (H.odot (H.fSlip hF hv)
    (H.addV (H.fSlip hG hv) (H.fSlip hF hw))))

theorem fcLin (hM : MRel r M M') (hN : MRel r N N') (hv : VRel r v v') :
    VRel r (c.fcLin M N v) (c'.fcLin M' N' v') :=
  H.addV (H.mulVec hM hv) (H.mulVec hN (H.h hv))

theorem fcQuad (hM : MRel r M M') (hN : MRel r N N') (hv : VRel r v v') (hw : VRel r w w') :
    VRel r (c.fcQuad M N v w) (c'.fcQuad M' N' v' w') :=
  H.mulVec (Rel0.transpose (H.frozen.jacobian (H.h hv)))
    (H.addV (H.mulVec hM hw) (H.ratV _ (H.mulVec hN (H.h hw))))

theorem fc (hM : MRel r M M') (hN : MRel r N N') (hv : VRel r v v') :
    VRel r (c.fc M N v) (c'.fc M' N' v') :=
  H.addV (H.fcLin hM hN hv) (H.fcQuad hM hN hv hv)

theorem linFc (hM : MRel r M M') (hN : MRel r N N') (hv : VRel r v v') (hK : MRel r K K')
    (hL : MRel r L L') (hw : VRel r w w') :
    VRel r (c.linFc M N v K L w) (c'.linFc M' N' v' K' L' w') :=
  H.addV (H.addV (H.addV (H.fc hK hL hv) (H.fcLin hM hN hw)) (H.fcQuad hM hN hw hv))
    (H.fcQuad hM hN hv hw)

/-! ### Operations involving Taylor series -/

theorem tc (n : ℕ) (hv : VRel r v v') (ha : r a a') : r (c.tc v n a) (c'.tc v' n a') := by
  induction n generalizing a a' with
  | zero => exact ha
  | succ n ih =>
    rw [Cell.tc, Cell.tc]
    exact H.rat _ (H.sum _ (fun i _ => H.mul (hv i) (ih (H.d i ha))))

theorem pc (n : ℕ) (hv : VRel r v v') (ha : r a a') : r (c.pc v n a) (c'.pc v' n a') := by
  induction n generalizing a a' with
  | zero => exact H.avg ha
  | succ n ih =>
    rw [Cell.pc, Cell.pc]
    exact H.neg (H.rat _ (H.sum _ (fun i _ => H.d i (ih (H.mul (hv i) ha)))))

theorem pull (l : c.Converges v) (l' : c'.Converges v') (q : c.slow a) (q' : c'.slow a')
    (hv : VRel r v v') (ha : r a a') :
    r (c.pull v a) (c'.pull v' a') :=
  H.tsum (l.tc q) (l'.tc q') (fun n => H.tc n hv ha)

theorem bridge (l : c.Converges v) (l' : c'.Converges v') (q : c.slow a) (q' : c'.slow a')
    (hv : VRel r v v') (ha : r a a') :
    r (c.bridge v a) (c'.bridge v' a') :=
  H.tsum (l.bridge q) (l'.bridge q') (fun n => H.rat _ (H.tc n hv ha))

theorem push (l : c.Converges v) (l' : c'.Converges v') (hv : VRel r v v') (ha : r a a') :
    r (c.push v a) (c'.push v' a') :=
  H.tsum (l.pc a) (l'.pc a') (fun n => H.pc n hv ha)

theorem lift (l : c.Converges (c.h v)) (l' : c'.Converges (c'.h v')) (q : c.Slow w)
    (q' : c'.Slow w') (hw : VRel r w w') (hv : VRel r v v') :
    VRel r (c.lift w v) (c'.lift w' v') :=
  fun i => H.pull l l' (q i) (q' i) (H.h hv) (hw i)

section

variable (e : c.Laws) (e' : c'.Laws)
variable (l : c.Converges (c.h v)) (l' : c'.Converges (c'.h v'))
include e e' l l'

theorem atQ (hF : DRel r F F') (hv : VRel r v v') :
    MRel r (c.atQ F v) (c'.atQ F' v') :=
  fun i j => H.pull l l' (e.slow_avg _) (e'.slow_avg _) (H.h hv) ((H.parent hF).1 i j)

theorem slip (hF : DRel r F F') (hv : VRel r v v') :
    VRel r (c.slip F v) (c'.slip F' v') :=
  H.mulVec (H.atQ e e' l l' hF hv) hv

theorem stress (hF : DRel r F F') (hS : MRel r S S') (hv : VRel r v v') :
    MRel r (c.stress F S v) (c'.stress F' S' v') := by
  have k := H.slip e e' l l' hF hv
  exact fun i j => H.push l l' (H.h hv) (H.addM hS (H.vecMulVec k k) i j)

theorem rateQ (hF : DRel r F F') (hv : VRel r v v') :
    MRel r (c.rateQ F v) (c'.rateQ F' v') := by
  unfold Cell.rateQ
  apply H.addM
  · intro i j
    exact H.pull l l' (e.slow_avg _) (e'.slow_avg _) (H.h hv) ((H.parent hF).2 i j)
  · refine H.sumM _ (fun k _ => H.smulM (hv k) ?_)
    intro i j
    exact H.pull l l' (e.slow_d k (e.slow_avg _)) (e'.slow_d k (e'.slow_avg _))
      (H.h hv) (H.d k ((H.parent hF).1 i j))

theorem displ (hF : DRel r F F') (hv : VRel r v v') :
    VRel r ((c.displ F v).1) ((c'.displ F' v').1) ∧
      VRel r ((c.displ F v).2) ((c'.displ F' v').2) := by
  unfold Cell.displ
  refine ⟨H.mulVec ?_ (H.h hv), H.addV (H.slip e e' l l' hF hv) (H.mulVec ?_ (H.h hv))⟩
  · exact fun i j => H.bridge l l' (e.slow_avg _) (e'.slow_avg _)
      (H.h hv) ((H.parent hF).1 i j)
  · exact fun i j => H.bridge l l' (e.slow_avg _) (e'.slow_avg _)
      (H.h hv) ((H.parent hF).2 i j)

end

theorem source (l : c.Converges (c.h v)) (l' : c'.Converges (c'.h v')) (q : c.Slow w)
    (q' : c'.Slow w') (hw : VRel r w w') (hv : VRel r v v') (hm : VRel r m m') :
    VRel r (c.source w v m) (c'.source w' v' m') := by
  have k := H.lift l l' q q' hw hv
  have g := H.mulVec (Rel0.transpose (H.adjugate (H.jacobian k))) (H.velocity hm)
  exact H.addV (H.avgV (H.initV hm))
    (H.h (H.mulVec (Rel0.transpose (H.jacobian hw)) (fun i => H.push l l' (H.h hv) (g i))))

end Rel0

/-! ### Unital case -/

namespace Rel

variable (H : c.Rel c' r)
include H

theorem oneM : MRel r 1 1 := by
  intro i j
  by_cases he : i = j
  · simpa [one_apply, he] using H.one
  · simpa [one_apply, he] using H.zero

theorem frozen : c.frozen.Rel c'.frozen r :=
  ⟨H.toRel0.frozen, H.one⟩

theorem km (hv : VRel r v v') : MRel r (c.km v) (c'.km v') :=
  H.addM H.oneM (H.jacobian (H.h hv))

theorem detRate (hv : VRel r v v') : r (c.detRate v) (c'.detRate v') :=
  H.trace (H.matMul (H.adjugate (H.km hv)) (H.jacobian hv))

theorem linDetRate (hv : VRel r v v') (hw : VRel r w w') :
    r (c.linDetRate v w) (c'.linDetRate v' w') :=
  H.trace (H.addM (H.matMul (H.ladj (H.km hv) (H.jacobian (H.h hw))) (H.jacobian hv))
    (H.matMul (H.adjugate (H.km hv)) (H.jacobian hw)))

theorem fChild (hF : DRel r F F') (hv : VRel r v v') : DRel r (c.fChild F v) (c'.fChild F' v') :=
  ⟨H.matMul (H.parent hF).1 (H.frozen.km hv),
   H.addM (H.matMul (H.parent hF).2 (H.frozen.km hv))
    (H.matMul (H.parent hF).1 (H.frozen.jacobian hv))⟩

theorem linChild (hF : DRel r F F') (hv : VRel r v v') (hG : DRel r G G') (hw : VRel r w w') :
    DRel r (c.linChild F v G w) (c'.linChild F' v' G' w') :=
  H.addD (H.fChild hG hv)
    ⟨H.matMul (H.parent hF).1 (H.frozen.jacobian (H.h hw)),
      H.addM (H.matMul (H.parent hF).2 (H.frozen.jacobian (H.h hw)))
        (H.matMul (H.parent hF).1 (H.frozen.jacobian hw))⟩

theorem fRes (hF : DRel r F F') (hS : MRel r S S') (hm : VRel r m m') (hX : SRel r X X') :
    SRel r (c.fRes F S m X) (c'.fRes F' S' m' X') :=
  H.frozen.pack (H.avgV hX.1)
    (H.addV
      (H.subV (H.fc (H.gram (H.parent hF)) (H.beta (H.parent hF)) hX.1) hm)
      (H.h (H.frozen.force (H.fChild hF hX.1).1 hS)))
    (H.frozen.detRate hX.1) hX.2

theorem lin (hF : DRel r F F') (hv : VRel r v v') (hG : DRel r G G') (hS : MRel r S S')
    (hm : VRel r m m') (hX : SRel r X X') :
    SRel r (c.lin F v G S m X) (c'.lin F' v' G' S' m' X') :=
  H.frozen.pack (H.avgV hX.1)
    (H.addV
      (H.subV (H.linFc (H.gram (H.parent hF)) (H.beta (H.parent hF)) hv
        (H.linGram (H.parent hF) (H.parent hG)) (H.linBeta (H.parent hF) (H.parent hG)) hX.1) hm)
      (H.h (H.frozen.force (H.fChild hF hv).1 hS)))
    (H.frozen.linDetRate hv hX.1) hX.2

section

variable (e : c.Laws) (e' : c'.Laws)
variable (l : c.Converges (c.h v)) (l' : c'.Converges (c'.h v'))
include e e' l l'

theorem child (hF : DRel r F F') (hv : VRel r v v') :
    DRel r (c.child F v) (c'.child F' v') := by
  have k := H.atQ e e' l l' hF hv
  exact ⟨H.matMul k (H.km hv),
    H.addM (H.matMul (H.rateQ e e' l l' hF hv) (H.km hv)) (H.matMul k (H.jacobian hv))⟩

theorem inc (hF : DRel r F F') (hv : VRel r v v') :
    VRel r (c.inc F v) (c'.inc F' v') := by
  obtain ⟨y, u⟩ := H.displ e e' l l' hF hv
  obtain ⟨A₀, B₀⟩ := H.parent hF
  exact H.subV
    (H.subV
      (H.mulVec (Rel0.transpose (H.child e e' l l' hF hv).1) u)
      (H.mulVec (Rel0.transpose B₀) y))
    (H.ratV _ (H.grad (H.dotProduct (H.mulVec A₀ (H.h hv)) (H.mulVec B₀ (H.h hv)))))

theorem pressure (hF : DRel r F F') (hS : MRel r S S') (hm : VRel r m m')
    (hv : VRel r v v') :
    VRel r (c.pressure F S m v) (c'.pressure F' S' m' v') :=
  H.addV (H.subV (H.inc e e' l l' hF hv) hm)
    (H.h (H.force (H.child e e' l l' hF hv).1 hS))

end

theorem res (e : c.Laws) (e' : c'.Laws) (l : c.Converges (c.h X.1))
    (l' : c'.Converges (c'.h X'.1)) (hF : DRel r F F') (hS : MRel r S S') (hm : VRel r m m')
    (hX : SRel r X X') :
    SRel r (c.res F S m X) (c'.res F' S' m' X') :=
  H.pack (fun i => H.push l l' (H.h hX.1) (hX.1 i))
    (H.pressure e e' l l' hF hS hm hX.1) (H.detRate hX.1) hX.2

end Rel

/-! ## Predicates

A predicate doubles as a relation ignoring its second argument.
Thus we get the API for free; here are wrappers for the lemmas we need.
-/

namespace Inv

variable (H : c.Inv P)
include H

theorem unary : c.Rel0 c (fun a _ => P a) where
  zero := H.zero
  add _ _ _ _ ha := H.add ha
  neg _ _ ha := H.neg ha
  mul _ _ _ _ ha := H.mul ha
  rat q _ _ ha := H.rat q ha
  closed := H.closed.preimage continuous_fst
  d i _ _ ha := H.d i ha
  b i _ _ ha := H.b i ha
  dt _ _ ha := H.dt ha
  prim _ _ ha := H.prim ha
  init _ _ ha := H.init ha
  avg _ _ ha := H.avg ha

theorem sub (ha : P a) (hb : P b) : P (a - b) :=
  H.unary.sub (a' := a) (b' := b) ha hb

theorem sum {ι : Type*} {f : ι → A} (s : Finset ι) (hf : ∀ i ∈ s, P (f i)) :
    P (∑ i ∈ s, f i) :=
  H.unary.sum (g := f) s hf

theorem zeroV : VPred P 0 :=
  ofV H.unary.zeroV

theorem addV (hv : VPred P v) (hw : VPred P w) : VPred P (v + w) :=
  ofV (H.unary.addV hv hw)

theorem subV (hv : VPred P v) (hw : VPred P w) : VPred P (v - w) :=
  ofV (H.unary.subV hv hw)

theorem negV (hv : VPred P v) : VPred P (-v) :=
  ofV (H.unary.negV hv)

theorem smulV (ha : P a) (hv : VPred P v) : VPred P (a • v) :=
  ofV (H.unary.smulV ha hv)

theorem zeroM : MPred P 0 :=
  ofM H.unary.zeroM

theorem addM (hM : MPred P M) (hN : MPred P N) : MPred P (M + N) :=
  ofM (H.unary.addM hM hN)

theorem subM (hM : MPred P M) (hN : MPred P N) : MPred P (M - N) :=
  ofM (H.unary.subM hM hN)

theorem smulM (ha : P a) (hM : MPred P M) : MPred P (a • M) :=
  ofM (H.unary.smulM ha hM)

theorem zeroS : SPred P 0 :=
  ofS H.unary.zeroS

theorem addS (hX : SPred P X) (hY : SPred P Y) : SPred P (X + Y) :=
  ofS (H.unary.addS hX hY)

theorem subS (hX : SPred P X) (hY : SPred P Y) : SPred P (X - Y) :=
  ofS (H.unary.subS hX hY)

theorem negS (hX : SPred P X) : SPred P (-X) :=
  ofS (H.unary.negS hX)

theorem zeroD : DPred P 0 :=
  ofD H.unary.zeroD

theorem addD (hF : DPred P F) (hG : DPred P G) : DPred P (F + G) :=
  ofD (H.unary.addD hF hG)

theorem subD (hF : DPred P F) (hG : DPred P G) : DPred P (F - G) :=
  ofD (H.unary.subD hF hG)

omit [CommRing A] [Algebra ℚ A] [TopologicalSpace A] H in
theorem transpose (hM : MPred P M) : MPred P (Mᵀ) :=
  ofM (Rel0.transpose hM)

theorem dotProduct (hv : VPred P v) (hw : VPred P w) : P (v ⬝ᵥ w) :=
  H.unary.dotProduct (v' := v) (w' := w) hv hw

theorem vecMulVec (hv : VPred P v) (hw : VPred P w) : MPred P (vecMulVec v w) :=
  ofM (H.unary.vecMulVec hv hw)

theorem mulVec (hM : MPred P M) (hv : VPred P v) : VPred P (M *ᵥ v) :=
  ofV (H.unary.mulVec hM hv)

theorem matMul (hM : MPred P M) (hN : MPred P N) : MPred P (M * N) :=
  ofM (H.unary.matMul hM hN)

theorem trace (hM : MPred P M) : P M.trace :=
  H.unary.trace (M' := M) hM

theorem grad (ha : P a) : VPred P (grad c.d a) :=
  ofV (H.unary.grad ha)

theorem jacobian (hv : VPred P v) : MPred P (jacobian c.d v) :=
  ofM (H.unary.jacobian hv)

theorem adjugate (hM : MPred P M) : MPred P M.adjugate :=
  ofM (H.unary.adjugate hM)

theorem frozen : c.frozen.Inv P :=
  { H with d := H.b }

theorem gram (hF : DPred P F) : MPred P (gram F) :=
  ofM (H.unary.gram hF)

theorem beta (hF : DPred P F) : MPred P (beta F) :=
  ofM (H.unary.beta hF)

theorem force (hM : MPred P M) (hN : MPred P N) : VPred P (force c.d M N) :=
  ofV (H.unary.force hM hN)

theorem linGram (hF : DPred P F) (hG : DPred P G) : MPred P (linGram F G) :=
  ofM (H.unary.linGram hF hG)

theorem linBeta (hF : DPred P F) (hG : DPred P G) : MPred P (linBeta F G) :=
  ofM (H.unary.linBeta hF hG)

theorem ratV (q : ℚ) (hv : VPred P v) : VPred P (q • v) :=
  ofV (H.unary.ratV q hv)

theorem oscV (hv : VPred P v) : VPred P (c.osc ∘ v) :=
  ofV (H.unary.oscV hv)

theorem avgV (hv : VPred P v) : VPred P (c.avg ∘ v) :=
  ofV (H.unary.avgV hv)

theorem avgM (hM : MPred P M) : MPred P (M.map c.avg) :=
  ofM (H.unary.avgM hM)

theorem h (hv : VPred P v) : VPred P (c.h v) :=
  ofV (H.unary.h hv)

theorem velocity (hv : VPred P v) : VPred P (c.velocity v) :=
  ofV (H.unary.velocity hv)

theorem deform (hv : VPred P v) : DPred P (c.deform v) :=
  ofD (H.unary.deform hv)

theorem initV (hv : VPred P v) : VPred P (c.init ∘ v) :=
  ofV (H.unary.initV hv)

theorem pack (hv : VPred P v) (hw : VPred P w) (ha : P a) (hb : P b) : SPred P (c.pack v w a b) :=
  ofS (H.unary.pack hv hw ha hb)

theorem parent (hF : DPred P F) : DPred P (c.parent F) :=
  ofD (H.unary.parent hF)

theorem fStress (hF : DPred P F) (hS : MPred P S) (hv : VPred P v) : MPred P (c.fStress F S v) :=
  ofM (H.unary.fStress hF hS hv)

theorem linStress (hF : DPred P F) (hv : VPred P v) (hG : DPred P G) (hS : MPred P S)
    (hw : VPred P w) :
    MPred P (c.linStress F v G S w) :=
  ofM (H.unary.linStress hF hv hG hS hw)

theorem pull (l : c.Converges v) (q : c.slow a) (hv : VPred P v) (ha : P a) : P (c.pull v a) :=
  H.unary.pull (v' := v) (a' := a) l l q q hv ha

theorem push (l : c.Converges v) (hv : VPred P v) (ha : P a) : P (c.push v a) :=
  H.unary.push (v' := v) (a' := a) l l hv ha

theorem lift (l : c.Converges (c.h v)) (q : c.Slow w) (hw : VPred P w) (hv : VPred P v) :
    VPred P (c.lift w v) :=
  ofV (H.unary.lift l l q q hw hv)

theorem stress (e : c.Laws) (l : c.Converges (c.h v)) (hF : DPred P F) (hS : MPred P S)
    (hv : VPred P v) :
    MPred P (c.stress F S v) :=
  ofM (H.unary.stress e e l l hF hS hv)

theorem displ (e : c.Laws) (l : c.Converges (c.h v)) (hF : DPred P F) (hv : VPred P v) :
    VPred P ((c.displ F v).1) ∧
      VPred P ((c.displ F v).2) :=
  H.unary.displ (F' := F) (v' := v) e e l l hF hv

theorem source (l : c.Converges (c.h v)) (q : c.Slow w) (hw : VPred P w) (hv : VPred P v)
    (hm : VPred P m) :
    VPred P (c.source w v m) :=
  ofV (H.unary.source l l q q hw hv hm)

end Inv

namespace Inv1

variable (H : c.Inv1 P)
include H

theorem unary : c.Rel c (fun a _ => P a) :=
  ⟨H.toInv.unary, H.one⟩

theorem oneM : MPred P 1 :=
  ofM H.unary.oneM

theorem frozen : c.frozen.Inv1 P :=
  ⟨H.toInv.frozen, H.one⟩

theorem km (hv : VPred P v) : MPred P (c.km v) :=
  ofM (H.unary.km hv)

theorem fChild (hF : DPred P F) (hv : VPred P v) : DPred P (c.fChild F v) :=
  ofD (H.unary.fChild hF hv)

theorem linChild (hF : DPred P F) (hv : VPred P v) (hG : DPred P G) (hw : VPred P w) :
    DPred P (c.linChild F v G w) :=
  ofD (H.unary.linChild hF hv hG hw)

theorem lin (hF : DPred P F) (hv : VPred P v) (hG : DPred P G) (hS : MPred P S) (hm : VPred P m)
    (hX : SPred P X) :
    SPred P (c.lin F v G S m X) :=
  ofS (H.unary.lin hF hv hG hS hm hX)

theorem child (e : c.Laws) (l : c.Converges (c.h v)) (hF : DPred P F) (hv : VPred P v) :
    DPred P (c.child F v) :=
  ofD (H.unary.child e e l l hF hv)

theorem pressure (e : c.Laws) (l : c.Converges (c.h v)) (hF : DPred P F) (hS : MPred P S)
    (hm : VPred P m) (hv : VPred P v) :
    VPred P (c.pressure F S m v) :=
  ofV (H.unary.pressure e e l l hF hS hm hv)

theorem res (e : c.Laws) (l : c.Converges (c.h X.1)) (hF : DPred P F) (hS : MPred P S)
    (hm : VPred P m) (hX : SPred P X) :
    SPred P (c.res F S m X) :=
  ofS (H.unary.res e e l l hF hS hm hX)

end Inv1

end

/-!
## Support of layer corrections

Cells may have nonvanishing background even where no layer is
added. When all new fields vanish, so do the corrections given by
the layer operations. We express this with an ideal of fields
supported on the active region.

Unlike more general naturality statements these need no convergence
hypotheses: belonging to one closed subgroup is preserved by any
`tsum`, even a junk-value sum.
-/

variable [CommRing A] [Algebra ℚ A] [TopologicalSpace A]
variable {c : Cell A} {P : A → Prop}

theorem Inv.tsum {ι : Type*} {f : ι → A} (h : c.Inv P) (hf : ∀ i, P (f i)) : P (∑' i, f i) := by
  by_cases hs : Summable f
  · exact h.closed.mem_of_tendsto hs.hasSum (Filter.Eventually.of_forall
      (fun _ => h.sum _ fun i _ => hf i))
  · rw [tsum_eq_zero_of_not_summable hs]
    exact h.zero

namespace Ideal

variable (h : c.Ideal P)
include h

theorem mul_left ⦃a⦄ (x : A) (ha : P a) : P (x * a) := mul_comm a x ▸ h.mul_right x ha

theorem smulV_left ⦃v⦄ (x : A) (hv : VPred P v) : VPred P (x • v) :=
  fun i => h.mul_left x (hv i)

theorem smulM_left ⦃M⦄ (x : A) (hM : MPred P M) : MPred P (x • M) :=
  fun i j => h.mul_left x (hM i j)

theorem dotProduct_left (v : Vec A) {w} (hw : VPred P w) : P (v ⬝ᵥ w) :=
  h.sum _ fun i _ => h.mul_left _ (hw i)

theorem dotProduct_right {v} (w : Vec A) (hv : VPred P v) : P (v ⬝ᵥ w) :=
  h.sum _ fun i _ => h.mul_right _ (hv i)

theorem mulVec_left (M : Mat3 A) {v} (hv : VPred P v) : VPred P (M *ᵥ v) :=
  fun _ => h.dotProduct_left _ hv

theorem mulVec_right {M} (v : Vec A) (hM : MPred P M) : VPred P (M *ᵥ v) :=
  fun i => h.dotProduct_right _ (hM i)

theorem matMul_left (M : Mat3 A) {N} (hN : MPred P N) : MPred P (M * N) :=
  fun _ j => h.dotProduct_left _ fun k => hN k j

/-! ### Core lemmas: supported data in unrestricted background -/

theorem div_core (M : Mat3 A) {S} (hS : MPred P S) : VPred P (div c.d M S) :=
  fun i => h.sum _ fun j _ => h.sum _ fun k _ => h.mul_left _ (h.d k (hS i j))

theorem force_core (M : Mat3 A) {S} (hS : MPred P S) : VPred P (force c.d M S) :=
  h.mulVec_left _ (h.div_core M hS)

theorem detRate_core {v} (hv : VPred P v) : P (c.detRate v) :=
  h.trace (h.matMul_left _ (h.jacobian hv))

theorem push_core (v : Vec A) {a} (ha : P a) : P (c.push v a) := by
  unfold push
  apply h.tsum
  intro n
  induction n generalizing a with
  | zero => exact h.avg ha
  | succ _ ih =>
    rw [pc]
    exact h.neg (h.rat _ (h.sum _ fun i _ => h.d i (ih (h.mul_left _ ha))))

theorem slip_core (F : Defo A) {v} (hv : VPred P v) : VPred P (c.slip F v) :=
  h.mulVec_left _ hv

theorem stress_core (F : Defo A) {S v} (hS : MPred P S) (hv : VPred P v) :
    MPred P (c.stress F S v) := by
  have k := h.slip_core F hv
  exact fun i j => h.push_core _ (h.addM hS (h.vecMulVec k k) i j)

theorem displ_core (F : Defo A) {v} (hv : VPred P v) :
    VPred P (c.displ F v).1 ∧ VPred P (c.displ F v).2 :=
  ⟨h.mulVec_left _ (h.h hv), h.addV (h.slip_core F hv) (h.mulVec_left _ (h.h hv))⟩

theorem inc_core (F : Defo A) {v} (hv : VPred P v) : VPred P (c.inc F v) := by
  obtain ⟨y, u⟩ := h.displ_core F hv
  exact h.subV
    (h.subV (h.mulVec_left _ u) (h.mulVec_left _ y))
    (h.ratV _ (h.grad (h.dotProduct_left _ (h.mulVec_left _ (h.h hv)))))

theorem pressure_core (F : Defo A) {S m v} (hS : MPred P S) (hm : VPred P m) (hv : VPred P v) :
    VPred P (c.pressure F S m v) :=
  h.addV (h.subV (h.inc_core F hv) hm) (h.h (h.force_core _ hS))

theorem res_core (F : Defo A) {S m X} (hS : MPred P S) (hm : VPred P m) (hX : SPred P X) :
    SPred P (c.res F S m X) :=
  h.pack (fun i => h.push_core _ (hX.1 i)) (h.pressure_core F hS hm hX.1)
    (h.detRate_core hX.1) hX.2

theorem source_core (Y v : Vec A) {r} (hr : VPred P r) : VPred P (c.source Y v r) :=
  h.addV (h.avgV (h.initV hr)) (h.h (h.mulVec_left _
    (fun i => h.push_core _ (h.mulVec_left _ (h.velocity hr) i))))

/-- For support of differences, one can use congruence modulo the ideal. -/
theorem rel [ContinuousSub A] : c.Rel c (fun x y => P (x - y)) where
  zero := by simpa using h.zero
  one := by simpa using h.zero
  add a b a' b' ha hb := by
    rw [add_sub_add_comm]
    exact h.add ha hb
  neg a a' ha := by
    simpa only [neg_sub_neg, neg_sub] using h.neg ha
  mul a b a' b' ha hb := by
    rw [← sub_add_sub_cancel _ (a * b'), ← mul_sub, ← sub_mul]
    exact h.add (h.mul_left _ hb) (h.mul_right _ ha)
  rat q a a' ha := by
    rw [← smul_sub]
    exact h.rat _ ha
  closed := h.closed.preimage (continuous_fst.sub continuous_snd)
  d i a a' ha := by rw [← map_sub]; exact h.d i ha
  b i a a' ha := by rw [← map_sub]; exact h.b i ha
  dt a a' ha := by rw [← map_sub]; exact h.dt ha
  prim a a' ha := by rw [← map_sub]; exact h.prim ha
  init a a' ha := by rw [← map_sub]; exact h.init ha
  avg a a' ha := by rw [← map_sub]; exact h.avg ha

end Ideal

end Cell

/-! ## Cell homomorphisms: apply the relation lemmas to the graph -/

def mapV (f : A → B) (x : Vec A) : Vec B := f ∘ x

def mapM (f : A → B) (x : Mat3 A) : Mat3 B := x.map f

def mapD (f : A → B) (x : Defo A) : Defo B := (mapM f x.1, mapM f x.2)

def mapS (f : A → B) (x : State A) : State B := (mapV f x.1, f x.2)

section Graph

variable {f : A → B}

theorem VRel.map {v w} (h : VRel (fun x y => f x = y) v w) :
    mapV f v = w := funext h

theorem MRel.map {M N} (h : MRel (fun x y => f x = y) M N) :
    mapM f M = N := Matrix.ext h

theorem DRel.map {F G} (h : DRel (fun x y => f x = y) F G) :
    mapD f F = G := Prod.ext h.1.map h.2.map

theorem SRel.map {X Y} (h : SRel (fun x y => f x = y) X Y) :
    mapS f X = Y := Prod.ext h.1.map h.2

theorem graphV (v : Vec A) : VRel (fun x y => f x = y) v (mapV f v) := fun _ => rfl

theorem graphM (M : Mat3 A) : MRel (fun x y => f x = y) M (mapM f M) := fun _ _ => rfl

theorem graphD (F : Defo A) : DRel (fun x y => f x = y) F (mapD f F) :=
  ⟨graphM F.1, graphM F.2⟩

theorem graphS (X : State A) : SRel (fun x y => f x = y) X (mapS f X) :=
  ⟨graphV X.1, rfl⟩

end Graph

namespace Cell.Hom

variable [CommRing A] [CommRing B] [TopologicalSpace A] [TopologicalSpace B]
variable {c : Cell A} {c' : Cell B} {f : A →+* B}
variable (H : c.Hom c' f)
include H

theorem slow {a : A} (ha : c.slow a) : c'.slow (f a) := by
  rw [Cell.slow, ← H.avg, ha]

variable [Algebra ℚ A] [Algebra ℚ B] [T2Space B]

theorem rel : c.Rel c' (fun x y => f x = y) where
  zero := map_zero f
  one := map_one f
  add _ _ _ _ ha hb := ha ▸ hb ▸ map_add f _ _
  neg _ _ ha := ha ▸ map_neg f _
  mul _ _ _ _ ha hb := ha ▸ hb ▸ map_mul f _ _
  rat _ _ _ ha := ha ▸ map_rat_smul f _ _
  closed := isClosed_eq (H.cont.comp continuous_fst) continuous_snd
  d _ _ _ ha := ha ▸ H.d _ _
  b _ _ _ ha := ha ▸ H.b _ _
  dt _ _ ha := ha ▸ H.dt _
  prim _ _ ha := ha ▸ H.prim _
  init _ _ ha := ha ▸ H.init _
  avg _ _ ha := ha ▸ H.avg _

theorem fStress (F : Defo A) (S : Mat3 A) (v : Vec A) :
    mapM f (c.fStress F S v) = c'.fStress (mapD f F) (mapM f S) (mapV f v) :=
  (H.rel.fStress (graphD F) (graphM S) (graphV v)).map

theorem pull (v : Vec A) (a : A) (l : c.Converges v) (l' : c'.Converges (mapV f v))
    (q : c.slow a) :
    f (c.pull v a) = c'.pull (mapV f v) (f a) :=
  H.rel.pull l l' q (H.slow q) (graphV v) (Eq.refl (f a))

theorem push (v : Vec A) (a : A) (l : c.Converges v) (l' : c'.Converges (mapV f v)) :
    f (c.push v a) = c'.push (mapV f v) (f a) :=
  H.rel.push l l' (graphV v) (Eq.refl (f a))

theorem stress (F : Defo A) (S : Mat3 A) (v : Vec A) (e : c.Laws) (e' : c'.Laws)
    (l : c.Converges (c.h v)) (l' : c'.Converges (c'.h (mapV f v))) :
    mapM f (c.stress F S v) = c'.stress (mapD f F) (mapM f S) (mapV f v) :=
  (H.rel.stress e e' l l' (graphD F) (graphM S) (graphV v)).map

theorem displ (F : Defo A) (v : Vec A) (e : c.Laws) (e' : c'.Laws) (l : c.Converges (c.h v))
    (l' : c'.Converges (c'.h (mapV f v))) :
    (mapV f ((c.displ F v).1), mapV f ((c.displ F v).2)) =
      c'.displ (mapD f F) (mapV f v) := by
  obtain ⟨hy, hu⟩ := H.rel.displ e e' l l' (graphD F) (graphV v)
  exact Prod.ext hy.map hu.map

theorem fChild (F : Defo A) (v : Vec A) :
    mapD f (c.fChild F v) = c'.fChild (mapD f F) (mapV f v) :=
  (H.rel.fChild (graphD F) (graphV v)).map

theorem fRes (F : Defo A) (S : Mat3 A) (m : Vec A) (X : State A) :
    mapS f (c.fRes F S m X) = c'.fRes (mapD f F) (mapM f S) (mapV f m) (mapS f X) :=
  (H.rel.fRes (graphD F) (graphM S) (graphV m) (graphS X)).map

theorem child (F : Defo A) (v : Vec A) (e : c.Laws) (e' : c'.Laws) (l : c.Converges (c.h v))
    (l' : c'.Converges (c'.h (mapV f v))) :
    mapD f (c.child F v) = c'.child (mapD f F) (mapV f v) :=
  (H.rel.child e e' l l' (graphD F) (graphV v)).map

theorem res (F : Defo A) (S : Mat3 A) (m : Vec A) (X : State A) (e : c.Laws) (e' : c'.Laws)
    (l : c.Converges (c.h X.1)) (l' : c'.Converges (c'.h (mapS f X).1)) :
    mapS f (c.res F S m X) = c'.res (mapD f F) (mapM f S) (mapV f m) (mapS f X) :=
  (H.rel.res e e' l l' (graphD F) (graphM S) (graphV m) (graphS X)).map

end Cell.Hom

end GaugeSpace.DifferentialLayer

end

end OAI.Analysis.AsymptoticField
