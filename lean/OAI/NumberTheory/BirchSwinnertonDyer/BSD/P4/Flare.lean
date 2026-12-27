module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PuffDye
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp.MacroGlobal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SurfPrism
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Collapse
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.Represents
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalClosure
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Height

/-!
# Naturality of period columns

Puffs of Shines representatives are our period columns, integral across
all sensors (and backgrounds) when clear for the given truncation.
Here we give the formulas for coefficients (including cutoff increases),
and for invariant vectors.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open P2 P3 Common.Hodge SharedCat _root_.CategoryTheory CategoryTheory
open scoped _root_.Matrix

variable {I : Type} {A B : Primary} {c d : ℝ} {p : Nat.Primes}

namespace WOp

lemma coeffHom_avail (f : A.obj ⟶ B.obj) (i : I) (le : c ≤ d) :
    (WAtom.coeff (.ins (.plus A) i c) (.ins (.plus B) i d) f.matrix).op.Avail := by
  have y : (WAtom.coeff (.ins (.plus A) i d) (.ins (.plus B) i d) f.matrix).op.Avail :=
    geo_avail (.atom (.plus A) ()) (.atom (.plus B) ()) i d f.geo
  have x : (WAtom.coeff (.ins (.plus A) i c) (.ins (.plus A) i d) 1).op.Avail :=
    cutoff_avail (a := .plus A) i le
  simpa using x.coeff_comp y

lemma Avail.onRight {x y : Wrd I} {f : WOp x y} (hf : f.Avail) (bg : Option (Wrd I)) :
    (f.onRight bg).Avail := by
  cases bg
  · exact hf
  · exact hf.right _

end WOp

namespace Sense
open _root_.MeasureTheory MeasureTheory

variable {R : Realization} (S : Sense R p I)

lemma dyed_prism (i : I) (f : A.obj ⟶ B.obj) {F}
    (g : (A.obj.localRep p).Prism (B.obj.localRep p) c d (f.matrix.castInt _) F) :
    S.Dyed i (.ins (.plus A) i c) (.ins (.plus B) i d) f.matrix
      (F.map (Brume.ofMist p)) := by
  have e : (F.map (Brume.ofMist p)).map (Brume.red p S.n) = F.map (Mist.red p S.n) :=
    Matrix.ext fun _ _ => Brume.red_ofMist ..
  have t : (f.matrix.castInt ℤ_[p]).map
      (algebraMap _ (SimpleFunc (Phase p) (WLoc p S.n))) = f.matrix.castInt _ := by
    ext i j : 2
    simp
  have a := MatRep.Prism.etale (G := A.obj.matRep p) (H := B.obj.matRep p)
    (f.isEquivariant p) g S.n
  rw [t] at a
  rw [Dyed, S.basis_unary _ _ (by simp), S.basis_unary _ _ (by simp), e]
  exact a

variable [Finite I] [LinearOrder I] [R.World] {ps : List (Cut (STw p I))} {i : I}

lemma tints_prism (i : I) (ps) (f : A.obj ⟶ B.obj) (le : c ≤ d) {F}
    (g : (A.obj.localRep p).Prism (B.obj.localRep p) c d (f.matrix.castInt _) F)
    (bg : Option (Wrd I)) :
    let x := Wrd.ins (.plus A) i c
    let y := Wrd.ins (.plus B) i d
    let op := (WAtom.coeff x y f.matrix).op.onRight bg
    S.Tints i ((op.eval S ps).relax (by simp [op,WAtom.onRight_coeff])).nat
      (WW.rightMat x y bg (F.map (Brume.ofMist p))) := by
  dsimp only
  have k := ((WOp.coeffHom_avail f i le).onRight bg).ready S
  apply Tints.eval (by simp) k ((S.dyed_prism i f g).right bg)
  simp [WAtom.onRight_coeff,WOp.testMat]
  ext; simp

lemma puff_prism (m : S.Moored ps i) (f : A.obj ⟶ B.obj) (le : c ≤ d) {F}
    (g : (A.obj.localRep p).Prism (B.obj.localRep p) c d (f.matrix.castInt _) F)
    (bg : Option (Wrd I)) (u) :
    let x := Wrd.ins (.plus A) i c
    let y := Wrd.ins (.plus B) i d
    let op := (WAtom.coeff x y f.matrix).op.onRight bg
    S.puff x bg (by simp [x]) m (Brume.ofMist p ∘ u) ≫
      ((op.eval S ps).relax (by simp [op,WAtom.onRight_coeff])).nat =
    S.puff y bg (by simp [y]) m (Brume.ofMist p ∘ (F *ᵥ u)) := by
  dsimp only
  have e : Brume.ofMist p ∘ F.mulVec u = F.map (Brume.ofMist p) *ᵥ (Brume.ofMist p ∘ u) :=
    funext ((Brume.ofMist p).toRingHom.map_mulVec F u)
  rw [e]
  exact (S.tints_prism i ps f le g bg).puff_comp ..

end Sense

namespace Primary
open Disk _root_.MeasureTheory MeasureTheory
variable (A) (p : Nat.Primes) (c : ℝ) (x : A.obj.ι → ℤ)

/-- Period column for a global invariant vector. -/
def alb : A.obj.ι → Mist p :=
  (A.obj.localRep p).phaseShoot c *ᵥ fun a => x a

private lemma eval_alb (q : Phase p) :
    (fun a => Mer.of p (A.alb p c x a q)) =
    ((A.obj.localRep p).frame (freq p c q)).inv *ᵥ fun a => x a := by
  let F : Mist p →+* Mer p := (Mer.of p).comp (SimpleFunc.evalRingHom q)
  have e : ((A.obj.localRep p).phaseShoot c).map F =
      ((A.obj.localRep p).frame (freq p c q)).inv :=
    (A.height_spec.localRep p).map_shoot _
  have e' : F ∘ (fun a => (x a : Mist p)) = (fun a => (x a : Mer p)) :=
    funext fun _ => map_intCast F _
  rw [← e', ← e]
  exact funext (F.map_mulVec _ _)

lemma shines_alb (N) {v : (A.obj.localRep p).DC}
    (hv : v.val = Periods.pure p _ (fun a => (x a : ℚ_[p]))) :
    (A.obj.localRep p).Shines c N v (A.alb p c x) := by
  intro q
  apply MatRep.Represents.of_pure ((A.height_spec.localRep p).isDR.isFrame _)
    (x := fun a => x a)
  · simpa only [Function.comp_def, map_intCast]
  · simpa only [Function.comp_def, map_intCast] using A.eval_alb p c x q

lemma dew_alb (i : I)
    (h : ∀ g, A.obj.act p g *ᵥ (fun a => (x a : ℤ_[p])) = (fun a => (x a : ℤ_[p]))) :
    let w := Wrd.ins (.plus A) i c
    Brume.Dew p 1 w (w.putVec none x)
      (w.putVec none (Brume.ofMist p ∘ A.alb p c x)) := by
  intro w q
  have r : (A.obj.act p q.rep.g⁻¹).map (algebraMap _ (Mer p)) *ᵥ (fun a => x a) =
      (fun a => (x a : Mer p)) := by
    have t := funext ((algebraMap _ (Mer p)).map_mulVec
      (A.obj.act p q.rep.g⁻¹) (fun a => x a))
    rw [h] at t
    simpa only [Function.comp_def, map_intCast] using t.symm
  have e : (w.atlas q Prod.snd).inv *ᵥ (fun a => x a) =
      (fun a => Mer.of p (A.alb p c x a q)) := by
    rw [A.eval_alb]
    exact (Matrix.mulVec_mulVec ..).symm.trans (congrArg (_ *ᵥ ·) r)
  rw [WW.atlas_one, MIso.val_one, Matrix.mul_one]
  ext a b
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun e.symm a

end Primary

namespace WOp

lemma Avail.coeff_right {x y : Wrd I} {F : Matrix y.ι x.ι ℤ}
    (h : (WAtom.coeff x y F).op.Avail) (bg : Option (Wrd I)) :
    (WAtom.coeff _ _ (WW.rightMat x y bg F)).op.Avail := by
  simpa only [WAtom.op, onRight_atom, WAtom.onRight_coeff] using h.onRight bg

lemma Avail.coeff_putVec {x : Wrd I} {v : x.ι → ℤ}
    (h : (WAtom.coeff 1 x (x.putVec none v)).op.Avail) (bg : Option (Wrd I)) :
    (WAtom.coeff _ _ (x.putVec bg v)).op.Avail := by
  rw [← WW.putVec_right]
  exact (uniform_avail (WW.uniform_put_unit bg)).coeff_comp (h.coeff_right bg)

lemma primary_putVec_avail (A : Primary) (i : I) (c : ℝ) (v) (bg : Option (Wrd I)) :
    (WAtom.coeff _ _ ((Wrd.ins (.plus A) i c).putVec bg v)).op.Avail := by
  apply Avail.coeff_putVec
  exact weights_avail (1 : WW Unit) (.atom (.plus A) ()) i c
    (Coeff.DRWeights.trivial _) A.height_spec _

end WOp

namespace Sense

variable {R : Realization} [R.World] [Finite I] [LinearOrder I] (S : Sense R p I)
variable {ps : List (Cut (STw p I))} {i : I}

lemma puff_alb (m : S.Moored ps i) (A : Primary) (c : ℝ) (x : A.obj.ι → ℤ)
    (h : ∀ g, A.obj.act p g *ᵥ (fun a => (x a : ℤ_[p])) = (fun a => (x a : ℤ_[p])))
    (bg : Option (Wrd I)) :
    let w := Wrd.ins (.plus A) i c
    S.puff w bg (by simp [w]) m (Brume.ofMist p ∘ A.alb p c x) =
      (((WAtom.coeff _ _ (w.putVec bg x)).op.eval S ps).relax (by simp)).nat := by
  intro w
  apply (S.tints_puff ..).unique _ m
  apply Dyed.coeff _ _ ((WOp.primary_putVec_avail A i c x bg).ready S)
  apply Dyed.putVec
  exact S.dyed_dew (by simp) (by simp) (A.dew_alb p c x i h)

end Sense
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
