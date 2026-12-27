module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.Basis
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Telescope
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.Represents

/-!
# Integral phase transitions

We need two views of coefficient/cutoff transitions: measured with
respect to local étale coordinates, over Ainf, and with respect to
global étale coordinates, necessarily reduced since the phase label
involves the global representation. Compatibility with period
columns is stated at full precision.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.MatRep
open Disk Common.Hodge P2 P3 _root_.MeasureTheory MeasureTheory SimpleFunc

variable {p : Nat.Primes} {ι κ ν : Type} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]

/-- Transition test in local coordinates. -/
def Prism (X : LocalRep p ι) (Y : LocalRep p κ) (c d : ℝ)
    (f : Matrix κ ι ℤ_[p]) (F : Matrix κ ι (Mist p)) : Prop :=
  ∀ θ, Focus (X.frame (freq p c θ)) (Y.frame (freq p d θ)) f
    (F.map (evalRingHom θ))

variable {X : LocalRep p ι} {Y : LocalRep p κ} {Z : LocalRep p ν}
variable {c d e : ℝ} {f : Matrix κ ι ℤ_[p]} {F : Matrix κ ι (Mist p)}

namespace Prism

lemma one : X.Prism X c c 1 1 := by
  intro θ
  rw [Matrix.map_one _ (map_zero _) (map_one _)]
  exact Focus.one _

lemma mul {g} {G} (k : Y.Prism Z d e g G) (h : X.Prism Y c d f F) :
    X.Prism Z c e (g*f) (G*F) := by
  intro θ
  rw [Matrix.map_mul]
  exact (k _).mul (h _)

lemma eq {g} {G} (h : X.Prism Y c d f F) (k : X.Prism Y c d g G)
    (e : f = g) : F = G :=
  matrix_ext fun _ => (h _).eq (k _) e

open scoped _root_.Matrix

lemma shines (h : X.Prism Y c d f F) (hf : X.IsEquivariant Y f)
    (y : Y.IsDR)
    {v a N} (ha : X.Shines c N v a) :
    Y.Shines d N (Cris.map (base p) hf.Vhom v) (F *ᵥ a) := by
  intro θ
  have eq : (fun i => (F *ᵥ a) i θ) = F.map (evalRingHom θ) *ᵥ (fun i => a i θ) :=
    funext ((evalRingHom θ).map_mulVec F a)
  rw [eq]
  exact hf.represents (y.isFrame _) (h θ) (ha θ)

lemma clear (h : X.Prism Y c d f F) (hf : X.IsEquivariant Y f)
    (y : Y.IsDR)
    {v N} (ha : X.Clear c N v) :
    Y.Clear d N (Cris.map (base p) hf.Vhom v) :=
  let ⟨_,ha⟩ := ha
  (h.shines hf y ha).clear

end Prism

/-- Phase cutoff transition. -/
def phaseTau (X : LocalRep p ι) (c d : ℝ) : Matrix ι ι (Mist p) :=
  .of fun i j => ((freq p c).pair (freq p d)).map fun u => X.tau u.1 u.2 i j

def phaseRefract (X : LocalRep p ι) (Y : LocalRep p κ) (c : ℝ)
    (f : Matrix κ ι ℤ_[p]) : Matrix κ ι (Mist p) :=
  .of fun i j => (freq p c).map fun k => X.refract Y k f i j

/-- Insertion of local étale coordinates. -/
def phaseShoot (X : LocalRep p ι) (c : ℝ) : Matrix ι ι (Mist p) :=
  .of fun i j => (freq p c).map fun k => X.shoot k i j

lemma phaseShoot_eval (X : LocalRep p ι) (c) (θ) :
    (X.phaseShoot c).map (evalRingHom θ) = X.shoot (freq p c θ) := rfl

lemma phaseTau_eval (X : LocalRep p ι) (c d) (θ) :
    (X.phaseTau c d).map (evalRingHom θ) = X.tau (freq p c θ) (freq p d θ) := rfl

lemma phaseRefract_eval (X : LocalRep p ι) (Y : LocalRep p κ) (c f) (θ) :
    (X.phaseRefract Y c f).map (evalRingHom θ) = X.refract Y (freq p c θ) f := rfl

variable {m l : ℤ}

lemma DRWeights.prism_phaseTau (x : X.DRWeights 0 m) (le : c ≤ d) :
    X.Prism X c d 1 (X.phaseTau c d) :=
  fun _ => x.focus_tau (freq_mono _ le)

lemma IsEquivariant.prism_phaseRefract (hf : X.IsEquivariant Y f)
    (x : X.IsDR) (y : Y.IsDR) (c : ℝ) :
    X.Prism Y c c f (X.phaseRefract Y c f) :=
  fun _ => hf.focus_refract x y _

lemma IsEquivariant.exists_prism (hf : X.IsEquivariant Y f)
    (x : X.DRWeights 0 m) (y : Y.IsDR) (le : c ≤ d) :
    ∃ F, X.Prism Y c d f F := by
  have h := (hf.prism_phaseRefract x.isDR y d).mul (x.prism_phaseTau le)
  rw [Matrix.mul_one] at h
  exact ⟨_,h⟩

lemma Prism.shoot (h : X.Prism Y c d f F)
    (x : X.DRWeights 0 m) (y : Y.DRWeights 0 l) :
    F * X.phaseShoot c = Y.phaseShoot d * f.map (algebraMap _ _) := by
  refine matrix_ext fun θ => ?_
  rw [Matrix.map_mul, Matrix.map_mul]
  exact shoot_focus x y (h θ)

end BSD.P4.MatRep

namespace BSD.P4.Disk.Mer

open P3 Common.Hodge

lemma toWLoc_algebraMap (p : Nat.Primes) (n : ℕ) (a : ℤ_[p]) :
    toWLoc p n (algebraMap _ _ a) = algebraMap _ _ a := by
  change toWLoc p n (of p (algebraMap _ _ a)) = _
  rw [toWLoc_of]
  exact (IsScalarTower.algebraMap_apply ℤ_[p] (AInf p) (WLoc p n) a).symm

end BSD.P4.Disk.Mer

namespace BSD.P4.MatRep
open Disk Common.Hodge P2 P3 _root_.MeasureTheory MeasureTheory SimpleFunc

variable {p : Nat.Primes} {ι κ : Type} {c d : ℝ}
variable {f : Matrix κ ι ℤ_[p]} {F : Matrix κ ι (Mist p)}

private lemma mold (F : Matrix κ ι (Mist p)) (n) (θ) :
    ((F.map (Mist.red p n)).map (mapRingHom WLoc.ι)).map (evalRingHom θ) =
      ((F.map (evalRingHom θ)).map (Mer.of p)).map (Mer.toWLoc p n) :=
  Matrix.ext fun _ _ => (WLoc.ι_map _).trans (Mer.toWLoc_of ..).symm

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {X : LocalRep p ι} {Y : LocalRep p κ}

lemma Prism.frame (h : X.Prism Y c d f F) (n) :
    (Y.phaseFrame n d).val * (F.map (Mist.red p n)).map (mapRingHom WLoc.ι) =
      f.map (algebraMap _ _) * (X.phaseFrame n c).val := by
  refine matrix_ext fun θ => ?_
  rw [Matrix.map_mul, Matrix.map_mul, ← MIso.val_map, phaseFrame_eval,
      ← MIso.val_map (X.phaseFrame n c), phaseFrame_eval, mold, MIso.val_map,
      ← Matrix.map_mul,(h θ).square,Matrix.map_mul]
  congr 1
  exact Matrix.ext fun _ _ => Mer.toWLoc_algebraMap ..

lemma DRWeights.frame_shoot {m : ℤ} (x : X.DRWeights 0 m) (c : ℝ) (n) :
    ((X.phaseShoot c).map (Mist.red p n)).map (mapRingHom WLoc.ι) =
      (X.phaseFrame n c).inv := by
  refine matrix_ext fun θ => ?_
  rw [mold,phaseShoot_eval,x.map_shoot,← MIso.inv_map (X.phaseFrame n c),phaseFrame_eval]
  rfl

variable {G : MatRep ℤ_[p] GQ ι} {H : MatRep ℤ_[p] GQ κ}

lemma IsEquivariant.label (hf : G.IsEquivariant H f) (n) :
    (H.phaseLabel n).val * f.map (algebraMap _ _) =
      f.map (algebraMap _ _) * (G.phaseLabel n).val := by
  refine matrix_ext fun θ => ?_
  rw [Matrix.map_mul, Matrix.map_mul]
  change (H.act θ.rep.g).map (algebraMap _ _) * f.map (algebraMap _ _) =
    f.map (algebraMap _ _) * (G.act θ.rep.g).map (algebraMap _ _)
  rw [← Matrix.map_mul,hf,Matrix.map_mul]

lemma Prism.etale (hf : G.IsEquivariant H f)
    (h : (G.res (ratPlace p).loc).Prism (H.res (ratPlace p).loc) c d f F)
    (n) :
    (H.phaseEt n d).val * (F.map (Mist.red p n)).map (mapRingHom WLoc.ι) =
      f.map (algebraMap _ _) * (G.phaseEt n c).val := by
  let ρ := mapRingHom (X := Phase p) (WLoc.ι (p := p) (n := n))
  have e : (f.map (algebraMap _ _)).map ρ = f.map (algebraMap _ _) :=
    Matrix.ext fun _ _ => SimpleFunc.ext fun _ =>
      (IsScalarTower.algebraMap_apply _ (WInt p n) (WLoc p n) _).symm
  rw [phaseEt,phaseEt,MIso.val_mul,MIso.val_mul,Matrix.mul_assoc,h.frame,← Matrix.mul_assoc,
    ← e,MIso.val_map, ← Matrix.map_mul, hf.label, Matrix.map_mul, Matrix.mul_assoc]
  rfl

/-- Insertion of global étale coordinates. Integral matrix. -/
def globalShoot (G : MatRep ℤ_[p] GQ ι) (n) (c : ℝ) :
    Matrix ι ι (SimpleFunc (Phase p) (WInt p n)) :=
  ((G.res (ratPlace p).loc).phaseShoot c).map (Mist.red p n) * (G.phaseLabel n).inv

lemma DRWeights.globalShoot {m : ℤ}
    (x : (G.res (ratPlace p).loc).DRWeights 0 m) (n) (c : ℝ) :
    (G.globalShoot n c).map (mapRingHom WLoc.ι) = (G.phaseEt n c).inv := by
  rw [MatRep.globalShoot,phaseEt, MIso.inv_mul, Matrix.map_mul,x.frame_shoot]
  rfl
end BSD.P4.MatRep

end OAI.NumberTheory.BirchSwinnertonDyer
