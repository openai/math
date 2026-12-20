module
public import OAI.NumberTheory.EllipticRank.Low.Wealth

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

variable {r : Reel} {h : Hall r} {a b c : r.sig.Wire}
open Obj Cable

variable {t : Tune r.G r.L}

variable [h.B.Rolls] (q : Hot h.B)

/-- Lift supply across product frames. -/
theorem Hot.every {P : Probe} {A : P → r.sig.Wire} {U : ∀ p, Film h (A p)}
    (hA : Legal A) (hU : Legal U) :
    Rush q.toCompiler (fun _ => 0) U := by
  let K : Probe := ⟨P ×ᵢ h.J,inferInstance⟩
  intro I g hg j hj
  have run := q.supply (a := fun k : K => core (A (ifst k)))
    (Z := fun k => (U (ifst k)).frame (isnd k)) (by legal) (by legal)
  let Goal (p : I → P) (j : I → h.J) := q.Fast (fun _ => 0) (fun i => (U (p i)).frame (j i))
  have mid : Goal (fun i => ifst (ipair (g i) (j i))) (fun i => isnd (ipair (g i) (j i))) :=
    run.pull (fun i => ipair (g i) (j i))
      (by obtain ⟨_,rfl⟩ := hg; obtain ⟨_,rfl⟩ := hj; is_internal)
  simpa only [ifst_ipair,isnd_ipair] using mid

def Hot.spool : Spool h where
  compiler := q.toCompiler
  budget _ := 0
  cap := 0
  pos _ := le_rfl
  capped _ := le_rfl
  cap_nonneg := le_rfl
  wall hA := ⟨q.every hA (by legal),q.every hA (by legal)⟩
  Script _ := True
  bot := trivial
  top := trivial
  image := by intros; trivial
  ker := by intros; trivial
  prod := by intros; trivial
  pi := by intros; trivial
  lag U := U
  lag_script := by intros; trivial
  lag_rush := by
    intro I A U _ k K g hg j hj
    exact q.reset (k g hg j hj)

instance : (Hot.spool q).Ready t where
  lag _ := .refl
  joint hA hU _ := ⟨_,⟨fun _ => trivial,q.every hA hU⟩,fun _ => .refl⟩

theorem Hot.dubs (t : Tune r.G r.L) (U : Film h a) : (Hot.spool q).Dubs t U :=
  Spool.Cheap.dubs ⟨fun _ => trivial,q.every (by legal) (by legal)⟩
