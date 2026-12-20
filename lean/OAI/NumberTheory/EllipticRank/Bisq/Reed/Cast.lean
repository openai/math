module
public import OAI.NumberTheory.EllipticRank.Bisq.Reed.Press
public import OAI.NumberTheory.EllipticRank.Bisq.Reed.Pipe

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally
set_option synthInstance.maxSize 4096

variable {z : Archive}
open Igneous.Radio Ramp
open scoped Rack
open scoped Bench Kilnbits

namespace Needle

variable [z.Ukulele] [z.Paver] [z.PaverOK]
variable (n : Needle z)

private def spot (B D t k : ℕ) : Fin (B+1) × Fin (D+1) :=
  (⟨min t B,by omega⟩, ⟨min k D,by omega⟩)

private theorem chain (B D : ℕ) {A : Type*} (a : A) (f g : Fin B → A → A) :
    ∃ x : Fin (B+1) × Fin (D+1) → A,
      (∀ i : Fin B, x (spot B D (i.val+1) D) = f i (x (spot B D i.val 0))) ∧
      (∀ (i : Fin B) k, k < D →
        x (spot B D (i.val+1) k) = g i (x (spot B D (i.val+1) (k+1)))) := by
  let step (t : ℕ) (p : ℕ → A) (k : ℕ) :=
    if h : t < B then (g ⟨t,h⟩)^[D-k] (f ⟨t,h⟩ (p 0)) else a
  let y : ℕ → ℕ → A := Nat.rec (fun _ => a) step
  let x (r : Fin (B+1) × Fin (D+1)) := y r.1.val r.2.val
  have e t k (l : t ≤ B) (m : k ≤ D) : x (spot B D t k) = y t k := by
    simp [x,spot,min_eq_left l,min_eq_left m]
  have z (i : Fin B) k : y (i.val+1) k = (g i)^[D-k] (f i (y i.val 0)) := by
    change step i.val (y i.val) k = _
    simp [step]

  refine ⟨x,fun i => ?_,fun i k l => ?_⟩
  · rw [e _ _ i.isLt le_rfl,e _ _ i.isLt.le (by omega),z]; simp
  · rw [e _ _ i.isLt l.le,e _ _ i.isLt l,z,z,
      show D-k = D-(k+1)+1 by omega, Function.iterate_succ_apply']

private theorem chain_star (A : NSA.Obj) (a : A) (f g : Beat ⟶ᵢ A ⟶ᵢ A) :
    ∃ x : StageRow ⟶ᵢ A,
      (∀ i, x (jobRow i full) = f i (x (row (hval i) 0))) ∧
      (∀ i k, k < full → x (jobRow i k) = g i (x (jobRow i (k+1)))) := by
  revert a
  standardize; intro a; exact chain _ _ a f g

/-- Ensemble performance on raw flags. Each beat rises at full depth,
then folds over Pipe through the depths, splitting both ways.
Leakage control is built on this pairing. -/
structure Cast where
  blob : Coat z.E → StageRow → Pipe → z.rawDeck.Flag
  legal : Legal blob
  band (c r j) : Banded (count r) (blob c r j)
  rise (c i j) :
    blob c (jobRow i full) j = blob c (row (hval i) 0) j + (n.dot (c i j)).val.val
  step (c i k) (l : k < full) (j) :
    blob c (jobRow i k) j = (blob c (jobRow i (k+1)) (below j)).halve
      (blob c (jobRow i (k+1)) (above j)) (side j)

attribute [legal] Cast.legal

theorem cast [z.main.C.FullStock] : Nonempty (Cast n) := by
  obtain ⟨p⟩ := n.press
  let A := Coat z.E ⟶ᵢ Pipe ⟶ᵢ p.T
  let a : A := ★[o:=p.stock](fun _ _ => o)
  let f : Beat ⟶ᵢ A ⟶ᵢ A :=
    ★[b:=p.feed](fun i v c j => b (i,c i j,v c j))
  let g : Beat ⟶ᵢ A ⟶ᵢ A :=
    opack fun i => opack fun v => opack fun c => opack fun j =>
      p.fold (ipair i (ipair (side j) (ipair (v c (below j)) (v c (above j)))))
  obtain ⟨x,e,h⟩ := chain_star A a f g
  refine ⟨⟨fun c r j => p.read (count r) (x r c j), by legal,
    fun _ _ _ => p.band .., fun c i j => ?_, fun c i k l j => ?_⟩⟩
  · have ev (v) : f i v c j = p.feed (ipair i (ipair (c i j) (v c j))) := by
      standardize; rfl
    rw [count_job,count_start,e,ev,p.rise]
  · have ev (v) : g i v c j =
        p.fold (ipair i (ipair (side j) (ipair (v c (below j)) (v c (above j))))) := by
      standardize; rfl
    rw [count_job,count_job,h i k l,ev,p.step]
