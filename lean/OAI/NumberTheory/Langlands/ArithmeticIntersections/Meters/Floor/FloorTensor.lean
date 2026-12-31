module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Floor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.ScanAPI

/-!
# Literal finite drawer products in a raw sample
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open scoped Ac SG
open Measurements Filter Patchwork
open Epoch

namespace Floor

variable {rawFog : UFrame ℕ} [RawFree rawFog]
variable {p : ℕ} [Fact p.Prime] {N : Type} {r : Epoch p N} {n : ℕ}

@[implicit_reducible]
def rack : {n : ℕ} → (Fin n → Floor) → Floor
 | 0, _ => Floor.one
 | _+1, X => X 0 ⋄₉ rack (X ∘ Fin.succ)

def unroll : {n : ℕ} → (X : Fin n → Floor) → (s : ℕ) →
    (rack X).flat s ≃ (∀ i, (X i).flat s)
 | 0, _, _ => ⟨fun _ i => i.elim0,fun _ => (),fun _ => rfl,fun _ => funext (fun i => i.elim0)⟩
 | n+1, X, s =>
    ((Equiv.refl ((X 0).flat s)).prodCongr (unroll (n := n) (X ∘ Fin.succ) s)).trans (Fin.consEquiv (fun i => (X i).flat s))

def bundle (X : Fin n → Floor) (x : ∀ i, r.Clip (X i).flat) :
    r.Clip (rack X).flat :=
  pull (unroll X) (family x)

lemma bundle_tame (X : Fin n → Floor) (x : ∀ i, r.Clip (X i).flat)
    (h : ∀ i, r.Tame norming (x i)) :
    r.Tame norming (bundle X x) :=
  (Tame.pi h).pull _

lemma bundle_zero (X : Fin 0 → Floor) (x : ∀ i, r.Clip (X i).flat) :
    bundle X x = r.blank := by
  have e : x = fun _ => r.blank := funext fun i => i.elim0
  rw [bundle, e, ← blank_family, pull_blank]

open Cuts in
lemma bundle_succ (X : Fin (n+1) → Floor) (x : ∀ i, r.Clip (X i).flat) :
    bundle X x = bothClip (x 0) (bundle (X ∘ Fin.succ) (fun i => x i.succ)) := by
  funext s
  simp only [bundle, pull, family, crowd, State.pull_iSup, ← State.pull_comp,
    bothClip, twin]
  have sup (f : Fin (n+1) → State (r.c s).D.data ((rack X).flat s)) :
      ⨆ i, f i = f 0 ⊔ ⨆ i : Fin n, f i.succ :=
    le_antisymm
      (iSup_le (Fin.cases le_sup_left (fun i => le_sup_of_le_right (le_iSup (fun i : Fin n => f i.succ) i))))
      (sup_le (le_iSup ..) (iSup_le fun i => le_iSup f i.succ))
  rw [sup, unroll]
  simp [Function.comp_def]
  rfl

variable {D : Type} [Finite D] (S : Shelf D)

@[implicit_reducible] def stall (d : D) : Floor :=
  ⟨S.dec.drawer d, fun _ => S.dec.drawer d, fun _ => ⟨_,S.dec.ok d⟩,
     fun _ => ⟨fun x _ => x, fun y => y (), fun _ => rfl, fun _ => rfl⟩⟩

def zipThrough (e : Fin n ≃ D) (s : ℕ) :
    S.flat s ≃ (rack (stall S ∘ e)).flat s :=
  (S.dec.openAt s).trans
    ((Equiv.piCongrLeft _ e).symm.trans (unroll (stall S ∘ e) s).symm)

def tyer (e : Fin n ≃ D) : GA (lot S) (rack (stall S ∘ e)) :=
  Specs.Gate.total (zipThrough S e) (fun _ => allows _ _ _ _)

open Cuts in
lemma tied (x : ∀ d, r.Clip (S.dec.drawer d)) (e : Fin n ≃ D) :
    pull (zipThrough S e) (bundle (stall S ∘ e) (fun i => x (e i))) =
      r.weave (.std S) x := by
  funext s
  rw [weave_eq]
  simp only [bundle, pull, family, crowd, State.pull_iSup, ← State.pull_comp]
  refine Eq.trans ?_ (e.iSup_comp (g := fun d => (x d s).pull (fun w => S.dec.openAt s w d)))
  apply iSup_congr
  intro i
  refine congrArg (fun f => (x (e i) s).pull f) ?_
  funext w
  let a := (Equiv.piCongrLeft (fun d => S.dec.drawer d s) e).symm (S.dec.openAt s w)
  exact congrFun ((unroll (stall S ∘ e) s).apply_symm_apply a) i


variable {C : Ac.{0}} [Tensor C] [Rows C]
variable {R : LabelCat C Floor} [R.Law] {w : Stand R r} {k : w.film.price.Recovery}

def spoolUp (U : LMS R.cat) :
    {n : ℕ} → (X : Fin n → Floor) → (∀ i, U (R.sensorRow (X i))) →
    U (R.sensorRow (rack X))
 | 0, _, _ => 0
 | n+1, X, y => U.act (R.sensorMul (X 0) (rack (X ∘ Fin.succ)))
     (U.mul (y 0) (spoolUp U (n := n) (X ∘ Fin.succ) (fun i => y i.succ)))

lemma bundle_mark (h : w.Scans k) (X : Fin n → Floor)
    (x : ∀ i, r.Clip (X i).flat) (t : ∀ i, r.Tame norming (x i)) :
    w.mark k (rack X) (bundle X x) =
      spoolUp k.S X (fun i => w.mark k (X i) (x i)) := by
  induction n with
  | zero => rw [bundle_zero, spoolUp]; exact h.blank _
  | succ n ih =>
    let Y := X ∘ Fin.succ
    let y : ∀ i : Fin n, r.Clip (Y i).flat := fun i => x i.succ
    have ty (i) : r.Tame norming (y i) := t i.succ
    have g := h.prod (X 0) (rack Y) (t 0) (bundle_tame Y y ty)
    rw [ih Y y ty] at g
    rw [bundle_succ, spoolUp]
    exact g.symm

/-- A reading assembled from clips on each drawer equals (up to the
canonical sensor isomorphism of unpacking) the product of the corresponding
readings in the single raw system, in any drawer order. -/
theorem unfold_mark (h : w.Scans k) (e : Fin n ≃ D)
    (x : ∀ d, r.Clip (S.dec.drawer d)) (t : ∀ d, r.Tame norming (x d)) :
    k.S.act (R.sensorMap (tyer S e)) (w.mark k (lot S) (r.weave (S := S) (.std S) x)) =
      spoolUp k.S (stall S ∘ e) (fun i => w.mark k (stall S (e i)) (x (e i))) := by
  refine Eq.trans ?_ (bundle_mark h (stall S ∘ e) (fun i => x (e i)) (fun i => t _))
  have a : (tyer S e).Mark (fun s => zipThrough S e s) := rfl
  refine h.gate _ (.weave (S := S) (.std S) t) (bundle_tame _ _ (fun i => t (e i))) ?_
  filter_upwards [a.ae] with s hs
  rw [funext hs]
  exact congrFun (tied S x e) s

end Floor
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
