module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Thin.Yard.Draft

/-!
# Local coverage on drafts

The mesh recovers the branch tests. Conversely, with the tests
present at unit dilation the meshes collectively cost at most
the summed uppers.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Thin
open PF Desk NumberField Filter
open scoped Topology
open Real (log)

set_option autoImplicit false

namespace Sight

variable [VerticalSystem] {V : Venue} {J L : Type} [Finite L]
  (c : Scale → J → ℝ)

def center (s : Raster V L) (j) := s.vert (-(fun σ => c σ j))

lemma contains {s : Raster V L} {a} (h : (fun σ => plates (c σ) a) ≤ s) (j) :
    still (a j) ≤ center c s j := by
  intro σ
  have k := Pad.vert_mono
    ((le_iSup (fun i => (a i).vert (c σ i)) j).trans (h σ)) (-c σ j)
  rw [Pad.vert_vert,add_neg_cancel,Pad.vert_zero] at k
  exact k

variable [Fintype J] {w : View V} {s : Raster V L} {a : J → Pad V L}

lemma covers {f : J → ℝ} (h : ∀ j, w.Covers (center c s j) (still (a j)) (f j)) :
    w.Covers s (fun σ => plates (c σ) a) (∑ j, f j) := by
  rw [← finsum_eq_sum_of_fintype,
    show (fun σ => plates (c σ) a) =
      ⨆ j, (still (a j)).vert (fun σ => c σ j)
      from funext fun _ => by rw [iSup_apply]; rfl]
  exact View.Covers.iSup fun j => (w.covers_vert_iff ..).mpr (h j)


lemma sum {f : J → ℝ} (h : ∀ j, w.Covers s (still (a j)) (f j)) :
    w.Covers s (still (⨆ j, a j)) (∑ j, f j) := by
  rw [← finsum_eq_sum_of_fintype,
      show still (⨆ j, a j) = (⨆ j, still (a j))
      from funext fun _ => by rw [iSup_apply]; rfl]
  exact View.Covers.iSup h

end Sight

def excess {I : Type} [Fintype I] (r : I → Request) : ℝ :=
  ∑ i, (r i).upper

namespace Yard

variable [VerticalSystem] {V : Venue} {I J L X : Type} {r : I → Request}
  [Fintype I] [Fintype J] [Finite L] [Nonempty L] [Finite X]
variable (D : Yard V r J L) (x : Signals r X)

open Sight
variable [Nonempty X]

structure Wall (t : ℝ) (s : Raster V (Reel J L X)) : Prop where
  base : (fun σ => D.board σ 0) ≤ s
  wall : (fun σ => D.stampPad σ (x.border V t)) ≤ s

namespace Wall

variable {D x} {s : Raster V (Reel J L X)} {t : ℝ} (w : View V)

omit [Nonempty X] in
lemma sees (h : D.Wall x t s) (j i) (u : Plane) (hu : u ∈ (x i).w) :
    w.Sees (center D.sites s j) (V.ap.site (t • u)) (info ((x i).π ∘ strip j)) := by
  apply w.free
  refine le_trans ?_ (contains D.sites h.wall j)
  intro σ
  have k := Pad.pull_mono
    (((x i).wall_has (V := V) t hu).trans (le_iSup (fun i => (x i).wallPad V t) i))
    (strip (L := L) j)
  rw [pull_record] at k
  exact k


variable [SaveAPI]

lemma thrives (h : D.Wall x t s) (j i) :
    Thrives w (center D.sites s j) (D.spool X j i) := by
  apply (D.met j w i).along
  apply w.free
  rw [focus, ← Raster.vert_pull]
  exact fun σ => Pad.vert_mono (h.base σ) _

variable {E} (v : ∀ i, (r i).Valid E)
include v

lemma recover (h : D.Wall x t s) (hm : (fun σ => D.mesh x (D.sites σ) t) ≤ s) :
    w.Free s (fun σ => D.stampPad σ (x.branch V t)) := by
  rw [View.Free, ← Finset.sum_const_zero (s := Finset.univ (α := J))]
  apply Sight.covers; intro j
  rw [Signals.branch,Pad.pull_iSup, ← Finset.sum_const_zero (s := Finset.univ (α := I))]
  apply Sight.sum; intro i
  rw [Signal.branch,pull_chisel]
  apply (h.thrives w j i).branch (v i)
  · have k := h.sees w j i _ (x i).origin
    simp at k; exact k
  · apply w.free
    exact le_trans (fun _ => le_iSup (fun i => D.pin x j i t) i)
      (contains D.sites hm j)


lemma cover (h : D.Wall x 1 s)
    (test : (fun σ => D.stampPad σ (x.branch V 1)) ≤ s) (hp : w.p ∈ E) :
    w.Covers s (fun σ => D.mesh x (D.sites σ) 1) (Fintype.card J * excess r) := by
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Sight.covers _ fun j => Sight.sum fun i => ?_
  apply (h.thrives w j i).upper (v i) hp (h.sees w j i)
  apply w.free
  refine le_trans ?_ (contains D.sites test j)
  intro σ
  have k := Pad.pull_mono (le_iSup (fun i => (x i).branch V 1) i) (strip (L := L) j)
  rw [Signal.branch,pull_chisel] at k
  exact k

end Wall
variable [SaveAPI] {E} (v : ∀ i, (r i).Valid E)
include v

lemma recover (P : V.B.Pack X) (t) (w : DView V) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ σ in through,
      ((D.swap x σ 0 t P) w.p (w.i σ)) * D.stamp σ (x.branch V t).pack w.p (w.i σ)
        ≤ ((D.swap x σ 0 t P) w.p (w.i σ)).shift ε := by
  let s := fun σ => D.board σ 0 ⊔ D.stampPad σ (x.border V t) ⊔ D.mesh x (D.sites σ) t
  have wall : D.Wall x t s :=
    ⟨fun _ => le_sup_left.trans le_sup_left,fun _ => le_sup_right.trans le_sup_left⟩
  have cd := (wall.recover w.view v (fun _ => le_sup_right)).keep.eventually ε he

  filter_upwards [cd] with σ k
  have eq : D.swap x σ 0 t P = D.stamp σ P * (s σ).pack := by
    simp only [swap,draft,blank,lay,s,board,Pad.pack_sup,D.stamp_mul,D.stamp_pack]
    ac_rfl
  rw [eq,Pi.mul_apply,Pi.mul_apply, mul_assoc,← Probe.mul_shift]
  apply mul_le_mul' le_rfl
  rw [← D.stamp_pack]
  rw [zero_add] at k
  exact k


lemma upper (P : ℝ → V.B.Pack X) {p} (hp : p ∈ E) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ σ in through, ∀ i, D.swap x σ 0 1 (P 1) p i ≤
      (D.blank σ 0 (read V.B V.ap x P 1) p i).shift (Fintype.card J * excess r + ε : ℝ) := by
  let a σ := D.board σ 0 ⊔ D.stampPad σ (x.border V 1)
  let s σ := a σ ⊔ D.stampPad σ (x.branch V 1)
  let u σ := a σ ⊔ D.mesh x (D.sites σ) 1
  have wall : D.Wall x 1 s :=
    ⟨fun _ => le_sup_left.trans le_sup_left,fun _ => le_sup_right.trans le_sup_left⟩
  have k i : (View.mk p i).Covers s u (Fintype.card J * excess r) :=
    (wall.cover _ v (fun _ => le_sup_right) hp).keep.mono le_rfl
      (fun _ => sup_le_sup le_sup_left le_rfl)
  filter_upwards [View.uniform_gap p k ε he] with σ ks i
  have left : D.swap x σ 0 1 (P 1) = D.stamp σ (P 1) * (u σ).pack := by
    simp only [swap,draft,blank,lay,u,a,board,Pad.pack_sup,D.stamp_mul,D.stamp_pack]
    ac_rfl
  have right : D.blank σ 0 (read V.B V.ap x P 1) = D.stamp σ (P 1) * (s σ).pack := by
    simp only [x.read_as,blank,lay,s,a,board,Pad.pack_sup,D.stamp_mul,D.stamp_pack]
    ac_rfl
  simp only [left,right,Pi.mul_apply, ← Probe.mul_shift]
  exact mul_le_mul' le_rfl (ks (i,i,0))

end Yard

end Thin

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
