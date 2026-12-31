module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.FIO
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOKernel

/-!
# Atlas operator calculus: interface

`Beam.FIO.API` packages the main analytic facts. User-facing API
(including principal symbol calculus) continues in `FIO.API`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open scoped Extensions.Matrix

open SmoothBranching.Micro SmoothBranching.Ultra
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

/-! ## High-frequency compatibility with transitions -/

/-- Scalar symbol shared across the atlas at high frequency. -/
def SharedHigh (Y : Mfd 3) [Pack Y] (r : ℝ) (b : Budget)
    (q : Hy (PS 3 → ℂ)) : Prop :=
  ∀ (i j : Disk Y) (z : Hy (PS 3)), 1 ≺[b] brk z.2 → Ev (Overlap i j r z.1) →
    Ev (q (jumpP i j z) = q z)

/-- Like `Synced` but only at high frequency. -/
def SyncedHigh {Y : Mfd 3} [Pack Y] {I J : Type} [Fintype I] [Fintype J]
    (r : ℝ) (b : Budget) (F : PBun Y I) (G : PBun Y J)
    (a : Hy (MSym 3 I J)) : Prop :=
  ∀ (i j : Disk Y) (z : Hy (PS 3)), 1 ≺[b] brk z.2 → Ev (Overlap i j r z.1) →
    Ev (G.cmat i j z.1 * a (jumpP i j z) = a z * F.cmat i j z.1)

namespace FIO

/-! ## Fixed linear decomposition -/

section
variable {Y : Mfd 3} [Pack Y] {I J : Type} [Fintype I] [Fintype J]

/-- Masked delivery j to i. -/
def via (p : PM Y) (i j : Disk Y) : FOp 3 I I :=
  byField (p i) ∘ₗ deliver i j ∘ₗ byField (p j)

/-- The part to be sent j to i in the decomposition. -/
def branch (p : PM Y) (i j : Disk Y) : FOp 3 I J →ₗ[ℂ] FOp 3 I J :=
  if i = j then 0 else {
    toFun T := deliver j i ∘ₗ byField (p i) ∘ₗ T ∘ₗ byField (p j)
    map_add' := by intros; rw [LinearMap.add_comp, LinearMap.comp_add, LinearMap.comp_add]
    map_smul' := by
      intros
      rw [LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.comp_smul]
      rfl
  }

/-- The local part in the decomposition. -/
def trunk (p : PM Y) : FOp 3 I J →ₗ[ℂ] FOp 3 I J where
  toFun T := T - ∑ i, ∑ j, via p i j ∘ₗ branch p i j T
  map_add' := by
    intros
    simp only [map_add, LinearMap.comp_add, Finset.sum_add_distrib, add_sub_add_comm]
  map_smul' := by
    intros
    simp only [map_smul, LinearMap.comp_smul, ← Finset.smul_sum, smul_sub,
      RingHom.id_apply]

theorem branch_apply (p : PM Y) (i j : Disk Y) (T : FOp 3 I J) :
    branch p i j T = if i = j then 0 else
      deliver j i ∘ₗ byField (p i) ∘ₗ T ∘ₗ byField (p j) := by
  unfold branch
  split <;> rfl

theorem trunk_apply (p : PM Y) (T : FOp 3 I J) :
    trunk p T = T - ∑ i, ∑ j, via p i j ∘ₗ branch p i j T := rfl

theorem decompose (p : PM Y) (T : FOp 3 I J) :
    T = trunk p T + ∑ i, ∑ j, via p i j ∘ₗ branch p i j T :=
  (sub_add_cancel ..).symm

end

attribute [irreducible] branch trunk

/-! ## Contract -/

class API : Prop where
  ord {Y : Mfd 3} [Pack Y] {I J : Type} [Fintype I] [Fintype J]
      {r : Rad} {b : Budget} {m : ℝ} {T : Hy (FOp 3 I J)}
      (h : FIO Y r b m T) :
    OrdOp b m T

  comp {Y : Mfd 3} [Pack Y] {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
      {r : Rad} {b : Budget} {m l : ℝ}
      {S : Hy (FOp 3 J K)} {T : Hy (FOp 3 I J)}
      (h : FIO Y r b m S) (g : FIO Y r b l T) :
    FIO Y r b (m + l) (S ∘ₗ T)

  adj {Y : Mfd 3} [Pack Y] {I J : Type} [Fintype I] [Fintype J]
      {r : Rad} {b : Budget} {m : ℝ} {T : Hy (FOp 3 I J)}
      (h : FIO Y r b m T) :
    FIO Y r b m (Micro.adj T)

  glue {Y : Mfd 3} [Pack Y] {I : Type} [Fintype I]
      {r : Rad} {b : Budget} {p q : PM Y}
      (F : PBun Y I) (hp : PMask r p) (hq : PMask r q) :
    FIO Y r b 0 (F.glue p q)

  of_via {Y : Mfd 3} [Pack Y] {I : Type} [Fintype I]
      {r : Rad} {b : Budget} {p : PM Y}
      (hp : PMask r p) (i j : Disk Y) :
    FIO Y r b 0 (via (I := I) p i j)

  /-- Commute with a principal scalar shared across the atlas. -/
  comm_scalar_leading {Y : Mfd 3} [Pack Y] {I J : Type} [Fintype I] [Fintype J]
      [DecidableEq I] [DecidableEq J]
      {r : Rad} {b : Budget} {m l : ℝ} {T : Hy (FOp 3 I J)}
      {R : Hy (FOp 3 I I)} {L : Hy (FOp 3 J J)} {q : Hy (PS 3 → ℂ)}
      (h : FIO Y r b m T)
      (hR : Leading b l R (fun z => q z • 1))
      (hL : Leading b l L (fun z => q z • 1))
      (hq : SharedHigh Y r b q) :
    FIO Y r b (m + l - 1) ((T ∘ₗ R) - (L ∘ₗ T))

  /-- Commute an operator with bundle-intrinsic principal symbol through
  the bundle transfers. See also `Lead.comm_glue`. -/
  comm_glue_leading {Y : Mfd 3} [Pack Y] {I J : Type} [Fintype I] [Fintype J]
      {r : Rad} {b : Budget} {m : ℝ} {T : Hy (FOp 3 I J)}
      {a : Hy (MSym 3 I J)} {F : PBun Y I} {G : PBun Y J}
      {p q : PM Y}
      (h : Leading b m T a) (ha : SyncedHigh r b F G a)
      (hp : PMask r p) (hq : PMask r q) :
    FIO Y r b (m - 1) ((T ∘ₗ F.glue p q) - (G.glue p q ∘ₗ T))

  /-- Localization: if the microlocal sandwich excludes off-diagonal
  transfers, then the result is a standard operator (with the expected
  microsupport). -/
  sandwich {Y : Mfd 3} [Pack Y] {I J : Type} [Fintype I] [Fintype J]
      {K L : Type} [Fintype K] [Fintype L]
      {r : Rad} {b : Budget} {m o n : ℝ} {T : Hy (FOp 3 I J)}
      {A : Hy (FOp 3 J K)} {B : Hy (FOp 3 L I)} {s t : Hy (Set (PS 3))}
      (h : FIO Y r b m T)
      (hA : PZone b o s A) (hB : PZone b n t B)
      (hsep : ∀ i j : Disk Y, i ≠ j →
        Ev (∀ z : PS 3, Overlap j i r z.1 → z ∈ t → jumpP j i z ∉ s)) :
    PZone b (o + m + n) (s ∩ t) (A ∘ₗ T ∘ₗ B)

  /-- See `decompose`. -/
  trunk_std {Y : Mfd 3} [Pack Y] {I J : Type} [Fintype I] [Fintype J]
      {r : Rad} {b : Budget} {m : ℝ} {T : Hy (FOp 3 I J)}
      {p : PM Y} (h : FIO Y r b m T)
      (hp : PMask 1 p) (hp' : ∀ i, Set.EqOn (p i) 1 (orbit i r)) :
    StdOp b m (trunk p T)

  branch_zone {Y : Mfd 3} [Pack Y] {I J : Type} [Fintype I] [Fintype J]
      {r : Rad} {b : Budget} {m : ℝ} {T : Hy (FOp 3 I J)}
      {p : PM Y} (h : FIO Y r b m T)
      (hp : PMask 1 p) (i j : Disk Y) :
    PZone b m {z | Overlap j i r z.1} (branch p i j T)

  of_approx {Y : Mfd 3} [Pack Y] {I J : Type} [Fintype I] [Fintype J]
      {r : Rad} {b : Budget} {m : ℝ} {T : Hy (FOp 3 I J)}
      (h : ∀ s, ∃ S : Hy (FOp 3 I J), FIO Y r b m S ∧ OrdOp b s (T - S)) :
    FIO Y r b m T

  /-- If standard at some order, then standard at this order. -/
  to_std {Y : Mfd 3} [Pack Y] {I J : Type} [Fintype I] [Fintype J]
      {r : Rad} {b : Budget} {m l : ℝ} {T : Hy (FOp 3 I J)}
      (h : FIO Y r b m T) (hl : StdOp b l T) :
    StdOp b m T

  sup_band {Y : Mfd 3} [Pack Y] {I J : Type} [Fintype I] [Fintype J]
      {r : Rad} {b : Budget} {m : ℝ} {T : Hy (FOp 3 I J)}
      {R : Hy ℝ → Hy ℝ → Prop} [GRel R b] {A p : Hy ℝ}
      (h : FIO Y r b m T) (hp : Ev (1 ≤ p))
      {s : Hy (Set (Λ 3))} (hs : Annular b p s) {u : Hy (FSeq 3 I)}
      (hl : Ev (Supported (Prod.fst ⁻¹' s) u))
      (hu : ∀ x : Hy (V 3), R ‖vsynth u x‖ A)
      (x : Hy (V 3)) :
    R ‖vsynth (T u) x‖ (p ^ m * A)

  mat_far {Y : Mfd 3} [Pack Y] {I J : Type} [Fintype I] [Fintype J]
      {r : Rad} {b : Budget} {m : ℝ} {T : Hy (FOp 3 I J)}
      (h : FIO Y r b m T)
      {k : Hy (Λ 3 × J)} {l : Hy (Λ 3 × I)}
      (hf : Ev (brk (freq k.1) * 1.2 ≤ brk (freq l.1) ∨
                brk (freq l.1) * 1.2 ≤ brk (freq k.1))) (a d) :
    ‖mat T k l‖ ≲[b] vsob a k * vsob d l

export API (ord comp adj glue of_via comm_scalar_leading comm_glue_leading sandwich
  trunk_std branch_zone of_approx to_std sup_band mat_far)

end FIO

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam
