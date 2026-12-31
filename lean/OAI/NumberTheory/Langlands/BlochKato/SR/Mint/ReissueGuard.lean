module
public import OAI.NumberTheory.Langlands.BlochKato.SR.Mint.ReissueCost
import OAI.NumberTheory.Langlands.BlochKato.HS.TraceBasic
import OAI.Analysis.Langlands.Age.Score
import OAI.NumberTheory.Langlands.Concave.Moreau

/-!
# Turning the guard into an upper estimate for the residual
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR.Mint

open Analysis.Langlands

open _root_.MeasureTheory Filter
open scoped Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {Ω : Type} [MeasurableSpace Ω]
  {M : Age.Score G} {μ : Measure Ω} {lab : Ω → TimeGroup G}
  (B : Mint M μ lab) (f : Age G)

/-- The grading cap, valid before taking closure as well. -/
def Fits (m : B.Edit) (r : ℝ) : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b → ∀ x,
    let z := HS.joint B.d a b x
    a*b * (r - B.fare f z) ≤
      B.d.surplus a b x + B.swing f m a b z ^ 2 / 2 -
      a*b * B.charge f m z f +
      B.tests f m a b z (B.d.h.prox a x) (B.d.v.prox b x)

variable {B f} {m : B.Edit} {e a b : ℝ}

lemma Fits.mono {r r' : ℝ} (h : B.Fits f m r) (le : r' ≤ r) :
    B.Fits f m r' :=
  fun a b ha hb x =>
    (mul_le_mul_of_nonneg_left (sub_le_sub_right le _) (mul_pos ha hb).le).trans (h a b ha hb x)

lemma Fits.limit (k : B.Keeps) (hf : Paper M f) (hm : B.Tight f m)
    {A : Type*} {l : Filter A} [l.NeBot] {X : A → B.Edit} {v : A → ℝ}
    (tr : B.Tracks f l X m) (t : Tendsto v l (𝓝 e)) (h : ∀ i, B.Fits f (X i) (v i)) :
    B.Fits f m e :=
  fun _ _ ha hb _ => le_of_tendsto_of_tendsto'
    ((t.sub_const _).const_mul _)
    ((((((tr.swing k hf ..).pow 2).div_const _).const_add _).sub
      ((tr.charge k hf hm ..).const_mul _)).add
      (tr.tests k hf hm ..))
    (fun i => h i _ _ ha hb _)

namespace Reissue.Valid

open HS.Guard
variable {C : B.Reissue} (w : C.Valid m e)
include w

lemma dom : C.d.dom = B.d.dom := by
  unfold DegreePair.dom
  rw [w.hdom,w.vdom]

variable (k : B.Keeps) (hf : Paper M f) (hm : B.LocalEdit f m)
include k hf hm

private lemma credit_eq (z) (hz : z ∈ B.d.dom) :
    credit C.d C.vec e (Age.H f) (Age.V f) z (M.vec f) =
      (e - B.deduction f m) - B.fare f z + B.charge f m z f := by
  rw [k.charge_eq hf hf hm, torque_zero, M.I_self]
  have g := w.fare hz hf
  unfold credit Age.Score.Q halfDist
  unfold Reissue.fare at g
  rw [real_inner_comm]
  linear_combination -g

private lemma slope (ha : 0 < a) (hb : 0 < b) (x) :
    let z := HS.joint B.d a b x
    ∀ y ∈ C.d.dom, obj C.d a b (a*Age.H f + b*Age.V f) x y -
      obj C.d a b (a*Age.H f + b*Age.V f) x z ≤ B.swing f m a b z * dist z y := by
  intro z y hy
  rw [w.dom] at hy
  have hz : z ∈ B.d.dom := HS.joint_mem ..
  have base := HS.miss_nonneg a b x hy
  have tip : HS.miss B.d a b x z = 0 := HS.miss_joint ..
  have cost := k.swing_bound hf hm ha hb z y
  unfold halfDist at cost
  unfold HS.miss at base tip
  rw [B.d.mix_apply ha hb] at base tip
  unfold obj
  rw [C.d.mix_apply ha hb,C.d.mix_apply ha hb,w.h hy.1,w.h hz.1,w.v hy.2,w.v hz.2]
  linear_combination cost + base + tip

omit hf in
private lemma settlement (ha : 0 < a) (hb : 0 < b) (x) :
    let z := HS.joint B.d a b x
    let p := B.d.h.prox a x
    let q := B.d.v.prox b x
    joint C.d a b (a*Age.H f+b*Age.V f) x z -
      side C.d.h a (Age.H f) x z p - side C.d.v b (Age.V f) x z q =
    B.d.surplus a b x + B.tests f m a b z p q := by
  intro z p q
  have hz : z ∈ B.d.dom := HS.joint_mem ..
  have hp : p ∈ B.d.h.dom := B.d.h.prox_mem ha x
  have hq : q ∈ B.d.v.dom := B.d.v.prox_mem hb x
  have tip : HS.miss B.d a b x z = 0 := HS.miss_joint ..
  rw [HS.miss,B.d.mix_apply ha hb] at tip
  have eq (d : Concave B.X) {s} (hs : 0 < s) :
      s * d.M s x = s * d (d.prox s x) - dist x (d.prox s x)^2 / 2 := by
    rw [d.M_eq hs]
    field_simp
  unfold joint side DegreePair.surplus
  rw [C.d.mix_apply ha hb,w.h hz.1,w.v hz.2,w.h hp,w.v hq,
    eq _ ha,eq _ hb,k.tests_eq hm]
  dsimp only [p,q]
  linear_combination -tip

/-- Upper estimate from guard at the reissued mint. -/
lemma fits : B.Fits f m (e - B.deduction f m) := by
  intro a b ha hb x z
  have hz : z ∈ B.d.dom := HS.joint_mem ..
  have g := w.guard a b (Age.H f) (Age.V f) ha hb (add_nonneg
      (mul_nonneg ha.le (Age.H_nonneg hf.nonneg)) (mul_nonneg hb.le (Age.V_nonneg hf.nonneg)))
    x z _ (w.dom.symm ▸ hz) (k.swing_nonneg hf hm.toTight ha hb z)
    (w.slope k hf hm ha hb x) (M.vec f) _ _
    (w.hdom.symm ▸ B.d.h.prox_mem ha x)
    (w.vdom.symm ▸ B.d.v.prox_mem hb x)
  rw [w.credit_eq k hf hm z hz,w.settlement k hm ha hb] at g
  linear_combination g

end Reissue.Valid
end OAI.NumberTheory.Langlands.BlochKato.SR.Mint
