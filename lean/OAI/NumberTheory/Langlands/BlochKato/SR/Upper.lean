module

public import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.Normed.Group.Continuity

/-! # Asymptotic upper bounds -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.BlochKato.SR
open Filter
open scoped Topology

variable {I : Type*}

def Upper (l : Filter I) (f : I → ℝ) (x : ℝ) : Prop :=
  ∀ y, x < y → ∀ᶠ i in l, f i ≤ y

namespace Upper

variable {l : Filter I} {f g : I → ℝ} {x y : ℝ}

lemma mono (h : Upper l f x) (le : x ≤ y) : Upper l f y :=
  fun z hz => h z (le.trans_lt hz)

lemma cover (h : Upper l g x) (le : ∀ᶠ i in l, f i ≤ g i) : Upper l f x :=
  fun y hy => (le.and (h y hy)).mono fun _ e => e.1.trans e.2

lemma lim (h : Tendsto f l (𝓝 x)) : Upper l f x :=
  fun _ hy => h.eventually (ge_mem_nhds hy)

lemma const (x : ℝ) : Upper l (fun _ => x) x := lim tendsto_const_nhds

lemma fence (h : Upper l f x) : Tendsto (fun i => max x (f i)) l (𝓝 x) := by
  refine tendsto_order.mpr ⟨fun y hy => .of_forall fun i =>
    hy.trans_le (le_max_left ..), fun y hy => ?_⟩
  obtain ⟨t,ht,ty⟩ := exists_between hy
  exact (h t ht).mono fun _ e => max_lt hy (e.trans_lt ty)

lemma add (h : Upper l f x) (k : Upper l g y) :
    Upper l (fun i => f i + g i) (x+y) :=
  (lim (h.fence.add k.fence)).cover (.of_forall fun _ =>
    add_le_add (le_max_right ..) (le_max_right ..))

lemma left_mul (h : Upper l f x) (k : Tendsto g l (𝓝 y)) (hn : ∀ᶠ i in l, 0 ≤ g i) :
    Upper l (fun i => g i * f i) (y*x) :=
  (lim (k.mul h.fence)).cover (hn.mono fun _ =>
    mul_le_mul_of_nonneg_left (le_max_right ..))

lemma scale (h : Upper l f x) (hy : 0 ≤ y) : Upper l (fun i => y * f i) (y*x) :=
  h.left_mul tendsto_const_nhds (.of_forall fun _ => hy)

lemma approach {J : Type*} {k : Filter J} [k.NeBot] {u : J → ℝ}
    (hu : Tendsto u k (𝓝 x)) (h : ∀ᶠ j in k, Upper l f (u j)) :
    Upper l f x := by
  intro y hy
  obtain ⟨j,a,b⟩ := (h.and (hu.eventually (gt_mem_nhds hy))).exists
  exact a y b

lemma abs_zero (h : Upper l (fun i => |f i|) 0) : Tendsto f l (𝓝 0) :=
  squeeze_zero_norm' (.of_forall fun _ => le_max_right ..) h.fence

lemma test [l.NeBot] (h : Upper l f x) (k : Tendsto f l (𝓝 y)) : y ≤ x :=
  le_of_tendsto_of_tendsto' k h.fence fun _ => le_max_right ..

end Upper
end OAI.NumberTheory.Langlands.BlochKato.SR
