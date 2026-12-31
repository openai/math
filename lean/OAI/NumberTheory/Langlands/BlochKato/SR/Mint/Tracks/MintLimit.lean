module
public import OAI.NumberTheory.Langlands.BlochKato.SR.Mint.MintCost
public import OAI.NumberTheory.Langlands.BlochKato.SR.MeterLimit
import OAI.NumberTheory.Langlands.CAT0Basic
import OAI.Analysis.Langlands.Age.Score.Kernel

/-!
# Passing to limits of edits and earnings
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR.Mint

open Analysis.Langlands

open _root_.MeasureTheory _root_.Filter
open scoped Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {Ω : Type} [MeasurableSpace Ω]
  {M : Age.Score G} {μ : Measure Ω} {lab : Ω → TimeGroup G}
  (B : Mint M μ lab) (f : Age G)
  {A : Type*}

/-- Edit convergence in ae profile units. -/
def Tracks (l : Filter A) (M : A → B.Edit) (m : B.Edit) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ a in l, ∀ᵐ i ∂μ, dist (M a i) (m i) ≤ ε * f (lab i)

namespace Tracks

variable {B f} {l : Filter A} {X Y : A → B.Edit} {m n : B.Edit}

lemma const (hf : Paper M f) (m : B.Edit) : B.Tracks f l (fun _ => m) m :=
  fun _ h => .of_forall fun _ => .of_forall fun _ => (dist_self _).trans_le
    (mul_nonneg h.le (hf.point _))

lemma congr (h : B.Tracks f l X m)
    (e : ∀ᶠ a in l, ∀ᵐ i ∂μ, X a i = Y a i) : B.Tracks f l Y m := by
  intro ε hε
  filter_upwards [h ε hε,e] with a ha hb
  filter_upwards [ha,hb] with i hi hi'
  rwa [← hi']

lemma mid (h : B.Tracks f l X m) (k : B.Tracks f l Y n) :
    B.Tracks f l (fun a => B.mid (X a) (Y a)) (B.mid m n) := by
  intro ε hε
  filter_upwards [h ε hε,k ε hε] with a ha hb
  filter_upwards [ha,hb] with i hi hj
  apply le_trans (dist_interp_interp_le _ _ _ _ (by norm_num) (by norm_num))
  linarith

lemma paste {g} (h : B.Tracks f l X m) (k : B.Tracks g l Y n)
    (hf : Paper M f) (hg : Paper M g) :
    B.Tracks (f+g) l (fun a => B.paste f (X a) (Y a)) (B.paste f m n) := by
  intro ε hε
  filter_upwards [h ε hε,k ε hε] with a ha hb
  filter_upwards [ha,hb] with i hi hj
  rw [Age.add_apply,mul_add]
  unfold Mint.paste
  split
  · exact hj.trans (le_add_of_nonneg_left (mul_nonneg hε.le (hf.point _)))
  · exact hi.trans (le_add_of_nonneg_right (mul_nonneg hε.le (hg.point _)))

lemma solar (k : B.Keeps) (hf : Paper M f) {x : A → B.X} {z}
    (h : Tendsto x l (𝓝 z)) :
    B.Tracks f l (fun a => B.solar f (x a)) (B.solar f z) := by
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp h ε hε] with a ha
  refine .of_forall fun i => ((k.pool i).lip (hf.point _) _ _).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right ha.le (hf.point _)

lemma dist_limit (h : B.Tracks f l X m) (k : B.Tracks f l Y n) :
    MeterLimit l (B.here f) (fun a i => dist (X a i) (Y a i) / f (lab i))
      (fun i => dist (m i) (n i) / f (lab i)) := by
  intro ε hε
  filter_upwards [h _ (half_pos hε),k _ (half_pos hε)] with a ha hb
  rw [B.here_iff]
  filter_upwards [ha,hb] with i hi hj hp
  rw [← sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  rw [abs_le]
  constructor
  · linarith [dist_triangle (m i) (X a i) (n i),dist_triangle (X a i) (Y a i) (n i),
      dist_comm (X a i) (m i)]
  · linarith [dist_triangle (X a i) (m i) (Y a i),dist_triangle_right (m i) (Y a i) (n i)]

lemma sep_limit (h : B.Tracks f l X m) (k : B.Tracks f l Y n)
    (hm : B.Tight f m) (hn : B.Tight f n) :
    MeterLimit l (B.here f) (fun a => B.sep f (X a) (Y a)) (B.sep f m n) := by
  unfold sep halfDist
  simpa only [div_pow,div_right_comm _ _ (2:ℝ)] using
    ((h.dist_limit k).sq (hm.guard_dist hn)).div_const 2

lemma J_limit (h : B.Tracks f l X m) (k : B.Keeps) (x) :
    MeterLimit l (B.here f) (fun a i => (B.P i).J (X a i) x / f (lab i))
      (fun i => (B.P i).J (m i) x / f (lab i)) := by
  intro ε hε
  filter_upwards [h (ε/(1 + dist x 0)) (by positivity)] with a ha
  rw [B.here_iff]
  filter_upwards [ha] with i hi hp
  rw [← sub_div,abs_div,abs_of_pos hp]
  calc
    _ ≤ dist (X a i) (m i) * dist x 0 / f (lab i) :=
      div_le_div_of_nonneg_right (k.J_diff ..) hp.le
    _ = dist (X a i) (m i) / f (lab i) * dist x 0 := by ring
    _ ≤ ε := le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
        (div_nonneg dist_nonneg hp.le))
      ((le_div_iff₀ (by positivity)).mp ((div_le_iff₀ hp).mpr hi))

variable (h : B.Tracks f l X m) (k : B.Keeps) (hf : Paper M f) (hm : B.Tight f m)
include h k hf

lemma swing (a b z) :
    Tendsto (fun i => B.swing f (X i) a b z) l (𝓝 (B.swing f m a b z)) :=
  ((h.dist_limit (const hf (B.solar f z))).left_mul
    ((Guarded.const a).add ((hf.guard (B.pos f) Age.continuous_u).const_mul b))).tendsto
    (k.meter hf)

include hm

lemma torque (h' : B.Tracks f l Y n) (hn : B.Tight f n) (g) :
    Tendsto (fun i => B.torque f g (X i) (Y i)) l (𝓝 (B.torque f g m n)) :=
  ((h.sep_limit h' hm hn).left_mul (hf.guard (B.pos f) (M.continuous_r g))).tendsto
    (k.meter hf)

lemma deduction :
    Tendsto (fun i => B.deduction f (X i)) l (𝓝 (B.deduction f m)) :=
  h.torque k hf hm (const hf 0) tight_zero f

lemma γ_limit (x) :
    MeterLimit l (B.here f) (fun a => B.γ f (X a) x) (B.γ f m x) :=
  ((h.sep_limit (const hf 0) hm tight_zero).add (.const (fun _ => halfDist x 0))).sub (h.J_limit k x)

lemma charge (z g) :
    Tendsto (fun i => B.charge f (X i) z g) l (𝓝 (B.charge f m z g)) :=
  ((h.γ_limit k hf hm z).left_mul (hf.guard (B.pos f) (M.continuous_r g))).tendsto
    (k.meter hf)

lemma tests (a b z p q) :
    Tendsto (fun i => B.tests f (X i) a b z p q) l (𝓝 (B.tests f m a b z p q)) :=
  let d := h.γ_limit k hf hm
  let lim x := ((d x).sub (d z)).sub (.const (fun _ => halfDist x z))
  (((lim p).left_mul (.const a)).add
    ((lim q).left_mul ((hf.guard (B.pos f) Age.continuous_u).const_mul b))).tendsto (k.meter hf)

end Tracks
end OAI.NumberTheory.Langlands.BlochKato.SR.Mint
