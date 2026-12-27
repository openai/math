module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Distance
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Grade


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Doubling

open SharedCat MeasureTheory Filter Topology

variable {L K : Type*}
  [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
  [CompleteLattice K] [MetricSpace K] [LengthLattice K] [CompleteSpace K]

open Score

/-- Recursive bound on the positive degree of a centered score.
In units of ambient mass this is 2^n a² ≤ σ². -/
def Bound (n : ℕ) (f : Score L) (x : L) : Prop :=
  f.trace = 0 → 0 < f.deg x →
    2 ^ n * (f.deg x) ^ 2 ≤ size (⊤ : L) * f.inner f

/-- Match a score in another lattice with a positive scaling. -/
structure Copies (f : Score L) (x : L) (g : Score K) (y : K) (c : ℝ) : Prop where
  pos : 0 < c
  total : size (⊤ : K) = c * size (⊤ : L)
  cut : size y = c * size x
  level t : size (g.level t) = c * size (f.level t)
  level_inf t : size (g.level t ⊓ y) = c * size (f.level t ⊓ x)

def Independent (g h : Score K) : Prop :=
  ∀ t, ∃ r : ℝ, size (h.level t) = r * size (⊤ : K) ∧
    ∀ s, size (g.level s ⊓ h.level t) = r * size (g.level s)

variable {f : Score L} {g h : Score K} {x : L} {y : K} {c : ℝ}

theorem deg_le_d₁_zero (hf : f.L1) (x : L) :
    f.deg x ≤ f.d₁ 0 := by
  refine (deg_mono hf (hf.sup L1.zero) le_sup_left x).trans ?_
  have h := deg_sub_le L1.zero (hf.sup L1.zero) le_sup_right x
  rw [trace_zero, zero_eq, deg_const, zero_mul, sub_zero, sub_zero] at h
  rw [d₁_trace hf L1.zero]
  rw [le_sub_iff_add_le]
  exact (add_le_add h
    ((trace_mono (hf.inf L1.zero) L1.zero inf_le_right).trans_eq trace_zero)).trans_eq
      (add_zero _)

/-- Cauchy-Schwarz. -/
theorem bound_zero (hf : f.L2) (x : L) : Bound 0 f x := by
  intro _ hpos
  rw [pow_zero, one_mul, ← d₂_zero_sq]
  exact (pow_le_pow_left₀ hpos.le (deg_le_d₁_zero hf.l1 x) 2).trans
    (d₁_sq_le hf L2.zero)

theorem deg_scales (hf : f.L1) (hg : g.L1)
    (hm : size y = c * size x)
    (hl : ∀ t, size (g.level t ⊓ y) = c * size (f.level t ⊓ x)) :
    g.deg y = c * f.deg x := by
  rw [deg_layer hf, deg_layer hg, ← integral_const_mul]
  apply integral_congr_ae
  refine .of_forall fun t => ?_
  dsimp only
  rw [hl, hm, mul_sub, mul_ite, mul_zero]

namespace Copies

variable (p : Copies f x g y c)
include p

theorem deg (hf : f.L1) (hg : g.L1) : g.deg y = c * f.deg x :=
  deg_scales hf hg p.cut p.level_inf

theorem trace (hf : f.L1) (hg : g.L1) : g.trace = c * f.trace := by
  rw [← deg_top, ← deg_top]
  apply deg_scales hf hg p.total
  intro t; simpa using p.level t

theorem deg_level (hf : f.L1) (hg : g.L1) (t) :
    g.deg (g.level t) = c * f.deg (f.level t) := by
  apply deg_scales hf hg (p.level t)
  intro s
  rcases le_total t s with h|h
  · rw [inf_eq_left.mpr (g.antitone h), inf_eq_left.mpr (f.antitone h), p.level]
  · rw [inf_eq_right.mpr (g.antitone h), inf_eq_right.mpr (f.antitone h), p.level]

theorem inner (hf : f.L2) (hg : g.L2) : g.inner g = c * f.inner f := by
  rw [inner_layer hf hf, inner_layer hg hg, ← integral_const_mul]
  apply integral_congr_ae
  refine .of_forall fun t => ?_
  dsimp only
  rw [p.deg_level hf.l1 hg.l1, p.trace hf.l1 hg.l1, mul_sub, mul_ite, mul_zero]

end Copies

theorem Independent.orthogonal (p : Independent g h) (hg : g.L2) (hh : h.L2)
    (ht : g.trace = 0) : g.inner h = 0 := by
  have hd t : g.deg (h.level t) = 0 := by
    obtain ⟨r,h₁,h₂⟩ := p t
    rw [deg_scales hg.l1 hg.l1 h₁ (by simpa using h₂), deg_top, ht, mul_zero]
  rw [inner_layer hg hh]
  simp [hd, ht]

theorem bound_succ {n : ℕ} {d}
    (hf : f.L2) (hg : g.L2) (hh : h.L2)
    (p : Copies f x g y c) (q : Copies f x h y d)
    (i : Independent g h)
    (b : Bound n (g+h) y) : Bound (n+1) f x := by
  intro hf₀ hx
  have hg₀ : g.trace = 0 := by rw [p.trace hf.l1 hg.l1,hf₀,mul_zero]
  have ht : (g+h).trace = 0 := by
    rw [trace_add hg.l1 hh.l1,hg₀,q.trace hf.l1 hh.l1,hf₀,mul_zero,add_zero]
  have ha := deg_add hg.l1 hh.l1 y
  rw [p.deg hf.l1 hg.l1,q.deg hf.l1 hh.l1,← add_mul] at ha
  have hp := mul_pos (add_pos p.pos q.pos) hx
  have hb := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le ha 2)
    (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) n)).trans (b ht (hp.trans_le ha))
  rw [inner_add_self hg hh,i.orthogonal hg hh hg₀,mul_zero,add_zero,
    p.inner hf hg,q.inner hf hh,← add_mul] at hb
  have hs : size (⊤ : K) = (c+d) * size (⊤ : L) / 2 := by
    rw [add_mul, ← p.total, ← q.total, add_self_div_two]
  rw [hs] at hb
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (add_pos p.pos q.pos))
  rw [pow_succ]
  linear_combination 2 * hb

theorem deg_nonpos (h : ∀ n, Bound n f x) (ht : f.trace = 0) : f.deg x ≤ 0 := by
  by_contra! hp
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt
    (size (⊤ : L) * f.inner f / (f.deg x)^2) (by norm_num : (1 : ℝ) < 2)
  exact ((div_lt_iff₀ (sq_pos_of_pos hp)).mp hn).not_ge (h n ht hp)

private theorem left_zero {u : ℝ → ℝ} (hu : Integrable u) (hp : 0 ≤ u)
    (hint : ∫ t, u t ≤ 0) (s : ℝ)
    (hs : Tendsto u (𝓝[<] s) (𝓝 (u s))) : u s = 0 := by
  have hae := (integral_eq_zero_iff_of_nonneg hp hu).mp
    (le_antisymm hint (integral_nonneg hp))
  by_contra ne
  obtain ⟨t,ht,h⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (hs.eventually (eventually_ne_nhds ne))
  have hz : volume (Set.Ioo t s) = 0 :=
    measure_mono_null h (ae_iff.mp hae)
  rw [Real.volume_Ioo] at hz
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr ht)).ne' hz

theorem level_exact (hf : f.L1) {r : ℝ}
    (hm : size x = r * size (⊤ : L))
    (hl : ∀ t, r * size (f.level t) ≤ size (f.level t ⊓ x))
    (hd : f.deg x ≤ r * f.trace) (s) :
    size (f.level s ⊓ x) = r * size (f.level s) := by
  let u := fun t => size (f.level t ⊓ x) - r * size (f.level t)
  have heu : u = (fun t => size (f.level t ⊓ x) - if t ≤ 0 then size x else 0) -
      (fun t => r * (size (f.level t) - if t ≤ 0 then size (⊤ : L) else 0)) := by
    funext t
    rw [Pi.sub_apply, mul_sub, mul_ite, mul_zero, hm, sub_sub_sub_cancel_right]
  refine sub_eq_zero.mp (left_zero (u := u) ?_ (fun t => sub_nonneg.mpr (hl t)) ?_ s ?_)
  · rw [heu]
    exact (hf.integrable_deg_layer x).sub (hf.integrable_layer.const_mul _)
  · rw [heu, integral_sub' (hf.integrable_deg_layer x) (hf.integrable_layer.const_mul _),
      integral_const_mul, ← deg_layer hf, ← trace_layer hf]
    exact sub_nonpos.mpr hd
  · exact (continuous_size.continuousAt.tendsto.comp
      ((f.tendsto_level_left s).inf_nhds tendsto_const_nhds)).sub
      ((continuous_size.continuousAt.tendsto.comp (f.tendsto_level_left s)).const_mul _)

variable {I : Type*}

/-- Constant fraction on sensors. -/
structure Decoupled (v : I → Score L) (x : L) (r : ℝ) : Prop where
  bounded i : (v i).Bounded
  exact_size {a} : IsSensor v a → size (a ⊓ x) = r * size a

variable {v : I → Score L} {r : ℝ}

theorem decoupled (hb : ∀ i, (v i).Bounded)
    (hm : size x = r * size (⊤ : L))
    (hl : ∀ a, IsGate v a → r * size a ≤ size (a ⊓ x))
    (hbnd : ∀ n (e : Term I), Bound n (e.eval v) x) :
    Decoupled v x r := by
  refine ⟨hb, fun {a} ha => ?_⟩
  by_cases hz : size (⊤ : L) = 0
  · have h (y : L) : size y = 0 := le_antisymm ((size_mono le_top).trans_eq hz) (size_nonneg _)
    rw [h,h a,mul_zero]
  refine IsSensor.induction ha ?_ ?_
  · rintro _ ⟨e,rfl⟩
    have hf := (e.bounded_eval hb).l1
    apply level_exact hf hm (fun t => hl _ (.level v e t))
    let c := - (e.eval v).trace / size (⊤ : L)
    have hd : ((e.eval v).shift c).deg x ≤ 0 :=
      deg_nonpos (fun n => hbnd n (e.shift c))
        (by rw [trace_shift hf, div_mul_cancel₀ _ hz, add_neg_cancel])
    rw [deg_shift hf,hm,mul_left_comm,div_mul_cancel₀ _ hz,mul_neg,← sub_eq_add_neg] at hd
    exact sub_nonpos.mp hd
  · exact isClosed_eq (continuous_size.comp (continuous_id.inf continuous_const))
      (continuous_const.mul continuous_size)

namespace Decoupled

variable (d : Decoupled v x r)
include d

theorem deg (hf : Readable v f) : f.deg x = r * f.trace := by
  have hb := (hf.bounded d.bounded).l1
  rw [← deg_top]
  apply deg_scales hb hb
  · simpa using d.exact_size (.top _)
  · intro t
    rw [d.exact_size (hf.level t).isSensor, inf_top_eq]

section

variable [Fact (x ≤ (⊤ : L))]

theorem grade_trace (hf : Readable v f) :
    (f.grade x ⊤).trace = f.trace - r * f.trace := by
  rw [← deg_sub (hf.bounded d.bounded).l1, d.deg hf, deg_top]

theorem grade_add {k : Score L} (hf : Readable v f) (hk : Readable v k) :
    (f+k).grade x ⊤ = f.grade x ⊤ + k.grade x ⊤ := by
  have hf' := (hf.bounded d.bounded).l1
  have hk' := (hk.bounded d.bounded).l1
  refine eq_of_le_of_trace ((hf'.add hk').grade x _)
    ((hf'.grade x _).add (hk'.grade x _))
    ((alignedAt_top f).grade_add_le k) ?_
  rw [trace_add (hf'.grade _ _) (hk'.grade _ _),
    d.grade_trace hf, d.grade_trace hk, d.grade_trace (hf.add hk),
    trace_add hf' hk',mul_add,add_sub_add_comm]

end

omit d in
private theorem add_zero_level {k : Score L} (hf : f ≤ 0) (hk : k ≤ 0) :
    (f+k).level 0 = f.level 0 ⊓ k.level 0 :=
  le_antisymm (le_inf ((show f+k ≤ f from add_le_of_nonpos_right hk) 0)
    ((show f+k ≤ k from add_le_of_nonpos_left hf) 0))
    (inf_le_level_add (by simp))

theorem project_gate {a b} (ha : IsGate v a) (hb : IsGate v b) :
    (a ⊔ x) ⊓ (b ⊔ x) = a ⊓ b ⊔ x := by
  have : Fact (x ≤ (⊤ : L)) := ⟨le_top⟩
  have make {z} (hz : IsGate v z) : ∃ g : Score L, Readable v g ∧ g ≤ 0 ∧ g.level 0 = z := by
    obtain ⟨e,rfl⟩ := hz
    exact ⟨_,(Readable.eval v e).inf (.zero v), inf_le_right, by simp⟩
  obtain ⟨g,hg,hg₀,rfl⟩ := make ha
  obtain ⟨h,hh,hh₀,rfl⟩ := make hb
  have neg {k : Score L} (hk : k ≤ 0) : k.grade x ⊤ ≤ 0 :=
    (map_mono _ _ hk).trans_eq (map_zero _ _)
  have eq := add_zero_level (neg hg₀) (neg hh₀)
  rw [← d.grade_add hg hh,level_grade,level_grade,level_grade,
    add_zero_level hg₀ hh₀] at eq
  simpa using congrArg Subtype.val eq.symm

/-- Meets project correctly modulo the piece. -/
theorem project {a b} (ha : IsSensor v a) (hb : IsSensor v b) :
    (a ⊔ x) ⊓ (b ⊔ x) = a ⊓ b ⊔ x := by
  obtain ⟨_,hA,h₁⟩ := ha.seq_gate
  obtain ⟨_,hB,h₂⟩ := hb.seq_gate
  exact tendsto_nhds_unique_of_eventuallyEq
    ((h₁.sup_nhds tendsto_const_nhds).inf_nhds (h₂.sup_nhds tendsto_const_nhds))
    ((h₁.inf_nhds h₂).sup_nhds tendsto_const_nhds)
    (.of_forall fun n => d.project_gate (hA n) (hB n))

end Decoupled
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Doubling
