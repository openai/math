module
public import OAI.NumberTheory.HeckeWeil.EN.EmArithmetic

/-!
# State minimizer and its restriction

Optimization on states respects products by cost projection.
Thus respects emissions; also respects existence of caps on capped
inputs (compare to anchor inputs). Thus sends emitter inputs to
emitters, by continuity to handle uncapped points.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent.ENProof

open Filter Topology AR

variable {s : Scale} {A B : Reg s}

variable {ι : Type} {ν : ι → ℝ} (S : Sys s ν)

lemma good_mono {μ : ι → ℝ} (h : 0 ≤ μ) (h' : μ ≤ ν) (A : Reg s) :
    GoodHeight μ (S.R (A := A)) S.h := (good S A).restrict h h'

lemma aug_split_mono {μ : ι → ℝ} (h : 0 ≤ μ) (h' : μ ≤ ν)
    (V : Finset ι) (p : ∀ v, S.L v A) (q : ∀ v, S.L v B)
    (f : S.G A) (g : S.G B) (x : S.G (A ×ₑ B)) :
    let c := aug μ S.R S.h V (fun v => p v ⊗ₑ q v) (f ⊗ₑ g)
    c ((split x).1 ⊗ₑ (split x).2) ≤ c x := by
  let z := fun v => p v ⊗ₑ q v
  let F := f ⊗ₑ g
  have e (w : ι → ℝ) (U) (y) :
      aug w S.R S.h U z F y ≤ aug w S.R S.h U z F x ↔
      S.h y + ↑(pair x F - pair y F : ℝ) +
        ↑(∑ v ∈ U, w v * (charge (S.R v) x (z v) - charge (S.R v) y (z v)) : ℝ) ≤ S.h x := by
    simp only [aug, reward, WT.le_slide, add_assoc, ← WithTop.coe_add, mul_sub,
      Finset.sum_sub_distrib]
    ring_nf
  exact (e μ V _).mpr (sum_restrict h h' (fun U _ => (e ν U _).mp (S.aug_split ..)))

variable (V : Finset ι)

lemma hn_tensor (p : ∀ v, S.L v A) (q : ∀ v, S.L v B)
    (f : S.G A) (g : S.G B) :
    S.hn V (fun v => p v ⊗ₑ q v) (f ⊗ₑ g) = S.hn V p f ⊗ₑ S.hn V q g := by
  let c := aug ν S.R S.h V (fun v => p v ⊗ₑ q v) (f ⊗ₑ g)
  have e (x y) : objective c (x ⊗ₑ y) =
      objective (aug ν S.R S.h V p f) x + objective (aug ν S.R S.h V q g) y := by
    unfold c objective
    rw [S.aug_tensor, size_sq_tensor, add_div, WithTop.coe_add, add_add_add_comm]
  refine ((good S _).aug_cost ..).unique fun z =>
    le_trans (b := objective c ((split z).1 ⊗ₑ (split z).2)) ?_ ?_
  · rw [e, e]
    exact add_le_add (((good S _).aug_cost ..).isHN _) (((good S _).aug_cost ..).isHN _)
  · exact add_le_add (S.aug_split ..) (WithTop.coe_le_coe.mpr
      (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (size_nonneg _) (size_projected_le z) _) (by norm_num)))

lemma hn_act (g : Gate A B) (p : ∀ v, S.L v A) (f : S.G A) :
    S.hn V (fun v => g.act (p v)) (g.act f) = g.act (S.hn V p f) := by
  refine ((good S _).aug_cost ..).unique fun y => ?_
  obtain ⟨x, rfl⟩ : ∃ x, g.act x = y := ⟨g.symm.act y, by simp⟩
  simp only [objective, S.aug_act, Gate.size_act]
  exact ((good S _).aug_cost V p f).isHN x

lemma hn_congr {p q : ∀ v, S.L v A} (h : ∀ v ∈ V, p v = q v) (f : S.G A) :
    S.hn V p f = S.hn V q f := by
  unfold Sys.hn
  congr 1
  funext x
  simp only [aug, reward]
  rw [Finset.sum_congr (g := fun v => ν v * charge (S.R v) x (q v)) rfl
    (fun v hv => by rw [h v hv])]

lemma hn_emit {V : Finset ι} {p : ∀ v, S.L v A} {q : ∀ v, S.L v B}
    {f : S.G A} {g : S.G B} {r : Value A B}
    (hpq : ∀ v ∈ V, Emit (p v) r (q v)) (hfg : Emit f r g) :
    Emit (S.hn V p f) r (S.hn V q g) := by
  rw [Emit, ← hn_tensor, ← hn_act, hfg]
  exact hn_congr S V hpq _

lemma hn_anchor (A : Reg s) (t) :
    S.hn V (fun _ => anchor t) (anchor t : S.G A) =
      anchor (t + ∑ v ∈ V, ν v * t) := by
  simpa only [aug_zero ν (good S A).isSolar, (good S A).hn_zero, Sys.hn, anchor, Pi.zero_apply]
    using (good S A).hn_shift V 0 0 (fun _ => t) t

lemma tendsto_hn {I : Type*} {l : Filter I}
    {p : ∀ v, S.L v A} {f : S.G A} {pi : I → ∀ v, S.L v A} {fi : I → S.G A}
    (hp : ∀ v, Tendsto (fun i => pi i v) l (𝓝 (p v))) (hf : Tendsto fi l (𝓝 f)) :
    Tendsto (fun i => S.hn V (pi i) (fi i)) l (𝓝 (S.hn V p f)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => (good S A).hn_dist ..) ?_
  simpa using (tendsto_iff_dist_tendsto_zero.mp hf).add (tendsto_finsetSum V (fun v _ =>
    tendsto_const_nhds (x := ν v) |>.mul (tendsto_iff_dist_tendsto_zero.mp (hp v))))

variable [EmAPI]

lemma hn_emitter (p : ∀ v, Em (S.L v) A) (f : Em S.G A) {a b}
    (hp : ∀ v, InCap a b (p v)) (hf : InCap a b f) :
    IsEmitter (S.hn V (fun v => (p v).val) f.val) := by
  simp only [InCap, ← Em.lower_iff, ← Em.upper_iff] at hp hf
  refine ⟨hn_emit S (fun v _ => member_self (p v).mem) (member_self f.mem),
    a + ∑ v ∈ V, ν v * a, b + ∑ v ∈ V, ν v * b, ?_, ?_⟩
  · rw [Lower, ← hn_anchor]
    exact hn_emit S (fun v _ => (hp v).1) hf.1
  · rw [Upper, ← hn_anchor]
    exact hn_emit S (fun v _ => (hp v).2) hf.2

lemma hn_member (p : ∀ v, Em (S.L v) A) (f : Em S.G A) :
    Member (S.hn V (fun v => (p v).val) f.val) := by
  refine isClosed_closure.mem_of_tendsto (tendsto_hn S V
    (pi := fun t v => (clip (p v) (-t) t).val) (fi := fun t => (clip f (-t) t).val)
    (fun v => (Em.isometry_val.continuous.tendsto _).comp (BT.tight _).tendsto_clip)
    ((Em.isometry_val.continuous.tendsto _).comp (BT.tight _).tendsto_clip)) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact subset_closure (hn_emitter S V _ _ (fun _ => inCap_clip _ (neg_le_self ht))
    (inCap_clip _ (neg_le_self ht)))

lemma val_emHN (p : ∀ v, Em (S.L v) A) (f : Em S.G A) :
    (S.emHN V p f).val = S.hn V (fun v => (p v).val) f.val := by
  suffices S.emHN V p f = ⟨_, hn_member S V p f⟩ from congrArg Em.val this
  refine ((arithmetic S A).aug_cost ..).unique fun x => ?_
  rw [objective, objective, val_aug, val_aug, ← Em.size_val, ← Em.size_val x]
  exact ((good S A).aug_cost ..).isHN x.val

end OAI.NumberTheory.HeckeWeil.Ent.ENProof
