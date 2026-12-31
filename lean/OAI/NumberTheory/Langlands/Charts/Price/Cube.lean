module

public import OAI.NumberTheory.Langlands.Charts.Volume.Realize
public import OAI.NumberTheory.Langlands.Charts.Price.ToVolume
import OAI.ArithmeticGeometry.Langlands.Seam.Mesh

/-!
# The cubical argument

The upper bound for the sum of the second-order terms is half the sum of
the two **final** squared distances, not merely those before minimization.
We use catalyst distances, which differ by bounded error from the original
distance but can approach any one final distance. With these distances we
iteratively halve the additive error in our inequality, using the two
diagonals produced at each iteration. (No centering needed.)
-/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.Langlands.Charts.Price
open scoped Ac
open ArithmeticGeometry.Langlands.Seam Filter Topology Volume

/-- An asymptotic upper bound. -/
def UB (f : ℝ → ℝ) (a : ℝ) := ∀ b, a < b → ∀ᶠ J in atTop, f J < b

variable {f g : ℝ → ℝ} {a b : ℝ}

theorem UB.of_le (hg : Tendsto g atTop (𝓝 a)) (h : ∀ᶠ J in atTop, f J ≤ g J) :
    UB f a := by
  intro b hb
  filter_upwards [h, hg.eventually_lt_const hb] with J hx hy
  exact hx.trans_lt hy

theorem UB.mono (hf : UB f a) (h : a ≤ b) : UB f b :=
  fun _ hb => hf _ (h.trans_lt hb)

theorem UB.limit {ι} {x : ι → ℝ} {l : Filter ι} [l.NeBot]
    (h : Tendsto x l (𝓝 a)) (hx : ∀ᶠ i in l, UB f (x i)) :
    UB f a := by
  intro b hb
  obtain ⟨_, hi, hu⟩ := (hx.and (h.eventually_lt_const hb)).exists
  exact hi b hu

theorem UB.ge (hf : UB f a) (hg : Tendsto g atTop (𝓝 b)) (h : ∀ᶠ J in atTop, g J ≤ f J) :
    b ≤ a := by
  by_contra! he
  obtain ⟨c, ca, cb⟩ := exists_between he
  obtain ⟨_, h₁, h₂, h₃⟩ := ((hf _ ca).and ((hg.eventually_const_lt cb).and h)).exists
  exact (h₁.trans h₂).not_ge h₃

theorem UB.split {k : ℝ → ℝ} {c : ℝ}
    (hf : UB f a) (hg : UB g b) (h : a + b ≤ 4 * c)
    (hs : ∀ᶠ J in atTop, 4 * k J ≤ f J + g J) :
    UB k c := by
  intro d hd
  filter_upwards [hf (a + (d - c)) (by linarith), hg (b + (d - c)) (by linarith), hs]
  intros
  linarith

variable {C : Ac.{u}} [Tensor C] [Rows C] {H : Charts C}
  {P : H.Price} {A B : Row C}

/-- Sum of the two second-order terms. -/
def pair (P : H.Price) (x y : H A) (J : ℝ) :=
  J ^ 2 * (P.Q x y J + P.Q y x J - 2)

/-- Same chart in the opposite system. -/
abbrev rev (x : H A) : H.op A.op := x

theorem op_pair (x y : H A) :
    P.op.pair (rev y) (rev x) = P.pair x y := rfl

namespace Good

variable (p : P.Good)
include p


theorem Q_mul (x y : H A) (u v : H B) {J : ℝ} (hJ : 0 < J) :
    P.Q (H.mul x u) (H.mul y v) J = P.Q x y J * P.Q u v J := by
  have h := p.mul .rfl .rfl x u (aid _) (aid _) y v hJ
  unfold Q
  rw [div_mul_div_comm, ← h, Row.dim_mul]
  simp
  rfl

private theorem split (x y : H A) :
    ∀ᶠ J in atTop, 4 * P.pair x y J ≤
      P.pair (H.mul x x) (H.mul y y) J + P.pair (H.mul x y) (H.mul y x) J := by
  filter_upwards [eventually_gt_atTop 0] with J hJ
  simp only [pair, p.Q_mul _ _ _ _ hJ]
  linear_combination J ^ 2 * sq_nonneg (P.Q x y J + P.Q y x J - 2)

private theorem area_eq (x y : H A) :
    area p.volume.first (p.volume.chart y) (p.volume.chart x) =
    ∫ t in Set.Ici 0,
      (p.kernel A).v (arc (p.down x) (p.down y) t) (p.up (H.origin _)) -
      (p.kernel A).v (p.down x) (p.up (H.origin _)) := by
  unfold area
  congr 1
  ext t
  rw [← p.volume.safe_first.dg_sh _ _ (-t), sh_sh, add_neg_cancel, sh_zero, sh_chart,
    dg, sup_comm, sup_eq, ← chart_sum, first_projected, p.volume.safe_first.on_chart,
    ← p.kernel_v_join, ← p.kernel_v_down]
  rfl

private theorem pair_eq (x y : H A) (J : ℝ) :
    P.pair x y J = J * ((p.kernel A).p J (p.down x) (p.up y) +
                        (p.kernel A).p J (p.down y) (p.up x)) := by
  simp only [pair, Kernel.p, p.kernel_pair]
  ring

theorem pair_uniform (x y : H A) {J : ℝ} (hJ : 2 ≤ J) :
    P.pair x y J ≤ 16 * (1 + P.Q x y 1 + P.Q y x 1) := by
  rw [p.pair_eq, ← p.kernel_pair, ← p.kernel_pair]
  exact (p.kernel A).uniform (p.paired x) (p.paired y) hJ

private theorem pay_dn (x y : H A) :
    Tendsto ((p.kernel A).pay (p.down x) (p.down y) (p.up y) (p.up x))
      atTop (𝓝 (area p.volume.first (p.volume.chart y) (p.volume.chart x))) := by
  rw [p.area_eq]
  exact (p.kernel A).pay_limit (p.paired x) (p.paired y) (p.paired _).rev.root.anch

private theorem pay_up (x y : H A) :
    Tendsto ((p.kernel A).op.pay (p.up x) (p.up y) (p.down y) (p.down x))
      atTop (𝓝 (area p.op.volume.first (p.op.volume.chart (rev y)) (p.op.volume.chart (rev x)))) := by
  have h := (p.kernel A).op.pay_limit (p.paired x).rev (p.paired y).rev
    (p.paired (H.origin _)).rev.rev.root.anch
  suffices e : (∫ t in Set.Ici 0,
      (p.kernel A).op.v (arc (p.up x) (p.up y) t) (p.down (H.origin A)) -
      (p.kernel A).op.v (p.up x) (p.down (H.origin A))) =
      area p.op.volume.first (p.op.volume.chart (rev y)) (p.op.volume.chart (rev x)) by
    rw [← e]
    exact h
  rw [p.op.area_eq]
  simp only [Kernel.v, Kernel.p]
  simp only [Kernel.op_Q, p.kernel_down, p.op.kernel_up]
  rfl

/-- Mean squared distance, lower and upper. -/
def both (s : p.volume.Score) (t : p.op.volume.Score) (x y : H A) :=
  (cd s x y ^ 2 + cd t (rev y) (rev x) ^ 2) / 2

theorem pair_first (x y : H A) :
    UB (P.pair x y) (p.both p.volume.first p.op.volume.first x y) := by
  unfold both cd
  rw [p.volume.safe_first.du_sq, p.op.volume.safe_first.du_sq, ← mul_add,
    mul_div_cancel_left₀ _ two_ne_zero]
  refine UB.of_le (((p.pay_dn x y).add (p.pay_dn y x)).add
    ((p.pay_up y x).add (p.pay_up x y))) ?_
  filter_upwards [eventually_ge_atTop 2] with J hJ
  rw [p.pair_eq]
  exact (p.kernel A).pair_bound (p.paired x) (p.paired y) hJ

variable [Quad.{u}] {s : p.volume.Score} {t : p.op.volume.Score}

/-- Improve a uniform bound by halving its additive error. -/
private theorem halve (hs : Volume.Good s) (ht : Volume.Good t)
    {l c : ℝ} (hl : 0 ≤ l)
    (h : ∀ {A} (x y : H A), UB (P.pair x y) (l * p.both s t x y + c))
    (x y : H A) :
    UB (P.pair x y) (l * p.both s t x y + c / 2) := by
  refine UB.split (h _ _) (h _ _) ?_ (p.split x y)
  unfold both
  have hu : cd t (rev (H.mul y y)) (rev (H.mul x x)) ^ 2 +
      cd t (rev (H.mul y x)) (rev (H.mul x y)) ^ 2 ≤ 4 * cd t (rev y) (rev x) ^ 2 :=
    ht.quad (rev y) (rev x)
  linear_combination (l/2) * hs.quad x y + (l/2) * hu

private theorem erase (hs : Volume.Good s) (ht : Volume.Good t)
    {l c : ℝ} (hl : 0 ≤ l)
    (h : ∀ {A} (x y : H A), UB (P.pair x y) (l * p.both s t x y + c))
    (x y : H A) :
    UB (P.pair x y) (l * p.both s t x y) := by
  rw [← add_zero (l * _)]
  have k : Tendsto (fun n : ℕ => c / 2 ^ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  refine UB.limit (k.const_add _) ?_
  refine Eventually.of_forall ?_
  intro n
  induction n generalizing A with
  | zero => simpa using h x y
  | succ n ih =>
    rw [pow_succ, ← div_div]
    exact p.halve hs ht hl ih _ _

omit p [Quad.{u}] in
private theorem loss {V : H.Volume} {s : V.Score} (hT : V.Tails)
    (hs : s ∈ V.catalysts) {ε : ℝ} (he : 0 < ε) :
    ∃ c, ∀ {A} (x y : H A), cd V.first x y ^ 2 ≤ (1 + ε) * cd s x y ^ 2 + c := by
  obtain ⟨d, _, hd⟩ := du_first_le hT hs
  refine ⟨d ^ 2 + d ^ 2 / ε, ?_⟩
  intro A x y
  apply (pow_le_pow_left₀ (du_nonneg ..) (hd x y) 2).trans
  change (cd s x y + d) ^ 2 ≤ _
  field_simp
  linear_combination sq_nonneg (ε * cd s x y - d)

theorem pair_catalyst (hs : s ∈ p.volume.catalysts) (ht : t ∈ p.op.volume.catalysts)
    (x y : H A) :
    UB (P.pair x y) (p.both s t x y) := by
  have lim : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  rw [← one_mul (p.both ..), ← add_zero (1:ℝ)]
  apply UB.limit ((lim.const_add _).mul_const _)
  filter_upwards [self_mem_nhdsWithin] with ε he
  change 0 < ε at he
  obtain ⟨a, ha⟩ := loss p.tails hs he
  obtain ⟨b, hb⟩ := loss p.op.tails ht he
  refine p.erase (c := (a+b)/2)
    ⟨catalysts_safe hs, p.tails⟩ ⟨catalysts_safe ht, p.op.tails⟩ (by positivity) ?_ x y
  intro B u v
  apply (p.pair_first u v).mono
  unfold both
  linarith only [ha u v, hb (rev v) (rev u)]

theorem pair_final (L : p.volume.Output) (R : p.op.volume.Output) (x y : H A) :
    UB (P.pair x y)
      ((dist (L.pt x) (L.pt y) ^ 2 + dist (R.pt (rev y)) (R.pt (rev x)) ^ 2)/2) := by
  rw [L.dist_pt, R.dist_pt]
  obtain ⟨_, h, l⟩ := exists_seq_du p.tails L.approx (p.volume.chart x) (p.volume.chart y)
  obtain ⟨_, k, m⟩ := exists_seq_du p.op.tails R.approx
    (p.op.volume.chart (rev y)) (p.op.volume.chart (rev x))
  exact UB.limit (((l.pow 2).add (m.pow 2)).div_const 2)
    (Eventually.of_forall fun n => p.pair_catalyst (h n) (k n) x y)

end Good
end OAI.NumberTheory.Langlands.Charts.Price
