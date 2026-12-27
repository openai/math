module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Sandwich
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MarkerCore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.BoxLaw
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Saturation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Distance
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore.ToScoreMetric

/-!
# Transmission by scaled charge
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Bandpass
open SharedCat P2 P2.H _root_.CategoryTheory CategoryTheory MonoidalCategory
open scoped SimpleScore Score

variable {A : Arith} {X Y : A.C} {ι : Type*} [Fintype ι]

/-- A (mass-one) channel. -/
structure Source (X : A.C) (ι : Type*) [Fintype ι] where
  unitMass : mass X = 1
  R : Region A ι
  unitSum : ∑ i, R.weight i = 1
  w : ℝ
  wpos : 0 < w
  L : ℝ
  Lpos : 0 < L
  mesh : ℝ
  meshpos : 0 < mesh
  ink : ι → SimpleScore (Cut X)
  clear : ∀ i, (ink i).Clear
  lo : ∀ i, SimpleScore.const (-L) ≤ ink i
  hi : ∀ i, ink i ≤ SimpleScore.const L

namespace Source

variable (T : Source X ι)

def mix : Score (Cut X) :=
  T.R.hn fun i => (T.ink i).scale T.w

def raw : Score (Cut X) := T.mix.scale T.w⁻¹

def receive : SimpleScore (Cut X) := T.raw.round (-T.L) T.L T.mesh

def send : SimpleScore (Cut X) := T.receive.shift T.L

theorem sum_const (r : ℝ) : ∑ i, T.R.weight i * r = r := by
  rw [← Finset.sum_mul, T.unitSum, one_mul]

theorem scaledLo (i : ι) :
    SimpleScore.const (T.w * -T.L) ≤ (T.ink i).scale T.w := by
  rw [← SimpleScore.scale_const T.wpos.le]
  exact SimpleScore.scale_mono _ (T.lo i)

theorem scaledHi (i : ι) :
    (T.ink i).scale T.w ≤ SimpleScore.const (T.w * T.L) := by
  rw [← SimpleScore.scale_const T.wpos.le]
  exact SimpleScore.scale_mono _ (T.hi i)

theorem scaledRat (i : ι) : ((T.ink i).scale T.w).Rational := (T.clear i).rational.scale _

theorem scale_raw : T.raw.scale T.w = T.mix := by
  ext : 1
  rw [Score.level_scale _ T.wpos, raw, Score.level_scale _ (inv_pos.mpr T.wpos),
    div_inv_eq_mul, div_mul_cancel₀ _ T.wpos.ne']

theorem send_nonneg : 0 ≤ T.send := by
  have h : SimpleScore.const (-T.L) ≤ T.receive := Score.const_le_round _
  simpa [SimpleScore.zero_eq, send] using SimpleScore.shift_mono h (le_refl T.L)

theorem send_le : T.send ≤ SimpleScore.const (2 * T.L) := by
  have h : T.receive ≤ SimpleScore.const T.L :=
    Score.round_le_const _ (by linarith [T.Lpos]) le_rfl
  simpa [two_mul, send] using SimpleScore.shift_mono h (le_refl T.L)

variable [Neutral X]

theorem raw_lo : Score.const (-T.L) ≤ T.raw := by
  rw [← Score.scale_le_scale _ _ T.wpos, T.scale_raw, Score.scale_const T.wpos.le]
  simpa only [mix, T.sum_const] using T.R.const_le_hn T.scaledRat T.scaledLo

theorem raw_hi : T.raw ≤ Score.const T.L := by
  rw [← Score.scale_le_scale _ _ T.wpos, T.scale_raw, Score.scale_const T.wpos.le]
  simpa only [mix, T.sum_const] using T.R.hn_le_const T.scaledRat T.scaledHi

theorem raw_l2 : T.raw.L2 := Score.Bounded.l2 ⟨_, _, T.raw_lo, T.raw_hi⟩

omit [Neutral X] in
include T in
theorem sizeTop : size (⊤ : Cut X) = 1 := by
  rw [size_top]
  exact T.unitMass

theorem d₁_receive : T.raw.d₁ T.receive.toScore ≤ T.mesh := by
  have hr := T.receive.bounded_toScore.l1
  have hs : T.raw ≤ T.receive.toScore.shift T.mesh :=
    T.raw.le_round_shift T.meshpos T.raw_hi
  have h := Score.trace_mono T.raw_l2.l1 (hr.shift _) hs
  rw [Score.trace_shift hr, T.sizeTop, mul_one] at h
  rw [Score.d₁_comm, Score.d₁_of_le hr T.raw_l2.l1 (T.raw.round_le T.raw_lo)]
  linarith

theorem rational : T.send.Rational := by
  intro t
  rw [send, SimpleScore.level_shift, receive, Score.level_round_eq _ T.meshpos]
  split
  · exact rational_top X
  split
  · rw [raw, Score.level_scale _ (inv_pos.mpr T.wpos)]
    exact T.R.rational_level_hn ..
  · exact rational_bot X

private theorem costlevel (t : ℝ) :
    SimpleScore.cutCost (T.mix.level t) ≤ 2 * T.w * T.L := by
  have h := T.R.cutDeg_level_hn_ge T.scaledRat T.scaledLo T.scaledHi t
  rw [T.sum_const, T.sum_const, show _ - _ = -(2 * T.w * T.L) from by ring, neg_mul] at h
  rw [SimpleScore.cutCost_neutral]
  apply (neg_le.mp h).trans
  exact mul_le_of_le_one_right (by have := T.wpos; have := T.Lpos; positivity)
    ((size_mono le_top).trans T.sizeTop.le)

theorem cost : T.send.cost ≤ 4 * T.w * T.L ^ 2 := by
  rw [show _ * T.L ^ 2 = (2 * T.L - 0) * (2 * T.w * T.L) from by ring]
  apply SimpleScore.cost_le (by linarith [T.Lpos]) T.send_nonneg T.send_le
  rintro t ⟨ht,ht'⟩
  rw [send, SimpleScore.level_shift, receive, Score.level_round _ T.meshpos
      ⟨by linarith, by linarith⟩, raw, Score.level_scale _ (inv_pos.mpr T.wpos)]
  exact T.costlevel _

omit [Neutral X] in
theorem detour (e : X ≅ X) {f g : Score (Cut X)} (hf : f.L1) (hg : g.L1) :
    f.d₁ (e ▶ₛ f) ≤ g.d₁ (e ▶ₛ g) + 2 * f.d₁ g := by
  have h := Score.d₁_triangle hg (hg.slideIso e) (hf.slideIso e)
  rw [Score.d₁_slideIso, Score.d₁_comm g f] at h
  linarith [Score.d₁_triangle hf hg (hf.slideIso e)]

theorem raw_detour (e : X ≅ X) :
    T.raw.d₁ (e ▶ₛ T.raw) ≤ T.send.d₁ (e ▶ₐ T.send) + 2 * T.mesh := by
  rw [send, SimpleScore.slideIso_shift, SimpleScore.d₁_shift,
      ← SimpleScore.d₁_toScore, SimpleScore.toScore_slideIso]
  apply (detour e T.raw_l2.l1 T.receive.bounded_toScore.l1).trans
  gcongr
  exact T.d₁_receive

theorem apply_test {p : Score (Cut X)} (hp : p.Hyaline) (hp' : p.L2)
    {a : ℝ} (h : ∀ i, a ≤ (T.ink i).toScore.inner p) :
    a ≤ T.raw.inner p := by
  apply le_of_mul_le_mul_left _ T.wpos
  rw [← Score.scale_inner .., T.scale_raw]
  · apply le_trans _ (T.R.le_inner_hn T.scaledRat hp hp')
    rw [← T.sum_const (T.w * a)]
    apply Finset.sum_le_sum
    intro i _
    rw [SimpleScore.toScore_scale, Score.scale_inner _ _ T.wpos.le]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h i) T.wpos.le)
      (T.R.shift i).weight_pos.le
  exact T.wpos.le

theorem antipode_bound {g : SimpleScore (Cut X)} (hg : g.Clear)
    (h : ∀ i, T.ink i + g = 0) :
    T.raw.inner T.raw ≤ -T.raw.inner g.toScore := by
  have H : T.mix.inner T.mix ≤ -T.mix.inner (g.scale T.w).toScore := by
    apply le_trans (T.R.inner_hn_le (fun i => (T.clear i).scale T.w)
      (fun _ => hg.scale T.w) (fun i => by rw [← SimpleScore.scale_add, h]; simp))
    simp only [neg_mul, Finset.sum_neg_distrib, T.sum_const]
    rw [Score.inner_comm]
    exact le_rfl
  rw [← T.scale_raw, Score.inner_scale_sq _ T.wpos.le,
      Score.scale_inner _ _ T.wpos.le, SimpleScore.toScore_scale,
      Score.inner_scale _ _ T.wpos.le, ← mul_assoc, ← sq, ← mul_neg] at H
  exact le_of_mul_le_mul_left H (pow_pos T.wpos _)

theorem spin_bound (e : X ≅ X) {g : SimpleScore (Cut X)}
    (hg : g.Clear) (lo : SimpleScore.const (-T.L) ≤ g) (hi : g ≤ SimpleScore.const T.L)
    (tested : ∀ i, (T.ink i).toScore.inner g.toScore = 0)
    (anti : ∀ i, T.ink i + (e ▶ₐ g) = 0) :
    T.raw.inner T.raw ≤ T.L * (T.send.d₁ (e ▶ₐ T.send) + 2 * T.mesh) := by
  have h := T.apply_test (p := g.toScore) hg g.bounded_toScore.l2 (fun i => (tested i).ge)
  have lo' : Score.const (-T.L) ≤ e ▶ₛ g.toScore := by
    rw [← SimpleScore.toScore_slideIso, ← SimpleScore.toScore_const,
        SimpleScore.toScore_le_toScore]
    simpa using SimpleScore.slideIso_mono e lo
  have hi' : (e ▶ₛ g.toScore) ≤ Score.const T.L := by
    rw [← SimpleScore.toScore_slideIso, ← SimpleScore.toScore_const,
        SimpleScore.toScore_le_toScore]
    simpa using SimpleScore.slideIso_mono e hi
  apply (T.antipode_bound (hg.slideIso e) anti).trans
  rw [SimpleScore.toScore_slideIso]
  apply le_trans _ (mul_le_mul_of_nonneg_left (T.raw_detour e) T.Lpos.le)
  have h' := (abs_le.mp (Score.abs_inner_sub_le_d₁ T.raw_l2 (T.raw_l2.slideIso e) lo' hi')).1
  rw [Score.inner_slideIso] at h'
  linarith

variable [TensorSlope A] [Neutral Y]

theorem hn_joint {q : SimpleScore (Cut Y)} (hq : q.Clear) :
    (q.toScore ⊠ₛ T.raw).scale T.w =
      T.R.hn (fun i => (q ⊠ₐ T.ink i).scale T.w) := by
  simp_rw [SimpleScore.scale_tensor]
  rw [T.R.hn_tensor (fun _ => hq.rational.scale T.w) T.scaledRat,
    T.R.hn_static T.unitSum (hq.scale _), SimpleScore.toScore_scale]
  simp [Score.boxtimes, ← Score.leftCy_scale, ← Score.rightCy_scale, T.scale_raw]
  rfl

theorem raw_slip (e : Y ⊗ X ≅ Y ⊗ X)
    {q : SimpleScore (Cut Y)} (hq : q.Clear)
    {d : ℝ} (h : ∀ i, (q ⊠ₐ T.ink i).d₁ (e ▶ₐ (q ⊠ₐ T.ink i)) ≤ d) :
    (q.toScore ⊠ₛ T.raw).d₁ (e ▶ₛ (q.toScore ⊠ₛ T.raw)) ≤ d := by
  have hr := q.bounded_toScore.l1.boxtimes T.raw_l2.l1
  have hc := fun i => (hq.rational.tensor (T.clear i).rational).scale T.w
  apply le_of_mul_le_mul_left _ T.wpos
  rw [← Score.d₁_scale hr (hr.slideIso e) T.wpos.le,
    ← Score.slideIso_scale, T.hn_joint hq, ← T.R.hn_slide hc]
  apply (T.R.d₁_hn_le hc (fun i => (hc i).slideIso e)).trans
  rw [← T.sum_const (T.w * d)]
  apply Finset.sum_le_sum
  intro i _
  rw [SimpleScore.slideIso_scale, SimpleScore.d₁_scale _ _ T.wpos.le]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h i) T.wpos.le)
    (T.R.shift i).weight_pos.le

theorem slip (e : Y ⊗ X ≅ Y ⊗ X) (hm : mass Y = 1)
    {q : SimpleScore (Cut Y)} (hq : q.Clear)
    {d : ℝ} (h : ∀ i, (q ⊠ₐ T.ink i).d₁ (e ▶ₐ (q ⊠ₐ T.ink i)) ≤ d) :
    (q ⊠ₐ T.send).d₁ (e ▶ₐ (q ⊠ₐ T.send)) ≤ d + 2 * T.mesh := by
  rw [send, SimpleScore.tensor_shift, SimpleScore.slideIso_shift, SimpleScore.d₁_shift,
      ← SimpleScore.d₁_toScore, SimpleScore.toScore_slideIso]
  have hx := q.bounded_toScore.l1
  apply (detour e (q ⊠ₐ _).bounded_toScore.l1 (hx.boxtimes T.raw_l2.l1)).trans
  gcongr
  · exact T.raw_slip e hq h
  · rw [SimpleScore.toScore_tensor, Score.d₁_comm]
    apply (Score.d₁_boxtimes_le hx T.raw_l2.l1 hx T.receive.bounded_toScore.l1).trans
    simpa [hm] using T.d₁_receive

theorem hn_cyl (Y : A.C) [Neutral Y] :
    T.R.hn (fun i => ((T.ink i).scale T.w).cylR Y) =
      (T.raw.rightCy Y).scale T.w := by
  simpa using (T.hn_joint (Y := Y) SimpleScore.clear_zero).symm

theorem fixed (e : Y ⊗ X ≅ Y ⊗ X)
    (h : ∀ i, e ▶ₐ (T.ink i).cylR Y = (T.ink i).cylR Y) :
    e ▶ₐ T.send.cylR Y = T.send.cylR Y := by
  have H : (e ▶ₛ T.raw.rightCy Y).scale T.w = (T.raw.rightCy Y).scale T.w := by
    rw [← Score.slideIso_scale, ← T.hn_cyl, ← T.R.hn_slide (fun i => (T.scaledRat i).cylR _)]
    simp_rw [SimpleScore.cylR_scale, SimpleScore.slideIso_scale, h]
  have H' : e ▶ₛ T.raw.rightCy Y = T.raw.rightCy Y :=
    le_antisymm ((Score.scale_le_scale _ _ T.wpos).mp H.le)
      ((Score.scale_le_scale _ _ T.wpos).mp H.ge)
  rw [send, SimpleScore.cylR_shift, SimpleScore.slideIso_shift, receive,
      ← Score.round_rightCy, ← Score.round_slideIso, H']

end Source

/-! ### Charged lattice -/

namespace Source

variable (T : Source X ι)

/-- Lattice ink on the joint bundle. -/
def localInk (Y : A.C) (i : ι) : SimpleScore (Cut (Y ⊗ X)) :=
  (((T.ink i).scale T.w).cylR Y).shift (-(T.w * T.L))

def lattice (Y : A.C) : Subobject (Y ⊗ X) :=
  T.R.modify (T.localInk Y)

theorem localInk_nonpos (Y : A.C) (i : ι) :
    T.localInk Y i ≤ 0 := by
  simpa [localInk, SimpleScore.zero_eq] using SimpleScore.shift_mono
    (SimpleScore.cylR_mono (X := Y) (T.scaledHi i)) (le_refl (-(T.w * T.L)))

theorem localInk_disp (e : Y ⊗ X ≅ Y ⊗ X) (i : ι) :
    (T.localInk Y i).d₁ (e ▶ₐ (T.localInk Y i)) =
      T.w * ((T.ink i).cylR Y).d₁ (e ▶ₐ (T.ink i).cylR Y) := by
  rw [localInk, SimpleScore.slideIso_shift, SimpleScore.d₁_shift, SimpleScore.cylR_scale,
      SimpleScore.slideIso_scale, SimpleScore.d₁_scale _ _ T.wpos.le]

theorem localInk_rat (i : ι) : (T.localInk Y i).Rational :=
  ((T.scaledRat i).cylR _).shift _

variable [Neutral X] [Neutral Y]

theorem depth_le_lattice {d : ℝ} (hd : 2 * T.w * T.L ≤ d) :
    (∑ i, T.R.shift i d).down (Y ⊗ X) ≤ T.lattice Y := by
  have h (i : ι) : SimpleScore.const (-d) ≤ T.localInk Y i := by
    simpa [localInk] using SimpleScore.shift_mono
      (SimpleScore.cylR_mono (X := Y) (T.scaledLo i))
      (show -d - T.w * -T.L ≤ -(T.w * T.L) by linarith)
  simpa [lattice] using T.R.down_le_modify h

theorem tone_lattice [TensorSlope A] :
    tone (T.lattice Y) = ((T.raw.rightCy Y).scale T.w).shift (-(T.w * T.L)) := by
  rw [lattice, ← T.R.hn_eq_tone T.localInk_rat (T.localInk_nonpos Y)]
  unfold localInk
  rw [T.R.hn_shift (fun i => (T.scaledRat i).cylR _), T.sum_const, T.hn_cyl]

theorem tune [TensorSlope A] (hm : mass Y = 1) :
    (tone (T.lattice Y)).d₁
      (((T.send.cylR Y).toScore.scale T.w).shift (- (2 * T.w * T.L))) ≤
    T.w * T.mesh := by
  have e : ((T.send.cylR Y).toScore.scale T.w).shift (- (2 * T.w * T.L)) =
      ((T.receive.toScore.rightCy Y).scale T.w).shift (-(T.w * T.L)) := by
    rw [send, SimpleScore.cylR_shift, SimpleScore.toScore_shift, SimpleScore.toScore_cylR]
    apply Score.ext
    intro s
    rw [Score.level_shift, Score.level_shift, Score.level_scale _ T.wpos, Score.level_shift,
      Score.level_scale _ T.wpos]
    congr 1
    have := T.wpos.ne'
    field_simp
    ring
  have hu := T.raw_l2.l1.rightCy Y
  have hv := T.receive.bounded_toScore.l1.rightCy Y
  rw [T.tone_lattice, e, Score.d₁_shift (hu.scale _) (hv.scale _),
      Score.d₁_scale hu hv T.wpos.le, Score.d₁_rightCy, hm, one_mul]
  exact mul_le_mul_of_nonneg_left T.d₁_receive T.wpos.le

end Source
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Bandpass
