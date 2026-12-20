module

public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Sandwich
public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Divergence

/-!
# The tilt argument and partition inequality

Apply the release inequality with different tilts on different subintervals.
After telescoping, we want to assert a limit inequality with a certain
polarization "bonus" from the tilts. Since the release inequality involves
differences divided by a small parameter, pointwise convergence might not
justify this. Instead, we use the discrete divergence (“after averaging”)
argument in the pulse parameter space. No need for measurability there.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Orchard
open Energy OAI.NumberTheory.HeckeWeil.AR Filter MeasureTheory
open scoped Topology

/-- Partition, specified as a finite collection of intervals telescoping. -/
structure Grid (I : Type*) [Fintype I] (l h : ℝ) where
  lo : I → ℝ
  hi : I → ℝ
  le (i) : lo i ≤ hi i
  lo_mem (i) : lo i ∈ Set.Icc l h
  hi_mem (i) : hi i ∈ Set.Icc l h
  telesc (f : ℝ → ℝ) : ∑ i, (f (lo i) - f (hi i)) = f l - f h

variable {B : Blocks} {v : Dims B} {b : B} {D : Form v}

/-- Polarization bonus. -/
def bonus (D : Form v) (w y : v b → ℝ) (d : Form v) (r : ℝ) : ℝ :=
  2 * (Form.xy v b ((D b).mat.mulVec w) y).dot d - D.ev b w w * r

lemma bonus_sub (w y : v b → ℝ) (d e : Form v) (r s : ℝ) :
    bonus D w y (d-e) (r-s) = bonus D w y d r - bonus D w y e s := by
  simp only [bonus, map_sub]; ring

lemma bonus_smul (c : ℝ) (w y : v b → ℝ) (d : Form v) (r : ℝ) :
    bonus D (c • w) (c • y) d r = c ^ 2 * bonus D w y d r := by
  simp only [bonus, Matrix.mulVec_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

lemma quad_tilt (s : ℝ) (k : Params v b) (w : v b → ℝ) (d : Form v) :
    (quad (tilt D s k w)).dot d = (quad k).dot d
      - 2 * s * (Form.xy v b ((D b).mat.mulVec w) k.1).dot d
      + s ^ 2 * (Form.sq v b ((D b).mat.mulVec w)).dot d := by
  simp only [quad, tilt, Form.sq, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul]
  rw [Form.xy_comm b k.1 ((D b).mat.mulVec w)]
  ring

namespace Pulse

variable {O : Orchard v} {P : O.Path} {H : P.Hull} {Q : H.Prize}
variable {I : Type*} [Fintype I] {l h ε : ℝ}

section

variable (p : Pulse v b) (D : Form v) (X : ℝ → H.L)

/-- Error: z vs target probe degree. -/
def err (k : Params v b) (t : ℝ) :=
  p.z k t - (quad k).dot (H.degree (X t))

/-- Transient bonus including finite step correction. -/
def extra (k : Params v b) (w : v b → ℝ) (t : ℝ) :=
  bonus D w k.1 (H.degree (X t)) (p.r t)
    - p.s * (Form.sq v b ((D b).mat.mulVec w)).dot (H.degree (X t))

lemma tilted_eq (hs : 0 < p.s) (k : Params v b) (w : v b → ℝ) (t : ℝ) :
    p.tilted D k w t = p.q k t + p.extra D X k w t -
      (p.err X (tilt D p.s k w) t - p.err X k t) / p.s := by
  simp only [tilted, err, extra, bonus, quad_tilt]
  field_simp
  ring

end

namespace Laws

variable {p : Pulse v b} {k : Params v b}

def level (p : Pulse v b) (k : Params v b) (l t : ℝ) :=
  p.q k t + ∫ r in l..t, p.a k r

lemma step (hp : p.Laws Q D l h ε) (X : ℝ → H.L)
    (hk : Valid D k) (w : v b → ℝ) (hw : Valid D (tilt D p.s k w))
    (t t' : ℝ) (ht : l ≤ t) (htt : t ≤ t') (ht' : t' ≤ h) :
    (level p k l t - level p k l t') +
      (p.extra D X k w t - p.extra D X k w t' - ε) ≤
        ((p.err X (tilt D p.s k w) t - p.err X (tilt D p.s k w) t') -
          (p.err X k t - p.err X k t')) / p.s := by
  have h0 := hp.release hk hw t t' ht htt ht'
  simp only [p.tilted_eq D X hp.pos] at h0
  have lh := ht.trans (htt.trans ht')
  have sub {a b} (ha : l ≤ a) (hab : a ≤ b) (hb : b ≤ h) :
      IntervalIntegrable (p.a k) volume a b :=
    (hp.integrable hk).mono_set (by
      rw [Set.uIcc_of_le hab, Set.uIcc_of_le lh]; exact Set.Icc_subset_Icc ha hb)
  have hi := intervalIntegral.integral_add_adjacent_intervals (sub le_rfl ht (htt.trans ht'))
    (sub ht htt ht')
  unfold level
  linear_combination h0 + hi

lemma sum_steps (hp : p.Laws Q D l h ε) (X : ℝ → H.L)
    (Z : Grid I l h) (w : I → v b → ℝ)
    (hk : Valid D k) (hw : ∀ i, Valid D (tilt D p.s k (w i))) :
    (base Q D l k - ε - (∫ r in l..h, p.a k r)) +
      (∑ i, (p.extra D X k (w i) (Z.lo i) - p.extra D X k (w i) (Z.hi i) - ε)) ≤
    ∑ i, (((p.err X (tilt D p.s k (w i)) (Z.lo i) - p.err X (tilt D p.s k (w i)) (Z.hi i)) -
      (p.err X k (Z.lo i) - p.err X k (Z.hi i))) / p.s) := by
  have s := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    hp.step X hk (w i) (hw i) _ _ (Z.lo_mem i).1 (Z.le i) (Z.hi_mem i).2)
  rw [Finset.sum_add_distrib, Z.telesc] at s
  refine le_trans (add_le_add ?_ le_rfl) s
  simp only [level, intervalIntegral.integral_same, hp.high hk, add_zero, zero_add]
  linear_combination hp.low hk

end Laws

@[fun_prop]
lemma continuous_base (Q : H.Prize) (D : Form v) (l : ℝ) :
    Continuous (base Q D l (b := b)) := by
  unfold base
  fun_prop

namespace Stream

variable (S : Stream Q D l h b)

lemma tendsto_extra (X : ℝ → H.L) (k : Params v b) (w : v b → ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc l h) (hx : Stable Q D t (X t)) :
    Tendsto (fun n => (S.p n.1).extra D X n.2 w t) (joint k)
      (𝓝 (bonus D w k.1 (H.degree (X t)) (len (X t)))) := by
  have hb : Continuous (fun z : Params v b × ℝ => bonus D w z.1.1 (H.degree (X t)) z.2) := by
    unfold bonus; fun_prop
  have hz : Tendsto (fun n => (n.2, (S.p n.1).r t)) (joint k) (𝓝 (k, len (X t))) :=
    tendsto_snd.prodMk_nhds ((S.tendsto_rank ht hx).comp tendsto_fst)
  let a := (Form.sq v b ((D b).mat.mulVec w)).dot (H.degree (X t))
  have hs : Tendsto (fun n => (S.p n.1).s) (joint k) (𝓝 0) := S.tendsto_step.comp tendsto_fst
  simpa only [zero_mul, sub_zero] using! ((hb.tendsto _).comp hz).sub (hs.mul_const a)

/-- Suitable thresholds, their optimizer cuts, and target integral. -/
structure Output (Q : H.Prize) (D : Form v) (Z : Grid I l h) (X : ℝ → H.L) (M : Form v) :
    Prop where
  ae : ∀ᵐ t ∂volume, Stable Q D t (X t)
  lo (i) : Stable Q D (Z.lo i) (X (Z.lo i))
  hi (i) : Stable Q D (Z.hi i) (X (Z.hi i))
  integral (A : Form v) :
    (∫ t in l..h, A.dot (H.degree (X t))) = A.dot M - l * A.dot (P.d ⊤)

variable {Z : Grid I l h} {X : ℝ → H.L} {M : Form v}

def gain (D : Form v) (Z : Grid I l h) (X : ℝ → H.L) (w : I → v b → ℝ) (y : v b → ℝ) :=
  ∑ i, bonus D (w i) y
    (H.degree (X (Z.lo i)) - H.degree (X (Z.hi i)))
    (len (X (Z.lo i)) - len (X (Z.hi i)))

def defect (Q : H.Prize) (D : Form v) (Z : Grid I l h) (X : ℝ → H.L) (M : Form v)
    (w : I → v b → ℝ) (y : v b → ℝ) :=
  O.euler D (Form.sq v b y) + (Form.sq v b y).dot Q.degree -
    (Form.sq v b y).dot M + gain D Z X w y

def testFun (Z : Grid I l h) (X : ℝ → H.L) (w : I → v b → ℝ) (n : ℝ × Params v b) :=
  (base Q D l n.2 - n.1 - (∫ r in l..h, (S.p n.1).a n.2 r)) +
    (∑ i, ((S.p n.1).extra D X n.2 (w i) (Z.lo i) -
      (S.p n.1).extra D X n.2 (w i) (Z.hi i) - n.1))

lemma tendsto_test (hx : Output Q D Z X M) (w : I → v b → ℝ)
    (k : Params v b) (hk : ∀ᶠ y in 𝓝 k, Valid D y) :
    Tendsto (S.testFun Z X w) (joint k) (𝓝 (defect Q D Z X M w k.1)) := by
  have ht : Tendsto Prod.fst (joint k) (𝓝 0) := tendsto_fst.mono_right nhdsWithin_le_nhds
  unfold testFun defect
  apply Tendsto.add
  · have hi := S.tendsto_integral hk X hx.ae
    rw [hx.integral] at hi
    have hb : Tendsto (fun n => base Q D l n.2) (joint k) (𝓝 (base Q D l k)) :=
      ((continuous_base Q D l).tendsto k).comp tendsto_snd
    have e := (hb.sub ht).sub hi
    rw [sub_zero, base, sub_sub_sub_cancel_right] at e
    exact e
  · unfold gain
    apply tendsto_finsetSum
    intro i _
    rw [bonus_sub]
    simpa only [sub_zero] using
      ((S.tendsto_extra X k (w i) (Z.lo_mem i) (hx.lo i)).sub
        (S.tendsto_extra X k (w i) (Z.hi_mem i) (hx.hi i))).sub ht

def dir (w : v b → ℝ) (ε : ℝ) : Params v b :=
  (-((D b).mat.mulVec w), (S.p ε).s * D.ev b w w)

lemma tendsto_dir (w : v b → ℝ) :
    Tendsto (S.dir w) (𝓝[>] 0) (𝓝 (-((D b).mat.mulVec w), 0)) := by
  apply tendsto_const_nhds.prodMk_nhds
  simpa only [zero_mul] using S.tendsto_step.mul_const (D.ev b w w)

lemma shift (w : v b → ℝ) (ε : ℝ) (k : Params v b) :
    k + (S.p ε).s • S.dir w ε = tilt D (S.p ε).s k w := by
  apply Prod.ext
  · simp [dir, tilt, sub_eq_add_neg]
  · simp only [Prod.snd_add, Prod.smul_snd, dir, tilt, smul_eq_mul]; ring

lemma tendsto_tilt (k : Params v b) (w : v b → ℝ) :
    Tendsto (fun n => tilt D (S.p n.1).s n.2 w) (joint k) (𝓝 k) := by
  simp_rw [← S.shift]
  have hs : Tendsto (fun n => (S.p n.1).s) (joint k) (𝓝 0) := S.tendsto_step.comp tendsto_fst
  have hk : Tendsto Prod.snd (joint k) (𝓝 k) := tendsto_snd
  simpa only [zero_smul, add_zero] using!
    hk.add (hs.smul ((S.tendsto_dir w).comp tendsto_fst))

include S

lemma defect_nonpos (hx : Output Q D Z X M) (w : I → v b → ℝ)
    (k : Params v b) (hk : ∀ᶠ y in 𝓝 k, Valid D y) :
    defect Q D Z X M w k.1 ≤ 0 := by
  refine divergence (e := fun i n => (S.p n.1).err X n.2 (Z.lo i) -
    (S.p n.1).err X n.2 (Z.hi i)) S.tendsto_step ?_ (fun i => S.tendsto_dir (w i))
    (S.tendsto_test hx w k hk) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε he using (S.laws he).pos
  · filter_upwards [hk.eventually_nhds] with k' hk'
    intro i
    simpa only [sub_zero] using!
      (S.tendsto_err hk' (Z.lo_mem i) (hx.lo i)).sub
        (S.tendsto_err hk' (Z.hi_mem i) (hx.hi i))
  · have ev : ∀ᶠ n in joint k, ∀ i, Valid D (tilt D (S.p n.1).s n.2 (w i)) :=
      eventually_all.mpr fun i => (S.tendsto_tilt k (w i)).eventually hk
    filter_upwards [pos k, tendsto_snd.eventually hk, ev] with n hn hv hw
    simp only [S.shift]
    exact (S.laws hn).sum_steps X Z w hv hw

omit S in
lemma defect_scale (w : I → v b → ℝ) (y : v b → ℝ) (c : ℝ) :
    defect Q D Z X M (fun i => c • w i) (c • y) = c^2 * defect Q D Z X M w y := by
  have h : Form.sq v b (c • y) = (c^2) • Form.sq v b y := by
    simp [Form.sq, -Form.xy_self, smul_smul, pow_two]
  simp only [defect, gain, h, map_smul, LinearMap.smul_apply, smul_eq_mul, bonus_smul,
    ← Finset.mul_sum]
  ring

theorem chain (hx : Output Q D Z X M) (w : I → v b → ℝ) (y : v b → ℝ) :
    (Form.sq v b y).dot Q.degree + O.euler D (Form.sq v b y) + gain D Z X w y ≤
      (Form.sq v b y).dot M := by
  have ht : Tendsto (fun c : ℝ => (c • y, (1:ℝ)/3)) (𝓝[>] 0) (𝓝 (0, 1/3)) := by
    apply Tendsto.prodMk_nhds _ tendsto_const_nhds
    have h : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
    simpa using h.smul_const y
  have hp : ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < c := self_mem_nhdsWithin
  obtain ⟨c, hc, h⟩ := (hp.and (ht.eventually (Valid.near S.pd b).eventually_nhds)).exists
  have hd : defect Q D Z X M w y ≤ 0 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hc)
    rw [mul_zero, ← defect_scale]
    exact S.defect_nonpos hx _ (c • y, 1/3) h
  unfold defect at hd
  linear_combination hd

end Stream
end Pulse
end OAI.NumberTheory.BSD.RADCOM.Orchard
