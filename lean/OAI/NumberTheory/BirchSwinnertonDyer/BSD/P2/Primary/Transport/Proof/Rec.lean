module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PrimaryTransport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Call

/-!
# Recovery before imposing the prior

Includes marginal-to-pair comparison via integrated upper tails
(`Score.join_compare`), in the primal sign convention. See [Boost](../Boost.lean)
for the API.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Transport.Proof

open SharedCat Score Filter Topology Set

section comparison
variable {L : Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
    {K : Type*} [CompleteLattice K] [MetricSpace K] [LengthLattice K] [CompleteSpace K]
    {f g : Score L} {f' g' : Score K}

omit [CompleteSpace L] [CompleteSpace K] in
lemma trace_eq (h : f.law = f'.law) : f.trace = f'.trace := by
  unfold trace
  rw [h]

def Clips (f : Score L) (f' : Score K) : Prop :=
  ∀ t, (f ⊓ const t).trace ≤ (f' ⊓ const t).trace

lemma Clips.call (h : Clips f f') (hm : size (⊤ : L) = size (⊤ : K)) (t) :
    f'.op.call t ≤ f.op.call t := by
  rw [call_op, call_op, hm]
  exact sub_le_sub_right (neg_le_neg (h (-t))) _


lemma cmpInf
    (hm : size (⊤ : L) = size (⊤ : K))
    (hf : f.Bounded) (hg : g.Bounded) (hf' : f'.Bounded) (hg' : g'.Bounded)
    (he : f.law = f'.law) (he' : g.law = g'.law)
    (hs : Clips (f ⊓ g) (f' ⊓ g'))
    (hp : ∀ t, Clips ((f.shift t ⊓ 0) + (g.shift t ⊓ 0))
                     ((f'.shift t ⊓ 0) + (g'.shift t ⊓ 0))) :
    (f ⊓ g).law = (f' ⊓ g').law := by
  rw [← law_op_eq_iff, op_inf, op_inf]
  refine join_compare hf.op hg.op hf'.op hg'.op
    (law_op_eq_iff.mpr he) (law_op_eq_iff.mpr he') ?_ ?_
  · simpa only [op_inf] using hs.call hm
  · intro t
    simpa only [op_add, op_inf, op_shift, neg_neg, op_zero] using (hp (-t)).call hm

lemma pair_of_inf (h : ∀ a b, ((f.shift a) ⊓ (g.shift b)).law =
    ((f'.shift a) ⊓ (g'.shift b)).law) :
    f.pair g = f'.pair g' := by
  apply ext_real_rect
  intro a b
  simpa only [pair_rect, level_inf, level_shift, zero_sub, neg_neg]
    using (law_eq_iff_level.mp (h (-a) (-b))) 0


lemma Clips.trace (h : Clips f f') (hf : f.Bounded) (hf' : f'.Bounded) :
    f.trace ≤ f'.trace := by
  obtain ⟨-,b,-,hf⟩ := hf
  obtain ⟨-,c,-,hf'⟩ := hf'
  simpa only [inf_eq_left.mpr (hf.trans (const_mono (le_max_left b c))),
    inf_eq_left.mpr (hf'.trans (const_mono (le_max_right b c)))] using h (max b c)

lemma law_of_clips (hm : size (⊤ : L) = size (⊤ : K))
    (hf : f.Bounded) (hf' : f'.Bounded)
    (h : Clips f f') (h' : Clips f' f) :
    f.law = f'.law := by
  rw [← law_op_eq_iff, law_eq_iff_call hf.op.l1 hf'.op.l1]
  exact fun t => le_antisymm (h'.call hm.symm t) (h.call hm t)

lemma restrict_law (h : f.pair g = f'.pair g') (a) :
    (f.restrict (g.level a)).law = (f'.restrict (g'.level a)).law := by
  rw [law_eq_iff_level]
  intro t
  change size (f.level t ⊓ g.level a) = size (f'.level t ⊓ g'.level a)
  rw [← pair_rect, ← pair_rect, h]

omit [MetricSpace L] [LengthLattice L] [CompleteSpace L] in
lemma shiftBack (f : Score L) (c : ℝ) : (f.shift c).shift (-c) = f :=
  Score.ext fun _ => by rw [level_shift, level_shift, sub_neg_eq_add, add_sub_cancel_right]


omit [MetricSpace L] [LengthLattice L] [CompleteSpace L] in
lemma scaleBack (f : Score L) {c : ℝ} (hc : 0 < c) : (f.scale c).scale c⁻¹ = f :=
  Score.ext fun t => by
    rw [level_scale _ (inv_pos.mpr hc), level_scale _ hc,
      div_inv_eq_mul, mul_div_cancel_right₀ _ hc.ne']

end comparison

variable {u : Ultrafilter ℕ} {X : ℕ → Type*} [∀ n, CompleteLattice (X n)]
    [∀ n, MetricSpace (X n)] [∀ n, LengthLattice (X n)] [∀ n, CompleteSpace (X n)]
    {Y : Type*} [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y] [CompleteSpace Y]
variable (tr : Transport u X Y) {f g : ∀ n, Score (X n)}

lemma clips (hf : Uniform u f) : Clips (tr.bar f) (tr.send f) :=
  tr.le_trace_send_inf hf

lemma clips_le (hf : Uniform u f) {y : Score Y} (hy : y.Bounded) (h : tr.send f ≤ y) :
    Clips (tr.bar f) y := fun t =>
  (clips tr hf t).trans (trace_mono ((tr.send_bounded hf).l1.inf (.const _))
    (hy.l1.inf (.const _)) (inf_le_inf h le_rfl))

lemma trace_le_send (hf : Uniform u f) : (tr.bar f).trace ≤ (tr.send f).trace :=
  (clips tr hf).trace (tr.bar_bounded hf) (tr.send_bounded hf)

lemma send_exact (hf : Uniform u f) {y : Score Y} (hy : y.Bounded)
    (h : tr.send f ≤ y) (he : y.law = (tr.bar f).law) : tr.send f = y :=
  eq_of_le_of_trace (tr.send_bounded hf).l1 hy.l1 h
    ((trace_eq he).le.trans (trace_le_send tr hf))

lemma rec_const (c) : tr.Rec (fun _ => const c) where
  uniform := .const c
  law := by rw [send_const, bar_const, law_const, law_const, tr.mass]
  mono {g} hg h := by
    rw [send_const]
    obtain ⟨a,b,hg⟩ := hg
    exact (tr.send_bounds ((hg.mono fun _ => And.left).and h)).2

variable {tr}


lemma size_level (hf : tr.Rec f) (a) :
    size ((tr.send f).level a) = size ((tr.bar f).level a) :=
  law_eq_iff_level.mp hf.law a

lemma rec_shift (hf : tr.Rec f) (c) : tr.Rec (fun n => (f n).shift c) where
  uniform := hf.uniform.shift c
  law := by rw [send_shift _ hf.uniform, bar_shift _ hf.uniform, law_shift, law_shift, hf.law]
  mono hg h := by
    rw [send_shift _ hf.uniform, ← shift_le_shift _ _ (-c), shiftBack, ← send_shift _ hg]
    apply hf.mono (hg.shift _)
    filter_upwards [h] with n hn
    exact ((shift_le_shift _ _ (-c)).mpr hn).trans (shiftBack _ _).le

lemma rec_scale (hf : tr.Rec f) (c) : tr.Rec (fun n => (f n).scale c) := by
  rcases lt_or_ge 0 c with hc|hc
  · exact {
      uniform := hf.uniform.scale c
      law := by
        rw [send_scale _ hf.uniform, bar_scale _ hf.uniform,
          law_scale _ hc.le, law_scale _ hc.le, hf.law]
      mono hg h := by
        rw [send_scale _ hf.uniform, ← scale_le_scale _ _ (inv_pos.mpr hc),
          scaleBack _ hc, ← send_scale _ hg]
        apply hf.mono (hg.scale _)
        filter_upwards [h] with n hn
        exact (scale_mono _ hn).trans (scaleBack _ hc).le
    }
  · simp_rw [scale_of_nonpos _ hc]
    exact rec_const tr 0


lemma lower_inf (hf : tr.Rec f) (hg : tr.Rec g) {x} (hx : Uniform u x)
    (h : ∀ᶠ n in u, x n ≤ f n ⊓ g n) :
    tr.send x ≤ tr.send f ⊓ tr.send g :=
  le_inf (hf.mono hx (h.mono fun _ hn => hn.trans inf_le_left))
    (hg.mono hx (h.mono fun _ hn => hn.trans inf_le_right))

lemma send_inf_le (hf : tr.Rec f) (hg : tr.Rec g) :
    tr.send (fun n => f n ⊓ g n) ≤ tr.send f ⊓ tr.send g :=
  lower_inf hf hg (hf.uniform.inf hg.uniform) (.of_forall fun _ => le_rfl)

lemma infLaw (hf : tr.Rec f) (hg : tr.Rec g) :
    (tr.bar f ⊓ tr.bar g).law = (tr.send f ⊓ tr.send g).law := by
  have hfb := tr.send_bounded hf.uniform
  have hgb := tr.send_bounded hg.uniform
  refine cmpInf tr.mass.symm (tr.bar_bounded hf.uniform) (tr.bar_bounded hg.uniform)
    hfb hgb hf.law.symm hg.law.symm ?_ ?_
  · rw [← bar_inf tr hf.uniform hg.uniform]
    exact clips_le tr (hf.uniform.inf hg.uniform) (hfb.inf hgb) (send_inf_le hf hg)
  · intro t
    let x n := (f n).shift t ⊓ 0
    let y n := (g n).shift t ⊓ 0
    have hx : Uniform u x := (hf.uniform.shift t).inf .zero
    have hy : Uniform u y := (hg.uniform.shift t).inf .zero

    have e : tr.bar (fun n => x n + y n) =
        ((tr.bar f).shift t ⊓ 0) + ((tr.bar g).shift t ⊓ 0) := by
      rw [tr.bar_add hx hy]
      unfold x y
      rw [tr.bar_inf (hf.uniform.shift t) .zero, tr.bar_inf (hg.uniform.shift t) .zero,
        tr.bar_shift hf.uniform, tr.bar_shift hg.uniform, bar_zero]
    rw [← e]
    apply clips_le tr (hx.add hy) (((hfb.shift _).inf .zero).add ((hgb.shift _).inf .zero))
    refine (tr.send_add_le hx hy).trans ?_
    have hz : tr.Rec (fun _ => 0) := rec_const tr 0
    simpa only [send_shift _ hf.uniform, send_shift _ hg.uniform, send_zero] using
      add_mono (send_inf_le (rec_shift hf t) hz) (send_inf_le (rec_shift hg t) hz)

lemma pair (hf : tr.Rec f) (hg : tr.Rec g) :
    (tr.send f).pair (tr.send g) = (tr.bar f).pair (tr.bar g) := by
  apply pair_of_inf
  intro a b
  simpa only [bar_shift _ hf.uniform, bar_shift _ hg.uniform, send_shift _ hf.uniform,
    send_shift _ hg.uniform] using (infLaw (rec_shift hf a) (rec_shift hg b)).symm

variable (tr)
lemma send_inf (hf : tr.Rec f) (hg : tr.Rec g) :
    tr.send (fun n => f n ⊓ g n) = tr.send f ⊓ tr.send g := by
  apply send_exact tr (hf.uniform.inf hg.uniform)
    ((tr.send_bounded hf.uniform).inf (tr.send_bounded hg.uniform)) (send_inf_le hf hg)
  rw [bar_inf _ hf.uniform hg.uniform, infLaw hf hg]


lemma send_add (hf : tr.Rec f) (hg : tr.Rec g) :
    tr.send (fun n => f n + g n) = tr.send f + tr.send g := by
  apply send_exact tr (hf.uniform.add hg.uniform)
    ((tr.send_bounded hf.uniform).add (tr.send_bounded hg.uniform))
    (tr.send_add_le hf.uniform hg.uniform)
  rw [bar_add _ hf.uniform hg.uniform, law_add, law_add, pair hf hg]

variable {tr}

lemma rec_inf (hf : tr.Rec f) (hg : tr.Rec g) :
    tr.Rec (fun n => f n ⊓ g n) where
  uniform := hf.uniform.inf hg.uniform
  law := by rw [send_inf _ hf hg, bar_inf _ hf.uniform hg.uniform, infLaw hf hg]
  mono hx h := by rw [send_inf _ hf hg]; exact lower_inf hf hg hx h

lemma rec_add (hf : tr.Rec f) (hg : tr.Rec g)
    (hs : ∀ᶠ n in u, (f n + g n).Split) : tr.Rec (fun n => f n + g n) where
  uniform := hf.uniform.add hg.uniform
  law := by rw [send_add _ hf hg, bar_add _ hf.uniform hg.uniform, law_add, law_add, pair hf hg]
  mono hx h := tr.send_mono hx (hf.uniform.add hg.uniform) hs h


lemma of_approx (hf : Uniform u f) (hs : ∀ᶠ n in u, (f n).Split)
    (ha : ∀ ε : ℝ, 0 < ε → ∃ g, tr.Rec g ∧ ∀ᶠ n in u,
      f n ≤ (g n).shift ε ∧ g n ≤ (f n).shift ε) : tr.Rec f where
  uniform := hf
  mono hx h := tr.send_mono hx hf hs h
  law := by
    rw [law_eq_iff_level]
    intro a
    have key (b) (hb : b < a) :
        size ((tr.send f).level a) ≤ size ((tr.bar f).level b) ∧
        size ((tr.bar f).level a) ≤ size ((tr.send f).level b) := by
      let ε := (a-b)/2
      have e : a-ε-ε = b := by dsimp [ε]; ring
      obtain ⟨g, hg, h⟩ := ha ε (half_pos (sub_pos.mpr hb))
      have h1 := h.mono fun _ => And.left
      have h2 := h.mono fun _ => And.right
      have hs' : ∀ᶠ n in u, ((f n).shift ε).Split :=
        hs.mono fun _ hn t => hn (t-ε)
      have s := (rec_shift hg ε).mono hf h1 a
      have t := tr.bar_mono hg.uniform (hf.shift ε) h2 (a-ε)
      have u' := tr.bar_mono hf (hg.uniform.shift ε) h1 a
      have v := tr.send_mono hg.uniform (hf.shift ε) hs' h2 (a-ε)

      rw [send_shift _ hg.uniform, level_shift] at s
      rw [bar_shift _ hf, level_shift, e] at t
      rw [bar_shift _ hg.uniform, level_shift] at u'
      rw [send_shift _ hf, level_shift, e] at v
      exact ⟨(size_mono s).trans ((size_level hg _).le.trans (size_mono t)),
        (size_mono u').trans ((size_level hg _).ge.trans (size_mono v))⟩
    refine le_antisymm
      (ge_of_tendsto ((continuous_size.tendsto _).comp ((tr.bar f).tendsto_level_left a))
        (Eventually.mono self_mem_nhdsWithin fun b hb => (key b hb).1))
      (ge_of_tendsto ((continuous_size.tendsto _).comp ((tr.send f).tendsto_level_left a))
        (Eventually.mono self_mem_nhdsWithin fun b hb => (key b hb).2))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Transport.Proof
