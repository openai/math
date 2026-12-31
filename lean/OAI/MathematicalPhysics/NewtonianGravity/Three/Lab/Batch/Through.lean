module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Lab.Route
import OAI.MathematicalPhysics.NewtonianGravity.Two.Calculus
import OAI.MathematicalPhysics.NewtonianGravity.Analytic

/-!
# The installed throughs

The reservation compiler handles the formal words of the throughs.
We need especially high accuracy, including on yaw. This comes
directly from reproduction (scalar lift included) by differentiation
on a slightly reduced fixed buffer. In addition we have compact travel
to feed the slot theorem.

We include also the routine estimates on the action scale and bias.
-/

noncomputable section
open Asymptotics

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Lab
open Two Final Filter Metric Set NC
open scoped Topology

namespace Batch

/-! ## From scalar lift to yaw -/

section

variable {ι : Type} {l : Filter ι} {d : ℕ} {x : ι → Loc d}

private def dj {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : Loc d → X) (z : Loc d) : X :=
  fderiv ℝ f z (ej, 0)

variable {w : ι → ℝ}

section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f g : ι → Loc d → X}

private lemma dj_est (h : AEst l x 1 f w) : AEst l x 1 (fun i => dj (f i)) w := by
  have hh := h.fderiv.clm (ContinuousLinearMap.apply ℝ X (ej, 0))
  simp only [Pi.one_apply, div_one] at hh
  exact hh

private lemma dj_sub (h : AEst l x 1 (fun i z => f i z - g i z) w)
    (hg : ∀ᶠ z in near l x 1, AnalyticAt ℝ (g z.1) z.2) :
    AEst l x 1 (fun i z => dj (f i) z - dj (g i) z) w := by
  refine (dj_est h).congr ?_
  filter_upwards [h.analyticAt, hg] with z hz hg
  have hf : DifferentiableAt ℝ (f z.1) z.2 := by
    simpa only [sub_add_cancel] using (hz.differentiableAt.fun_add hg.differentiableAt)
  unfold dj
  rw [fderiv_fun_sub hf hg.differentiableAt]
  rfl

end

private def theta (a : Arr d) (z : Loc d) : ℝ :=
  Prim.bil 0 (a.f z) (dj a.f z)

private lemma yaw (a : Arr d) (s : Param → ℝ) (z : Loc d) :
    a.yaw (Prim.level s) z = s z.1 * theta a z - dj a.K z := rfl

/-- Accuracy from the map and scalar. -/
private lemma lifted {a e : ι → Arr d} {s : ι → Param → ℝ}
    (hw : w =O[l] (1 : ι → ℝ))
    (hs : AEst l x 1 (fun i z => s i z.1) 1)
    (he : AEst l x 1 (fun i => (e i).f) 1)
    (hek : ∀ᶠ z in near l x 1, AnalyticAt ℝ (e z.1).K z.2)
    (hf : AEst l x 1 (fun i z => (a i).f z - (e i).f z) w)
    (hk : AEst l x 1 (fun i z => (a i).K z - (e i).K z) w) :
    AEst l x 1 (fun i z => CE.readout (Prim.level (s i)) (a i) z -
      CE.readout (Prim.level (s i)) (e i) z) w := by
  have ha : AEst l x 1 (fun i => (a i).f) 1 := by
    simpa only [sub_add_cancel] using (hf.mono hw).add he
  have ht : AEst l x 1 (fun i z => theta (a i) z - theta (e i) z) w := by
    have h₁ := ha.bilin (Prim.bil 0) (dj_sub hf he.analyticAt)
    have h₂ := hf.bilin (Prim.bil 0) (dj_est he)
    simp only [Pi.one_apply, one_mul, mul_one] at h₁ h₂
    refine (h₁.add h₂).congr (.of_forall fun z => ?_)
    rw [map_sub, map_sub, sub_apply, sub_add_sub_cancel]
    rfl
  have hy : AEst l x 1 (fun i z => (a i).yaw (Prim.level (s i)) z -
      (e i).yaw (Prim.level (s i)) z) w := by
    have hs' := hs.mul ht
    simp only [Pi.one_apply, one_mul] at hs'
    refine (hs'.sub (dj_sub hk hek)).congr (.of_forall fun z => ?_)
    rw [yaw, yaw, mul_sub, sub_sub_sub_comm]
  exact hf.prodMk (hk.prodMk hy)

end

/-! ## Recovering estimates on depth/all-n ranges -/

variable {D : Dim} {A : CB.Alphabet D.d} {E : CB.Engine A} {b : Batch D E}

private lemma thin {ι : Type} {l : Filter ι} {m k : ℕ} {n : ι → ℕ}
    (b : Batch D E) (hle : k ≤ m) :
    (fun z => b.τ (n z) ^ m) =O[l] (fun z => b.τ (n z) ^ k) := by
  apply isBigO_of_le
  intro z
  have hp := b.tau_pos (n z)
  have hu : b.τ (n z) ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_pow₀ one_le_two))
  rw [Real.norm_of_nonneg (pow_nonneg hp.le _), Real.norm_of_nonneg (pow_nonneg hp.le _)]
  exact pow_le_pow_of_le_one hp.le hu hle

private lemma thin_one {ι : Type} {l : Filter ι} {m : ℕ} {n : ι → ℕ}
    (b : Batch D E) :
    (fun z => b.τ (n z) ^ m) =O[l] (fun _ => (1 : ℝ)) := by
  simpa only [pow_zero] using thin (l := l) (n := n) b (Nat.zero_le m)

/-- Scale and inverse-scale recovered from factor and inverse. -/
private lemma unfactor {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {s : Set X} {f g : ℕ → X → ℝ} {w : ℕ → ℝ}
    (h : AAll s g 1) (he : ∀ i z, f i z = g i z * w i) : AAll s f w := by
  have hw : AAll s (fun i _ => w i) w :=
    AEst.const h.pos (isBigO_refl ..)
  rw [show f = _ from funext fun i => funext (he i)]
  simpa only [Pi.one_apply, one_mul] using h.mul hw

private lemma scale_a (h : b.Valid) :
    AAll b.P.patch b.P.S (fun i => b.P.τ i ^ 2) := by
  apply unfactor h.plant.scale.bound
  intro i z
  exact (div_mul_cancel₀ _ (pow_ne_zero _ (b.P.τ_pos i).ne')).symm

private lemma scale_rev (h : b.Valid) :
    AAll b.P.patch (fun i z => (b.P.S i z)⁻¹) (fun i => (b.P.τ i ^ 2)⁻¹) := by
  apply unfactor h.plant.scale.inv
  intro i z
  rw [← mul_inv, Stage.factor, div_mul_cancel₀ _ (pow_ne_zero _ (b.P.τ_pos i).ne')]

section

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private abbrev Uniform (s : Set X) (f : ℕ → X → Y) (w : ℕ → ℝ) :=
  AEst (wide atTop (fun _ => s)) Prod.snd 1 (fun z => f z.1) (fun z => w z.1)

private lemma pull {s t : Set X} {f : ℕ → X → Y} {w : ℕ → ℝ}
    (b : Batch D E) (hf : AAll s f w) (hs : t ⊆ s) :
    Uniform t (fun n => f (b.i n)) (fun n => w (b.i n)) :=
  hf.reindex (a := fun z => (b.i z.1, z.2))
    (tendsto_wide.mpr ⟨tendsto_top, wide_mem.mono fun _ hz => hs hz⟩)

private lemma pull_param {s : Set Param} {t : Set (PC D.d)} {f : ℕ → Param → Y} {w : ℕ → ℝ}
    (b : Batch D E) (hf : AAll s f w) :
    Uniform (s ×ˢ t) (fun n z => f (b.i n) z.1) (fun n => w (b.i n)) := by
  refine AEst.comp_mov (w := 1) (f := fun _ => Prod.fst) ?_ (AMov.id ?_).fst
  · exact hf.reindex (l' := wide atTop (fun _ => s ×ˢ t)) (a := fun z => (b.i z.1, z.2.1))
      (tendsto_wide.mpr ⟨tendsto_top, wide_mem.mono fun _ hz => hz.1⟩)
  · exact .of_forall fun _ => zero_lt_one

end

/-! ## Through accuracy -/

private lemma track (h : b.Valid)
    {T : ℕ → Trip D.d} {rev : Bool} {s t : Set (PC D.d)}
    {w : Word D.d} {g : ℕ → Param → ℝ}
    (ht : b.P.Track b.N b.C s T rev w g)
    (hg : b.P.BiasBound b.C g)
    (hc : IsCompact t) (hs : t ⊆ s)
    {e : ℕ → Arr D.d}
    (ef : ∀ n z, (e n).f z = w.act z.2)
    (ek : ∀ n z, (e n).K z = b.P.S (b.i n) z.1 * w.K z.2 + g (b.i n) z.1) :
    Uniform (b.P.patch ×ˢ t) (fun n z =>
      CE.readout (b.gauge n) ((T (b.i n)).map rev) z - CE.readout (b.gauge n) (e n) z)
      (fun n => b.τ n ^ b.N) := by
  let K := b.P.patch ×ˢ t
  have sc : Uniform K (fun n z => b.P.S (b.i n) z.1) (fun _ => 1) :=
    (pull_param b (scale_a h)).mono b.thin_one
  have sub : K ⊆ b.P.patch ×ˢ s := prod_mono Subset.rfl hs
  refine lifted (l := wide atTop (fun _ => K)) (x := Prod.snd)
    (w := fun z => b.τ z.1 ^ b.N)
    (a := fun z => (T (b.i z.1)).map rev) (e := fun z => e z.1)
    (s := fun z => b.P.S (b.i z.1)) b.thin_one sc ?_ ?_ ?_ ?_
  · simp only [show ∀ n, (e n).f = _ from fun n => funext (ef n)]
    refine AEst.fixed_compact (h.plant.compact.prod hc) (fun z _ => ?_) ?_
    · exact (w.contDiff_act.contDiffAt.analyticAt).comp analyticAt_snd
    · intro U hU
      change ∀ᶠ z in wide (atTop (α := ℕ)) (fun _ => K), z.2 ∈ U
      exact wide_mem.mono fun _ hz => subset_of_mem_nhdsSet hU hz
  · unfold Stage.BiasBound at hg
    filter_upwards [sc.analyticAt, (pull_param (t := t) b hg).analyticAt] with z hz hg'
    rw [show (e _).K = _ from funext (ek _)]
    have ak : AnalyticAt ℝ (fun x : Loc _ => w.K x.2) z.2 :=
      (w.contDiff_K.contDiffAt.analyticAt).comp analyticAt_snd
    exact (hz.mul ak).add hg'
  · simp only [ef]
    exact pull b ht.approx.estimate sub
  · simp only [ek, ← sub_sub]
    exact (pull b ht.scalar sub).mono (b.thin (Nat.le_add_right ..))

/-! ## Both orientations -/

private abbrev branch (b : Batch D E) (t : E.score.Tag) := b.res.thru t

private def model (b : Batch D E) (t : E.score.Tag) (n : ℕ) : Arr D.d :=
  let shift : Arr D.d := ⟨1, fun z => b.P.bias (b.i n) z.1⟩
  shift * (E.score.slot t).act.arr (b.P.S (b.i n))

private abbrev trip (b : Batch D E) (t : E.score.Tag) (n : ℕ) :=
  b.P.thru (b.branch t) (b.i n)

/-- Estimates and routed calls on a buffer. -/
private structure Side (b : Batch D E) (t : E.score.Tag) (f : Bool) : Prop where
  compact : IsCompact (region f t)
  accurate : Uniform (b.P.patch ×ˢ region f t) (fun n z =>
    CE.readout (b.gauge n) (orient f (b.trip t n).go) z -
    CE.readout (b.gauge n) (orient f (b.model t n)) z)
    (fun n => b.τ n ^ b.N)
  route : ∃ s : Set (PC D.d),
    region f t ⊆ interior s ∧ ∀ u : Set (Loc D.d),
      (∀ᶠ n in atTop, Compact.thick (route b.k) (fun _ => u) n ⊆ b.P.patch ×ˢ s) →
      Compact.Routed (route b.k) (b.trip t) (!f) (fun _ => u)

private lemma side_of (h : b.Valid) {t : E.score.Tag} {f : Bool}
    (hc : IsCompact (region f t))
    {s : Set (PC D.d)} {w : Word D.d} {g : ℕ → Param → ℝ}
    (hs : region f t ⊆ interior s)
    (hg : b.P.BiasBound b.C g)
    (ht : b.P.Track b.N b.C s (b.P.thru (b.branch t)) (!f) w g)
    (hf : Trip.FastOn (b.P.thru (b.branch t)) (!f) (fun _ => b.P.patch ×ˢ s))
    (ef : ∀ n z, (orient f (b.model t n)).f z = w.act z.2)
    (ek : ∀ n z, (orient f (b.model t n)).K z = b.P.S (b.i n) z.1 * w.K z.2 + g (b.i n) z.1) :
    b.Side t f := by
  have oi (n) : orient f (b.trip t n).go = (b.trip t n).map (!f) := by cases f <;> rfl
  refine ⟨hc, ?_, s, hs, fun _ hu => h.route_thru ht.path hf hu⟩
  simp only [oi]
  exact track h ht hg hc (hs.trans interior_subset) ef ek

private lemma inv_f {d : ℕ} {a : Arr d} {w : Word d} (ha : ∀ z, a.f z = w.act z.2)
    (z : Loc d) : (orient false a).f z = w.rev.act z.2 := by
  calc
    _ = w.rev.act (w.act ((a⁻¹).eval z).2) := (w.rev_act_act _).symm
    _ = _ := by rw [← ha, ← Arr.snd_eval, Arr.eval_eval_inv]

private lemma inv_k {d : ℕ} {a : Arr d} {w : Word d} {s g : Param → ℝ}
    (ha : ∀ z, a.f z = w.act z.2)
    (hk : ∀ z, a.K z = s z.1 * w.K z.2 + g z.1) (z : Loc d) :
    (orient false a).K z = s z.1 * w.rev.K z.2 + -g z.1 := by
  have inv : (a⁻¹).f z = _ := inv_f ha z
  simp only [orient, Bool.cond_false, Arr.K_inv, hk, Arr.fst_eval, Arr.snd_eval,
    inv, Word.K_rev, mul_neg, neg_add]

private lemma image_interior {d : ℕ} {s t : Set (PC d)}
    (w : Word d) (h : s ⊆ interior t) : w.act '' s ⊆ interior (w.act '' t) := by
  let e : PC d ≃ₜ PC d := ⟨w.equiv, w.continuous_act, w.rev.continuous_act⟩
  change e '' s ⊆ interior (e '' t)
  rw [← e.image_interior]
  exact image_mono h

private lemma sides (h : b.Valid) (t : E.score.Tag) (f) : b.Side t f := by
  let c := b.branch t
  have hmem : c ∈ b.P.req.thru := h.req.symm ▸ h.res.thru t
  have hc := (h.plant.req.thru.valid _ hmem).compact
  have hi : c.dom ⊆ interior (b.P.input c) :=
    (self_subset_thickening (h.plant.positive.trans_le h.plant.buffer) _).trans
      (thickening_subset_interior_cthickening ..)
  have mf n z : (b.model t n).f z = c.word.act z.2 := h.res.thru_f t (b.P.S (b.i n)) z
  have mk n z : (b.model t n).K z =
      b.P.S (b.i n) z.1 * c.word.K z.2 + b.P.bias (b.i n) z.1 := by
    unfold model
    rw [Arr.K_mul, h.res.thru_K]
    rfl
  have ht := h.plant.thru _ hmem
  have hf := h.fast.thru _ hmem
  cases f
  case true =>
    have he : region true t = c.dom := (h.res.thru_dom t).symm
    exact side_of h (he.symm ▸ hc) (he.symm ▸ hi) h.plant.bias ht.along hf.along mf mk
  case false =>
    have he : region false t = c.image := (h.res.thru_image t).symm
    refine side_of h ?_ ?_ ?_ ht.against hf.against (fun n => inv_f (mf n)) ?_
    · rw [he]
      exact hc.image c.word.continuous_act
    · rw [he]
      exact image_interior c.word hi
    · exact AEst.neg h.plant.bias
    · exact fun n => inv_k (mf n) (mk n)

/-! ## Buffered domain -/

private lemma routed (h : b.Valid) (t : E.score.Tag) (f : Bool) :
    ∃ u : ℕ → Set (Loc D.d), Compact.Routed (route b.k) (b.trip t) (!f) u ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ n, ∀ p ∈ closedBall b.ref r, ∀ z ∈ region f t,
        closedBall (p, z) r ⊆ Compact.thick (shortRead b.k) u n := by
  have hs := sides h t f
  obtain ⟨s, inside, go⟩ := hs.route
  let K := {b.ref} ×ˢ region f t
  have kc : IsCompact K := isCompact_singleton.prod hs.compact
  obtain ⟨δ, hδ, sub⟩ := kc.exists_thickening_subset_open
    (isOpen_interior.prod isOpen_interior)
    (prod_mono (singleton_subset_iff.mpr h.plant.center) inside)
  refine ⟨fun _ => thickening (δ / 2) K, go _ ?_, ?_⟩
  · have small : ∀ᶠ n in atTop, size n (-(route b.k)) ≤ δ / 2 :=
      (size_small (b.k.lo_pos _)).eventually (ge_mem_nhds (half_pos hδ))
    filter_upwards [small] with n hn
    exact (thickening_thickening_subset ..).trans
      ((thickening_mono ((add_le_add_left hn _).trans_eq (add_halves δ)) _).trans
        (sub.trans (prod_mono interior_subset interior_subset)))
  · have small : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < δ / 4 :=
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by positivity))
    filter_upwards [small, self_mem_nhdsWithin] with r hr (hrp : 0 < r)
    intro n p hp z hz x hx
    refine self_subset_thickening (size_pos n _) _ (mem_thickening_iff.mpr ?_)
    refine ⟨(b.ref, z), ⟨rfl, hz⟩, ?_⟩
    have pair : dist (p, z) (b.ref, z) ≤ r := by
      rw [Prod.dist_eq, dist_self]
      exact max_le hp hrp.le
    exact ((dist_triangle x (p, z) _).trans (add_le_add (mem_closedBall.mp hx) pair)).trans_lt
      (by linarith only [hr])

/-! ## Finishing the estimates -/

section

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {s : Set X} {f : ℕ → X → Y} {w : ℕ → ℝ}

private lemma extract (hf : Uniform s f w) (hw : ∀ n, 0 < w n) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ c > 0, ∀ᶠ n in atTop, ∀ x ∈ s, ABound r (f n) x (c * w n) := by
  obtain ⟨d, hd, c, hc, est⟩ := hf.bound
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hd)] with r (hr : r ≤ d)
  refine ⟨c, hc, ?_⟩
  filter_upwards [eventually_wide.mp est] with n hn
  intro x hx
  have hh := hn x hx
  change ABound (d * 1) (f n) x (c * |w n|) at hh
  rw [mul_one, abs_of_pos (hw n)] at hh
  exact hh.shrink hr

private lemma extract_gap (hf : Uniform s f w) (hw : ∀ n, 0 < w n) {g : ℕ → ℝ}
    (gap : ∀ c : ℝ, 0 < c → ∀ᶠ n in atTop, c * w n ≤ g n) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop, ∀ x ∈ s, ABound r (f n) x (g n) := by
  filter_upwards [extract hf hw] with r ⟨c, hc, hr⟩
  filter_upwards [hr, gap c hc] with n hn le
  exact fun x hx => (hn x hx).mono le

end

private lemma bias (h : b.Valid) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop, ∀ x ∈ b.P.patch,
      ABound r (b.P.bias (b.i n)) x (size n (compact b.k)) := by
  have hb := h.plant.bias
  unfold Stage.BiasBound at hb
  refine extract_gap (pull b hb Subset.rfl)
    (fun n => inv_pos.mpr (pow_pos (b.tau_pos n) _)) ?_
  intro c hc
  have gap := h.budget.path.trans (h.budget.short.trans h.budget.compact_loss)
  filter_upwards [size_gap gap c] with n hn
  have le := inv_anti₀ (size_pos n _) (h.size_le_pow n b.C)
  rw [size_neg, inv_inv] at le
  exact (mul_le_mul_of_nonneg_left le hc.le).trans hn.le

private lemma accurate (h : b.Valid) (f : Bool) (t : E.score.Tag) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop, ∀ y ∈ b.P.patch ×ˢ region f t,
      ABound r (fun z =>
        CE.readout (b.gauge n) (orient f (b.trip t n).go) z -
        CE.readout (b.gauge n) (orient f (b.model t n)) z) y
        (size n (-b.k.thru)) := by
  refine extract_gap (sides h t f).accurate (fun n => pow_pos (b.tau_pos n) _) ?_
  intro c hc
  filter_upwards [size_gap (neg_lt_neg h.precision) (c * b.P.M ^ b.N)] with n hn
  rw [mul_assoc] at hn
  exact (mul_le_mul_of_nonneg_left (h.pow_le_size n _) hc.le).trans hn.le

private lemma params (h : b.Valid) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), closedBall b.ref r ⊆ b.P.patch := by
  obtain ⟨δ, hδ, k⟩ := nhds_basis_closedBall.mem_iff.mp
    (mem_interior_iff_mem_nhds.mp h.plant.center)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hδ)] with r hr
  exact (closedBall_subset_closedBall hr).trans k

private lemma scale (h : b.Valid) (T axis th) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ C > 0, ∀ᶠ n in atTop, (b.lab T axis th r).ScaleBounds b.k C n := by
  have pos n := pow_pos (b.tau_pos n) 2
  filter_upwards [extract (pull b (scale_a h) Subset.rfl) pos,
    extract (pull b (scale_rev h) Subset.rfl) (fun n => inv_pos.mpr (pos n)),
    params h] with r ⟨c, hc, sc⟩ ⟨g, _, sg⟩ hr
  let C := max (max c g) b.P.M
  have le : c ≤ C := le_max_of_le_left (le_max_left ..)
  have le' : g ≤ C := le_max_of_le_left (le_max_right ..)
  refine ⟨C, hc.trans_le le, ?_⟩
  filter_upwards [sc, sg] with n sc sg
  refine ⟨⟨(h.depth.scale n).1,
    (h.depth.scale n).2.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (size_pos _ _).le)⟩,
    fun _ hp => h.plant.scale.positive _ _ (hr hp),
    fun _ hp => (sc _ (hr hp)).mono (mul_le_mul_of_nonneg_right le (pos n).le), ?_⟩
  intro p hp
  rw [div_eq_mul_inv]
  exact (sg _ (hr hp)).mono (mul_le_mul_of_nonneg_right le' (inv_nonneg.mpr (pos n).le))

public lemma Valid.throughs (h : b.Valid) : b.Throughs := by
  choose u route reach using routed h
  have ready t := h.short (fun _ => rfl) (fun _ => rfl) (route t)
  let th t := buffered (shortRead b.k) (fun n => (b.trip t n).go) (u t)
  intro T axis
  refine ⟨th, ?_⟩
  filter_upwards [scale h T axis th, params h, bias h,
    eventually_all.mpr (fun t => eventually_all.mpr (reach t)),
    eventually_all.mpr (fun f => eventually_all.mpr (accurate h f))]
    with r ⟨c, hc, sc⟩ hr bi reach acc
  refine ⟨⟨c, hc, ?_⟩, h.uniform h.fast.S hr, h.uniform h.fast.bias hr,
    fun t => (ready t).1.predict, fun t => (ready t).2⟩
  filter_upwards [sc, bi, eventually_all.mpr (fun f => eventually_all.mpr (acc f)),
    eventually_all.mpr (fun t => (ready t).1.bounds h.budget.compact_loss.le)]
    with n sn bn an tn
  exact ⟨sn, fun _ hp => bn _ (hr hp), tn, fun f t => reach t f n,
    fun f t _ hp _ hz => an f t _ ⟨hr hp, hz⟩⟩

end Batch
end OAI.MathematicalPhysics.NewtonianGravity.Three.Lab
