module

public import OAI.NumberTheory.BSD.RADCOM.C08.Core.AtlasAPI
import OAI.NumberTheory.BSD.RADCOM.C08.Core.ChargeDist
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Early
import OAI.NumberTheory.BSD.RADCOM.ST.ZFacts
import OAI.NumberTheory.BSD.RADCOM.ST.Germ

/-!
# Canonical core families

Their lengths are constant by the matching property. Closure under
lattice operations uses fixed and cheap exactness. Then translation
is isometric. Early intersections tend to the minimum.
-/

set_option maxHeartbeats 60000
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Rotor
open Sheet OAI.NumberTheory.HeckeWeil.AR Filter Topology Atlas

variable {W : Coh} {G : QGroup} {R : Rotor W G}
variable {A : W.C.Ob} {x y : Z G → W.G.Cut}

def high (x : Z G → W.G.Cut) (z : Z G) : ℝ → W.G.Cut :=
  fun _ => x z

def low (x : Z G → W.G.Cut) (g : R.rotation.Germ) (z : Z G) : ℝ → W.G.Cut :=
  fun n => x (z * g.z⁻¹ * Z.tau (-n))

def mismatch (R : Rotor W G) (A : W.C.Ob) (x : Z G → W.G.Cut)
    (g : R.rotation.Germ) (z : Z G) (b : ℝ) : ℝ :=
  R.miss g b A (high x z) (low x g z)

/-- Small relative to duration as duration/frequency tends to zero. -/
def Tiny (f : R.rotation.Germ → Z G → ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ g z b, 0 < b → b ≤ δ * z.R → f g z b ≤ ε * b

variable {f f' : R.rotation.Germ → Z G → ℝ → ℝ}

lemma Tiny.mono (h : Tiny f) (he : ∀ g z b, 0 < b → f' g z b ≤ f g z b) : Tiny f' := by
  intro ε hε
  obtain ⟨δ, hd, h⟩ := h ε hε
  exact ⟨δ, hd, fun g z b hb hbd => (he g z b hb).trans (h g z b hb hbd)⟩

lemma Tiny.add (h : Tiny f) (h' : Tiny f') : Tiny (fun g z b => f g z b + f' g z b) := by
  intro ε hε
  obtain ⟨δ, hd, h⟩ := h _ (half_pos hε)
  obtain ⟨δ', hd', h'⟩ := h' _ (half_pos hε)
  refine ⟨min δ δ', lt_min hd hd', fun g z b hb hbd => ?_⟩
  rw [min_mul_of_nonneg _ _ z.R_pos.le, le_min_iff] at hbd
  exact (add_le_add (h g z b hb hbd.1) (h' g z b hb hbd.2)).trans_eq (by ring)

lemma Tiny.scale (h : Tiny f) {c : ℝ} (hc : 0 ≤ c) :
    Tiny (fun g z b => c * f g z b) := by
  intro ε hε
  rcases hc.eq_or_lt with e|e
  · exact ⟨1, zero_lt_one, fun g z b hb _ => by beta_reduce; rw [← e, zero_mul]; exact (mul_pos hε hb).le⟩
  obtain ⟨δ, hd, h⟩ := h _ (div_pos hε e)
  exact ⟨δ, hd, fun g z b hb hbd => (mul_le_mul_of_nonneg_left (h g z b hb hbd) hc).trans_eq
    (by rw [← mul_assoc, mul_div_cancel₀ _ e.ne'])⟩

lemma Tiny.approx
    (h : ∀ ε : ℝ, 0 < ε → ∃ f', Tiny f' ∧ ∀ g z b, 0 < b → f g z b ≤ f' g z b + ε * b) :
    Tiny f := by
  intro ε hε
  obtain ⟨f', hf', h⟩ := h _ (half_pos hε)
  obtain ⟨δ, hd, hf'⟩ := hf' _ (half_pos hε)
  exact ⟨δ, hd, fun g z b hb hbd => by linarith only [h g z b hb, hf' g z b hb hbd]⟩

lemma high_seq (hx : ∀ z, W.Visible A (x z)) (z) :
    W.VisibleSeq A (high x z) := (hx z).seq

lemma low_seq (hx : ∀ z, W.Visible A (x z)) (g : R.rotation.Germ) (z) :
    W.VisibleSeq A (low x g z) := fun _ => hx _

lemma mismatch_eq [R.Atlas] (hx : ∀ z, W.Visible A (x z)) (g : R.rotation.Germ) (z)
    {b : ℝ} (hb : 0 < b) :
    R.mismatch A x g z b = dist (pin g b A (high x z)) (pin g b A (low x g z)) :=
  (dist_pin g hb (high_seq hx z) (low_seq hx g z)).symm

namespace Family

variable (hx : R.Family A x)
include hx

lemma tiny : Tiny (R.mismatch A x) := hx.matching

lemma seq (g : R.rotation.Germ) (z) : W.VisibleSeq A (low x g z) :=
  low_seq hx.visible g z

lemma cheap_seq (g : R.rotation.Germ) (z) : W.Cheap A atTop (low x g z) :=
  hx.cheap _

lemma shift (u : Z G) : R.Family A (fun z => x (u * z)) := by
  refine ⟨hx.neutral, fun _ => hx.visible _, hx.continuous.comp (continuous_const.mul continuous_id),
    fun y => ?_, ?_⟩
  · simpa only [mul_assoc] using hx.cheap (u * y)
  intro ε hε
  obtain ⟨δ, hd, h⟩ := hx.matching ε hε
  refine ⟨δ * u.R, mul_pos hd u.R_pos, fun g z b hb hbd => ?_⟩
  simpa only [mul_assoc] using h g (u * z) b hb (by rwa [Z.R_mul, ← mul_assoc])

variable [R.Atlas]

omit hx in
lemma of_clear {X} (h : W.Clear A X) : R.Family A (fun _ => X) := by
  refine ⟨h.neutral, fun _ => h.reg.visible, continuous_const, fun _ => h.cheap atTop, ?_⟩
  intro ε hε
  refine ⟨1, zero_lt_one, fun g z b hb _ => ?_⟩
  rw [← dist_pin g hb h.reg.visible.seq h.reg.visible.seq, dist_self]
  exact (mul_pos hε hb).le

variable [R.Audit]

omit [R.Atlas] in
lemma low_exact (hy : R.Family A y) (g : R.rotation.Germ) (z) {b : ℝ} (hb : 0 < b) :
    R.disc g b A (low x g z) (low y g z) = 0 :=
  disc_cheap g hb (hx.seq g z) (hy.seq g z) hx.neutral (hx.cheap_seq g z) (hy.cheap_seq g z)

lemma inf (hy : R.Family A y) : R.Family A (x ⊓ y) := by
  have v (z) : W.Visible A ((x ⊓ y) z) := (hx.visible z).inf (hy.visible z)
  refine ⟨hx.neutral, v, hx.continuous.inf hy.continuous,
    fun z => (hx.cheap z).inf (hy.cheap z) hx.neutral,
    (hx.tiny.add hy.tiny).mono (f' := R.mismatch A (x ⊓ y)) ?_⟩
  intro g z b hb
  rw [mismatch_eq v g z hb, mismatch_eq hx.visible g z hb, mismatch_eq hy.visible g z hb,
    show high (x ⊓ y) z = fun _ => x z ⊓ y z from rfl,
    show low (x ⊓ y) g z = low x g z ⊓ low y g z from rfl,
    pin_const_inf g hb (hx.visible z) (hy.visible z),
    pin_inf g hb (hx.seq g z) (hy.seq g z) (hx.low_exact hy g z hb)]
  exact dist_inf_le ..

lemma sup (hy : R.Family A y) : R.Family A (x ⊔ y) := by
  have v (z) : W.Visible A ((x ⊔ y) z) := (hx.visible z).sup (hy.visible z)
  refine ⟨hx.neutral, v, hx.continuous.sup hy.continuous,
    fun z => (hx.cheap z).sup (hy.cheap z) hx.neutral,
    (hx.tiny.add hy.tiny).mono (f' := R.mismatch A (x ⊔ y)) ?_⟩
  intro g z b hb
  rw [mismatch_eq v g z hb, mismatch_eq hx.visible g z hb, mismatch_eq hy.visible g z hb,
    show high (x ⊔ y) z = fun _ => x z ⊔ y z from rfl,
    show low (x ⊔ y) g z = low x g z ⊔ low y g z from rfl,
    pin_const_sup g hb (hx.visible z) (hy.visible z),
    pin_sup g hb (hx.seq g z) (hy.seq g z) (hx.low_exact hy g z hb)]
  exact dist_sup_le ..

omit [R.Audit] in
lemma compare (g : R.rotation.Germ) (z : Z G) {t : ℝ}
    (h : ∀ b : ℝ, 0 < b → b * t ≤ dist (pin g b A (fun _ => x z)) (pin g b A (low x g z))) :
    t ≤ 0 := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hd, hm⟩ := hx.tiny ε hε
  have hb := mul_pos hd z.R_pos
  specialize hm g z _ hb le_rfl
  rw [mismatch_eq hx.visible g z hb, mul_comm ε] at hm
  rw [zero_add]
  exact le_of_mul_le_mul_left ((h _ hb).trans hm) hb

omit [R.Audit] in
lemma len_eq_ulow (g : R.rotation.Germ) (z : Z G) :
    len (x z) = ulen g.U (low x g z) := by
  rw [← sub_eq_zero, ← abs_nonpos_iff]
  apply hx.compare g z
  intro b hb
  nth_rw 1 [← abs_of_pos hb]
  rw [← abs_mul, mul_sub,
    ← len_pin_const g hb (hx.visible z), ← len_pin g hb (hx.seq g z), dist_eq_d1]
  exact abs_sub_le_d1 ..

variable [R.Law]

omit [R.Audit] in
lemma length (z : Z G) : len (x z) = len (x 1) := by
  have h (z) : len (x z) = ulen (Ultrafilter.of atTop) (fun n => x (Z.tau (-n))) := by
    obtain ⟨g, hu, hz⟩ := (Law.haar (R:=R)).exists_germ (Ultrafilter.of_le atTop) z
    rw [hx.len_eq_ulow g z, hu]
    congr 1
    funext n
    simp [low, hz]
  exact (h z).trans (h 1).symm

lemma dist_eq (hy : R.Family A y) (z : Z G) :
    dist (x z) (y z) = dist (x 1) (y 1) := by
  rw [Cut.dist_eq, d1_eq_sub, Cut.dist_eq, d1_eq_sub]
  exact congrArg₂ (· - ·) ((hx.sup hy).length z) ((hx.inf hy).length z)

lemma dist_mul (u v z : Z G) :
    dist (x (u * z)) (x (v * z)) = dist (x u) (x v) := by
  simpa using (hx.shift u).dist_eq (hx.shift v) z

private lemma early_of_rays (f : W.G.Cut → ℝ) (r : ℝ)
    (hf : ∀ X Y, dist (f X) (f Y) ≤ dist X Y)
    (ht : ∀ u : Z G, Tendsto (fun n => f (x (u * Z.tau (-n)))) atTop (𝓝 r)) :
    Tendsto (fun z => f (x z)) Z.early (𝓝 r) := by
  rw [tendsto_iff_ultrafilter]
  intro v hv
  let u : Z G := ⟨0, (v.map Z.g).lim⟩
  have th : Tendsto (fun z => -z.t) v.toFilter atTop :=
    tendsto_neg_atBot_atTop.comp (Z.tendsto_t_early.mono_left hv)
  apply ((ht u).comp th).congr_dist
  have tl : Tendsto (fun z => Z.mk 0 z.g) v.toFilter (𝓝 u) :=
    ((Z.continuous_mk continuous_const continuous_id).tendsto _).comp
      (show Tendsto Z.g v.toFilter _ from (v.map Z.g).le_nhds_lim)
  have td := tendsto_iff_dist_tendsto_zero.mp ((hx.continuous.tendsto _).comp tl)
  refine squeeze_zero (fun _ => dist_nonneg) (fun z => ?_) td
  simp only [Function.comp_apply, neg_neg]
  apply (hf ..).trans
  rw [dist_comm, ← hx.dist_mul (Z.mk 0 z.g) u (Z.tau z.t),
    show Z.mk 0 z.g * Z.tau z.t = z by ext <;> simp]

lemma cheap_early : W.Cheap A Z.early x :=
  hx.early_of_rays _ _ (fun _ _ => by
    simpa using hx.neutral.chargeDist_lipschitz.dist_le_mul _ _) hx.cheap

omit [R.Law] in
lemma ulen_inf_le (g : R.rotation.Germ) (z) {Y} (hY : W.Visible A Y) :
    ulen g.U (low x g z ⊓ fun _ => Y) ≤ len (x z ⊓ Y) := by
  rw [← sub_nonpos]
  apply hx.compare g z
  intro b hb
  rw [mul_sub, ← len_pin g hb ((hx.seq g z).inf hY.seq),
    ← len_pin_const g hb ((hx.visible z).inf hY), pin_const_inf g hb (hx.visible z) hY,
    dist_comm, dist_eq_d1]
  apply (sub_le_sub (len_mono (pin_inf_le g hb (hx.seq g z) hY.seq)) le_rfl).trans
  exact (le_abs_self _).trans ((abs_sub_le_d1 ..).trans (d1_inf_right_le ..))

lemma early {Y} (hY : W.Visible A Y) :
    Tendsto (fun z => len (x z ⊓ Y)) Z.early (𝓝 (⨅ z, len (x z ⊓ Y))) := by
  refine hx.early_of_rays (fun X => len (X ⊓ Y)) _ (fun U V => ?_) (fun u => ?_)
  · rw [Real.dist_eq, Cut.dist_eq]
    exact (abs_sub_le_d1 ..).trans (d1_inf_right_le ..)
  rw [tendsto_iff_ultrafilter]
  intro v hv
  let w n := x (u * Z.tau (-n))
  have hw : W.VisibleSeq A w := fun _ => hx.visible _
  have ht := (hw.inf hY.seq).tendsto_ulen v
  have e : ulen v (w ⊓ fun _ => Y) = ⨅ z, len (x z ⊓ Y) := by
    apply le_antisymm
    · apply le_ciInf
      intro z
      obtain ⟨g, hu, hz⟩ := (Law.haar (R:=R)).exists_germ hv (u⁻¹ * z)
      have hw' : low x g z = w := by funext n; simp [low, hz, w]
      rw [← hu, ← hw']
      exact hx.ulen_inf_le g z hY
    · refine ge_of_tendsto' ht fun n => ciInf_le ?_ (u * Z.tau (-n))
      exact ⟨0, by rintro _ ⟨_,rfl⟩; exact Cut.len_nonneg _⟩
  rw [← e]
  exact ht

end Family

variable [R.Atlas]

lemma mismatch_le (vx : ∀ z, W.Visible A (x z)) (vy : ∀ z, W.Visible A (y z))
    {d : ℝ} (h : ∀ z, dist (x z) (y z) ≤ d) (g : R.rotation.Germ) (z) {b : ℝ} (hb : 0 < b) :
    R.mismatch A x g z b ≤ R.mismatch A y g z b + 2 * d * b := by
  rw [mismatch_eq vx g z hb, mismatch_eq vy g z hb]
  have h1 := dist_pin_le_of_bound g hb (high_seq vx z) (high_seq vy z)
    (.of_forall fun _ => h z)
  have h2 := dist_pin_le_of_bound g hb (low_seq vx g z) (low_seq vy g z)
    (.of_forall fun _ => h _)
  rw [dist_comm] at h2
  linarith only [h1, h2, dist_triangle4 (pin g b A (high x z)) (pin g b A (high y z))
    (pin g b A (low y g z)) (pin g b A (low x g z))]

lemma family_limit {s : ℕ → Z G → W.G.Cut} (hs : ∀ i, R.Family A (s i))
    (h : TendstoUniformly s x atTop) : R.Family A x := by
  have a := (hs 0).neutral
  have vx (z) : W.Visible A (x z) :=
    (W.isClosed_visible A).mem_of_tendsto (h.tendsto_at z)
      (.of_forall fun i => (hs i).visible z)
  have ap {ε : ℝ} (hε : 0 < ε) :=
    (Metric.tendstoUniformly_iff.mp h _ (half_pos hε)).exists
  refine ⟨a, vx, h.continuous (Eventually.of_forall fun i => (hs i).continuous).frequently,
    fun z => ?_, Tiny.approx (f := R.mismatch A x) ?_⟩
  · apply tendsto_order.2
    refine ⟨fun _ h0 => .of_forall fun _ => h0.trans_le (a.chargeDist_nonneg _), fun ε hε => ?_⟩
    obtain ⟨i, hi⟩ := ap hε
    filter_upwards [((hs i).cheap z).tendsto.eventually (gt_mem_nhds (half_pos hε))] with n hn
    exact (a.chargeDist_triangle _ _).trans_lt
      ((add_lt_add (hi _) hn).trans_eq (add_halves ε))
  · intro ε hε
    obtain ⟨i, hi⟩ := ap hε
    refine ⟨_, (hs i).tiny, fun g z b hb => ?_⟩
    exact (mismatch_le vx (hs i).visible (fun z => (hi z).le) g z hb).trans_eq
      (by rw [mul_div_cancel₀ ε (by norm_num : (2 : ℝ) ≠ 0)])

lemma closed_core [W.Metric] [R.Audit] [R.Law] (A) : IsClosed {X | R.action.Core A X} := by
  apply IsSeqClosed.isClosed
  intro U X hU ht
  choose s hs es using fun i => (show R.action.Core A (U i) from hU i).hasOrbit
  change ∀ i, R.Family A (s i) at hs
  have de i j z : dist (s i z) (s j z) = dist (U i) (U j) :=
    ((hs i).dist_eq (hs j) z).trans (by rw [es, es])
  have h (z) : ∃ Y, Tendsto (fun i => s i z) atTop (𝓝 Y) := by
    have hc : CauchySeq (fun i => s i z) := by
      simpa only [Metric.cauchySeq_iff, de] using ht.cauchySeq
    obtain ⟨Y, -, h⟩ := Cut.isComplete_Iic (W.η.ob A).full _ hc
      (le_principal_iff.mpr (show ∀ᶠ i in atTop, s i z ≤ (W.η.ob A).full from
        .of_forall fun i => ((hs i).visible z).le))
    exact ⟨Y, h⟩
  choose y hy using h
  refine ⟨y, family_limit hs ?_, tendsto_nhds_unique ((hy 1).congr es) ht⟩
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp ht ε hε] with i hi z
  have e : dist (s i z) (y z) = dist (U i) X :=
    tendsto_nhds_unique ((tendsto_const_nhds.dist (hy z)).congr (fun j => de i j z))
      (tendsto_const_nhds.dist ht)
  rwa [dist_comm, e]

end OAI.NumberTheory.BSD.RADCOM.Rotor
