module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Seeley.ManSeeley
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.VarSymLocal

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import Mathlib.Analysis.Calculus.TangentCone.Prod
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormComp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps

/-!
# Annular data compactness and short-time evolution
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Local

set_option autoImplicit false
noncomputable section

open SmoothBranching SmoothBranching.Extensions

open _root_.Filter _root_.Set SmoothBranching.PDE
open scoped Topology _root_.ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-!
## Annulus: Through-the-boundary precompactness of data on annuli

Uniform derivative bounds on varying annuli plus smoothness through
(possibly shrinking) neighborhoods. We extend the data with uniform
derivative bounds, preserving germs on each annulus. Then Ascoli applies
through the boundary.

Extension trick avoiding charts and partitions: for affine radial
coordinate `u` in [-1,1], lift evaluation onto the graph
`s = 1-u²`, and use Seeley half-space extension in `s` on data
sampled at `u / (u²+s)`.
-/

namespace Annulus

variable {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {k : ℕ} {B C : ℝ}

/-! ### Bounded jets -/

structure Good (k : ℕ) (B : ℝ) (f : E → F) (x : E) : Prop where
  cd : ContDiffAt ℝ ∞ f x
  bound : jnorm k f x ≤ B

variable {f : E → F} {x : E}

lemma fin : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

lemma Good.cdk (h : Good k B f x) : ContDiffAt ℝ k f x := h.cd.of_le fin

lemma Good.andThen (h : Good k B f x) {g : F → G} (h' : Good k C g (f x)) :
    Good k (jetFactor k B * C) (g ∘ f) x :=
  ⟨h'.cd.comp x h.cd, (jnorm_comp_bound h'.cdk h.cdk h.bound).trans
    (mul_le_mul_of_nonneg_left h'.bound (jetFactor_pos ..).le)⟩

lemma good_compact {K} (h : IsCompact K)
    (cd : ∀ x ∈ K, ContDiffAt ℝ ∞ f x) (k : ℕ) :
    ∃ C, ∀ x ∈ K, Good k C f x := by
  obtain ⟨C, -, b⟩ := jnorm_bound (k := k) h (fun x hx => (cd x hx).of_le fin)
  exact ⟨C, fun x hx => ⟨cd x hx, b x hx⟩⟩

lemma Good.add_left (a : E) (h : Good k B f (a + x)) :
    Good k B (fun y => f (a + y)) x :=
  ⟨h.cd.comp x (contDiffAt_const.add contDiffAt_id),
    (jnorm_comp_add_left ..).le.trans h.bound⟩

lemma Good.restrict (L : G →L[ℝ] E) (hl : ∀ z, ‖L z‖ ≤ ‖z‖)
    {z} (h : Good k B f (L z)) :
    Good k B (f ∘ L) z := by
  have b : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one (by simpa using hl)
  refine ⟨h.cd.comp _ L.contDiff.contDiffAt, (jnorm_comp_clm L h.cdk).trans ?_⟩
  simpa [max_eq_left b] using h.bound

lemma Good.fix {f : G × E → F} {a} (h : Good k B f (a, x)) :
    Good k B (fun y => f (a, y)) x := by
  simpa [Function.comp_def] using Good.restrict (z := x) (ContinuousLinearMap.inr ℝ G E)
    (by simp [Prod.norm_def]) (Good.add_left (a, 0) (f := f) (B := B) (k := k) (by simpa using h))

lemma Good.slice {f : V 4 → E} {t x} (h : Good k B f (tx t x)) :
    Good k B (fun y => f (tx t y)) x :=
  (Good.restrict (txCLE 3).toContinuousLinearMap (fun _ => (norm_tx ..).le)
    (z := (t, x)) h).fix

lemma seeley [Seeley.Theory] {f : E × ℝ → F} {s : ℝ} (hB : 0 ≤ B)
    (h : ∀ t ∈ Seeley.touch s, Good k B f (x, t)) :
    Good k (Seeley.cost k * B) (Seeley.extend f) (x, s) := by
  refine ⟨Seeley.contDiffAt_extend le_rfl (fun t ht => (h t ht).cd.contDiffWithinAt),
    Seeley.jnorm_extend_le (fun t ht => (h t ht).cdk.contDiffWithinAt) hB ?_⟩
  intro t ht
  rw [jnormWithin_eq_jnorm (x := (x, t)) (uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0))
    ⟨trivial, Seeley.nonneg_of_mem ht⟩ (h t ht).cdk]
  exact (h t ht).bound

/-! ### Geometry -/

abbrev R := ℝ × ℝ

def valid : Set R := {p | 0 < p.1 ∧ p.1 < p.2}
def shell (p : R) : Set (V 3) := rad ⁻¹' Icc p.1 p.2

lemma open_valid : IsOpen valid :=
  (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_snd)

variable {p : R} {x : V 3}

lemma upper (p : R) {U} (hU : U ∈ 𝓝ˢ (shell p)) : ∀ᶠ q in 𝓝 p, shell q ⊆ U := by
  let W : Set (R × V 3) := {y | y.2 ∈ shell y.1}
  have hw : IsClosed W :=
    (isClosed_le continuous_fst.fst (continuous_rad.comp continuous_snd)).inter
      (isClosed_le (continuous_rad.comp continuous_snd) continuous_fst.snd)
  let L : Set (V 3) := {x | rad x ≤ p.2+1}
  have hl : IsCompact L := isCompact_rad_le _
  have h : ∀ᶠ q in 𝓝 p, ∀ x ∈ L, x ∈ shell q → x ∈ U := by
    refine hl.eventually_all fun x _ => ?_
    by_cases hx : x ∈ shell p
    · filter_upwards [tendsto_snd.eventually (mem_nhdsSet_iff_forall.mp hU x hx)]
        with z hz _ using hz
    · rw [← nhds_prod_eq]
      filter_upwards [hw.isOpen_compl.mem_nhds hx] with z hz h using (hz h).elim
  filter_upwards [h, continuous_snd.continuousAt.eventually_le_const (lt_add_one p.2)] with q h b
  exact fun x hx => h x (hx.2.trans b) hx

lemma widen (p : R) {U} (hU : U ∈ 𝓝ˢ (shell p))
    {K} (hK : K ∈ 𝓝 p) :
    ∃ q ∈ K, shell q ∈ 𝓝ˢ (shell p) ∧ shell q ⊆ U := by
  let f (e : ℝ) : R := (p.1-e, p.2+e)
  have hf : Tendsto f (𝓝[>] 0) (𝓝 p) := by
    have c : Continuous f :=
      (continuous_const.sub continuous_id).prodMk (continuous_const.add continuous_id)
    simpa [f] using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨e, he, h, h'⟩ := ((eventually_mem_nhdsWithin).and
    (hf.eventually ((eventually_mem_set.mpr hK).and (upper p hU)))).exists
  refine ⟨f e, h, mem_nhdsSet_iff_forall.mpr fun x hx => ?_, h'⟩
  exact continuous_rad.continuousAt.preimage_mem_nhds
    (Icc_mem_nhds ((sub_lt_self _ he).trans_le hx.1)
      (hx.2.trans_lt (lt_add_of_pos_right _ he)))

/-! ### Lift radial interval to a parabola -/

abbrev X := R × V 3
abbrev Y := X × ℝ

def m (p : R) := (p.1 + p.2)/2
def w (p : R) := (p.2 - p.1)/2

lemma pos (hp : p ∈ valid) : 0 < w p :=
  half_pos (sub_pos.mpr hp.2)

def coord (z : X) := (rad z.2 - m z.1)/w z.1
def lift (z : X) : Y := (z, 1 - coord z ^ 2)

def den (y : Y) := coord y.1 ^ 2 + y.2
def sample (y : Y) := (m y.1.1 + w y.1.1 * (coord y.1 / den y)) • dir y.1.2

variable {z : X} {y : Y}

lemma m_cd : ContDiff ℝ ∞ m := (contDiff_fst.add contDiff_snd).div_const _
lemma w_cd : ContDiff ℝ ∞ w := (contDiff_snd.sub contDiff_fst).div_const _

lemma coord_cd (hp : z.1 ∈ valid) (hne : z.2 ≠ 0) : ContDiffAt ℝ ∞ coord z :=
  (((contDiffAt_rad hne).comp z contDiffAt_snd).sub
    (m_cd.comp contDiff_fst).contDiffAt).div
      (w_cd.comp contDiff_fst).contDiffAt (pos hp).ne'

lemma lift_cd (hp : z.1 ∈ valid) (hne : z.2 ≠ 0) : ContDiffAt ℝ ∞ lift z :=
  contDiffAt_id.prodMk (contDiffAt_const.sub ((coord_cd hp hne).pow 2))

lemma den_cd (hp : y.1.1 ∈ valid) (hne : y.1.2 ≠ 0) : ContDiffAt ℝ ∞ den y :=
  (((coord_cd hp hne).comp y contDiffAt_fst).pow 2).add contDiffAt_snd

lemma sample_cd (hp : y.1.1 ∈ valid) (hne : y.1.2 ≠ 0) (hd : 0 < den y) :
    ContDiffAt ℝ ∞ sample y :=
  ((m_cd.comp contDiff_fst.fst).contDiffAt.add
    ((w_cd.comp contDiff_fst.fst).contDiffAt.mul
      (((coord_cd hp hne).comp y contDiffAt_fst).div (den_cd hp hne) hd.ne'))).smul
    ((contDiffAt_dir hne).comp y contDiffAt_fst.snd)

lemma height (hp : p ∈ valid) (hx : x ∈ shell p) : 0 ≤ (lift (p, x)).2 := by
  have b : |coord (p, x)| ≤ 1 := by
    rw [coord, abs_div, abs_of_pos (pos hp), div_le_one (pos hp), abs_le]
    dsimp [m, w]
    exact ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
  exact sub_nonneg.mpr (by simpa using pow_le_pow_left₀ (abs_nonneg _) b 2)

lemma proj (hp : z.1 ∈ valid) : sample (lift z) = z.2 := by
  simp [sample, den, lift, coord, mul_div_cancel₀ _ (pos hp).ne']

lemma touch {t} (ht : t ∈ Seeley.touch (lift z).2) : t ∈ Icc 0 1 ∧ 1 ≤ den (z, t) := by
  have h := Seeley.nonneg_of_mem ht
  rcases le_or_gt 0 (lift z).2 with g|g
  · rw [Seeley.touch_nonneg g, mem_singleton_iff] at ht
    subst t
    exact ⟨⟨h, sub_le_self _ (sq_nonneg _)⟩, by simp [den, lift]⟩
  · refine ⟨⟨h, (Seeley.touch_bounds g ht).2.1.trans (by norm_num)⟩, ?_⟩
    exact ((sub_neg.mp g).le).trans (le_add_of_nonneg_right h)

lemma affine (hp : p ∈ valid) {a : ℝ} (ha : |a| ≤ 1) :
    m p + w p * a ∈ Icc p.1 p.2 := by
  obtain ⟨h, g⟩ := abs_le.mp ha
  constructor
  · exact (show p.1 ≤ m p + w p * (-1) from by unfold m w; linarith).trans
      (by gcongr; exact (pos hp).le)
  · exact le_trans (show _ ≤ m p + w p * 1 by gcongr; exact (pos hp).le)
      (by unfold m w; linarith)

lemma inside (hp : z.1 ∈ valid) (hne : z.2 ≠ 0) {t}
    (ht : t ∈ Seeley.touch (lift z).2) :
    sample (z, t) ∈ shell z.1 := by
  obtain ⟨⟨h, _⟩, hd⟩ := touch ht
  have b : |coord z / den (z, t)| ≤ 1 := by
    have dp := zero_lt_one.trans_le hd
    rw [abs_div, abs_of_pos dp, div_le_one dp, abs_le]
    dsimp [den] at hd ⊢
    exact ⟨by linarith only [h, hd, sq_nonneg (coord z + 1)],
      by linarith only [h, hd, sq_nonneg (coord z - 1)]⟩
  have g := affine hp b
  rw [shell, mem_preimage, sample, rad_smul, rad_dir hne, mul_one,
    abs_of_pos (hp.1.trans_le g.1)]
  exact g

/-! ### Extension -/

variable {f : V 3 → E}

def extend (p : R) (f : V 3 → E) (x : V 3) :=
  Seeley.extend (f ∘ sample) (lift (p, x))

lemma eq (hp : p ∈ valid) (hx : x ∈ shell p) : extend p f x = f x := by
  rw [extend, Seeley.extend_nonneg (height hp hx), Function.comp_apply, proj hp]

variable [Seeley.Theory]

lemma estimate {L : Set X} (hL : IsCompact L)
    (h : ∀ z ∈ L, z.1 ∈ valid ∧ z.2 ≠ 0) (k : ℕ) (hB : 0 ≤ B) :
    ∃ C, ∀ p x, (p, x) ∈ L → ∀ f : V 3 → E,
      (∀ y ∈ shell p, Good k B f y) → Good k C (extend p f) x := by
  obtain ⟨C, c⟩ := good_compact hL (fun z hz => lift_cd (h z hz).1 (h z hz).2) k
  have hM : IsCompact ((L ×ˢ Icc (0:ℝ) 1) ∩ {y | 1 ≤ den y}) :=
    (hL.prod isCompact_Icc).of_isClosed_subset
      (ContinuousOn.preimage_isClosed_of_isClosed
        (fun y hy => (den_cd (h _ hy.1).1 (h _ hy.1).2).continuousAt.continuousWithinAt)
        (hL.prod isCompact_Icc).isClosed isClosed_Ici)
      inter_subset_left
  obtain ⟨D, d⟩ := good_compact hM (fun y hy =>
    sample_cd (h _ hy.1.1).1 (h _ hy.1.1).2 (zero_lt_one.trans_le hy.2)) k
  refine ⟨_, fun p x hx f hf =>
    ((c _ hx).andThen (seeley (f := f ∘ sample)
      (mul_nonneg (jetFactor_pos k D).le hB) ?_)).fix⟩
  intro t ht
  obtain ⟨b, hd⟩ := touch ht
  exact (d _ ⟨⟨hx, b⟩, hd⟩).andThen (hf _ (inside (h _ hx).1 (h _ hx).2 ht))

variable {ι : Type} {l : Ultrafilter ι}

/-- Smooth data with `k+1` derivative bounds on a sequence of
varying slices admits a convergent family of germ extensions. -/
public theorem precompact [FiniteDimensional ℝ E]
    {a b : ι → ℝ} {A B : ℝ}
    (ha : Tendsto a l (𝓝 A)) (hb : Tendsto b l (𝓝 B))
    (hA : 0 < A) (hB : A < B)
    {t : ι → ℝ} {u : ι → V 4 → E} (k : ℕ) (C : ℝ)
    (h : ∀ᶠ i in (l : Filter ι), ∀ x, rad x ∈ Icc (a i) (b i) →
      (∀ᶠ z in 𝓝 (tx (t i) x), ContDiffAt ℝ ∞ (u i) z) ∧
      jnorm (k+1) (u i) (tx (t i) x) ≤ C) :
    ∃ d D, (∀ x : V 3, x ≠ 0 → StrongAt True k l d D x) ∧
      ∀ᶠ i in (l : Filter ι), ∀ x, rad x ∈ Icc (a i) (b i) →
        d i =ᶠ[𝓝 x] (fun y => u i (tx (t i) y)) := by
  obtain ⟨K, hK, hk, sub⟩ := exists_compact_subset
    open_valid (show (A, B) ∈ valid from ⟨hA, hB⟩)
  let f i x := u i (tx (t i) x)
  have widen_event : ∀ᶠ i in (l : Filter ι), ∃ p ∈ K,
      shell p ∈ 𝓝ˢ (shell (a i, b i)) ∧
      ∀ x ∈ shell p, Good (k+1) (|C|+1) (f i) x := by
    filter_upwards [h, (ha.prodMk_nhds hb).eventually (isOpen_interior.mem_nhds hk)] with i hi hk
    change ∃ p ∈ K, _ ∧ shell p ⊆ {x | Good (k+1) (|C|+1) (f i) x}
    refine widen _ (mem_nhdsSet_iff_forall.mpr fun x hx => ?_)
      (mem_interior_iff_mem_nhds.mp hk)
    obtain ⟨cd, bnd⟩ := hi x hx
    have cj := (cd.self_of_nhds.of_le (fin (k := k+1))).continuousAt_jnorm
    have bc := lt_of_le_of_lt (bnd.trans (le_abs_self C)) (lt_add_one _)
    filter_upwards [((continuous_const.tx continuous_id).tendsto x).eventually
      (cd.and (cj.eventually_le_const bc))]
      with y hy using Good.slice ⟨hy.1, hy.2⟩
  obtain ⟨M, hm, hp⟩ := eventually_iff_exists_mem.mp widen_event
  choose! p hp using hp
  let d i := extend (p i) (f i)
  have bounded x (hx : x ≠ 0) : ∃ D, ∀ᶠ z in (l : Filter ι) ×ˢ 𝓝 x,
      Good (k+1) D (d z.1) z.2 := by
    obtain ⟨L, hL, hl, nz⟩ := exists_compact_subset
      isClosed_singleton.isOpen_compl (show x ∈ ({0} : Set (V 3))ᶜ from hx)
    obtain ⟨D, b⟩ := estimate (E := E) (hK.prod hL) (fun _ h => ⟨sub h.1, nz h.2⟩)
      (k+1) (show 0 ≤ |C|+1 by positivity)
    refine ⟨D, ?_⟩
    filter_upwards [tendsto_fst hm, tendsto_snd (mem_interior_iff_mem_nhds.mp hl)]
      with z hz hL
    exact b _ _ ⟨(hp _ hz).1, hL⟩ _ (hp _ hz).2.2
  refine ⟨d, fun y => limUnder (l : Filter ι) (fun i => d i y), fun x hx => ⟨?_, ?_⟩, ?_⟩
  · filter_upwards [eventually_ne_nhds hx] with y hy
    obtain ⟨D, b⟩ := bounded y hy
    exact TendsCAt.ascoli (b.mono fun _ g => ⟨by simpa using g.cdk, g.bound⟩)
  · obtain ⟨_, b⟩ := bounded x hx
    exact fun _ => b.mono fun _ g => g.cd
  · filter_upwards [hm] with i hi x hx
    filter_upwards [mem_nhdsSet_iff_forall.mp (hp _ hi).2.1 x hx]
      with y hy using eq (sub (hp _ hi).1) hy

end Annulus

/-!
## Short: Short-time evolution for precompact families of data

Time scaling trick for variable-energy symmetrizable systems. A family
of solutions on shrinking slabs follows from perturbation stability, by
compressing the time-principal direction and using the trivial frozen
evolution as the reference.
-/

namespace Short

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Scaling -/

variable (S : VarSymSystem P E)

/-- Slow system: add time-width as a new parameter. -/
def slow : VarSymSystem (ℝ × P) E :=
  let proj (z : (ℝ × P) × E) := (z.1.2, z.2)
  have cd : ContDiff ℝ ∞ proj := contDiff_fst.snd.prodMk contDiff_snd
  { dom := proj ⁻¹' S.dom
    A := fun i z => z.1.1 • S.A i (proj z)
    F := fun z => z.1.1 • S.F (proj z)
    B := S.B ∘ proj
    open_dom := S.open_dom.preimage cd.continuous
    smooth_A := fun i =>
      contDiff_fst.fst.contDiffOn.smul ((S.smooth_A i).comp cd.contDiffOn (mapsTo_preimage ..))
    smooth_F :=
      contDiff_fst.fst.contDiffOn.smul (S.smooth_F.comp cd.contDiffOn (mapsTo_preimage ..))
    smooth_B := S.smooth_B.comp cd.contDiffOn (mapsTo_preimage ..)
    energy := fun z hz => S.energy _ hz
    sym := fun i z hz v w => by simp [S.sym i _ hz v w] }

def stamp (t r : ℝ) (z : V 4) : V 4 := tx (t + r * z 0) (sp z)

def undo (t r : ℝ) (z : V 4) : V 4 := tx ((z 0 - t) / r) (sp z)

lemma stamp_zero (t : ℝ) (z : V 4) : stamp t 0 z = tx t (sp z) := by simp [stamp]

lemma undo_cd (t r : ℝ) : ContDiff ℝ ∞ (undo t r) :=
  (((contDiff_apply ℝ ℝ 0).sub contDiff_const).div_const r).tx contDiff_sp

variable {t r : ℝ}

lemma stamp_undo (hr : r ≠ 0) (z : V 4) : stamp t r (undo t r z) = z := by
  simp [stamp, undo, mul_div_cancel₀ _ hr]

lemma undo_stamp (hr : r ≠ 0) (z : V 4) : undo t r (stamp t r z) = z := by
  simp [stamp, undo, hr]

def param (p : V 4 → P) (t r : ℝ) (z : V 4) : ℝ × P :=
  (r, p (stamp t r z))

lemma scale (p : V 4 → P) (u : V 4 → E) (z : V 4)
    (hu : DifferentiableAt ℝ u (stamp t r z)) :
    (slow S).resid (param p t r) (u ∘ stamp t r) z =
    r • S.resid p u (stamp t r z) := by
  have d : DifferentiableAt ℝ (fun y => t + r * y 0) z :=
    (contDiff_const.add (contDiff_const.mul
      (contDiff_apply (n := 1) ℝ ℝ 0))).contDiffAt.differentiableAt one_ne_zero
  have ds := differentiable_sp z
  have g : DifferentiableAt ℝ (stamp t r) z := d.tx ds
  have e i : pd i (stamp t r) z = tx (r * (Pi.single i 1 : V 4) 0) (sp (Pi.single i 1)) := by
    unfold stamp
    rw [pd_tx d ds, pd_const_add, pd_const_mul, pd_sp]
    have ex : pd i (fun y => y 0) z = _ := pd_apply differentiableAt_id 0
    rw [ex, pd_id]
  have et : pd 0 (stamp t r) z = r • Pi.single 0 1 := by
    simp [e, sp_single_zero, tx_single_zero, ← Pi.single_smul]
  have ex (i : Fin 3) : pd i.succ (stamp t r) z = Pi.single i.succ 1 := by
    simp [e, sp_single_succ, (Fin.succ_ne_zero i).symm, tx_single_succ]
  simp only [VarSymSystem.resid, pd_comp hu g, et, ex, map_smul, slow, param,
    Function.comp_apply, smul_apply, smul_sub, Finset.smul_sum]
  rfl

lemma frozen (p : V 4 → P) (D : V 3 → E) (z : V 4)
    (h : DifferentiableAt ℝ D (sp z)) :
    (slow S).resid (param p t 0) (D ∘ sp) z = 0 := by
  simp [VarSymSystem.resid, pd_comp h (differentiable_sp z), pd_sp, sp_single_zero, slow, param]

lemma unscale (hr : r ≠ 0) (p : V 4 → P) (u : V 4 → E) (z : V 4)
    (hu : ContDiffAt ℝ ∞ u (undo t r z))
    (he : (slow S).resid (param p t r) u (undo t r z) = 0) :
    ContDiffAt ℝ ∞ (u ∘ undo t r) z ∧ S.resid p (u ∘ undo t r) z = 0 := by
  have cd := hu.comp z (undo_cd t r).contDiffAt
  constructor
  · exact cd
  have e := scale (t := t) (r := r) S p (u ∘ undo t r) (undo t r z)
    (by rw [stamp_undo hr]; exact cd.differentiableAt (by simp))
  rw [show (u ∘ undo t r) ∘ stamp t r = u from funext fun _ => congrArg u (undo_stamp hr _),
    stamp_undo hr, he] at e
  exact (smul_eq_zero.mp e.symm).resolve_left hr

/-! ### Apply localized stability -/

variable {ι : Type} {l : Filter ι} {k : ℕ} {a r : ι → ℝ} {T : ℝ}

lemma constant (ha : Tendsto a l (𝓝 T)) (z : V 4) :
    StrongAt True k l (fun i _ => a i) (fun _ => T) z :=
  ⟨.of_forall fun _ => tendsCAt_const ha, fun _ => .of_forall fun _ => contDiffAt_const⟩

lemma stamp_strong (ha : Tendsto a l (𝓝 T)) (hr : Tendsto r l (𝓝 0)) (z : V 4) :
    StrongAt True k l (fun i => stamp (a i) (r i)) (stamp T 0) z := by
  have h : StrongAt True k l (fun _ => id) id z := .fixed (.of_forall fun _ => contDiffAt_id)
  have cd : ContDiff ℝ ∞ (fun y : (ℝ × ℝ) × V 4 => stamp y.1.1 y.1.2 y.2) :=
    (contDiff_fst.fst.add (contDiff_fst.snd.mul
      ((contDiff_apply ℝ ℝ 0).comp contDiff_snd))).tx contDiff_snd.sp
  exact (((constant ha z).prodMk (constant hr z)).prodMk h).post cd

def cylinder (L : Set (V 3)) := {z : V 4 | z 0 ∈ Icc (0:ℝ) 1 ∧ sp z ∈ L}

lemma cyl_prod (L : Set (V 3)) :
    cylinder L = (txCLE 3) '' (Icc 0 1 ×ˢ L) := by
  ext z
  rw [ContinuousLinearEquiv.image_eq_preimage_symm]
  rfl

lemma cyl_compact {L} (h : IsCompact L) : IsCompact (cylinder L) := by
  rw [cyl_prod]
  exact (isCompact_Icc.prod h).image (txCLE 3).continuous

variable {L : Set (V 3)} {p : V 4 → P} {d : ι → V 3 → E} {D : V 3 → E}

lemma inputs (ha : Tendsto a l (𝓝 T)) (hr : Tendsto r l (𝓝 0))
    (hL : IsCompact L)
    (hp : ∀ x ∈ L, ∀ᶠ z in 𝓝 (tx T x), ContDiffAt ℝ ∞ p z)
    (hd : ∀ x ∈ L, StrongAt True 17 l d D x)
    (hdom : ∀ x ∈ L, (p (tx T x), D x) ∈ S.dom) :
    (slow S).LocalInputs True 6 l (cylinder L) 0
      (param p T 0) (D ∘ sp) (fun i => param p (a i) (r i)) d (fun _ _ => 0) := by
  refine ⟨cyl_compact hL, fun z hz => ?_,
    fun z hz => (hd _ hz.2).cd.comp z contDiff_sp.contDiffAt,
    fun z hz => (constant hr z).prodMk ((stamp_strong ha hr z).andThen (.fixed ?_)),
    fun x hx => ?_, fun z hz => ?_⟩
  · change (p (stamp T 0 z), D (sp z)) ∈ S.dom
    rw [stamp_zero]; exact hdom _ hz.2
  · rw [stamp_zero]; exact hp _ hz.2
  · exact ((hd x (by simpa using hx.2)).of_le (by decide)).congr_limit
      (.of_forall fun _ => congrArg D (sp_tx ..).symm)
  · refine (StrongAt.fixed (.of_forall fun _ => contDiffAt_const)).congr_limit ?_
    filter_upwards [continuous_sp.continuousAt.eventually (hd _ hz.2).conv] with y hy
    exact (frozen S p D y (hy.contDiffAt.differentiableAt (by decide))).symm

lemma uniform {q : ι → V 4 → Prop} (hL : IsCompact L)
    (h : ∀ z ∈ cylinder L, ∀ᶠ iz in l ×ˢ 𝓝 z, q iz.1 iz.2) :
    ∃ U ∈ 𝓝ˢ L, ∀ᶠ i in l, ∀ z ∈ cylinder U, ∀ᶠ y in 𝓝 z, q i y := by
  have e : ∀ᶠ iz in l ×ˢ 𝓝ˢ (cylinder L), q iz.1 iz.2 :=
    (cyl_compact hL).mem_prod_nhdsSet_of_forall h
  obtain ⟨A, hA, M, hM, sub⟩ := mem_prod_iff.mp e
  rw [cyl_prod, ← subset_interior_iff_mem_nhdsSet, image_subset_iff] at hM
  obtain ⟨I, U, -, hU, hI, hsub, ht⟩ := generalized_tube_lemma isCompact_Icc hL
    (isOpen_interior.preimage (txCLE 3).continuous) hM
  refine ⟨U, hU.mem_nhdsSet.mpr hsub, ?_⟩
  filter_upwards [hA] with i hi z hz
  rw [cyl_prod] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  filter_upwards [mem_interior_iff_mem_nhds.mp (ht ⟨hI hy.1, hy.2⟩)] with z hz
  exact @sub (i, z) ⟨hi, hz⟩

/-- Uniformly solve on short slabs if data converge with enough derivatives
and the limit configuration lies safely inside the domain.

Applicability: `L` can be a limiting slice of a set with moving walls; `Q`
can encode strict outflow. See `StrongAt` for the convergence hypothesis
(which includes smoothness through a neighborhood). No particular relation
between the slice start `a i`, end `b i` and limit time `T` is needed. -/
public theorem solve [VarSymAPI] [FiniteDimensional ℝ P] [FiniteDimensional ℝ E]
    (hl : ∃ f : ι → ℕ, Tendsto f l atTop)
    {b : ι → ℝ} (ha : Tendsto a l (𝓝 T)) (hb : Tendsto b l (𝓝 T))
    (h : ∀ᶠ i in l, a i < b i)
    (hL : IsCompact L)
    (hp : ∀ x ∈ L, ∀ᶠ z in 𝓝 (tx T x), ContDiffAt ℝ ∞ p z)
    (hd : ∀ x ∈ L, StrongAt True 17 l d D x)
    (hdom : ∀ x ∈ L, (p (tx T x), D x) ∈ S.dom)
    {Q : V 4 → E → Prop} (hQ : ∀ x ∈ L, ∀ᶠ z in 𝓝 (tx T x, D x), Q z.1 z.2) :
    ∃ U ∈ 𝓝ˢ L, ∀ᶠ i in l, ∃ u, ∀ z : V 4,
      z 0 ∈ Icc (a i) (b i) → sp z ∈ U →
      ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ u y ∧ S.resid p u y = 0 ∧
        Q y (u y) ∧ (y 0 = a i → u y = d i (sp y)) := by
  let r i := b i - a i
  have hr : Tendsto r l (𝓝 0) := sub_self T ▸ hb.sub ha
  obtain ⟨u, out⟩ := (slow S).local_solve le_rfl hl (inputs S ha hr hL hp hd hdom)
  let q i z := ContDiffAt ℝ ∞ (u i) z ∧
    (slow S).resid (param p (a i) (r i)) (u i) z = 0 ∧
    Q (stamp (a i) (r i) z) (u i z) ∧ u i (tx 0 (sp z)) = d i (sp z)
  have event z (hz : z ∈ cylinder L) : ∀ᶠ iz in l ×ˢ 𝓝 z, q iz.1 iz.2 := by
    have cv := out.conv z hz
    have c := ((stamp_strong ha hr z).prodMk cv).tends.tendsto
    rw [stamp_zero] at c
    have hc : tx 0 (sp z) ∈ cylinder L := by simpa [cylinder] using hz.2
    have g : Tendsto (fun iz => (iz.1, sp iz.2)) (l ×ˢ 𝓝 z) (l ×ˢ 𝓝 (sp z)) :=
      tendsto_fst.prodMk ((continuous_sp.tendsto z).comp tendsto_snd)
    filter_upwards [cv.smooth trivial, out.solves z hz, c.eventually (hQ _ hz.2),
      g.eventually (out.data _ hc)] with iz a b c e using ⟨a, b.2, c, e⟩
  obtain ⟨U, hU, good⟩ := uniform hL event
  refine ⟨U, hU, ?_⟩
  filter_upwards [good, h] with i hi abi
  have pos : 0 < r i := sub_pos.mpr abi
  refine ⟨u i ∘ undo (a i) (r i), fun z hz hx => ?_⟩
  have hc : undo (a i) (r i) z ∈ cylinder U := by
    simp only [undo, cylinder, mem_ofPred, sp_tx, tx_zero]
    exact ⟨⟨div_nonneg (sub_nonneg.mpr hz.1) pos.le,
      (div_le_one pos).mpr (sub_le_sub_right hz.2 _)⟩, hx⟩
  filter_upwards [((undo_cd _ _).continuous.tendsto z).eventually (hi _ hc)]
    with y ⟨cd, eqn, safe, data⟩
  obtain ⟨cu, eu⟩ := unscale S pos.ne' p (u i) y cd eqn
  rw [stamp_undo pos.ne'] at safe
  exact ⟨cu, eu, safe, fun hy => by simpa [undo, hy] using data⟩

end Short

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Local
