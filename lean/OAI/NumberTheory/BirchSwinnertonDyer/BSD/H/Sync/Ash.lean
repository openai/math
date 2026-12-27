module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Mean
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-!
# Finite quadrature

We can use finite mean products at every stage of sync ultralimits,
by approximating arbitrary means. In particular domination and
reweighting can now be treated as inequalities of functionals on
all functions. Metric products can use the actual finite support.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Sync

open Filter Topology Set

variable {Ω Ω' : Type*}

/-- Finite mean. -/
structure Ash (Ω : Type*) extends (Ω → ℝ) →ₗ[ℝ] ℝ where
  one' : toLinearMap 1 = 1
  pos' {f} : 0 ≤ f → 0 ≤ toLinearMap f
  uses : ∃ s : Set Ω, s.Finite ∧ ∀ {f g}, Set.EqOn f g s → toLinearMap f = toLinearMap g

namespace Ash

instance : FunLike (Ash Ω) (Ω → ℝ) ℝ where
  coe m := m.toLinearMap
  coe_injective := by
    rintro ⟨m,_⟩ ⟨n,_⟩ h
    cases show m = n from DFunLike.coe_injective h
    rfl

instance : LinearMapClass (Ash Ω) ℝ (Ω → ℝ) ℝ where
  map_add m := m.toLinearMap.map_add
  map_smulₛₗ m r := m.toLinearMap.map_smul r

variable (m : Ash Ω) {f g : Ω → ℝ} {c : ℝ}

@[simp] lemma one : m 1 = 1 := m.one'

lemma nonneg : 0 ≤ f → 0 ≤ m f := m.pos'

lemma mono : Monotone m := fun _ _ h =>
  sub_nonneg.mp (by rw [← map_sub]; exact m.nonneg (sub_nonneg.mpr h))

@[simp] lemma const (c : ℝ) : m (fun _ => c) = c := by
  rw [show (fun _ : Ω => c) = c • (1 : Ω → ℝ) by ext; simp]
  simp

lemma le (h : ∀ w, f w ≤ c) : m f ≤ c := (m.mono h).trans_eq (m.const c)

lemma ge (h : ∀ w, c ≤ f w) : c ≤ m f := (m.const c).symm.trans_le (m.mono h)

lemma abs_le_of (h : ∀ w, |f w| ≤ c) : |m f| ≤ c :=
  abs_le.mpr ⟨m.ge fun w => (abs_le.mp (h w)).1,
    m.le fun w => (abs_le.mp (h w)).2⟩

lemma add (f g) : m (fun w => f w + g w) = m f + m g := map_add ..
lemma sub (f g) : m (fun w => f w - g w) = m f - m g := map_sub ..
lemma cmul (c : ℝ) (f) : m (fun w => c * f w) = c * m f := map_smul m c f

open scoped Classical in
def coeff (w : Ω) := m (fun x => if x = w then 1 else 0)

def support := {w | 0 < m.coeff w}

open scoped Classical

lemma coeff_nonneg (w : Ω) : 0 ≤ m.coeff w := m.nonneg fun _ => by simp; split <;> simp

lemma bite (hf : 0 ≤ f) (w : Ω) : m.coeff w * f w ≤ m f := by
  rw [mul_comm, coeff, ← cmul]
  exact m.mono fun x => by by_cases h : x = w <;> simp [h]; exact hf x

lemma support_subset {s : Set Ω} (h : ∀ {f g}, Set.EqOn f g s → m f = m g) :
    m.support ⊆ s := by
  rintro w hw
  by_contra hn
  apply ne_of_gt (show 0 < m.coeff w from hw)
  rw [← map_zero m]
  refine h fun x hx => _root_.ite_eq_right (fun e : x = w => hn (e ▸ hx))

lemma finite_support : m.support.Finite :=
  let ⟨_,fin,h⟩ := m.uses
  fin.subset (m.support_subset h)

instance : Finite m.support := m.finite_support

lemma mono_on (h : ∀ w ∈ m.support, f w ≤ g w) : m f ≤ m g := by
  obtain ⟨s,fs,huse⟩ := m.uses
  have formula (f : Ω → ℝ) : m f = ∑ w ∈ fs.toFinset, f w * m.coeff w := by
    simp_rw [coeff, ← cmul, ← map_sum]
    refine huse fun w hw => ?_
    simp [Finset.sum_apply, hw]
  rw [formula f, formula g]
  apply Finset.sum_le_sum
  intro w _
  rcases (m.coeff_nonneg w).eq_or_lt with z | pos
  · rw [← z]; simp
  exact mul_le_mul_of_nonneg_right (h w pos) pos.le

lemma eq_on (h : Set.EqOn f g m.support) : m f = m g :=
  le_antisymm (m.mono_on fun _ hw => (h hw).le) (m.mono_on fun _ hw => (h hw).ge)

instance : Nonempty m.support := by
  by_contra! k
  exact zero_ne_one (by rw [← map_zero m, ← m.one]; exact m.eq_on fun w hw => isEmptyElim (⟨w,hw⟩ : m.support))

/-- Push a finite mean. -/
def map (p : Ω → Ω') : Ash Ω' where
  toFun f := m (f ∘ p)
  map_add' f g := map_add m (f ∘ p) (g ∘ p)
  map_smul' c f := map_smul m c (f ∘ p)
  one' := m.one
  pos' h := m.nonneg (fun _ => h _)
  uses := ⟨p '' m.support, m.finite_support.image p, fun h =>
    m.eq_on fun _ hw => h (mem_image_of_mem p hw)⟩

lemma map_apply (p : Ω → Ω') (f) : m.map p f = m (f ∘ p) := rfl

lemma map_support (p : Ω → Ω') : (m.map p).support ⊆ Set.range p :=
  support_subset _ fun h => m.eq_on fun _ _ => h (mem_range_self _)

/-- Corestrict to the actual support. -/
def focus : Ash m.support :=
  m.map (Function.invFun Subtype.val)

lemma focus_apply (f : Ω → ℝ) : m.focus (fun w => f w) = m f :=
  m.eq_on fun w hw => congrArg f (Function.invFun_eq (show ∃ x : m.support, x.1 = w from ⟨⟨w,hw⟩,rfl⟩))

lemma focus_full (w : m.support) : w ∈ m.focus.support := by
  have e := m.focus_apply (fun x => if x = w then 1 else 0)
  change 0 < m.focus.coeff w
  apply lt_of_lt_of_eq (show 0 < m.coeff w from w.2)
  rw [coeff, coeff, ← e]
  congr 1
  ext x
  by_cases h : x = w <;> simp [Subtype.val_inj,h]

/-- Domination by a principal multiple. -/
def Under (n : Ash Ω) (c : ℝ) := ∀ {f}, 0 ≤ f → n f ≤ c * m f

variable {m} {n : Ash Ω}

lemma Under.pos (h : m.Under n c) : 0 < c :=
  zero_lt_one.trans_le (by simpa using h (show (0 : Ω → ℝ) ≤ 1 from fun _ => zero_le_one))

lemma Under.complement (h : m.Under n c) :
    ∃ p : Ash Ω, m.Under p (1+c⁻¹) ∧
      ∀ f, n f + c * p f = (c+1) * m f := by
  have hc := h.pos
  let d := (1+c⁻¹) • m.toLinearMap - c⁻¹ • n.toLinearMap
  have e (f) : d f = (1+c⁻¹)*m f - c⁻¹*n f := rfl
  refine ⟨⟨d,by simp [e], ?_, ?_⟩,?_,?_⟩
  · intro f hf
    rw [e, sub_nonneg]
    exact (mul_le_mul_of_nonneg_left (h hf) (by positivity)).trans (by
      rw [inv_mul_cancel_left₀ hc.ne']
      exact le_mul_of_one_le_left (m.nonneg hf) (le_add_of_nonneg_right (by positivity)))

  · refine ⟨_, m.finite_support.union n.finite_support, fun hfg => ?_⟩
    rw [e,e,m.eq_on (hfg.mono subset_union_left),n.eq_on (hfg.mono subset_union_right)]
  · intro f hf
    change d f ≤ _
    rw [e]
    exact sub_le_self _ (mul_nonneg (by positivity) (n.nonneg hf))
  · intro f
    change _ + c * d f = _
    rw [e]; field_simp; ring

/-- Express mixed moments via a bounded density. -/
lemma tilt (m : Ash Ω) {b : ℝ} (hb : 0 < b) (hg : ∀ w, |g w| ≤ b) :
    ∃ n : Ash Ω, m.Under n 2 ∧
      ∀ f, m (fun w => f w * g w) = 2*b*(n f - m f) + m f * m g := by
  let k w := 1 + (2*b)⁻¹ * (g w - m g)
  have bounds (w) : k w ∈ Set.Icc 0 2 := by
    have : |(2*b)⁻¹ * (g w - m g)| ≤ 1 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < (2*b)⁻¹), inv_mul_le_iff₀ (by positivity)]
      exact (abs_sub _ _).trans (by linarith only [hg w, m.abs_le_of hg])
    constructor <;> unfold k <;> linarith only [(abs_le.mp this).1, (abs_le.mp this).2]

  let d : (Ω → ℝ) →ₗ[ℝ] ℝ := {
    toFun := fun f => m (k * f)
    map_add' := by simp [mul_add]
    map_smul' := by simp
  }
  refine ⟨⟨d,?_, fun h => m.nonneg fun w => mul_nonneg (bounds w).1 (h w),
    _, m.finite_support, fun e => m.eq_on (fun _ h => congrArg (_ * ·) (e h))⟩, ?_, ?_⟩
  · change m (k * 1) = _
    rw [mul_one, add, const, cmul, sub, const]
    simp
  · intro f hf
    rw [← cmul m 2 f]
    exact m.mono fun w => mul_le_mul_of_nonneg_right (bounds w).2 (hf w)
  · intro f
    change _ = 2*b*(m (k * f) - _) + _
    rw [mul_comm (m f), ← cmul, ← map_sub, ← cmul, ← map_add]
    congr 1
    ext w
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, k]
    field_simp
    ring

section
variable {V : Type*} [Fintype V] (a : V → Ash Ω)
  (w : V → ℝ) (hw : ∀ v, 0 < w v) (he : ∑ v, w v = 1)

include hw he in
def blend : Ash Ω where
  toFun f := ∑ v, w v * a v f
  map_add' := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c f; simp [Finset.mul_sum, mul_left_comm]
  one' := by change ∑ v, w v * a v 1 = 1; simpa
  pos' hf := Finset.sum_nonneg fun v _ => mul_nonneg (hw v).le ((a v).nonneg hf)
  uses := ⟨_,finite_iUnion fun v => (a v).finite_support, fun h =>
    Finset.sum_congr rfl fun v _ => congrArg _ ((a v).eq_on (h.mono (subset_iUnion (fun i => (a i).support) v)))⟩

lemma blend_apply (f) : blend a w hw he f = ∑ v, w v * a v f := rfl

lemma blend_under (v : V) : (blend a w hw he).Under (a v) (w v)⁻¹ := fun hf =>
  (le_inv_mul_iff₀ (hw v)).mpr
    (Finset.single_le_sum (f := fun i => w i * a i _) (s := Finset.univ)
      (fun i _ => mul_nonneg (hw i).le ((a i).nonneg hf)) (Finset.mem_univ v))

end

section Quadrature
variable (μ : Mean Ω)

/-- Approximation by finite-range resampling. -/
private theorem resample (r : Ω → Ω) (hr : (Set.range r).Finite) :
    ∃ m : Ash Ω, ∀ f, m f = μ (f ∘ r) := by
  refine ⟨⟨(μ.map r).toLinearMap, (μ.map r).one, fun {f} hf => ?_,
    Set.range r, hr, fun h => congrArg μ (funext fun x => h (mem_range_self x))⟩, fun _ => rfl⟩
  obtain ⟨c,hc⟩ := (hr.image (fun w => |f w|)).bddAbove
  exact μ.nonneg ⟨c,fun x => hc ⟨_,mem_range_self x,rfl⟩⟩ (fun w => hf (r w))

theorem approx {V : Type*} [Fintype V] {X : V → Ω → ℝ}
    (hX : ∀ v, Dom (X v)) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : Ash Ω, ∀ v, dist (m (X v)) (μ (X v)) ≤ ε := by
  have := μ.nonempty
  choose C hC using hX
  let F (w : Ω) : V → ℝ := fun v => X v w
  obtain ⟨s,fs,cover⟩ := Metric.totallyBounded_iff.mp
    (isCompact_Icc (a := -C) (b := C)).totallyBounded (ε/2) (half_pos hε)
  have hw (w) : ∃ v ∈ s, dist (F w) v < ε/2 := by
    simpa using cover (show F w ∈ Set.Icc (-C) C from
      ⟨fun i => (abs_le.mp (hC i w)).1, fun i => (abs_le.mp (hC i w)).2⟩)

  choose k kin good using hw
  let r := Function.invFun k ∘ k
  obtain ⟨m,hm⟩ := resample μ r ((fs.image (Function.invFun k)).subset
    (by rintro _ ⟨w,rfl⟩; exact ⟨_,kin w,rfl⟩))
  refine ⟨m, fun v => ?_⟩
  rw [hm, Real.dist_eq, ← map_sub]
  apply μ.abs_le_of
  intro w
  change dist (F (r w) v) (F w v) ≤ _
  apply (dist_le_pi_dist ..).trans
  apply (dist_triangle _ (k w) _).trans
  conv_lhs => lhs; rw [← show k (r w) = k w from Function.invFun_eq ⟨w,rfl⟩]
  rw [dist_comm (k w)]
  linarith only [good w, good (r w)]

/-- A tail filter on finite quadratures. -/
theorem approx_filter :
    ∃ l : Filter (Ash Ω), l.NeBot ∧ ∀ {f}, Dom f → Tendsto (fun m => m f) l (𝓝 (μ f)) := by
  choose m hm using fun (p : Finset {f : Ω → ℝ // Dom f} × ℝ) =>
    approx μ (X := fun f : p.1 => f.1.1) (fun f => f.1.2)
      (show (0:ℝ) < if 0 < p.2 then p.2 else 1 by split; assumption; exact zero_lt_one)
  refine ⟨Filter.map m (atTop ×ˢ 𝓝[>] 0), by infer_instance, fun {f} hf => ?_⟩
  rw [tendsto_map'_iff, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [tendsto_fst.eventually (eventually_finset_mem_atTop ⟨f,hf⟩),
    tendsto_snd.eventually (Ioo_mem_nhdsGT hε)] with p h k
  apply lt_of_le_of_lt (hm p ⟨⟨f,hf⟩,h⟩)
  rw [_root_.ite_eq_left k.1]
  exact k.2

end Quadrature

theorem approx_ultra {I : Type*} {U : I → Type*} (μ : ∀ i, Mean (U i)) :
    ∃ l : Ultrafilter (∀ i, Ash (U i)), ∀ i {f}, Dom f →
      Tendsto (fun m : ∀ i, Ash (U i) => m i f) l (𝓝 (μ i f)) := by
  choose l hl h using fun i => approx_filter (μ i)
  refine ⟨Ultrafilter.of (Filter.pi l), fun i {f} hf => ?_⟩
  exact (h i hf).comp ((tendsto_id.mono_left (Ultrafilter.of_le _)).apply i)

end Ash

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Sync
