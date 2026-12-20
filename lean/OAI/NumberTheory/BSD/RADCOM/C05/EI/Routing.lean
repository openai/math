module

public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Basic
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.SideRay
import OAI.NumberTheory.ShaFiniteness.Flags.LevelsLaw

/-!
# Replacing the charging list

Suppose we can formally express each flag fᵢ as
`c i • H + ∑ j, w i j • g ⟨i,j⟩`,
where `w ≥ 0`, `c` possibly negative. Formal expression needs to hold
for pairing with any flag, and for flag degrees. (In applications H
is central.)

Then sides charging the list `prepend H f` rewrite as sides charging
`prepend H g`, with identical scalar degree and cross payment. We can
route any sides for `f` in this way if we first let them charge H too.
The key observation: the routed sides become compatible upon charging
H by high enough amounts, without affecting the mixed side z, even
though c could be negative.

Used in lifting indicator bounds and in grading.

The second half of this file also treats continuity/density for
comparisons; culminates in `EGrowth.dense_indicator`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Energy Filter

variable {B : Blocks} {v : Dims B} {L : Type*} [RankLat L] {ι : Type*} [Fintype ι]

namespace Deg

section Rewrites
variable {J : Type*} [Fintype J]

/-- Two sides on different charging lists with the same relevant moments. -/
structure Rewrites (d : Deg L (Form v)) (f : ι → F L) (g : J → F L)
    (a : Side v ι) (b : Side v J) : Prop where
  fst : a.1 = b.1
  fee (X : Form v) : ∑ i, a.2 i * X.dot (d.fd (f i)) = ∑ j, b.2 j * X.dot (d.fd (g j))
  charges (x : F L) : ∑ i, a.2 i * pair (f i) x = ∑ j, b.2 j * pair (g j) x

namespace Rewrites

variable {d : Deg L (Form v)} {f : ι → F L} {g : J → F L}
variable {a b z : Side v ι} {a' b' z' : Side v J}

theorem side (ha : d.Rewrites f g a a') : d.side f a = d.side g a' :=
  Deg.ext (fun _ => Iff.rfl) fun U => by
    rw [deg_side, deg_side, ha.fst]
    congr 1
    simpa only [mul_comm] using ha.charges (indic U)

theorem cross (ha : d.Rewrites f g a a') (hb : d.Rewrites f g b b') (e : Euler v) :
    d.cross e f a b = d.cross e g a' b' := by
  rw [cross_apply, cross_apply, ha.fst, hb.fst, ha.fee, hb.fee]
  congr 1
  have hb' (x : F L) :
      ∑ j, b.2 j * pair x (f j) = ∑ j, b'.2 j * pair x (g j) := by
    simp only [pair_comm x, hb.charges]
  simp only [mul_assoc, ← Finset.mul_sum, hb']
  simp only [Finset.mul_sum, mul_left_comm _ (b'.2 _)]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, ha.charges]

theorem adjust (ha : d.Rewrites f g a a') (hb : d.Rewrites f g b b') (hz : d.Rewrites f g z z')
    (e : Euler v) (k : ℝ) :
    d.adjust e f a b z k = d.adjust e g a' b' z' k := by
  unfold Deg.adjust
  rw [ha.cross hb, hz.cross hz]

end Rewrites
end Rewrites
end Deg

namespace Deg

variable {τ : ι → Type*} [∀ i, Fintype (τ i)]

/-- A formal expansion of f in terms of H (arbitrary coefficients)
and the families g (nonnegative coefficients). -/
structure Expansion (d : Deg L (Form v)) (f : ι → F L)
    (H : F L) (g : (Σ i, τ i) → F L) where
  c : ι → ℝ
  w : (i : ι) → τ i → ℝ
  nonneg : ∀ i j, 0 ≤ w i j
  fd_eq (i : ι) :
    d.fd (f i) = c i • d.fd H + ∑ j, w i j • d.fd (g ⟨i,j⟩)
  pair_eq (i : ι) (x : F L) :
    pair (f i) x = c i * pair H x + ∑ j, w i j * pair (g ⟨i,j⟩) x

namespace Expansion

variable {d : Deg L (Form v)} {f : ι → F L}
variable {H : F L} {g : (Σ i, τ i) → F L}
variable (r : d.Expansion f H g)

/-- Distribute coefficients using the expansion. -/
def route (s : ℝ) (a : ι → ℝ) : Option (Σ i, τ i) → ℝ :=
  prepend (s + ∑ i, a i * r.c i) (fun j => a j.1 * r.w j.1 j.2)

def reroute (s : ℝ) (a : Side v ι) : Side v (Option (Σ i, τ i)) :=
  (a.1, r.route s a.2)

theorem route_weight (s : ℝ) (a : ι → ℝ) (φ : F L → ℝ)
    (h : ∀ i, φ (f i) = r.c i * φ H + ∑ j, r.w i j * φ (g ⟨i,j⟩)) :
    ∑ i, prepend s a i * φ (prepend H f i) =
      ∑ j, r.route s a j * φ (prepend H g j) := by
  simp only [Fintype.sum_option, Fintype.sum_sigma, route, prepend_none,
    prepend_some, h, mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum,
    Finset.sum_mul, mul_assoc, add_assoc]

theorem rewrites (s : ℝ) (a : Side v ι) :
    d.Rewrites (prepend H f) (prepend H g) (a.cons s) (r.reroute s a) where
  fst := rfl
  charges x := r.route_weight s a.2 (pair · x) (fun i => r.pair_eq i x)
  fee X := by
    refine r.route_weight s a.2 (fun x => X.dot (d.fd x)) ?_
    intro i
    simp only [r.fd_eq, map_add, map_sum, map_smul, smul_eq_mul]

theorem reroute_zero : r.reroute 0 0 = 0 := by
  refine Prod.ext rfl (funext ?_)
  rintro (_|_) <;> simp [reroute, route]

/-- First choosing t large, then s arbitrarily large, get valid
coefficients upon rerouting. -/
theorem eventually_coeff {a b z : ι → ℝ} (h : Coeff a b z) :
    ∀ᶠ t in atTop, ∀ᶠ s in atTop,
      Coeff (r.route s a) (r.route t b) (r.route 0 z) := by
  filter_upwards [eventually_ge_atTop (1 - ∑ i, b i * r.c i)] with t ht
  replace ht := sub_le_iff_le_add.mp ht
  filter_upwards [
    eventually_ge_atTop ((0 + ∑ i, z i * r.c i)^2 - ∑ i, a i * r.c i)] with s hs
  replace hs := sub_le_iff_le_add.mp hs
  have hs' := (sq_nonneg _).trans hs
  refine Coeff.cons ?_ hs' (zero_le_one.trans ht) (hs.trans (le_mul_of_one_le_right hs' ht))
  exact {
    left := fun _ => mul_nonneg (h.left _) (r.nonneg ..)
    right := fun _ => mul_nonneg (h.right _) (r.nonneg ..)
    sq := fun j => by
      rw [mul_pow, mul_mul_mul_comm (a _), ← sq]
      exact mul_le_mul_of_nonneg_right (h.sq _) (sq_nonneg _)
  }

theorem eventually_compatible {a b z : Side v ι} {k : ℝ} (h : Compatible a b z k) :
    ∀ᶠ t in atTop, ∀ᶠ s in atTop,
      Compatible (r.reroute s a) (r.reroute t b) (r.reroute 0 z) k := by
  refine (r.eventually_coeff h.coeff).mono fun _ ht => ht.mono fun _ hs => ?_
  cases h with
  | pure ha hb =>
    rw [reroute_zero]
    exact .pure ⟨ha.1, hs.left⟩ ⟨hb.1, hs.right⟩
  | mixed p q _ => exact .mixed p q hs

theorem side_reroute (s : ℝ) (a : Side v ι) :
    d.side (prepend H g) (r.reroute s a) = (d.side f a).charge H s := by
  rw [← (r.rewrites _ _).side, side_cons]

theorem adjust_reroute (hH : d.Adm H) (e : Euler v) (a b z : Side v ι) (k s t : ℝ) :
    d.adjust e (prepend H g) (r.reroute s a) (r.reroute t b) (r.reroute 0 z) k =
      d.adjust e f a b z k + s * (d.side f b).fd H + t * (d.side f a).fd H +
        s*t*size H ^ 2 := by
  rw [← (r.rewrites _ _).adjust (r.rewrites _ _) (r.rewrites _ _), adjust, adjust,
    cross_cons (hx := hH), cross_cons (hx := hH)]
  ring

end Expansion

/-! ## Rerouting optimizer bounds

A probe optimizer bound for a pair of probes at the new list
`prepend H g` implies one at f, for H the top indicator.
-/

/-- At a given charging list and probe pair, full probe optimizer bounds. -/
def ProbeAt (d : Deg L (Form v)) (e : Euler v) (f : ι → F L) (p q : Probe v) : Prop :=
  ∀ ⦃a b z : ι → ℝ⦄, Coeff a b z →
    ∃ u : F L, d.Adm u ∧ (d.side f (p.sq, a)).IsOpt u ∧
      d.adjust e f (p.sq, a) (q.sq, b) (p.xy q, z) (p.k q) ≤
        (d.side f (q.sq, b)).fd u

theorem charge_top_is_shift (a : Deg L ℝ) (s : ℝ) :
    a.charge (indic ⊤) s = a.shift s := by
  rw [shift_eq_charge, indic_top]
  exact Deg.ext (fun _ => Iff.rfl) fun _ => by
    simp only [deg_charge, pair_anchor_left, smul_eq_mul, one_mul, mul_one]
    rw [mul_comm]

variable {d : Deg L (Form v)} {e : Euler v} {f : ι → F L} {g : (Σ i, τ i) → F L}

theorem Expansion.probeAt (r : d.Expansion f (indic ⊤) g)
    (hd : d.EGrowth) {p q : Probe v}
    (h : d.ProbeAt e (prepend (indic ⊤) g) p q) :
    d.ProbeAt e f p q := by
  intro m n z hc
  obtain ⟨t, ht⟩ := (r.eventually_coeff hc).exists
  obtain ⟨s, hs⟩ := ht.exists
  obtain ⟨u, hu, ho, hle⟩ := h hs
  let a : Side v ι := (p.sq, m)
  let b : Side v ι := (q.sq, n)
  have ha := hd.side f (show 0 ≤ a from ⟨p.sq_nonneg, hc.left⟩)
  have hb := hd.side f (show 0 ≤ b from ⟨q.sq_nonneg, hc.right⟩)
  change (d.side _ (r.reroute s a)).IsOpt u at ho
  change d.adjust _ _ (r.reroute s a) (r.reroute t b)
    (r.reroute 0 (p.xy q, z)) _ ≤ (d.side _ (r.reroute t b)).fd u at hle
  rw [r.side_reroute, charge_top_is_shift] at ho
  obtain rfl : u = OAI.NumberTheory.HeckeWeil.AR.shift (d.side f a).opt s :=
    ((ha.shift s).opt_eq ho).symm.trans (ha.opt_shift s)
  have hx : d.Adm (d.side f a).opt := by
    simpa using hd.adm_shift hu (-s)
  refine ⟨_, hx, ha.isOpt_iff.mpr ⟨hx.side _ _, ?_⟩, ?_⟩
  · have eq := ho.obj_eq
    rw [ha.s_shift, ha.obj_shift (hx.side _ _)] at eq
    linarith only [eq]
  · have hsize : size (indic (⊤ : L)) ^ 2 = total L := by
      rw [size_indic, Real.sq_sqrt (len_nonneg _)]
      rfl
    rw [r.adjust_reroute (hd.adm_indic hd.top), ha.fd_indic, hb.fd_indic,
      hsize, r.side_reroute, charge_top_is_shift,
      (hu.side _ _).shift_fd, hb.fd_shift (hx.side _ _), len_shift, ha.len_opt] at hle
    change d.adjust _ _ a b _ _ ≤ (d.side f b).fd (d.side f a).opt
    rw [smul_eq_mul, rate_F] at hle
    linarith only [hle]

/-- Reduce probe bounds to lists of indicators at regular cuts.
This works at a *fixed* probe pair. -/
theorem ProbeAt.of_indicator (hd : d.EGrowth) {p q : Probe v}
    (h : ∀ {J : Type} [Fintype J] {A : J → L}, (∀ j, d.Reg (A j)) →
      d.ProbeAt e (fun j => indic (A j)) p q)
    {ι : Type} [Fintype ι] {f : ι → F L} (hf : ∀ i, d.FinReg (f i)) :
    d.ProbeAt e f p q := by
  choose l hl using fun i => (hf i).simple.levels
  let A : (Σ i, Fin (l i).n) → L := fun ⟨i,j⟩ => cut (f i) ((l i) j.succ)
  let g := fun j => indic (A j)
  let r : d.Expansion f (indic ⊤) g := {
    c := fun i => (l i).lo
    w := fun i => (l i).jump
    nonneg := fun i j => ((l i).jump_pos j).le
    fd_eq := fun i => by
      refine Form.ext_probe fun p => ?_
      simp only [g, map_add, map_sum, map_smul, smul_eq_mul, hd.fd_indic]
      rw [← (hd.adm (hf i)).fd_test, fd_eq_spread]
      exact (hl i).spread_eq (hd.test p.sq_nonneg).deg_bot
    pair_eq := fun i x => by
      rw [indic_top, pair_anchor_left, one_mul]
      exact (hl i).pair_eq x
  }
  refine r.probeAt hd ?_
  have hA : ∀ j, d.Reg (A j) := fun ⟨i,_⟩ => (hf i).reg _
  rw [show prepend (indic ⊤) g = fun j => indic (prepend ⊤ A j) from
    funext fun j => by cases j <;> rfl]
  exact h (prepend_all hd.top hA)

end Deg
/-! ## Comparisons and density -/

namespace Deg

/-- Single comparison inequality, formulated in real energies assuming
growth. -/
def Comparison (d : Deg L (Form v)) (e : Euler v) (f : ι → F L)
    (a b z : Side v ι) (k : ℝ) : Prop :=
  (d.side f a).s + d.adjust e f a b z k ≤ (d.side f (a+b)).s

variable {d : Deg L (Form v)} {e : Euler v} {f : ι → F L}

open Topology

/-- Closure rule: both sides can vary as long as their sum is
perturbed upwards. -/
theorem Comparison.limit {a b z : Side v ι} {J : Type*} {l : Filter J} [l.NeBot]
    {A C Z : J → Side v ι} {k : ℝ} (hd : d.EGrowth) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : Tendsto A l (𝓝 a)) (hC : Tendsto C l (𝓝 b)) (hZ : Tendsto Z l (𝓝 z))
    (h : ∀ᶠ j in l, 0 ≤ A j ∧ a+b ≤ A j + C j ∧ d.Comparison e f (A j) (C j) (Z j) k) :
    d.Comparison e f a b z k := by
  have ht := hd.tendsto_s_side_above f (add_nonneg ha hb)
    (h.mono fun _ hj => hj.2.1) (hA.add hC)
  have hu : Tendsto (fun j => d.adjust e f (A j) (C j) (Z j) k) l
      (𝓝 (d.adjust e f a b z k)) := by
    unfold adjust cross
    refine Tendsto.sub ?_ (tendsto_const_nhds.mul ?_)
    · apply tendsto_payment _ _ _ hA hC <;> intros <;> exact tendsto_const_nhds
    · apply tendsto_payment _ _ _ hZ hZ <;> intros <;> exact tendsto_const_nhds
  refine (le_sub_iff_add_le).mp ((hd.side f ha).s_le_iff.mpr fun x hx => ?_)
  have hx' : d.FinReg x := hx
  refine le_of_tendsto_of_tendsto
    ((hd.adm hx').tendsto_obj_side tendsto_const_nhds hA) (ht.sub hu) ?_
  filter_upwards [h] with j hj
  exact ((hd.side f hj.1).obj_le_fin hx').trans (le_sub_iff_add_le.mpr hj.2.2)

/-- Wide probe comparisons: a probe square on the first side, the
second test allowed larger than a probe square. -/
def Wide (d : Deg L (Form v)) (e : Euler v) (f : ι → F L) (p : Probe v) : Prop :=
  ∀ (q : Probe v) ⦃m n z : ι → ℝ⦄, Coeff m n z →
    ∀ ⦃Y⦄, q.sq ≤ Y → d.Comparison e f (p.sq, m) (Y, n) (p.xy q, z) (p.k q)

theorem Wide.forward_mixed (h : ∀ p, d.Wide e f p) :
    d.Forward e f ∧ d.Mixed e f := by
  refine ⟨?_, fun p q _ _ _ hc => h p q hc le_rfl⟩
  rintro p m hm ⟨Y,n⟩ hb
  obtain ⟨hY,hn⟩ : 0 ≤ Y ∧ 0 ≤ n := hb
  let q := (0 : ℝ) • p
  have hq : q.sq ≤ Y := by simpa [q, Probe.sq_smul] using hY
  simpa only [Pure, Comparison, adjust_test] using h p q (.pure hm hn) hq

/-- Probe optimizer bounds imply wide comparisons. -/
theorem ProbeAt.wide (hd : d.EGrowth) {p : Probe v}
    (h : ∀ q, d.ProbeAt e f p q) : d.Wide e f p := by
  intro q m n z hc Y hY
  obtain ⟨u, hu, ho, hle⟩ := h q hc
  let a : Side v ι := (p.sq, m)
  have ha : 0 ≤ a := ⟨p.sq_nonneg, hc.left⟩
  have hb : (0 : Side v ι) ≤ (Y,n) := ⟨q.sq_nonneg.trans hY, hc.right⟩
  have hfu := (hd.side f ha).opt_eq ho
  have hExtra (b : Side v ι) (hb : 0 ≤ b) :
      d.cross e f a b ≤ (d.side f b).fd u := by
    induction b, hb using Side.psd_induction with
    | probe q n hn =>
      obtain ⟨u', -, ho', hle'⟩ := h q (.pure hc.left hn)
      rw [adjust_test] at hle'
      rw [← hfu, (hd.side f ha).opt_eq ho']
      exact hle'
    | add _ _ _ _ ih ih' =>
      rw [map_add, hu.fd_side_add]
      exact add_le_add ih ih'
  refine le_trans (add_le_add le_rfl ?_) (hd.s_ge_of_opt hb ha hu ho)
  let b : Side v ι := (Y - q.sq, 0)
  rw [show (Y,n) = b + (q.sq, n) by simp [b]]
  rw [hu.fd_side_add, adjust, map_add, add_sub_assoc]
  exact add_le_add (hExtra b ⟨sub_nonneg.mpr hY, le_rfl⟩) hle

private theorem continuous_xy_left (i : B) (q : Probe v) :
    Continuous fun x => (Probe.mk i x).xy q := by
  obtain ⟨j,y⟩ := q
  by_cases h : i = j
  · subst j
    simpa [Probe.xy] using
      (Form.continuous_xy (i := i) (v := v) continuous_id (continuous_const (y := y)))
  · simp only [Probe.xy, dite_eq_right h]
    exact continuous_const

/-- Wide comparisons extend by density in the first probe. In
passing to the limit, enlarge the second test slightly so as to
perturb the sum upward. -/
theorem Wide.dense (hd : d.EGrowth) {i : B}
    (h : Dense {x | d.Wide e f ⟨i,x⟩}) (x : v i → ℝ) :
    d.Wide e f ⟨i,x⟩ := by
  obtain ⟨g, hg, hlim⟩ := mem_closure_iff_seq_limit.mp (h x)
  intro q m n z hc Y hY
  let p : Probe v := ⟨i,x⟩
  let P : ℕ → Probe v := fun j => ⟨i, g j⟩
  have hs : Tendsto (fun j => (P j).sq) atTop (𝓝 p.sq) :=
    ((Form.continuous_sq v i).tendsto x).comp hlim
  have hx : Tendsto (fun j => (P j).xy q) atTop (𝓝 (p.xy q)) :=
    ((continuous_xy_left i q).tendsto x).comp hlim
  let C := fun j => Y + ‖p.sq - (P j).sq‖ • (1 : Form v)
  have hy : Tendsto C atTop (𝓝 Y) := by
    simpa only [sub_self, norm_zero, zero_smul, add_zero] using
      (tendsto_const_nhds (x := Y)).add
        (((tendsto_const_nhds (x := p.sq)).sub hs).norm.smul
          (tendsto_const_nhds (x := (1 : Form v))))
  refine Comparison.limit (A := fun j => ((P j).sq, m)) (C := fun j => (C j, n))
    (Z := fun j => ((P j).xy q, z))
    hd ⟨p.sq_nonneg, hc.left⟩ ⟨q.sq_nonneg.trans hY, hc.right⟩
    (hs.prodMk_nhds tendsto_const_nhds)
    (hy.prodMk_nhds tendsto_const_nhds)
    (hx.prodMk_nhds tendsto_const_nhds) (Eventually.of_forall fun j => ?_)
  have hj : p.sq + Y ≤ (P j).sq + C j := by
    rw [show (P j).sq + C j = (‖p.sq - (P j).sq‖ • (1 : Form v) + (P j).sq) + Y by
      dsimp only [C]; abel]
    exact add_le_add (sub_le_iff_le_add.mp (Form.le_norm_one _)) le_rfl
  have hw : d.Wide e f (P j) := hg j
  have hyj : Y ≤ C j := le_add_of_nonneg_right (smul_nonneg (norm_nonneg _) zero_le_one)
  exact ⟨⟨(P j).sq_nonneg, hc.left⟩, ⟨hj, le_rfl⟩, hw q hc (hY.trans hyj)⟩

/-- It suffices to prove the probe-pair optimizer bound for a dense
set of first probes in each block, on indicator charging lists. -/
theorem EGrowth.dense_indicator (hd : d.EGrowth) (he : e.IsSymm)
    (h : ∀ i : B, Dense {x : v i → ℝ |
      ∀ (q : Probe v) {J : Type} [Fintype J] {A : J → L}, (∀ j, d.Reg (A j)) →
        d.ProbeAt e (fun j => indic (A j)) ⟨i,x⟩ q}) :
    d.EI e := by
  refine hd.ei_of_forward he ?_
  intro ι _ f hf
  refine Wide.forward_mixed ?_
  rintro ⟨i,x⟩
  refine Wide.dense hd ((h i).mono ?_) x
  intro x hx
  exact ProbeAt.wide hd (fun q => ProbeAt.of_indicator hd (hx q) hf)

end Deg
end OAI.NumberTheory.BSD.RADCOM
