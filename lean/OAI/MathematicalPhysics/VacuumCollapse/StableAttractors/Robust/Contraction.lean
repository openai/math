module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Extend
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRMonoDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Singular -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.LinearBlock.FIRRobust -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRCylinder -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcNorm2 -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntTorusAlg -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPlancherel -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierHaar

-- internal

/-!
# Inheritance of low-level monodromy contraction

For a harness pair, stability of the limit (with level 1 decay)
and convergence of channels (actuators measured in slice L²) imply
uniform contraction and stability along the sequence:
`Harness.contraction`, `Harness.stable`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust

open scoped Accelerate FastAdditive

noncomputable section
set_option autoImplicit false

open Wave MeasureTheory Set

variable {ι : Type} [Fintype ι]

@[expose] public section

/-- Channel convergence on the cylinder: continuous convergence of sensors;
actuators in slice L², uniformly through the interval. -/
structure LFConv (D : Set (X 3)) (t u : ℝ) (f : ℋ (LF ι)) (g : LF ι) : Prop where
  sensor {x : ℋ (X 4)} {y : X 4} :
    Ev (x ∈ cyl D t u) → Cv x y → Cv (f.sensor x) (g.sensor y)
  act (r : ℋ ℝ) : Ev (r ∈ Icc t u) →
    Cv (norm2 (volume.restrict D) (slice f.act r - slice g.act r)) 0

end

-- begin internal

/-!
Take the extensions promised by the harness for the free equation. For
channels, do not inadvertently need uniform convergence of operator
coefficients: actuators can be taken zero outside the cylinder (then
periodized), sensors unchanged; torus channel convergence for actuators
at the energy level is then just slice L² convergence. The resulting
torus blocks are domain-valid. Robust propagation via Singular yields
robust convergence of the blocks. Monodromy equals the compressed
operator, so conclude by the abstract FIR robust contraction theorem.
-/
namespace Roll

open Filter Torus

variable {bc : Boundary} {D : Set (X 3)} {t u : ℝ}

lemma bd {f : X 3 → ι → ℝ} (hp : Per f) (hc : Continuous f) : Bd 0 f (norm2 (μ 3) f) := by
  refine bd_of_proj hp hc (fun L hL => ?_)
  exact (bd_fc_iff (memLp_μ (by fun_prop) 2)).mpr
    (norm2_mono (memLp_μ hc 2) (fun x => by simpa using L.le_of_opNorm_le hL (f x)))

structure OK (D : Set (X 3)) (t u : ℝ) (f : LF ι) : Prop where
  domain : CylDomain D
  lt : t < u
  valid : f.Valid 200 (cyl D t u)
  inside : closure ({x | f.act x ≠ 0} ∩ cyl D t u) ⊆ interior (cyl D t u)

structure Wrap (D : Set (X 3)) (t u : ℝ) (f : LF ι) (g : X 4 → ι → ℝ) : Prop where
  valid : (LF.mk f.sensor g).Valid 200 (slab (Icc t u))
  per (r) : Per (slice g r)
  match_act : EqOn g f.act (cyl D t u)
  off : ∀ x ∈ slab (Icc t u), x.tail ∉ orbit D → g x = 0

def wrap (D : Set (X 3)) (t u : ℝ) (f : LF ι) : LF ι :=
  ⟨f.sensor, Classical.epsilon (Wrap D t u f)⟩

lemma mass_cont {F : ℝ → X 3 → ι → ℝ}
    (hc : Continuous (fun p : Icc t u × X 3 => F p.1 p.2)) :
    ContinuousOn (fun r => norm2 (μ 3) (F r)) (Icc t u) := by
  let Z := closure (cube 3)
  have hz : IsCompact Z := (isBounded_cube _).isCompact_closure
  have he : (μ 3).restrict Z = μ 3 := by
    rw [μ, Measure.restrict_smul, Measure.restrict_restrict hz.measurableSet,
      inter_eq_self_of_subset_right subset_closure]
  rw [continuousOn_iff_continuous_domRestrict, ← he]
  exact (continuous_parametric_integral_of_continuous (hc.norm.pow 2) hz).sqrt

namespace OK

variable {f : LF ι} (hf : OK D t u f) {r : ℝ}
include hf

lemma wrapped : Wrap D t u f (wrap D t u f).act := by
  apply Classical.epsilon_spec
  obtain ⟨g, v, m, p, o⟩ := LF.Valid.extend (k := 200) hf.domain hf.lt hf.valid hf.inside
  exact ⟨g, v, p, m, o⟩

lemma on : ContinuousOn (wrap D t u f).act (slab (Icc t u)) :=
  fun _ hx => (hf.wrapped.valid.actCD _ hx).continuousAt.continuousWithinAt

lemma cont : Continuous (fun p : Icc t u × X 3 => slice (wrap D t u f).act p.1 p.2) :=
  hf.on.comp_continuous (by fun_prop) (by
    rintro ⟨r, x⟩; change X.cons _ _ 0 ∈ Icc t u; simp)

lemma slice_cont (hr : r ∈ Icc t u) : Continuous (slice (wrap D t u f).act r) :=
  hf.cont.comp (f := fun x => ((⟨r, hr⟩ : Icc t u), x)) (by fun_prop)

lemma seen {x} (hx : f.sensor x ≠ 0) : x ∈ interior (cyl D t u) :=
  hf.valid.sensorSupp (subset_closure hx)

lemma outside {x} (hx : x ∉ cyl D t u) : f.sensor x = 0 :=
  not_ne_iff.mp (fun h => hx (interior_subset (hf.seen h)))

lemma tor : (wrap D t u f).TorValid t u 1 where
  sensorCont := hf.valid.sensorCD.continuous.continuousOn
  sensorSupp _ _ h := hf.domain.cube (interior_subset (hf.seen h)).2
  actCont := hf.on
  actSlices := by
    obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn (mass_cont hf.cont)).bddAbove
    refine ⟨C, fun r hr => ?_⟩
    rw [sub_self]
    exact (bd (hf.wrapped.per r) (hf.slice_cont hr)).mono (hC ⟨_, hr, rfl⟩)
  delay x y _ hx := hf.wrapped.valid.delay x (subset_closure hx) y

lemma sub {x : X 3} (hx : x ∈ cube 3) (hr : r ∈ Icc t u) :
    slice (wrap D t u f).act r x = D.indicator (slice f.act r) x := by
  by_cases h : x ∈ D
  · rw [indicator_of_mem h]; exact hf.wrapped.match_act (by simpa [cyl, h] using hr)
  rw [indicator_of_notMem h]
  apply hf.wrapped.off _ (by simpa [slab] using hr)
  rw [X.tail_cons]
  rw [← orbit_inter_cube (hf.domain.cube.trans interior_subset)] at h
  exact fun e => h ⟨e, hx⟩

def factor := √(ENNReal.ofReal (cvol 3)).toReal

lemma eq {g : LF ι} (hg : OK D t u g) (hr : r ∈ Icc t u) :
    norm2 (μ 3) (slice (wrap D t u f).act r - slice (wrap D t u g).act r) =
    factor * norm2 (volume.restrict D) (slice f.act r - slice g.act r) := by
  rw [μ, norm2_smul_measure, factor]
  congr 1
  have e : volume.restrict D = (volume.restrict (cube 3)).restrict D := by
    rw [Measure.restrict_restrict hf.domain.compact.measurableSet,
      inter_eq_self_of_subset_left (hf.domain.cube.trans interior_subset)]
  rw [e, ← norm2_indicator hf.domain.compact.measurableSet]
  apply norm2_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_cube _)] with x hx
  rw [Pi.sub_apply, hf.sub hx hr, hg.sub hx hr]
  rw [indicator_sub', Pi.sub_apply]

end OK

lemma diff_bd {f g : LF ι} (hf : OK D t u f) (hg : OK D t u g)
    {r p} (hr : r ∈ Icc t u) (hp : p ∈ Icc t u) :
    let h := slice (wrap D t u f).act r - slice (wrap D t u g).act p
    Bd 0 h (norm2 (μ 3) h) :=
  bd ((hf.wrapped.per r).sub (hg.wrapped.per p))
    ((hf.slice_cont hr).sub (hg.slice_cont hp))

lemma tor_cv {f : ℋ (LF ι)} {g : LF ι} (h : LFConv D t u f g)
    (hf : Ev (OK D t u f)) (hg : OK D t u g) :
    LF.TorCv 1 t u (wrap D t u f) (wrap D t u g) where
  sensor x y _ hx := by
    by_cases he : Ev (x ∈ cyl D t u)
    · exact h.sensor he hx
    · refine ((hg.valid.sensorCD.continuous.tendsto y).comp hx).congr' ?_
      change Ev (g.sensor x = f.sensor x)
      evt [hf, Ev.not_iff.mpr he] with hf he
      exact (hg.outside he).trans (hf.outside he).symm
  act r p hr hc ε he := by
    have hp := isClosed_Icc.mem_of_tendsto hc hr
    let F := slice (wrap D t u g).act
    have high := (h.act r hr).const_mul OK.factor
    have low : Cv (norm2 (μ 3) (F r - F p)) (norm2 (μ 3) (F p - F p)) :=
      (mass_cont (F := fun q => F q - F p) (hg.cont.sub
        ((hg.slice_cont hp).comp continuous_snd)) p hp).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hc, hr⟩)
    have small : Ev (OK.factor * norm2 (volume.restrict D) (slice f.act r - slice g.act r)
        + norm2 (μ 3) (F r - F p) < ε) :=
      (high.add low).eventually (gt_mem_nhds (by simpa))
    evt [hf, hr, small]
    have hb := (diff_bd hf hg hr hr).add (diff_bd hg hg hr hp)
    rw [sub_add_sub_cancel, hf.eq hg hr] at hb
    rw [sub_self]
    exact hb.mono small.le

open Wave.LinearBlock

def extend (D : Set (X 3)) (t u : ℝ) (b : LinearBlock ι) (L : LinearEq ι) :
    LinearBlock ι := ⟨L, b.channels.map (wrap D t u)⟩

structure Valid (bc : Boundary) (D : Set (X 3)) (t u : ℝ)
    (b : LinearBlock ι) (L : LinearEq ι) : Prop where
  base : b.CylValid 200 bc D t u
  int : b.Internal (cyl D t u)
  agree : EqOn L b.eqn (cyl D t u)
  valid : L.Valid .raw (Icc t u) 1

namespace Valid

variable {b : LinearBlock ι} {L : LinearEq ι} (hb : Valid bc D t u b L)
include hb

lemma ok (f) (hf : f ∈ b.channels) : OK D t u f :=
  ⟨hb.base.domain, hb.base.lt, hb.base.channels _ hf, hb.int _ hf⟩

lemma dom : (extend D t u b L).DomValid 1 bc D t u where
  le := hb.base.lt.le
  level := le_rfl
  eqn := hb.valid
  channels := List.forall_mem_map.mpr fun _ hf => (hb.ok _ hf).tor
  domain := hb.base.domain
  sensor := List.forall_mem_map.mpr fun _ hf _ _ ne =>
    ((interior_cyl ..).le ((hb.ok _ hf).seen ne)).2
  act _ := List.forall_mem_map.mpr fun _ hf => (hb.ok _ hf).wrapped.off
  outflow := hb.base.barrier.outflow hb.base.domain
    (fun _ hx => congrArg (·.p) (hb.agree hx)) (by
      obtain ⟨_, _, h⟩ := hb.valid
      exact fun r hr x k => congrArg (·.p) ((h.high rfl r hr).1.per x k))

lemma mono : b.mono 1 bc D t u = (extend D t u b L).compressed 1 bc D t u :=
  CylValid.mono_eq hb.base (k := 200) le_rfl le_rfl (by norm_num) hb.dom
    ⟨hb.agree.symm, List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr
      (fun f hf => ⟨rfl, (hb.ok f hf).wrapped.match_act.symm⟩))⟩

end Valid

lemma prod_pow (b : LinearBlock ι) (n : ℕ) :
    product 1 bc D t u (fun _ => b) n = b.compressed 1 bc D t u ^ n := by
  induction n with
  | zero => rw [product, pow_zero]
  | succ n ih => rw [product, pow_succ', ih]

end Roll

open Roll Filter Wave.LinearBlock

-- end internal

public section

namespace Harness

variable [DecidableEq ι] {K : Scale} {bc : Boundary} {D : Set (X 3)} {P : ℝ}
  {z : ℋ (LinearBlock ι)} {b : LinearBlock ι} {a : ℋ (LinearEq ι)} {L : LinearEq ι}
  (h : Harness K bc D P z b a L)
  (channels : CvList (LFConv D 0 P) z.channels b.channels)
  (hd : b.CylDecay 100 D 0 P 1) (hs : b.Stable 1 bc D 0 P)
include h channels hd hs

theorem contraction {q : ℝ} (hq : 0 < q) :
    ∃ n : ℕ, 0 < n ∧ Ev (‖z.mono 1 bc D 0 P ^ n‖ ≤ q) := /-impl-/ by
  obtain ⟨A, B, eA, eB, p, g⟩ := h.singular
  have base := h.base.valid
  have va : Ev (Roll.Valid bc D 0 P z A) := by
    evt [h.trial, eA, g.valid] with ha ea v
    exact ⟨ha.valid, ha.int, ea, v⟩
  have vb : Roll.Valid bc D 0 P b B :=
    ⟨base, h.base.int, eB, by rw [← uIcc_of_le base.lt.le]; exact g.ref.valid (by decide) ..⟩
  have dom := va.mono fun v => v.dom
  have cv : RobustCv B 1 0 P (Roll.extend D 0 P z A) (Roll.extend D 0 P b B) := by
    refine ⟨⟨CvList.map_mem _ _ channels ?_, ?_⟩, ?_⟩
    · intro _ _ conv hf hg
      exact tor_cv conv (by evt [hf, va]; exact va.ok _ hf) (vb.ok _ hg)
    · exact fun _ _ _ _ he hx hy =>
        g.star (he.mono fun h => h.2) (he.mono fun h => h.1) hy hx
    · exact fun _ => g.hf (Ev.all (left_mem_Icc.mpr base.lt.le))
        (Ev.all (right_mem_Icc.mpr base.lt.le)) tendsto_const_nhds tendsto_const_nhds
  have decay : (Roll.extend D 0 P b B).TorDecay B 1 D 0 P :=
    torDecay_of base.domain base.lt (g.ref.ready (by decide) _) (by simpa only [sub_zero])
      (fun _ _ => rfl) eB.symm hd
  rw [Stable, vb.mono] at hs
  obtain ⟨n, hn, H⟩ := ((eventually_gt_atTop 0).and
    (decay.contraction vb.dom hs q hq)).exists
  have small := H (fun _ => Roll.extend D 0 P z A) (fun _ _ => dom) (fun _ _ => cv)
  refine ⟨n, hn, ?_⟩
  evt [va, small]
  rwa [va.mono, ← Roll.prod_pow]

theorem stable : Ev (z.Stable 1 bc D 0 P) := /-impl-/ by
  obtain ⟨n, -, hc⟩ := h.contraction channels hd hs (q := 1/2) (by norm_num)
  evt [hc]
  exact ⟨n, hc.trans_lt (by norm_num)⟩

end Harness
end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust
