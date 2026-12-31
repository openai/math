module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.GentleProof.GentleRank
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Reach
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceChart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldFlashAPI

/-!
# Gentle geometry: central cone foliation

[V] B2.3, B3.3–4; also [SB] Xn2.1. Single chamber through the closed rim.

* Existence on the whole receiver region: properness for closedness;
  openness also at vertices via prompt rays.
* Uniqueness uses a minimum argument instead of covering theory.
  Look at all shots (same vertical rail, same time sense) to any
  point of a fixed cone generator segment. Minimize signed emission
  over them. A competing shot at the minimum can't be distinct:
  then it's transverse, continues to slightly shorter points
  by the nonconjugacy test, and would thus give still smaller
  emission by the contact identity.
* Therefore emission distinguishes chronology (by prompt rays), and
  emission and direction are regular off the vertex.
* Partner map: use the same prompt shortcut to find intersections;
  also treat short and long contacts. For the latter we give an
  elementary proof of uniform attraction in the north–south dynamics.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.GentleProof

set_option autoImplicit false
@[expose] public section
noncomputable section

open Ultra.Extensions

open Bichar Set Filter Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

/-- Local package for this arena only. -/
structure Stage where
  h : Sheet
  g : Met
  P : ℝ
  R : ℝ
  ξ : ℝ
  H : h.Arena g P R ξ

namespace Stage
open SmoothBranching.Extensions

inductive Way where
  | F
  | P

namespace Way

def sgn : Way → ℝ
  | .F => 1
  | .P => -1

@[simp] lemma sgn_F : F.sgn = 1 := rfl
@[simp] lemma sgn_P : P.sgn = -1 := rfl
lemma cancel (d : Way) (s : ℝ) : d.sgn * (d.sgn * s) = s := by cases d <;> simp
lemma inj (d : Way) : Function.Injective (d.sgn * ·) :=
  (show Function.LeftInverse _ _ from d.cancel).injective

lemma obtain_way {d : ℝ} (hd : d = 1 ∨ d = -1) : ∃ w : Way, d = w.sgn :=
  hd.elim (fun h => ⟨.F, h⟩) (fun h => ⟨.P, h⟩)

end Way

variable (C : Stage)

abbrev disk := shell 0 C.R
abbrev rail := C.h.Rail C.g C.R
abbrev region (d : Way) := C.h.recvRegion C.R d.sgn
abbrev Light (d : Way) := Incidence C.g C.R d.sgn
abbrev send (d : Way) := emit C.g C.R d.sgn
abbrev target (d : Way) := aim C.g C.R d.sgn

abbrev shoots (z : V 4) (p : V 3) := Through C.g C.disk (z 0) (sp z, p)
abbrev path (z : V 4) (p : V 3) := loc C.g (z 0) (sp z, p)
abbrev phaseOut (z : V 4) (p : V 3) := ray C.g (z 0) (sp z, p)
abbrev out (z : V 4) (p : V 3) (y : V 4) := pRay C.g (z 0) (sp z, p) (y 0)

/-! ## Causality in either direction -/

def J (d : Way) (z y : V 4) : Prop := match d with
  | .F => (Lor.ofSlice C.g).Causal C.disk z y
  | .P => (Lor.ofSlice C.g).Causal C.disk y z

def I (d : Way) (z y : V 4) : Prop := match d with
  | .F => (Lor.ofSlice C.g).Chron C.disk z y
  | .P => (Lor.ofSlice C.g).Chron C.disk y z

variable {C} {d : Way} {s t u : ℝ} {z y z' y' : V 4} {x p q : V 3}

set_option linter.unusedSectionVars false -- common context for cone proofs

variable [Lor.PathTheory] [ReachAPI] [TubeAPI]
    [BasinAPI] [ArenaWindowAPI] [GentleTransferAPI]

lemma setup (C : Stage) : Setup C.g 0 C.R :=
  C.H.setting.setup

lemma sliced (C : Stage) (y) (hy : y ∈ C.disk) : Sliced (C.g y) :=
  (C.setup.regular y hy).sliced

lemma good (C : Stage) : (Lor.ofSlice C.g).GoodOn C.disk :=
  Lor.goodOn_ofSlice C.sliced fun y hy =>
    (C.setup.regular y hy).cd.continuousAt.continuousWithinAt

lemma temporal (C : Stage) : (Lor.ofSlice C.g).TemporalOn (fun y => y 0) C.disk :=
  Lor.temporalOn_ofSlice C.sliced

lemma push (C : Stage) : (Lor.ofSlice C.g).PushUp C.disk :=
  by simpa only [tube_univ] using C.setup.pushUp (by infer_instance)

lemma I.weak (h : C.I d z y) : C.J d z y := by
  cases d <;> exact Lor.Chron.causal h C.good

lemma J.time (h : C.J d z y) : d.sgn * z 0 ≤ d.sgn * y 0 := by
  cases d <;> simpa using Lor.Causal.temporal_le h C.temporal

lemma J.trans (h : C.J d z y) (h' : C.J d y y') : C.J d z y' := by
  cases d
  · exact Lor.Causal.trans h h'
  · exact Lor.Causal.trans h' h

lemma I.first (h : C.I d z y) (h' : C.J d y y') : C.I d z y' := by
  cases d
  · exact C.push.left h h'
  · exact C.push.right h' h

lemma J.first (h : C.J d z y) (h' : C.I d y y') : C.I d z y' := by
  cases d
  · exact C.push.right h h'
  · exact C.push.left h' h

section Persistence

variable {α : Type} {l : Filter α} {a b : α → V 4}

lemma stable (C : Stage) :
    TendstoLocallyUniformlyOn (fun _ => C.g) C.g l (tube 0 C.R univ) :=
  TendstoUniformlyOn.tendstoLocallyUniformlyOn fun _ hs => .of_forall fun _ _ _ => refl_mem_uniformity hs

lemma chron_near (h : (Lor.ofSlice C.g).Chron C.disk z y)
    (ha : Tendsto a l (𝓝 z)) (hb : Tendsto b l (𝓝 y)) :
    ∀ᶠ i in l, a i ∈ C.disk → b i ∈ C.disk → (Lor.ofSlice C.g).Chron C.disk (a i) (b i) := by
  unfold disk at h ⊢
  rw [← tube_univ] at h ⊢
  exact C.setup.chron_limit inferInstance C.stable h ha hb

lemma I.near (h : C.I d z y)
    (ha : Tendsto a l (𝓝 z)) (hb : Tendsto b l (𝓝 y)) :
    ∀ᶠ i in l, a i ∈ C.disk → b i ∈ C.disk → C.I d (a i) (b i) := by
  cases d
  · exact chron_near h ha hb
  · exact (chron_near h hb ha).mono fun _ he hz hy => he hy hz

lemma causal_closed [l.NeBot] (h : ∀ᶠ i in l, (Lor.ofSlice C.g).Causal C.disk (a i) (b i))
    (ha : Tendsto a l (𝓝 z)) (hb : Tendsto b l (𝓝 y)) : (Lor.ofSlice C.g).Causal C.disk z y := by
  unfold disk at h ⊢
  rw [← tube_univ] at h ⊢
  exact C.setup.causal_limit isClosed_univ C.stable (.of_forall fun _ => C.setup) h ha hb

lemma closed_J [l.NeBot] (h : ∀ᶠ i in l, C.J d (a i) (b i))
    (ha : Tendsto a l (𝓝 z)) (hb : Tendsto b l (𝓝 y)) : C.J d z y := by
  cases d
  · exact causal_closed h ha hb
  · exact causal_closed h hb ha

end Persistence

lemma in_disk (hy : C.h.gap y < 0) : y ∈ C.disk :=
  ⟨rad_nonneg _, (C.H.inside_radius hy.le).le⟩

lemma region_gap (hy : C.h.gap y < 0) : y ∈ C.region d :=
  ⟨in_disk hy, fun _ => hy⟩

@[simp] lemma region_F : C.region .F = C.disk := by
  norm_num [region, recvRegion, disk]

lemma gap_P (hy : y ∈ C.region .P) : C.h.gap y < 0 :=
  hy.2 rfl

lemma rail_zone (hx : C.rail x) (s) : tx s x ∈ C.region d :=
  region_gap (hx s).gap

lemma rail_disk (hx : C.rail x) (s) : tx s x ∈ C.disk :=
  in_disk (hx s).gap

lemma vertical (hx : C.rail x) (hs : s < t) :
    (Lor.ofSlice C.g).Chron C.disk (tx s x) (tx t x) := by
  refine Lor.Chron.of_deriv (q := fun t => tx t x) hs ?_ (fun t _ => rail_disk hx t) ?_
  · exact fun _ _ => contDiffAt_id.tx contDiffAt_const
  · intro t _
    rw [((hasDerivAt_id' t).tx (hasDerivAt_const ..)).deriv]
    exact (hx t).time

lemma vertical_I (hx : C.rail x) (hs : d.sgn * s < d.sgn * t) :
    C.I d (tx s x) (tx t x) := by
  cases d <;> exact vertical hx (by simpa using hs)

/-! ## Incidence -/

namespace Light

variable (h : C.Light d z p y)
include h

lemma run : C.path z p (y 0) = y := by
  rw [path, loc, h.pos, tx_sp]

lemma proj : (C.out z p y).1 = sp y :=
  h.pos

lemma time : d.sgn * z 0 ≤ d.sgn * y 0 :=
  sub_nonneg.mp (by rw [← mul_sub]; exact h.sign)

lemma time_ne (hne : y ≠ z) : y 0 ≠ z 0 := by
  intro he
  have r := h.run
  simp only [he, path, loc_self, tx_sp] at r
  exact hne r.symm

lemma strict (hne : y ≠ z) : d.sgn * z 0 < d.sgn * y 0 :=
  h.time.lt_of_ne' fun he => h.time_ne hne (d.inj he)

lemma sp_ne (hx : C.rail (sp z)) (hne : y ≠ z) : sp y ≠ sp z :=
  h.pos ▸ hx.vertex.no_self p h.unit (y 0) (h.time_ne hne) h.through

lemma goes : C.J d z y := by
  have ht := h.time
  rw [← h.run]
  cases d
  · have r := ray_future h.through (by simpa using ht)
    simpa only [tx_sp] using! r
  · have r := ray_past h.through (by simpa using ht)
    simpa only [tx_sp] using! r

lemma back :
    pRay C.g (y 0) (C.out z p y) (z 0) = (sp z, p) :=
  h.through.lives.p_back.trans (by simp only [normed, rescale, h.unit, inv_one, one_smul])

end Light

lemma region_before (hy' : y' ∈ C.region d)
    (hc : (Lor.ofSlice C.g).Causal C.disk y y') : y ∈ C.region d :=
  ⟨hc.left_mem, fun hd =>
    (C.H.setting.valid.gap_causal C.H.setting.facing hc).1 (hy'.2 hd)⟩

lemma Light.receives (h : C.Light d z p y) (hx : C.rail (sp z)) : y ∈ C.region d := by
  cases d
  · rw [region_F]
    exact Lor.Causal.right_mem h.goes
  · exact region_before (region_gap hx.vertex.gap) h.goes

lemma light_path (hp : rad p = 1) (ht : C.shoots z p t)
    (hs : d.sgn * z 0 ≤ d.sgn * t) :
    C.Light d z p (C.path z p t) :=
  ⟨hp, by rw [mul_sub]; exact sub_nonneg.mpr hs, ht, (sp_loc ..).symm⟩

lemma Way.between (d : Way) {a b c : ℝ} (hab : d.sgn * a ≤ d.sgn * b)
    (hac : c ∈ uIcc a b) : d.sgn * a ≤ d.sgn * c ∧ d.sgn * c ≤ d.sgn * b := by
  cases d
  · simp at hab
    simpa only [Way.sgn_F, one_mul] using! (uIcc_of_le hab ▸ hac : c ∈ Icc a b)
  · simp at hab
    rw [uIcc_of_ge hab] at hac
    simpa using And.intro hac.2 hac.1

lemma Light.sub (h : C.Light d z p y) (ht : t ∈ uIcc (z 0) (y 0)) :
    C.Light d z p (C.path z p t) :=
  light_path h.unit (h.through.sub ht) (d.between h.time ht).1

lemma Light.aligned {d' : Way} (h : C.Light d z p y) (h' : C.Light d' z' q y)
    (he : C.out z p y = C.out z' q y) :
    C.shoots z p (z' 0) ∧ C.out z p z' = (sp z', q) := by
  have ht : C.shoots z p (z' 0) :=
    h.through.p_iff.mp (by simpa only [← he] using! h'.through.p_rev)
  refine ⟨ht, (h.through.lives.p_comp ht.lives).symm.trans ?_⟩
  change pRay _ _ (C.out ..) _ = _
  rw [he, h'.back]

lemma Light.aligned_same (h : C.Light d z p y) (h' : C.Light d z' q y)
    (hx : C.rail (sp z)) (hx' : sp z' = sp z)
    (he : C.out z p y = C.out z' q y) :
    z' 0 = z 0 ∧ q = p := by
  obtain ⟨ht, ho⟩ := h.aligned h' he
  have ht' : z' 0 = z 0 := by
    by_contra hn
    exact hx.vertex.no_self p h.unit _ hn ht ((congrArg Prod.fst ho).trans hx')
  have e := h'.back
  rw [ht', ← he, h.back] at e
  exact ⟨ht', congrArg Prod.snd e.symm⟩

lemma prompt (hc : C.J d z y) (hn : ¬ C.I d z y) : ∃ p, C.Light d z p y := by
  have ht : 0 ≤ d.sgn * (y 0 - z 0) := by rw [mul_sub]; exact sub_nonneg.mpr hc.time
  cases d
  · obtain ⟨p, hp, hr, he⟩ := C.setup.prompt hc hn
    have h : C.Light .P y p z :=
      ⟨hp, by simpa only [Way.sgn_P, neg_one_mul, neg_sub, Way.sgn_F, one_mul] using ht, hr, he⟩
    refine ⟨_, hr.lives.rad_pRay, ht, ?_, ?_⟩
    · rw [← h.proj]
      exact hr.p_rev
    · rw [← h.proj]
      exact congrArg Prod.fst h.back
  · obtain ⟨p, hp, hr, he⟩ := C.setup.prompt hc hn
    exact ⟨p, hp, ht, hr, he⟩

/-- Latest (signed) causal vertex is prompt, hence gives incidence. -/
lemma extreme (hx : C.rail x) (hc : C.J d (tx s x) y) :
    ∃ t p, C.Light d (tx t x) p y ∧ d.sgn * s ≤ d.sgn * t ∧ ¬ C.I d (tx t x) y := by
  let S := {r | C.J d (tx (d.sgn * r) x) y}
  have hs : d.sgn * s ∈ S := by
    simpa only [S, mem_ofPred, d.cancel]
  have hb : BddAbove S :=
    ⟨d.sgn * y 0, fun r (hr : C.J _ _ _) =>
      (d.cancel _).symm.le.trans hr.time⟩
  have hmap (r : ℝ) : ContinuousAt (fun r => tx (d.sgn * r) x) r :=
    (continuousAt_const.mul continuousAt_id).tx continuousAt_const
  have hcl : IsClosed S := by
    apply isClosed_iff_clusterPt.mpr
    intro r hr
    have : (𝓝[S] r).NeBot := hr
    exact closed_J self_mem_nhdsWithin (hmap r).continuousWithinAt tendsto_const_nhds
  have hm : C.J d (tx (d.sgn * sSup S) x) y :=
    hcl.csSup_mem ⟨_, hs⟩ hb
  have hy : y ∈ C.disk := by
    cases d
    · exact Lor.Causal.right_mem hc
    · exact Lor.Causal.left_mem hc
  have hn : ¬ C.I d (tx (d.sgn * sSup S) x) y := by
    intro h
    have he := h.near (hmap (sSup S)) tendsto_const_nhds
    obtain ⟨t, ht', ht⟩ := (eventually_mem_nhdsWithin.and (he.filter_mono
      (nhdsWithin_le_nhds (s := Ioi (sSup S))))).exists
    exact not_le.mpr ht' (le_csSup hb (ht (rail_disk hx _) hy).weak)
  obtain ⟨p, hp⟩ := prompt hm hn
  exact ⟨_, p, hp, by rw [d.cancel]; exact le_csSup hb hs, hn⟩

/-! ## Properness of the cone parametrization -/

lemma freeze (C : Stage) (τ : Hy ℝ) :
    ∃ a, ArenaWindow C.R C.h C.g Corr.unit τ (C.h.shift a) (Bichar.shift a C.g) :=
  C.H.fixed.recenter ⟨C.P, .of_forall
    ⟨_, le_rfl, C.H.setting.valid, C.H.setting.periodic, rfl⟩⟩ τ

lemma rolls (C : Stage) : Rolls C.R C.h C.g Corr.unit where
  target := .of_forall ⟨_, _, C.H, rfl⟩
  freeze τ := by obtain ⟨_, hw⟩ := C.freeze τ; exact ⟨_, _, hw⟩

section
variable {X D : Hy (V 3)} {Z Y : Hy (V 4)} {T : Hy ℝ}

lemma near_sp (hy : Near (𝓝 y) Y) : Near (𝓝 (sp y)) (sp Y) :=
  hy.map_nhds continuous_sp.continuousAt

lemma closed (hz : Near (𝓝 z) Z) (hp : Near (𝓝 p) D) (hy : Near (𝓝 y) Y)
    (h : Ev (C.Light d Z D Y)) : C.Light d z p y := by
  have hu : rad p = 1 := (hp.map_nhds continuous_rad.continuousAt).unique
    ((Near.const 1).congr (h.mono fun h => h.unit.symm))
  have hs := NearTime.zero (hz.apply 0)
  have he := (near_sp hz).prodMk hp
  have ht := NearTime.zero (hy.apply 0)
  have hh := pass_through C.H.fixed.toShellWindow (unit_ne hu) hs he ht (h.mono fun h => h.through)
  refine ⟨hu, ?_, hh, ?_⟩
  · exact (Near.const 0).le
      ((Near.const d.sgn).mul ((hy.apply 0).sub (hz.apply 0))) (h.mono fun h => h.sign)
  · obtain ⟨_, hi, hw⟩ := C.H.fixed.window
    exact ((near_ray hw hs he ht (hh.mono hi)).fst.congr (h.mono fun h => h.pos)).unique (near_sp hy)

lemma duration (hx : C.rail x) (hz : Near (𝓝 x) (sp Z))
    (h : Ev (C.Light d Z D Y)) :
    (∃ r, Near (𝓝 r) (Y 0 - Z 0)) ∨
    (d = .P ∧ Near (𝓝 0) (C.h.defect (Y 0) (C.out Z D Y))) := by
  obtain ⟨a, hw⟩ := C.freeze (Z 0)
  obtain ⟨_, hu, hp⟩ := near_angle (h.mono fun h => h.unit)
  have tail := C.rolls.tail hw (NearTime.center (Z 0)).near (hz.prodMk hp)
    (h.mono fun h => in_shell.mp h.through.start) (unit_ne hu)
  rcases time_tri (Y 0 - Z 0) with ht|ht|ht
  · right
    refine ⟨?_, tail.defect _ ht⟩
    cases d
    · obtain ⟨_, h, hlt⟩ := (h.and (ht.ev (eventually_lt_atBot 0))).exists
      exact (hlt.not_ge (by simpa using h.sign)).elim
    rfl
  · have hg := ((rail_shift _ _ a ..).mpr hx 0).gap
    exact (tail.short (of_gap_ne hg.ne) _ ht (h.mono fun h => h.through)).elim
  · exact .inl ht

lemma horizon_limit (hy : Near (𝓝 y) Y) (h : Ev (C.Light d Z D Y))
    (hw : Near (𝓝 0) (C.h.defect (Y 0) (C.out Z D Y))) :
    C.h.gap y = 0 ∧ ∃ e, On C.h C.g (y 0) e ∧ Near (𝓝 e) (C.out Z D Y) ∧ e.1 = sp y := by
  have hv := C.H.setting.valid
  obtain ⟨e, he, hn⟩ := on_limit (tracks_self hv) (.zero (hy.apply 0)) hv hw
  have hx := (hn.fst.congr (h.mono fun h => h.proj)).unique (near_sp hy)
  refine ⟨?_, _, he, hn, hx⟩
  rw [← tx_sp y, ← hx]
  exact (gap_defect ..).trans (congrArg Prod.fst he.defect)

lemma proper (hx : C.rail x) (hy : y ∈ C.region d)
    (hX : Near (𝓝 x) X) (hY : Near (𝓝 y) Y)
    (h : Ev (C.Light d (tx T X) D Y)) :
    ∃ s p, C.Light d (tx s x) p y ∧ Near (𝓝 s) T ∧ Near (𝓝 p) D := by
  rcases duration hx (by simpa only [sp_tx]) h with ⟨r, hr⟩ | ⟨rfl, hw⟩
  · obtain ⟨p, _, hp⟩ := near_angle (h.mono fun h => h.unit)
    have ht : Near (𝓝 (y 0 - r)) T := by
      simpa only [sub_sub_cancel] using! ((hY.apply 0).sub hr)
    exact ⟨_, p, closed (near_tx ht hX) hp hY h, ht, hp⟩
  · exact False.elim ((gap_P hy).ne (horizon_limit hY h hw).1)

end

/-! ## Coverage -/

def Lit (C : Stage) (d : Way) (x : V 3) (y : V 4) := ∃ s p, C.Light d (tx s x) p y

lemma lit (hx : C.rail x) (hc : C.J d (tx s x) y) : C.Lit d x y := by
  obtain ⟨_, _, h, _⟩ := extreme hx hc
  exact ⟨_, _, h⟩

lemma lit_near (hx : C.rail x) (hy : y ∈ C.region d)
    {Y : Hy (V 4)} (hY : Near (𝓝 y) Y) (hm : Ev (Y ∈ C.disk)) :
    Ev (C.Lit d x Y = C.Lit d x y) := by
  by_cases h : C.Lit d x y
  · obtain ⟨s, p, hp⟩ := h
    obtain ⟨a, ha⟩ := exists_lt (d.sgn * s)
    have hlt : d.sgn * (d.sgn * a) < d.sgn * s := (d.cancel a).trans_lt ha
    have hi := ((vertical_I hx hlt).first hp.goes).near tendsto_const_nhds hY.tendsto
    filter_upwards [hi, hm] with i hi hm
    exact propext (iff_of_true (lit hx (hi (rail_disk hx _) hm).weak) ⟨_, _, hp⟩)
  · have hn : Ev (¬ C.Lit d x Y) := by
      refine ev_not.mpr fun he => ?_
      obtain ⟨_, he⟩ := ev_exists.mp he
      obtain ⟨_, he⟩ := ev_exists.mp he
      obtain ⟨_, _, hv, _⟩ := proper hx hy (.const x) hY he
      exact h ⟨_, _, hv⟩
    exact hn.mono fun hn => propext (iff_of_false hn h)

lemma radially {t : ℝ} (hy : y ∈ C.region d) (ht : t ∈ Icc (0 : ℝ) 1) :
    tx (y 0) (t • sp y) ∈ C.region d := by
  rcases ht.1.eq_or_lt with rfl | hpos
  · rw [zero_smul]
    exact region_gap (gap_zero_pos C.H.setting.valid _)
  have hl : rad (t • sp y) ≤ rad (sp y) := by
    rw [rad_smul, abs_of_pos hpos]
    exact mul_le_of_le_one_left (rad_nonneg _) ht.2
  refine ⟨in_shell.mpr (hl.trans hy.1.2), fun hd => ?_⟩
  have hg := hy.2 hd
  rw [← tx_sp y, gap_tx] at hg
  rw [gap_tx, angle_smul hpos]
  exact (sub_le_sub_right hl _).trans_lt hg

lemma radial_lit (hx : C.rail x) (hy : y ∈ C.region d) :
    C.Lit d x (tx (y 0) 0) = C.Lit d x y := by
  let f (t : unitInterval) := tx (y 0) ((t : ℝ) • sp y)
  have cf : Continuous f :=
    continuous_const.tx (continuous_subtype_val.smul continuous_const)
  have hm (t) : f t ∈ C.region d := radially hy t.prop
  have hl : IsLocallyConstant (fun t => C.Lit d x (f t)) := by
    intro S
    refine isOpen_iff_mem_nhds.mpr fun t ht => eventually_iff_near.mpr fun u hu => ?_
    have hn := lit_near hx (hm t) (hu.map_nhds cf.continuousAt) (.of_forall (hm _).1)
    exact hn.mono fun he => (congrArg (· ∈ S) he).mpr ht
  simpa [f] using hl.apply_eq_of_preconnectedSpace 0 1

lemma incidence (hx : C.rail x) (hy : y ∈ C.region d) :
    C.Light d (tx (C.send d x y) x) (C.target d x y) y := by
  have h : C.Lit d x y := by
    rw [← radial_lit hx hy]
    have hz : tx (y 0) x ∈ C.region d := rail_zone hx _
    refine (radial_lit hx hz).mpr (lit (s := y 0) hx ?_)
    cases d <;> exact Lor.Causal.refl hz.1
  have he : ∃ p, C.Light d (tx (C.send d x y) x) p y := Classical.epsilon_spec h
  exact Classical.epsilon_spec he

/-! ## The local shooting map -/

abbrev Receiver := V 3 × V 4
abbrev Shot := ℝ × V 3

def residual (C : Stage) (a : Receiver × Shot) : Shot :=
  (rad a.2.2 - 1, (ray C.g a.2.1 (a.1.1, a.2.2) (a.1.2 0)).1 - sp a.1.2)

def Formula (C : Stage) (z : V 4) (p : V 3) (y : V 4) (f : Receiver → ℝ) :=
  ∀ v : Receiver, wav (C.g z) p ⬝ᵥ tx (fderiv ℝ f (sp z, y) v) v.1 =
    wav (C.g y) (C.phaseOut z p (y 0)).2 ⬝ᵥ v.2

/-- Smooth incidence branch through the given generator point. -/
structure Branch (C : Stage) (k : ℕ∞ω) (d : Way) (z : V 4) (p : V 3)
    (y : V 4) (f : Receiver → Shot) : Prop where
  cd : ContDiffAt ℝ k f (sp z, y)
  point : f (sp z, y) = (z 0, p)
  nearby : ∀ᶠ a in 𝓝 (sp z, y), a.2 ∈ C.disk →
    C.Light d (tx (f a).1 a.1) (f a).2 a.2
  contact : C.Formula z p y (fun a => (f a).1)

lemma Light.residual_zero (h : C.Light d z p y) :
    C.residual ((sp z, y), z 0, p) = 0 :=
  Prod.ext (sub_eq_zero.mpr h.unit) (sub_eq_zero.mpr h.pos)

lemma coefficient (w : V 4) (a : ℝ) : w ⬝ᵥ tx a 0 = a * (w ⬝ᵥ tx 1 0) := by
  have he : tx a 0 = a • (tx 1 0 : V 4) := by rw [← tx_smul, mul_one, smul_zero]
  rw [he, dotProduct_smul, smul_eq_mul]

lemma positive (hx : C.rail (sp z)) (hp : rad p = 1) : 0 < wav (C.g z) p ⬝ᵥ tx 1 0 :=
  have hc := C.sliced _ (in_disk hx.vertex.gap)
  have hw := wav_spec hc (unit_ne hp)
  hc.good.mono_dot_pos (hw.mono hc) hw.ne hx.vertex.time

namespace Light

variable (h : C.Light d z p y)
include h

lemma test (hx : C.rail (sp z)) (hne : y ≠ z)
    (hp : p ⬝ᵥ q = 0)
    (hh : (fderiv ℝ (inputs (ray C.g)) (z 0, (sp z, p), y 0) (s, (0, q), 0)).1 = 0) :
    (s, q) = (0, 0) := by
  have l := h.through.lives
  have hc := l.contact s (0, q) 0
  have hd := (txCLE 3).hasFDerivAt.comp _
    (hasFDerivAt_snd.snd.prodMk ((l.cd1.differentiableAt one_ne_zero).hasFDerivAt.fst))
  have hz : (fderiv ℝ (inputs (event C.g)) (z 0, (sp z, p), y 0)) (s, (0, q), 0) = 0 := by
    refine (DFunLike.congr_fun hd.fderiv _).trans ?_
    change tx 0 ((fderiv ℝ (inputs (ray C.g)) _) _).1 = _
    rw [hh]
    simp
  rw [hz, dotProduct_zero] at hc
  have hk : s * (wav (C.g z) p ⬝ᵥ tx 1 0) = 0 := by
    rw [← coefficient]
    simpa only [Bichar.cov, tx_sp] using hc.symm
  have hs := (mul_eq_zero.mp hk).resolve_right (positive hx h.unit).ne'
  rw [l.fderiv_ray, hs, zero_smul, zero_smul, sub_zero, add_zero] at hh
  exact Prod.ext hs (hx.vertex.lens p h.unit _ (h.time_ne hne) h.through q hp hh)

lemma invert (hx : C.rail (sp z)) (hne : y ≠ z) :
    (fderiv ℝ (fun a => C.residual ((sp z, y), a)) (z 0, p)).IsInvertible := by
  refine invertible_of_test rfl ?_
  have hd := (h.through.lives.cd1.differentiableAt one_ne_zero).hasFDerivAt.comp (z 0, p)
    (f := fun a => (a.1, (sp z, a.2), y 0))
    (hasFDerivAt_fst.prodMk (((hasFDerivAt_const (sp z) _).prodMk hasFDerivAt_snd).prodMk
      (hasFDerivAt_const (y 0) _)))
  have hn := unit_ne h.unit
  have hr := ((differentiableAt_rad hn).hasFDerivAt.comp
    (z 0, p) (f := Prod.snd) hasFDerivAt_snd).sub_const (1 : ℝ)
  have hd := hr.prodMk (hd.fst.sub_const (sp y))
  rintro ⟨s, q⟩ he
  have hz := (DFunLike.congr_fun hd.fderiv.symm _).trans he
  have hu : fderiv ℝ rad p q = 0 := congrArg Prod.fst hz
  rw [fderiv_rad hn, SmoothBranching.dir_eq h.unit] at hu
  exact h.test hx hne hu (congrArg Prod.snd hz)

end Light

lemma through (C : Stage) {e : Phase} (l : Lives C.g s e t)
    (hs : rad e.1 ≤ C.R) (ht : rad (ray C.g s e t).1 ≤ C.R) :
    Through C.g C.disk s e t := by
  rcases le_total t s with hts|hst
  · exact C.H.through_past hs l.start.2 t hts
  · have h := (C.H.through_past ht l.finish.2 s hst).rev
    rwa [l.back] at h

lemma light_of_zero (hx : C.rail x) (hy : y ∈ C.disk) (hs : d.sgn * s < d.sgn * y 0)
    (l : Lives C.g s (x, p) (y 0)) (he : C.residual ((x, y), s, p) = 0) :
    C.Light d (tx s x) p y := by
  have hu : rad p = 1 := sub_eq_zero.mp (congrArg Prod.fst he)
  have ho : (ray C.g s (x, p) (y 0)).1 = sp y := sub_eq_zero.mp (congrArg Prod.snd he)
  refine ⟨hu, ?_, ?_, ?_⟩
  · rw [mul_sub]
    exact sub_nonneg.mpr hs.le
  · rw [sp_tx, tx_zero]
    exact C.through l (in_shell.mp (rail_disk hx s)) (by rw [ho]; exact hy.2)
  · rw [sp_tx]; exact ho

structure Order (C : Stage) (k : ℕ∞ω) : Prop where
  cd : ∀ z ∈ C.disk, ContDiffAt ℝ (k+1) C.g z
  one : 1 ≤ k
  fin : k ≠ ω

lemma basic (C : Stage) : C.Order 1 :=
  ⟨fun z hz => (C.H.setting.cd z hz).of_le (by decide), le_rfl, by decide⟩

lemma raise (n : ℕ) (hc : ∀ z ∈ C.disk, ContDiffAt ℝ (n+1 : ℕ) C.g z) :
    ∃ k ≥ (n : ℕ∞ω), C.Order k := by
  rcases n with _|n
  · exact ⟨1, by simp, C.basic⟩
  exact ⟨_, le_rfl, fun z hz => by simpa using hc z hz, by norm_cast; omega, by simp⟩

variable {k : ℕ∞ω}

lemma Order.flow (o : C.Order k) (h : C.shoots z p t) :
    ContDiffAt ℝ k (inputs (ray C.g)) (z 0, (sp z, p), t) :=
  h.lives.cd o.one o.fin fun u hu => o.cd _ (h.mem u hu)

lemma Light.cd (h : C.Light d z p y) (o : C.Order k) :
    ContDiffAt ℝ k C.residual ((sp z, y), z 0, p) := by
  let a := ((sp z, y), z 0, p)
  refine ContDiffAt.prodMk ?_ (ContDiffAt.sub ?_ contDiffAt_fst.snd.sp)
  · exact ((contDiffAt_rad (unit_ne h.unit)).comp a contDiffAt_snd.snd).sub contDiffAt_const
  · exact ((o.flow (z := z) h.through).comp a
      (contDiffAt_snd.fst.prodMk ((contDiffAt_fst.fst.prodMk contDiffAt_snd.snd).prodMk
        (contDiffAt_pi.mp contDiffAt_fst.snd 0)))).fst

lemma Order.ne (o : C.Order k) : k ≠ 0 :=
  (lt_of_lt_of_le zero_lt_one o.one).ne'

lemma open_rail (hx : C.rail x) : ∀ᶠ x in 𝓝 x, C.rail x :=
  (rail_open C.H).mem_nhds hx

lemma Light.branch (h : C.Light d z p y) (hx : C.rail (sp z)) (hne : y ≠ z)
    (o : C.Order k) : ∃ f, C.Branch k d z p y f := by
  obtain ⟨f, hc, hf, he, _⟩ := implicit_solution o.one (h.cd o) h.residual_zero (h.invert hx hne)
  let σ (a : Receiver) := (f a).1
  let e (a : Receiver) := (a.1, (f a).2)
  let t (a : Receiver) := a.2 0
  let b := (sp z, y)
  have l : Lives C.g (σ b) (e b) (t b) := by simpa only [σ, e, b, hf] using h.through.lives
  have ht : DifferentiableAt ℝ t b := differentiableAt_pi.mp differentiableAt_snd 0
  have hs : DifferentiableAt ℝ σ b := hc.fst.differentiableAt o.ne
  have hd := hasFDerivAt_fst.prodMk (hc.snd.differentiableAt o.ne).hasFDerivAt
  refine ⟨f, hc, hf, ?_, ?_⟩
  · have hl := (hs.continuousAt.prodMk (hd.continuousAt.prodMk ht.continuousAt)).eventually l.eventually
    have hlt : d.sgn * σ b < d.sgn * t b := by simpa only [σ, b, hf] using h.strict hne
    filter_upwards [he, hl, (continuousAt_const.mul hs.continuousAt).eventually_lt
      (continuousAt_const.mul ht.continuousAt) hlt,
      continuousAt_fst.eventually (open_rail hx)] with a he hl hlt hx hy
    exact light_of_zero hx hy hlt hl he
  · intro v
    have he' : (fun a => event C.g (σ a) (e a) (t a)) =ᶠ[𝓝 b] Prod.snd := by
      filter_upwards [he] with a he
      have hp : (ray C.g (σ a) (e a) (t a)).1 = sp a.2 :=
        sub_eq_zero.mp (congrArg Prod.snd he)
      rw [event, hp]; exact tx_sp _
    have hd' : (fderiv ℝ e b v).1 = v.1 :=
      congrArg Prod.fst (DFunLike.congr_fun hd.fderiv v)
    have hk := l.contact_comp hs hd.differentiableAt ht v
    rw [he'.fderiv_eq, fderiv_snd, hd'] at hk
    simpa only [σ, e, t, b, hf, Bichar.cov, h.pos, tx_sp] using! hk.symm

lemma Light.disk (h : C.Light d z p y) : y ∈ C.disk := by
  rw [← h.run]; exact h.through.finish

/-- Emission derivative positive along a distinct null direction. -/
lemma crossing (h : C.Light d z p y) (hx : C.rail (sp z))
    {f : Receiver → ℝ} (hd : DifferentiableAt ℝ f (sp z, y))
    (hf : C.Formula z p y f)
    {c : ℝ → V 4} (he : c t = y)
    (hc : HasDerivAt c (tang (C.g y) q) t) (hq : q ≠ 0)
    (hne : (C.out z p y).2 ≠ SmoothBranching.dir q) :
    ∃ a > (0 : ℝ), HasDerivAt (fun t => f (sp z, c t)) a t := by
  subst y
  refine ⟨_, ?_, hd.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const ..).prodMk hc)⟩
  apply (mul_pos_iff_of_pos_right (positive hx h.unit)).mp
  rw [← coefficient]
  refine (hf _).symm ▸ ?_
  exact wav_tang_pos (C.sliced _ h.disk) h.through.lives.finish.2 hq hne

lemma Light.vel (h : C.Light d z p y) :
    HasDerivAt (C.path z p) (tang (C.g y) (C.phaseOut z p (y 0)).2) (y 0) := by
  have hv := loc_deriv h.through.lives
  rwa [show loc _ _ _ _ = y from h.run] at hv

lemma crossing_ray (h : C.Light d z p y) (hx : C.rail (sp z))
    {f : Receiver → ℝ} (hd : DifferentiableAt ℝ f (sp z, y))
    (hf : C.Formula z p y f)
    {d' : Way} (h' : C.Light d' z' q y)
    (hne : C.out z p y ≠ C.out z' q y) :
    ∃ a > (0 : ℝ), HasDerivAt (fun t => f (sp z, C.path z' q t)) a (y 0) :=
  crossing h hx hd hf h'.run h'.vel h'.through.lives.finish.2
    fun he => hne (Prod.ext (h.proj.trans h'.proj.symm) he)

/-! ## Uniqueness -/

lemma minimum {S : Set ℝ} (hne : S.Nonempty)
    (hc : ∀ r : Hy ℝ, Ev (r ∈ S) → ∃ a ∈ S, Near (𝓝 a) r) :
    ∃ a, IsLeast S a := by
  have hb : BddBelow S := by
    by_contra hn
    obtain ⟨r, hr⟩ := exists_near (atBot (α := ℝ))
    obtain ⟨u, hu⟩ := ev_exists.mp (.of_forall (not_bddBelow_iff.mp hn r))
    obtain ⟨a, _, ha⟩ := hc u (hu.mono fun h => h.1)
    obtain ⟨_, h₁, h₂, h₃⟩ := ((hr.ev (eventually_lt_atBot (a-1))).and
      (hu.and (ha.ev (eventually_gt_nhds (sub_one_lt a))))).exists
    exact h₃.not_ge (h₂.2.trans h₁).le
  have hs : IsClosed S := by
    refine isClosed_iff_clusterPt.mpr fun a ha => ?_
    have : (𝓝[S] a).NeBot := ha
    obtain ⟨r, hr⟩ := exists_near (𝓝[S] a)
    obtain ⟨_, hu, h⟩ := hc r hr.mem_of_within
    exact h.unique hr.of_within ▸ hu
  exact ⟨_, hs.csInf_mem hne hb, fun _ hu => csInf_le hb hu⟩

lemma Way.shorter (d : Way) {f : ℝ → ℝ} {a} (hst : d.sgn * s < d.sgn * t)
    (hd : HasDerivAt f a t) (ha : 0 < a) {P : ℝ → Prop} (he : ∀ᶠ u in 𝓝 t, P u) :
    ∃ u ∈ uIcc s t, P u ∧ d.sgn * f u < d.sgn * f t := by
  have h := (he.filter_mono nhdsWithin_le_nhds).and
    (hd.tendsto_slope.eventually (eventually_gt_nhds ha))
  cases d <;> simp at hst ⊢
  · obtain ⟨u, hu, hp, hf⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hst)).and
      (h.filter_mono (nhdsLT_le_nhdsNE t))).exists
    rw [slope_def_field, lt_div_iff_of_neg (sub_neg.mpr hu.2), zero_mul, sub_neg] at hf
    exact ⟨u, mem_uIcc_of_le hu.1.le hu.2.le, hp, hf⟩
  · obtain ⟨u, hu, hp, hf⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hst)).and
      (h.filter_mono (nhdsGT_le_nhdsNE t))).exists
    rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hu.1), zero_mul, sub_pos] at hf
    exact ⟨u, mem_uIcc_of_ge hu.1.le hu.2.le, hp, hf⟩

namespace Light

variable (h : C.Light d z p y) (hx : C.rail (sp z))
include h hx

/-- If the competing shot has minimum signed emission time
among shots to this generator segment, it can't be distinct. -/
lemma if_min (h' : C.Light d z' q y) (hx' : sp z' = sp z)
    (hm : ∀ t ∈ uIcc (z 0) (y 0), ∀ s q,
      C.Light d (tx s (sp z)) q (C.path z p t) → d.sgn * z' 0 ≤ d.sgn * s) :
    z' 0 = z 0 ∧ (y ≠ z → q = p) := by
  have hr : C.rail (sp z') := hx'.symm ▸ hx
  by_cases hy : y = z
  · subst y
    have he : z = z' := by_contra fun hn => h'.sp_ne hr hn hx'.symm
    subst z'
    exact ⟨rfl, fun he => False.elim (he rfl)⟩
  have hy' : y ≠ z' := by rintro rfl; exact h.sp_ne hx hy hx'
  by_cases he : C.out z p y = C.out z' q y
  · obtain ⟨h₁, h₂⟩ := h.aligned_same h' hx hx' he
    exact ⟨h₁, fun _ => h₂⟩
  obtain ⟨f, hf⟩ := h'.branch hr hy' C.basic
  obtain ⟨a, ha, hd⟩ := crossing_ray h' hr (hf.cd.fst.differentiableAt one_ne_zero) hf.contact h (Ne.symm he)
  have hc : Tendsto (fun t => (sp z', C.path z p t)) (𝓝 (y 0)) (𝓝 (sp z', y)) := by
    simpa only [h.run] using tendsto_const_nhds.prodMk_nhds h.vel.continuousAt
  obtain ⟨t, ht, hl, hlt⟩ := d.shorter (h.strict hy) hd ha (hc.eventually hf.nearby)
  rw [h.run, hf.point] at hlt
  have hl := hl (h.sub ht).disk
  exact False.elim (hlt.not_ge (hm _ ht _ _ (by rw [← hx']; exact hl)))

lemma earliest :
    ∀ t ∈ uIcc (z 0) (y 0), ∀ s q,
      C.Light d (tx s (sp z)) q (C.path z p t) → d.sgn * z 0 ≤ d.sgn * s := by
  let S := {a | ∃ t s q, t ∈ uIcc (z 0) (y 0) ∧
    C.Light d (tx s (sp z)) q (C.path z p t) ∧ d.sgn * s = a}
  have hne : S.Nonempty :=
    ⟨_, _, _, _, right_mem_uIcc, by rw [h.run, tx_sp]; exact h, rfl⟩
  obtain ⟨_, ⟨t, s, q, ht, hq, rfl⟩, hm⟩ := minimum hne (by
    intro a ha
    obtain ⟨t, he⟩ := ev_exists.mp ha
    obtain ⟨s, he⟩ := ev_exists.mp he
    obtain ⟨q, he⟩ := ev_exists.mp he
    obtain ⟨ht, he⟩ := ev_and.mp he
    obtain ⟨hl, he⟩ := ev_and.mp he
    obtain ⟨t₀, ht₀, ht⟩ := isCompact_uIcc.exists_near ht
    have hs := h.sub ht₀
    obtain ⟨s₀, q₀, hq₀, hs, _⟩ := proper hx (hs.receives hx) (.const _)
      (ht.map_nhds hs.vel.continuousAt) hl
    exact ⟨_, ⟨_, _, _, ht₀, hq₀, rfl⟩, ((Near.const d.sgn).mul hs).congr he⟩)
  have hs : s = z 0 :=
    ((h.sub ht).if_min hx hq (sp_tx ..) fun _ hu _ _ hl =>
      hm ⟨_, _, _, uIcc_subset_uIcc_left ht hu, hl, rfl⟩).1
  subst s
  exact fun _ hu _ _ hl => hm ⟨_, _, _, hu, hl, rfl⟩

lemma unique (h' : C.Light d z' q y) (hx' : sp z' = sp z) :
    z' 0 = z 0 ∧ (y ≠ z → q = p) := by
  have hr : C.rail (sp z') := hx'.symm ▸ hx
  have hle := h'.earliest hr _ right_mem_uIcc (z 0) p (by rwa [h'.run, hx', tx_sp])
  exact h.if_min hx h' hx' (fun _ ht _ _ hl => hle.trans (h.earliest hx _ ht _ _ hl))

lemma send_eq : C.send d (sp z) y = z 0 :=
  (h.unique hx (incidence hx (h.receives hx)) (sp_tx ..)).1

lemma target_eq (hne : y ≠ z) : C.target d (sp z) y = p :=
  (h.unique hx (incidence hx (h.receives hx)) (sp_tx ..)).2 hne

end Light

lemma Light.send_tx (h : C.Light d (tx s x) p y) (hx : C.rail x) :
    C.send d x y = s := by
  have hx' : C.rail (sp (tx s x)) := by rwa [sp_tx]
  simpa only [sp_tx, tx_zero] using h.send_eq hx'

/-! ## Regularity of emission -/

def emission (C : Stage) (d : Way) (a : Receiver) := C.send d a.1 a.2
def both (C : Stage) (d : Way) (a : Receiver) : Shot :=
  (C.send d a.1 a.2, C.target d a.1 a.2)

lemma continuous (hx : C.rail x) (hy : y ∈ C.region d) :
    ContinuousWithinAt (C.emission d) (univ ×ˢ C.region d) (x, y) := by
  refine tendsto_iff_near.mpr fun a h => ?_
  have ha := h.of_within
  obtain ⟨s, p, hl, hs, _⟩ := proper hx hy ha.fst ha.snd
    ((h.mem_of_within.and (ha.fst.ev (open_rail hx))).mono fun h => incidence h.2 h.1.2)
  change Near (𝓝 (C.send d x y)) _
  rw [hl.send_tx hx]
  exact hs

lemma disk_nhds (hy : rad (sp y) < C.R) : C.disk ∈ 𝓝 y :=
  have he : ∀ᶠ z in 𝓝 y, rad (sp z) < C.R :=
    ((continuous_rad.comp continuous_sp).tendsto y).eventually (gt_mem_nhds hy)
  he.mono fun _ hz => ⟨rad_nonneg _, hz.le⟩

lemma Branch.agree {f : Receiver → Shot} (hf : C.Branch k d z p y f)
    (hx : C.rail (sp z)) (hne : sp y ≠ sp z) :
    C.both d =ᶠ[𝓝[univ ×ˢ C.disk] (sp z, y)] f := by
  have hn : ∀ᶠ a in 𝓝 (sp z, y), sp a.2 ≠ a.1 :=
    (isOpen_ne_fun (continuous_sp.comp continuous_snd) continuous_fst).mem_nhds hne
  have hm := (continuousAt_fst.eventually (open_rail hx)).and (hf.nearby.and hn)
  filter_upwards [self_mem_nhdsWithin, hm.filter_mono nhdsWithin_le_nhds] with a ha h
  have hl := h.2.1 ha.2
  refine Prod.ext (hl.send_tx h.1) ?_
  have hx' := h.1
  have he := hl.target_eq (by rwa [sp_tx]) (fun he => h.2.2 (by rw [he, sp_tx]))
  rwa [sp_tx] at he

lemma regular (o : C.Order k) (hx : C.rail x) (hy : y ∈ C.region d) (hne : sp y ≠ x) :
    ContDiffWithinAt ℝ k (C.both d) (univ ×ˢ C.region d) (x, y) := by
  let z := tx (C.send d x y) x
  have hz : sp z = x := sp_tx ..
  have hr : C.rail (sp z) := hz.symm ▸ hx
  obtain ⟨_, hf⟩ := (incidence hx hy).branch hr (fun he => hne ((congrArg sp he).trans hz)) o
  have he := hf.cd.contDiffWithinAt.congr_of_eventuallyEq_of_mem
    (hf.agree hr (fun h => hne (h.trans hz))) ⟨trivial, hy.1⟩
  rw [← hz]
  exact he.mono (fun _ h => ⟨trivial, h.2.1⟩)

lemma Light.interior (h : C.Light d z p y) (hx : C.rail (sp z)) (hne : y ≠ z)
    (hy : rad (sp y) < C.R) (o : C.Order k) :
    ContDiffAt ℝ k (C.both d) (sp z, y) ∧ C.Formula z p y (C.emission d) := by
  obtain ⟨f, hf⟩ := h.branch hx hne o
  have he := hf.agree hx (h.sp_ne hx hne)
  rw [nhdsWithin_eq_nhds.mpr (prod_mem_nhds univ_mem (disk_nhds hy))] at he
  have he' : C.emission d =ᶠ[𝓝 (sp z, y)] fun a => (f a).1 :=
    he.mono fun _ hv => congrArg Prod.fst hv
  exact ⟨hf.cd.congr_of_eventuallyEq he, fun v => by rw [he'.fderiv_eq]; exact hf.contact v⟩

lemma Light.differential (h : C.Light d z p y) (hx : C.rail (sp z)) (hne : y ≠ z)
    (hy : rad (sp y) < C.R) :
    DifferentiableAt ℝ (C.emission d) (sp z, y) ∧ C.Formula z p y (C.emission d) :=
  let he := h.interior hx hne hy C.basic
  ⟨he.1.fst.differentiableAt one_ne_zero, he.2⟩

/-! ## Chronological classification -/

lemma J.le_send (hc : C.J d (tx s x) y) (hx : C.rail x) :
    d.sgn * s ≤ d.sgn * C.send d x y := by
  obtain ⟨_, _, hl, ht, _⟩ := extreme hx hc
  rwa [hl.send_tx hx]

lemma I.lt_send (hc : C.I d (tx s x) y) (hx : C.rail x) :
    d.sgn * s < d.sgn * C.send d x y := by
  obtain ⟨t, _, hl, ht, hn⟩ := extreme hx hc.weak
  have hne : s ≠ t := by rintro rfl; exact hn hc
  rw [hl.send_tx hx]
  exact ht.lt_of_ne (d.inj.ne hne)

lemma chron (hx : C.rail x) (hy : y ∈ C.region d) :
    C.I d (tx s x) y ↔ d.sgn * s < d.sgn * C.send d x y :=
  ⟨fun h => h.lt_send hx, fun h => (vertical_I hx h).first (incidence hx hy).goes⟩

lemma Light.not_chron (h : C.Light d z p y) (hx : C.rail (sp z)) : ¬ C.I d z y := by
  intro hc
  rw [← tx_sp z, chron hx (h.receives hx), h.send_eq hx] at hc
  exact lt_irrefl _ hc

lemma exclusive (h : C.Light d z p y) (hx : C.rail (sp z))
    (h' : C.Light d z' q y) (hx' : C.rail (sp z'))
    (hc : (Lor.ofSlice C.g).Chron C.disk z z') : False := by
  cases d
  · exact h.not_chron hx (C.push.left hc h'.goes)
  · exact h'.not_chron hx' (C.push.right h.goes hc)

lemma le_of_go (hx : C.rail x) (hy' : y' ∈ C.region d)
    (hc : (Lor.ofSlice C.g).Causal C.disk y y') :
    C.send d x y ≤ C.send d x y' := by
  cases d
  · simpa using ((incidence hx (region_before hy' hc)).goes.trans hc).le_send hx
  · simpa using ((incidence hx hy').goes.trans hc).le_send hx

lemma lt_of_go (hx : C.rail x) (hy' : y' ∈ C.region d)
    (hc : (Lor.ofSlice C.g).Chron C.disk y y') :
    C.send d x y < C.send d x y' := by
  cases d
  · have hy := region_before hy' (hc.causal C.good)
    simpa using ((incidence hx hy).goes.first hc).lt_send hx
  · simpa using ((incidence hx hy').goes.first hc).lt_send hx

lemma future (hx : C.rail x) (hy : y ∈ C.disk) :
    (Lor.ofSlice C.g).Chron C.disk (tx s x) y ↔ s < C.send .F x y := by
  simpa only [Way.sgn_F, one_mul] using! chron (s := s) (d := .F) hx (region_F.symm ▸ hy)

lemma past (hx : C.rail x) (hy : C.h.gap y < 0) :
    (Lor.ofSlice C.g).Chron C.disk y (tx s x) ↔ C.send .P x y < s := by
  simpa using! chron (s := s) (d := .P) hx (region_gap hy)

lemma send_late (hx : C.rail x) (s : ℝ) :
    ∃ T, ∀ y ∈ C.disk, T ≤ y 0 → s < C.send .F x y := by
  by_contra! hn
  obtain ⟨t, ht⟩ := exists_near (atTop (α := ℝ))
  obtain ⟨Y, hY⟩ := ev_exists.mp (.of_forall (hn t))
  have hl := hY.mono fun h => incidence (d := .F) hx (region_F.symm ▸ h.1)
  rcases duration hx (by simpa only [sp_tx] using Near.const x) hl with ⟨r, hr⟩ | h
  · obtain ⟨_, hY, hr', ht'⟩ := (hY.and
      ((hr.ev (eventually_lt_nhds (lt_add_one r))).and
        (ht.ev (eventually_gt_atTop (r+1+s))))).exists
    rw [tx_zero] at hr'
    exact ht'.not_ge (hY.2.1.trans ((sub_le_iff_le_add.mp hr'.le).trans
      (add_le_add_right hY.2.2 _)))
  · cases h.1

lemma late (hx : C.rail x) (hy : C.h.gap y < 0) :
    ∃ T, ∀ y' ∈ C.disk, T ≤ y' 0 → (Lor.ofSlice C.g).Chron C.disk y y' := by
  have hl := incidence (d := .P) hx (region_gap hy)
  obtain ⟨T, hT⟩ := send_late hx (C.send .P x y)
  exact ⟨T, fun _ h ht => C.push.right hl.goes ((future hx h).mpr (hT _ h ht))⟩

lemma convex (C : Stage) : Convex ℝ C.disk := by
  intro _ hz _ hz' a b ha hb he
  refine ⟨rad_nonneg _, ?_⟩
  rw [sp_add, sp_smul, sp_smul]
  refine (rad_add_le ..).trans ?_
  rw [rad_smul, rad_smul, abs_of_nonneg ha, abs_of_nonneg hb]
  exact (add_le_add (mul_le_mul_of_nonneg_left hz.2 ha)
    (mul_le_mul_of_nonneg_left hz'.2 hb)).trans_eq (by rw [← add_mul, he, one_mul])

lemma not_chord (h : C.Light d z p y) (hx : C.rail (sp z))
    (h' : C.Light d z' q y) (hx' : C.rail (sp z')) :
    ¬ ∀ w ∈ segment ℝ z z', (Cone.ofSlice (C.g w)).time (z' - z) :=
  fun hv => exclusive h hx h' hx' (.of_segment
    (C.convex.segment_subset (in_disk hx.vertex.gap) (in_disk hx'.vertex.gap)) hv)

lemma lip {D} (hc : Convex ℝ D) (hr : ∀ x ∈ D, C.rail x)
    {c : ℝ} (hc₀ : 0 < c)
    (hv : ∀ x ∈ D, ∀ s v, rad v ≤ c → (Cone.ofSlice (C.g (tx s x))).time (tx 1 v))
    (hy : y ∈ C.region d) {x'} (hx : x ∈ D) (hx' : x' ∈ D) :
    |C.send d x y - C.send d x' y| ≤ rad (x - x') / c := by
  let S x := C.send d x y
  suffices h : ∀ x ∈ D, ∀ x' ∈ D, S x - S x' ≤ rad (x - x') / c by
    exact abs_sub_le_iff.mpr ⟨h x hx x' hx', by rw [rad_sub_comm]; exact h x' hx' x hx⟩
  intro x hx x' hx'
  by_contra! hn
  let u := S x - S x'
  have hu : 0 < u := (div_nonneg (rad_nonneg _) hc₀.le).trans_lt hn
  apply not_chord (incidence (hr x' hx') hy) (by rw [sp_tx]; exact hr _ hx')
    (incidence (hr x hx) hy) (by rw [sp_tx]; exact hr _ hx)
  intro w hw
  have hm : sp w ∈ D := by
    obtain ⟨_, _, ha, hb, he, rfl⟩ := hw
    rw [sp_add, sp_smul, sp_smul, sp_tx, sp_tx]
    exact hc hx' hx ha hb he
  have hv' : rad (u⁻¹ • (x - x')) ≤ c := by
    rw [rad_smul, abs_of_pos (inv_pos.mpr hu)]
    exact (inv_mul_le_iff₀ hu).mpr ((div_lt_iff₀ hc₀).mp hn).le
  have ht := hv _ hm (w 0) _ hv'
  rw [tx_sp] at ht
  have hs := (C.sliced w (in_disk (hr _ hm).vertex.gap)).good.time_smul hu ht
  rw [← tx_smul, mul_one, smul_smul, mul_inv_cancel₀ hu.ne', one_smul] at hs
  rw [← tx_sub]
  exact hs

lemma send_orbit (hx : C.rail x) {q} (hq : C.h.Orbit C.g q) :
    StrictMono (fun t => C.send .F x (C.h.pt t (q t))) := by
  apply strictMono_of_deriv_pos
  intro t
  let c u := C.h.pt u (q u)
  let z := tx (C.send .F x (c t)) x
  have hz : sp z = x := sp_tx ..
  have hv := C.H.setting.valid
  have hg : C.h.gap (c t) = 0 := hv.gap_pt ..
  have hr := C.H.inside_radius hg.le
  have hx' : C.rail (sp z) := hz.symm ▸ hx
  have hl := incidence hx (y := c t) (d := .F) (by rw [region_F]; exact C.H.setting.pt_mem _ _)
  have hne : c t ≠ z := fun he => hx'.vertex.gap.ne (he ▸ hg)
  obtain ⟨hd, hf⟩ := hl.differential hx' hne hr
  let e := C.h.phase t (q t)
  have he := hv.lives t (q t) t
  have hp : c = loc C.g t e := by
    funext u
    have hw : pRay C.g t e u = C.h.phase u (q u) := by
      rw [← hq.step t u]
      exact hv.invariant ..
    change c u = tx u (pRay _ _ e _).1
    exact congrArg (fun e : Phase => tx u e.1) hw.symm
  obtain ⟨a, ha, hd⟩ := crossing hl hx' hd hf (c := c) (t := t) rfl
    (q := (ray C.g t e t).2) (by rw [hp]; exact loc_deriv he) he.finish.2 (by
      intro hk
      apply defect_ne_later hv (of_gap_ne _) hl.through.lives
      · have hk' : C.out z _ (c t) = pRay C.g t e t :=
          Prod.ext (hl.proj.trans (by rw [hp, sp_loc]; rfl)) hk
        change C.h.defect t (C.out z _ (c t)) = 0
        rw [hk', hv.invariant]
        exact hv.defect_phase ..
      · change C.h.gap (tx (z 0) (sp z)) ≠ 0
        rw [tx_sp]
        exact hx'.vertex.gap.ne)
  change HasDerivAt (fun u => C.send .F (sp z) (c u)) a t at hd
  rw [hz] at hd
  exact hd.deriv.trans_gt ha

/-! ## Two cones: contact -/

def Way.rev : Way → Way
  | .F => .P
  | .P => .F

lemma Way.rev_sign (d : Way) : d.rev.sgn = -d.sgn := by cases d; rfl; norm_num [rev]

structure Duo (C : Stage) (d : Way) (z z' : V 4) : Prop where
  first : C.rail (sp z)
  second : C.rail (sp z')
  chron : C.I d z z'

lemma Duo.other (g : C.Duo d z z') : C.I d.rev z' z := by
  cases d <;> exact g.chron

lemma Duo.ofPair (h : C.h.Pair C.g C.R d.sgn z z') : C.Duo d z z' := by
  refine ⟨h.first, h.second, ?_⟩
  have hc := h.chron
  cases d <;> norm_num at hc <;> exact hc

structure Meeting (C : Stage) (d : Way) (z z' : V 4) (p : V 3)
    (y : V 4) (q : V 3) : Prop where
  first : C.Light d z p y
  second : C.Light d.rev z' q y

@[simp] lemma start (C : Stage) (z : V 4) (p) : C.path z p (z 0) = z := by
  rw [path, loc_self, tx_sp]

lemma vertex_disk (hx : C.rail (sp z)) : z ∈ C.disk :=
  in_disk hx.vertex.gap

lemma Duo.away (g : C.Duo d z z') (hp : rad p = 1) :
    ∃ y, C.Light d z p y ∧ ¬ C.J d.rev z' y := by
  have hz := vertex_disk g.first
  cases d
  · have hx : C.h.gap (tx (z 0) (sp z)) < 0 := by rw [tx_sp]; exact g.first.vertex.gap
    obtain ⟨ht, hl, he, _⟩ := C.H.hit_spec (e := (sp z, p)) hx (unit_ne hp)
    refine ⟨_, light_path hp hl (by simpa using ht.le), fun hc => ?_⟩
    have hg := (C.H.setting.valid.gap_causal C.H.setting.facing hc).1 g.second.vertex.gap
    exact hg.ne he
  · obtain ⟨t, ht⟩ := exists_lt (min (z 0) (z' 0))
    obtain ⟨ht, ht'⟩ := lt_min_iff.mp ht
    have hl : C.shoots z p t := C.H.through_past hz.2 (unit_ne hp) _ ht.le
    refine ⟨_, light_path hp hl (by simpa using ht.le), fun hc => ?_⟩
    exact ht'.not_ge (by simpa only [Way.rev, Way.sgn_F, one_mul] using! hc.time)

/-- Intermediate value step, phrased via causal relation rather than emission. -/
lemma Duo.meeting (g : C.Duo d z z') (hp : rad p = 1) :
    ∃ y q, C.Meeting d z z' p y q := by
  by_contra! hn
  obtain ⟨y, h, hf⟩ := g.away hp
  let T := uIcc (z 0) (y 0)
  let f (t : T) := C.path z p t
  let S := {t : T | C.J d.rev z' (f t)}
  have cf : Continuous f :=
    continuous_iff_continuousAt.mpr fun t =>
      (show ContinuousAt (C.path z p) (t : ℝ) from (h.sub t.prop).vel.continuousAt).comp
        continuous_subtype_val.continuousAt
  have hc : IsClosed S := by
    refine isClosed_iff_clusterPt.mpr fun t ht => ?_
    have : (𝓝[S] t).NeBot := ht
    exact closed_J self_mem_nhdsWithin tendsto_const_nhds cf.continuousAt.continuousWithinAt
  have ho : IsOpen S := by
    refine isOpen_iff_mem_nhds.mpr fun t ht => ?_
    have hi : C.I d.rev z' (f t) := by
      by_contra hn'
      obtain ⟨_, h'⟩ := prompt ht hn'
      exact hn _ _ ⟨h.sub t.prop, h'⟩
    exact (hi.near tendsto_const_nhds (cf.tendsto t)).mono fun u he =>
      (he (vertex_disk g.second) (h.sub u.prop).disk).weak
  have he : S.Nonempty :=
    ⟨⟨_, left_mem_uIcc⟩, by change C.J _ _ (C.path z p (z 0)); rw [start]; exact g.other.weak⟩
  have : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.mp isPreconnected_uIcc
  have hS := IsClopen.eq_univ ⟨hc, ho⟩ he
  have hr : (⟨_, right_mem_uIcc⟩ : T) ∈ S := hS.symm ▸ trivial
  exact hf (by rw [← h.run]; exact hr)

namespace Meeting

variable (m : C.Meeting d z z' p y q) (g : C.Duo d z z')
include m g

lemma left : y ≠ z := by
  rintro rfl
  exact m.second.not_chron g.second g.other

lemma right : y ≠ z' := by
  rintro rfl
  exact m.first.not_chron g.first g.chron

lemma transverse : C.out z p y ≠ C.out z' q y := by
  intro he
  obtain ⟨ht, ho⟩ := m.first.aligned m.second he
  have h : C.Light d z p z' :=
    ⟨m.first.unit, by rw [mul_sub]; exact sub_nonneg.mpr g.chron.weak.time,
      ht, congrArg Prod.fst ho⟩
  exact h.not_chron g.first g.chron

lemma gap : C.h.gap y < 0 := by
  cases d
  · exact gap_P (m.second.receives g.second)
  · exact gap_P (m.first.receives g.first)

lemma inside : rad (sp y) < C.R :=
  C.H.inside_radius (m.gap g).le

lemma derivative :
    ∃ a > (0 : ℝ), HasDerivAt (fun t => C.send d.rev (sp z') (C.path z p t)) a (y 0) := by
  obtain ⟨hd, hf⟩ := m.second.differential g.second (m.right g) (m.inside g)
  exact crossing_ray m.second g.second hd hf m.first (m.transverse g).symm

lemma not_before {q'} (m' : C.Meeting d z z' p y' q') : ¬ y' 0 < y 0 := by
  intro hlt
  obtain ⟨a, ha, hd⟩ := m.derivative g
  obtain ⟨t, ht, _, hf⟩ := Way.F.shorter (s := y' 0) (by simpa using hlt) hd ha
    (.of_forall fun _ => trivial)
  rw [uIcc_of_le hlt.le] at ht
  rw [m.first.run, m.second.send_eq g.second, Way.sgn_F, one_mul, one_mul] at hf
  have hl : C.shoots z p t := by
    rcases le_total (z 0) t with h|h
    · exact m.first.through.sub (mem_uIcc_of_le h ht.2)
    · exact m'.first.through.sub (mem_uIcc_of_ge ht.1 h)
  have hr : C.path z p t ∈ C.region d.rev := by
    apply region_before (m.second.receives g.second)
    rw [← m.first.run]
    exact ray_between hl m.first.through ht.2
  apply hf.not_ge
  rw [← m'.second.send_eq g.second]
  refine le_of_go g.second hr ?_
  rw [← m'.first.run]
  exact ray_between m'.first.through hl ht.1

lemma unique {q'} (m' : C.Meeting d z z' p y' q') : y = y' ∧ q = q' := by
  have ht := (le_of_not_gt (m.not_before g m')).antisymm (le_of_not_gt (m'.not_before g m))
  have he : y = y' :=
    m.first.run.symm.trans ((congrArg _ ht).trans m'.first.run)
  subst y'
  exact ⟨rfl, (m'.second.unique g.second m.second rfl).2 (m.right g)⟩

end Meeting

lemma Duo.spec (g : C.Duo d z z') (hp : rad p = 1) :
    C.Light d z p (partner C.g C.R d.sgn z z' p).1 ∧
    Incidence C.g C.R (-d.sgn) z' (partner C.g C.R d.sgn z z' p).2
      (partner C.g C.R d.sgn z z' p).1 := by
  obtain ⟨y, q, m⟩ := g.meeting hp
  exact Classical.epsilon_spec
    (p := fun v => C.Light d z p v.1 ∧ Incidence C.g C.R (-d.sgn) z' v.2 v.1)
    ⟨(y, q), m.first, by rw [← d.rev_sign]; exact m.second⟩

abbrev contact (C : Stage) (d : Way) := partner C.g C.R d.sgn

lemma Duo.contact_spec (g : C.Duo d z z') (hp : rad p = 1) :
    C.Meeting d z z' p (C.contact d z z' p).1 (C.contact d z z' p).2 := by
  obtain ⟨ha, hb⟩ := g.spec hp
  rw [← d.rev_sign] at hb
  exact ⟨ha, hb⟩

lemma Meeting.eq (m : C.Meeting d z z' p y q) (g : C.Duo d z z') :
    C.contact d z z' p = (y, q) := by
  obtain ⟨h₁, h₂⟩ := (g.contact_spec m.first.unit).unique g m
  exact Prod.ext h₁ h₂

lemma duo_near {α : Type} {l : Filter α} {a b : α → V 4}
    (g : C.Duo d z z') (ha : Tendsto a l (𝓝 z)) (hb : Tendsto b l (𝓝 z')) :
    ∀ᶠ i in l, C.Duo d (a i) (b i) := by
  filter_upwards [((continuous_sp.tendsto _).comp ha).eventually (open_rail g.first),
    ((continuous_sp.tendsto _).comp hb).eventually (open_rail g.second),
    g.chron.near ha hb] with i ha hb hc
  exact ⟨ha, hb, hc (vertex_disk ha) (vertex_disk hb)⟩

section Regularity

abbrev Data := V 4 × V 4 × V 3

lemma Duo.regular (g : C.Duo d z z') (o : C.Order k) (hp : p ≠ 0) :
    ContDiffAt ℝ k (fun a : Data => C.contact d a.1 a.2.1 (angle a.2.2)) (z, z', p) := by
  obtain ⟨y, q, m⟩ := g.meeting (rad_angle p)
  let u := (z, z', p)
  let u₀ := (u, y 0)
  let launch (b : Data × ℝ) := (b.1.1 0, (sp b.1.1, angle b.1.2.2), b.2)
  let Y (b : Data × ℝ) := C.path b.1.1 (angle b.1.2.2) b.2
  let f (b : Data × ℝ) := C.both d.rev (sp b.1.2.1, Y b)
  let r (b : Data × ℝ) := (f b).1 - b.1.2.1 0
  have he : Y u₀ = y := m.first.run
  have cl : ContDiffAt ℝ k launch u₀ :=
    (contDiffAt_pi.mp contDiffAt_fst.fst 0).prodMk
      ((contDiffAt_fst.fst.sp.prodMk
        ((contDiffAt_angle hp).comp u₀ contDiffAt_fst.snd.snd)).prodMk contDiffAt_snd)
  have cy : ContDiffAt ℝ k Y u₀ := contDiffAt_snd.tx
    (((o.flow (z := z) m.first.through).comp u₀ (g := inputs (ray C.g)) cl).fst)
  have cf : ContDiffAt ℝ k f u₀ := by
    have hc := (m.second.interior g.second (m.right g) (m.inside g) o).1
    rw [← he] at hc
    exact hc.comp u₀ (contDiffAt_fst.snd.fst.sp.prodMk cy)
  have cr : ContDiffAt ℝ k r u₀ :=
    cf.fst.sub (contDiffAt_pi.mp contDiffAt_fst.snd.fst 0)
  have hz : r u₀ = 0 := by
    change C.send d.rev (sp z') (Y u₀) - z' 0 = 0
    rw [he, m.second.send_eq g.second, sub_self]
  obtain ⟨T, cT, hT, rT, _⟩ := implicit_solution o.one cr hz (by
    obtain ⟨a, ha, hd⟩ := m.derivative g
    have hr : HasDerivAt (fun t => r (u, t)) a (y 0) := hd.sub_const _
    rw [hr.hasFDerivAt.fderiv]
    exact invertible_of_test rfl fun _ h => (mul_eq_zero.mp h).resolve_right ha.ne')
  let B (a : Data) := (a, T a)
  have hB : B u = u₀ := Prod.ext rfl hT
  have cB : ContDiffAt ℝ k B u := contDiffAt_id.prodMk cT
  have tB : Tendsto B (𝓝 u) (𝓝 u₀) := by rw [← hB]; exact cB.continuousAt
  have hm : ContDiffAt ℝ k (fun b => (Y b, (f b).2)) (B u) := by
    rw [hB]
    exact cy.prodMk cf.snd
  refine (hm.comp _ cB).congr_of_eventuallyEq ?_
  have gl := duo_near g (l := 𝓝 u) continuousAt_fst continuousAt_snd.fst
  have hl := (cl.continuousAt.tendsto.comp tB).eventually m.first.through.lives.eventually
  have gy : C.h.gap (Y u₀) < 0 := by rw [he]; exact m.gap g
  have hg := (cy.continuousAt.tendsto.comp tB).eventually
    ((open_neg C.H.setting.valid).mem_nhds gy)
  have hs : ∀ᶠ a in 𝓝 u, d.sgn * a.1 0 < d.sgn * T a := by
    refine (continuousAt_const.mul (continuousAt_pi.mp continuousAt_fst 0)).eventually_lt
      (continuousAt_const.mul cT.continuousAt) ?_
    rw [hT]
    exact m.first.strict (m.left g)
  filter_upwards [gl, hl, hg, hs, rT] with a ga la ha hs hr
  change C.h.gap (Y (B a)) < 0 at ha
  refine Meeting.eq ⟨light_path (rad_angle _) ?_ hs.le, ?_⟩ ga
  · exact C.through la (vertex_disk ga.first).2 (in_shell.mp (in_disk ha))
  · have hi := incidence (d := d.rev) ga.second (region_gap ha)
    have he : C.send d.rev (sp a.2.1) (Y (B a)) = a.2.1 0 := sub_eq_zero.mp hr
    rw [he, tx_sp] at hi
    exact hi

end Regularity

/-! ## Short contacts -/

section Algebra

variable {G : Mat 4 4} (hg : Sliced G) (hp : rad p = 1)
include hg hp

lemma pairing (hq : rad q = 1) (hne : p ≠ q) : 0 < wav G p ⬝ᵥ tang G q :=
  wav_tang_pos hg (unit_ne hp) (unit_ne hq)
    (by rwa [SmoothBranching.dir_eq hp, SmoothBranching.dir_eq hq])

lemma null_pairing : wav G p ⬝ᵥ tang G p = 0 := by
  rw [wav_dot hg (unit_ne hp), tang_null hg (unit_ne hp), mul_zero]

lemma elbow_time (hq : rad q = 1) (hne : p ≠ q) :
    (Cone.ofSlice G).time (tang G p + tang G q) := by
  have h := pairing hg hp hq hne
  rw [wav_dot hg (unit_ne hp)] at h
  exact hg.good.time_add_of_bil_neg (tang_causal hg (unit_ne hp)) (tang_causal hg (unit_ne hq))
    ((mul_pos_iff.mp h).resolve_left (fun h => (aff_neg hg (unit_ne hp)).asymm h.1)).2

lemma different (a b : ℝ) (hv : (Cone.ofSlice G).time (a • tang G p + b • tang G q)) :
    p ≠ q := by
  rintro rfl
  have hw := wav_spec hg (unit_ne hp)
  have h := hg.good.mono_dot_pos (hw.mono hg) hw.ne hv
  rw [← add_smul, dotProduct_smul, null_pairing hg hp, smul_zero] at h
  exact lt_irrefl _ h

lemma elbow_unique (hq : rad q = 1) (hne : p ≠ q) {r : V 3} (hr : rad r = 1)
    {a b : ℝ} (hb : 0 ≤ b) (he : tang G p + tang G q = a • tang G p + b • tang G r) :
    q = r := by
  have hd := different hg hp a b (he ▸ elbow_time hg hp hq hne)
  by_contra hn
  have he₁ := congrArg (wav G q ⬝ᵥ ·) he
  have he₂ := congrArg (wav G r ⬝ᵥ ·) he
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at he₁ he₂
  rw [null_pairing hg hq, add_zero] at he₁
  rw [null_pairing hg hr, mul_zero, add_zero] at he₂
  have ha : a ≤ 1 := by
    apply (mul_le_mul_iff_left₀ (pairing hg hq hp hne.symm)).mp
    rw [one_mul]
    exact (le_add_of_nonneg_right (mul_nonneg hb (pairing hg hq hr hn).le)).trans_eq he₁.symm
  exact (lt_add_of_pos_right _ (pairing hg hr hq (Ne.symm hn))).not_ge
    (he₂.trans_le (mul_le_of_le_one_left (pairing hg hr hp hd.symm).le ha))

end Algebra

section Scale

def sec (C : Stage) (z : V 4) (p : V 3) (y : V 4) :=
  tx 1 (secVel C.g (z 0) (sp z, p) (y 0))

lemma Light.sec_eq (h : C.Light d z p y) :
    (y 0 - z 0) • C.sec z p y = y - z := by
  by_cases he : y = z
  · rw [he, sub_self, sub_self, zero_smul]
  rw [sec, ← tx_smul, mul_one, secVel, ite_eq_right (h.time_ne he).symm, h.pos,
    smul_smul, mul_inv_cancel₀ (sub_ne_zero.mpr (h.time_ne he)), one_smul,
    tx_sub, tx_sp, tx_sp]

variable [LensAPI] {Z W Y : Hy (V 4)} {P Q : Hy (V 3)}

lemma sec_near (hx : z ∈ C.disk) (hp : rad p = 1)
    (hz : Near (𝓝 z) Z) (hP : Near (𝓝 p) P) (hy : Near (𝓝 (z 0)) (Y 0)) :
    Near (𝓝 (tang (C.g z) p)) (C.sec Z P Y) := by
  obtain ⟨_, hs, hw⟩ := C.H.fixed.window
  have hh := (C.H.through_past (e := (sp z, p)) hx.2 (unit_ne hp) (z 0) le_rfl).mono hs
  have hv := (hw.weak.secant hh
    (hz.apply 0).tendsto hy.tendsto (near_sp hz).tendsto).uf_near hP
  apply near_tx (.const 1)
  simpa only [Bichar.shift_zero, secVel, ite_true, tx_sp] using hv

lemma Meeting.parts {w : V 4} (m : C.Meeting .F z (z + t • w) p y q)
    (ht : 0 < t) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a+b = w 0 ∧
      w = a • C.sec z p y + b • C.sec (z + t • w) q y := by
  let u := z + t • w
  have h₁ : z 0 ≤ y 0 := by simpa using m.first.time
  have h₂ : y 0 ≤ u 0 := by simpa [Way.rev, u] using m.second.time
  refine ⟨_, _, mul_nonneg (inv_pos.mpr ht).le (sub_nonneg.mpr h₁),
    mul_nonneg (inv_pos.mpr ht).le (sub_nonneg.mpr h₂), ?_, ?_⟩
  · rw [← mul_add]
    change t⁻¹ * ((y 0 - z 0) + (z 0 + t * w 0 - y 0)) = _
    rw [show _ + (_ - y 0) = t * w 0 by ring, inv_mul_cancel_left₀ ht.ne']
  · rw [mul_smul, mul_smul, m.first.sec_eq, ← neg_sub (y 0) (u 0), neg_smul]
    dsimp only [u]
    rw [m.second.sec_eq, neg_sub, ← smul_add, add_comm (y - z), sub_add_sub_cancel,
      add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]

lemma tangent_contact (hx : z ∈ C.disk) (hz : Near (𝓝 z) Z)
    {v : V 4} (hw : Near (𝓝 v) W)
    {T : Hy ℝ} (ht : Near (𝓝 0) T) (ht' : Ev (0 < T))
    (hP : Near (𝓝 p) P) (hQ : Near (𝓝 q) Q)
    (m : Ev (C.Meeting .F Z (Z + T • W) P Y Q)) :
    Near (𝓝 z) Y ∧ ∃ a b : ℝ, 0 ≤ b ∧ v = a • tang (C.g z) p + b • tang (C.g z) q := by
  have hu : Near (𝓝 z) (Z + T • W) := by simpa using hz.add (ht.smul hw)
  have hy : Near (𝓝 (z 0)) (Y 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (hz.apply 0).tendsto (hu.apply 0).tendsto
      (m.mono fun m => by simpa using m.first.time)
      (m.mono fun m => by simpa [Way.rev] using m.second.time)
  have hp := (hP.map_nhds continuous_rad.continuousAt).eq_of_const (m.mono fun m => m.first.unit)
  have hq := (hQ.map_nhds continuous_rad.continuousAt).eq_of_const (m.mono fun m => m.second.unit)
  have hs := sec_near hx hp hz hP hy
  have hs' := sec_near hx hq hu hQ hy
  constructor
  · have h := ((hy.sub (hz.apply 0)).smul hs).add hz
    rw [sub_self, zero_smul, zero_add] at h
    exact h.congr (m.mono fun m => by rw [m.first.sec_eq, sub_add_cancel])
  · obtain ⟨A, h⟩ := ev_exists.mp ((m.and ht').mono fun h => h.1.parts h.2)
    obtain ⟨B, h⟩ := ev_exists.mp h
    have hv := hw.apply 0
    obtain ⟨r, hr⟩ := exists_gt (v 0)
    have hb : Ev (B ∈ Icc 0 r) :=
      (h.and (hv.ev (eventually_lt_nhds hr))).mono fun h =>
        ⟨h.1.2.1, (le_add_of_nonneg_left h.1.1).trans
          (h.1.2.2.1.trans_le h.2.le)⟩
    obtain ⟨b, hb', hb⟩ := isCompact_Icc.exists_near hb
    have ha : Near (𝓝 (v 0 - b)) A :=
      (hv.sub hb).congr (h.mono fun h => sub_eq_iff_eq_add.mpr h.2.2.1.symm)
    exact ⟨_, _, hb'.1, hw.eq_of_eq ((ha.smul hs).add (hb.smul hs')) (h.mono fun h => h.2.2.2)⟩

end Scale

lemma near_dist {E : Type} [PseudoMetricSpace E] {x : E} {X : Hy E} {ε : Hy ℝ}
    (he : Near (𝓝 0) ε) (h : Ev (dist X x ≤ ε)) : Near (𝓝 x) X :=
  tendsto_iff_dist_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he.tendsto
      (.of_forall fun _ => dist_nonneg) h)

lemma short_contact [LensAPI] (hx : C.rail (sp z))
    {v} (hv : (Cone.ofSlice (C.g z)).time v) :
    ∃ ε > (0 : ℝ), ∀ a : V 4, dist a z ≤ ε → ∀ w, dist w v ≤ ε →
      ∀ t ∈ Ioc 0 ε, ∀ p q y,
      C.Light .F a p y → C.Light .P (a + t • w) q y → ε ≤ dist p q := by
  apply (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)).and ?_ |>.exists
  refine eventually_iff_near.mpr fun ε hε => ev_forall.mpr fun a =>
    ev_imp.mpr fun ha => ev_forall.mpr fun w => ev_imp.mpr fun hw =>
    ev_forall.mpr fun t => ev_imp.mpr fun ht =>
    ev_forall.mpr fun P => ev_forall.mpr fun Q => ev_forall.mpr fun y =>
    ev_imp.mpr fun hl => ev_imp.mpr fun hr => ?_
  obtain ⟨p, hp, hP⟩ := near_angle (hl.mono fun h => h.unit)
  obtain ⟨q, _, hQ⟩ := near_angle (hr.mono fun h => h.unit)
  have hε := hε.of_within
  have ht' : Near (𝓝 0) t :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hε.tendsto
      (ht.mono fun h => h.1.le) (ht.mono fun h => h.2)
  obtain ⟨_, _, _, _, he⟩ := tangent_contact (Y := y) (vertex_disk hx) (near_dist hε ha)
    (near_dist hε hw) ht' (ht.mono fun h => h.1) hP hQ
    ((hl.and hr).mono fun h => ⟨h.1, h.2⟩)
  have hn : p ≠ q := different (C.sliced _ (vertex_disk hx)) hp _ _ (he ▸ hv)
  exact (hε.ev_lt (hP.dist hQ) (dist_pos.mpr hn)).mono fun h => h.le

lemma duo_line (hx : C.rail (sp z)) {v} (hv : (Cone.ofSlice (C.g z)).time v) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), C.Duo .F z (z + t • v) := by
  let f (t : ℝ) := z + t • v
  have hf : f 0 = z := by simp [f]
  have cf (t) : ContDiffAt ℝ 1 f t :=
    contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  have ht : Tendsto f (𝓝 0) (𝓝 z) := by rw [← hf]; exact (cf 0).continuousAt
  have cb : Continuous (fun g => bil g v v) := by unfold bil; fun_prop
  have hl := (cb.tendsto _).comp ((C.H.setting.cd z (vertex_disk hx)).continuousAt.tendsto.comp ht)
  obtain ⟨a, b, ⟨ha, hb⟩, h⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((((continuous_sp.tendsto _).comp ht).eventually (open_rail hx)).and
      (hl.eventually (eventually_lt_nhds hv.1)))
  filter_upwards [Ioo_mem_nhdsGT hb] with t ht
  have hs (s) (hs : s ∈ Icc 0 t) := h (show s ∈ Ioo a b from
    ⟨ha.trans_le hs.1, hs.2.trans_lt ht.2⟩)
  refine ⟨hx, (hs t ⟨ht.1.le, le_rfl⟩).1, ?_⟩
  change (Lor.ofSlice C.g).Chron C.disk z (f t)
  rw [← hf]
  refine Lor.Chron.of_deriv ht.1 (fun s _ => cf s)
    (fun s h => vertex_disk (hs s h).1) (fun s h => ?_)
  rw [(((hasDerivAt_id' s).smul_const v).const_add z).deriv, one_smul]
  exact ⟨(hs s h).2, hv.2⟩

lemma elbow [LensAPI] (hx : C.rail (sp z)) (hp : rad p = 1) (hq : rad q = 1) (hne : p ≠ q) :
    let v := tang (C.g z) p + tang (C.g z) q
    (Cone.ofSlice (C.g z)).time v ∧
      (∀ᶠ t : ℝ in 𝓝[>] 0, C.h.Pair C.g C.R 1 z (z + t • v)) ∧
      Tendsto (fun t : ℝ => C.contact .F z (z + t • v) p) (𝓝[>] 0) (𝓝 (z, q)) := by
  intro v
  have hg := C.sliced _ (vertex_disk hx)
  have hv := elbow_time hg hp hq hne
  have hl := duo_line hx hv
  refine ⟨hv, hl.mono (fun _ g => ⟨hx, g.second, .inl ⟨rfl, g.chron⟩⟩),
    tendsto_iff_near.mpr fun t ht => ?_⟩
  have m := (ht.ev hl).mono fun g => g.contact_spec hp
  obtain ⟨_, hr, hR⟩ := near_angle (m.mono fun m => m.second.unit)
  obtain ⟨hy, _, _, hb, he⟩ := tangent_contact (vertex_disk hx) (.const z)
    (.const v) ht.of_within ht.mem_of_within (.const p) hR m
  obtain rfl := elbow_unique hg hp hq hne hr hb he
  exact hy.prodMk hR

end Stage

/-! ## Long contact

We recall a uniformity property of north–south. After ordinary entry
near the sink, arbitrarily late departure is impossible. Otherwise,
recenter on a first exit to get a nonsink generator whose whole past
avoids the source (on period sections).
-/

section

lemma first_exit {f : ℝ → ℝ} (hc : Continuous f) {s t r : ℝ}
    (hle : s ≤ t) (ht : r ≤ f t) :
    ∃ u ≥ s, r ≤ f u ∧ ∀ v ∈ Ico s u, f v < r := by
  let S := Ici s ∩ {u | r ≤ f u}
  have h : IsClosed S := isClosed_Ici.inter (isClosed_le continuous_const hc)
  have hb : BddBelow S := ⟨s, fun _ hv => hv.1⟩
  have he := h.csInf_mem ⟨t, hle, ht⟩ hb
  exact ⟨_, he.1, he.2, fun _ hv => lt_of_not_ge fun hn =>
    hv.2.not_ge (csInf_le hb ⟨hv.1, hn⟩)⟩

variable {h : Sheet} {g : Met} {P : ℝ} {src sink : ℝ → V 3}

lemma sink_at_late [RayAPI]
    (hv : h.Raw g) (hp : h.Periodic g P) (hn : h.NS g 1 src sink)
    (ha : Function.Periodic src P) (hb : Function.Periodic sink P)
    {s : ℝ} {x : V 3} (hx₁ : rad x = 1) (hne : x ≠ src s)
    {σ : Hy ℝ} {q : Hy (V 3)} (hs : Near (𝓝 s) σ) (hx : Near (𝓝 x) q)
    {t : Hy ℝ} (ht : Near atTop t) {ε : ℝ} (hε : 0 < ε) :
    Ev (dist (h.step g σ q t) (sink t) ≤ ε) := by
  have hc := (hn.sinkPole.orbit.cd hv).continuous
  obtain ⟨r, hr, hr'⟩ := exists_between (lt_min hε (dist_pos.mpr (hn.ne 0)))
  obtain ⟨hre, hrd⟩ := lt_min_iff.mp hr'
  obtain ⟨L, hL⟩ := hn.forward hx₁ hne (r/2) (half_pos hr)
  let b := s + L
  by_contra hf
  obtain ⟨u, hu⟩ := ev_exists.mp <| ((ht.ev (eventually_ge_atTop b)).and
    (ev_not.mpr hf)).mono fun hp' =>
      first_exit (((hv.orbit_step σ q).cd hv).continuous.dist hc)
        hp'.1 (hre.le.trans (le_of_not_ge hp'.2))
  have hu' : Near atTop u := by
    rcases time_tri u with hlu | hlu | ⟨c, hc'⟩
    · obtain ⟨_, hl, h⟩ := ((hlu.ev (eventually_lt_atBot b)).and hu).exists
      exact (hl.not_ge h.1).elim
    · exact hlu
    · have hbc := (Near.const b).le hc' (hu.mono fun h => h.1)
      have hl := hL c (by rw [one_mul]; exact le_sub_iff_add_le'.mpr hbc)
      have hg := (hs.prodMk (hx.prodMk hc')).map_nhds (hv.cd_step s hx₁ c).continuousAt
      have hr' := (Near.const r).le (hg.dist (hc'.map_nhds hc.continuousAt))
        (hu.mono fun h => h.2.1)
      exact False.elim ((half_lt_self hr).not_ge (hr'.trans hl))
  obtain ⟨c, n, hc'⟩ := recenter hp.pos u
  obtain ⟨y, hy₁, hy⟩ := near_angle (.of_forall (h.rad_step g σ q u))
  have hyn : y ≠ sink c := by
    have hu₁ := (Near.const r).le (hy.dist (hc'.map_nhds hc.continuousAt))
      (hu.mono fun h => by rw [hb.zsmul]; exact h.2.1)
    exact dist_pos.mp (hr.trans_le hu₁)
  have trapped (w : ℝ) (hw : w < c) : dist (h.step g c y w) (sink w) ≤ r := by
    have hw' : Near (𝓝 w) (u + (w-c) + n • P) := by
      simp only [add_right_comm _ (w-c) (_ • P)]
      simpa using hc'.add (Near.const (w-c))
    have hg := (hc'.prodMk (hy.prodMk hw')).map_nhds (hv.cd_step c hy₁ w).continuousAt
    refine (hg.dist (hw'.map_nhds hc.continuousAt)).le (.const r) ?_
    filter_upwards [hu, hu'.ev (eventually_ge_atTop (b-(w-c)))] with i hi hb'
    rw [tri, hb.zsmul, ← hv.shift_step, shift_zsmul hp.sheet,
      regionShift_zsmul hp.metric, hv.step_comp]
    exact (hi.2.2 _ ⟨sub_le_iff_le_add.mp hb', add_lt_of_neg_right _ (sub_neg.mpr hw)⟩).le
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (sub_pos.mpr hrd)
  obtain ⟨M, hM⟩ := hn.backward hy₁ hyn δ hδ
  obtain ⟨m, _, hm⟩ := (existsUnique_add_zsmul_mem_Ico hp.pos 0 (min c (c-M) - P)).exists
  rw [sub_add_cancel, lt_min_iff] at hm
  have hs' := hM _ (by rw [neg_one_mul, neg_sub]; exact le_sub_comm.mp hm.2.le)
  have he := (dist_triangle _ _ _).trans
    (add_le_add (le_trans (dist_comm _ _).le hs') (trapped _ hm.1))
  rw [ha.zsmul, hb.zsmul] at he
  exact (lt_sub_iff_add_lt.mp hδ').not_ge he

end

namespace Stage

variable [Lor.PathTheory] [ReachAPI] [TubeAPI]
    [BasinAPI] [ArenaWindowAPI] [GentleTransferAPI]
variable {C : Stage} {z y : V 4} {p : V 3}

set_option linter.unusedSectionVars false

lemma Light.cross_time (h : C.Light .F z p y) (hz : C.rail (sp z)) (hg : C.h.gap y = 0) :
    y 0 = C.h.hit C.g C.R (z 0) (sp z, p) := by
  have hx : C.h.gap (tx (z 0) (sp z)) < 0 := by rw [tx_sp]; exact hz.vertex.gap
  obtain ⟨_, _, _, _, ht⟩ := C.H.hit_spec (e := (sp z, p)) hx (unit_ne h.unit)
  obtain ⟨hl, hr⟩ := ht _ h.through
  simp only [h.pos, tx_sp, hg] at hl hr
  exact le_antisymm (le_of_not_gt fun h => lt_irrefl _ (hr h))
    (le_of_not_gt fun h => lt_irrefl _ (hl h))

lemma Light.shift {d : Way} (h : C.Light d z p y) (n : ℤ) :
    C.Light d (z + tx (n • C.P) 0) p (y + tx (n • C.P) 0) := by
  refine (incidence_shift ..).mp ?_
  rwa [regionShift_zsmul C.H.setting.periodic.metric]

variable {Z Z' Y B : Hy (V 4)} {P Q : Hy (V 3)}

lemma future_limit (hx : C.rail (sp z)) (hz : Near (𝓝 z) Z) (hp : Near (𝓝 p) P)
    (h : Ev (C.Light .F Z P Y)) :
    ∃ y, Near (𝓝 y) Y ∧ C.Light .F z p y := by
  obtain ⟨r, hr⟩ := (duration hx (near_sp hz) h).resolve_right (fun h => by cases h.1)
  have ht : Near (𝓝 (r + z 0)) (Y 0) := by simpa using hr.add (hz.apply 0)
  obtain ⟨_, _, hs⟩ := (isCompact_rad_le C.R).exists_near (h.mono fun h => h.disk.2)
  have hy := near_tx ht hs
  simp only [tx_sp] at hy
  exact ⟨_, hy, closed hz hp hy h⟩

variable [RayAPI] [LabelAPI] {src sink : ℝ → V 3}

lemma Light.read (h : C.Light .P z p y) :
    C.h.step C.g (y 0) (C.h.label C.g (y 0) (C.out z p y)) (z 0) =
      C.h.label C.g (z 0) (sp z, p) := by
  have ha := C.H.approaches (e := C.out z p y) (y 0) (h.proj.symm ▸ h.disk.2)
    h.through.lives.p_finish.2
  have he := (C.H.labeling.label_pRay ha h.through.lives.p_rev).symm
  rwa [h.back] at he

variable (hn : C.h.NS C.g 1 src sink)
    (ha : Function.Periodic src C.P) (hb : Function.Periodic sink C.P)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
include hn ha hb hδ hε

lemma long_aux (hx : C.rail (sp z)) {x'} (hx' : C.rail x')
    (hz : Near (𝓝 z) Z) (hz' : Near (𝓝 x') (sp Z')) (ht : Near atTop (Z' 0))
    (hl : Ev (C.Light .F Z P B)) (hg : Ev (C.h.gap B = 0))
    (hd : Ev (δ ≤ dist (angle (sp B)) (src (B 0))))
    (hm : Ev (C.Light .F Z P Y)) (hm' : Ev (C.Light .P Z' Q Y)) :
    Ev (dist (C.h.label C.g (Z' 0) (sp Z', Q)) (sink (Z' 0)) ≤ ε) := by
  obtain ⟨p, _, hp⟩ := near_angle (hl.mono fun h => h.unit)
  obtain ⟨b, hB, hl₀⟩ := future_limit hx hz hp hl
  obtain ⟨y, hY, hm₀⟩ := future_limit hx hz hp hm
  have hv := C.H.setting.valid
  have hgb : C.h.gap b = 0 :=
    le_antisymm (hB.closed (closed_nonpos hv) (hg.mono fun h => h.le))
      (hB.closed (closed_nonneg hv) (hg.mono fun h => h.ge))
  rcases duration hx' hz' hm' with ⟨r, hr⟩ | ⟨_, hw⟩
  · have hu : Near (𝓝 (y 0 - r)) (Z' 0) := by simpa using (hY.apply 0).sub hr
    exact (not_tendsto_atTop_of_tendsto_nhds hu.tendsto ht).elim
  obtain ⟨hgy, e, he, hout, hproj⟩ := horizon_limit hY hm' hw
  have heq : b = y :=
    hl₀.run.symm.trans ((congrArg (C.path z p)
      ((hl₀.cross_time hx hgb).trans (hm₀.cross_time hx hgy).symm)).trans hm₀.run)
  subst b
  have hpos : sp y ≠ 0 := by
    intro hz
    rw [← tx_sp y, hz] at hgy
    exact (gap_zero_pos hv _).ne hgy
  have hne : angle (sp y) ≠ src (y 0) :=
    have hc := (hn.sourcePole.orbit.cd hv.raw).continuous
    dist_pos.mp (hδ.trans_le ((Near.const δ).le
      (((near_sp hB).map_nhds (contDiffAt_angle (k := 1) hpos).continuousAt).dist
        ((hB.apply 0).map_nhds hc.continuousAt)) hd))
  have he₀ := (hv.defect_eq_zero ..).mp he.defect
  rw [hproj] at he₀
  have he₁ : C.h.label C.g (y 0) e = angle (sp y) := by
    rw [he₀, hv.label_phase]
    simp
  have hq := ((hY.apply 0).prodMk hout).map_nhds (C.H.labeling.label_cd he.approaches).continuousAt
  simp only [he₁] at hq
  have hs := sink_at_late hv.raw C.H.setting.periodic hn ha hb (rad_angle _) hne
    (hY.apply 0) hq ht hε
  exact (hs.and hm').mono fun h => by rw [← h.2.read]; exact h.1

lemma long_contact {D} (hc : IsCompact D) (hr : ∀ x ∈ D, C.rail x) :
    ∃ T : ℝ, ∀ z z' : V 4, sp z ∈ D → sp z' ∈ D → T ≤ z' 0 - z 0 →
      ∀ p b, C.Light .F z p b → C.h.gap b = 0 →
        δ ≤ dist (angle (sp b)) (src (b 0)) →
      ∀ y q, C.Light .F z p y → C.Light .P z' q y →
      dist (C.h.label C.g (z' 0) (sp z', q)) (sink (z' 0)) ≤ ε := by
  apply Eventually.exists (f := atTop)
  refine eventually_iff_near.mpr fun T hT =>
    ev_forall.mpr fun Z => ev_forall.mpr fun Z' =>
    ev_imp.mpr fun hz => ev_imp.mpr fun hz' => ev_imp.mpr fun ht =>
    ev_forall.mpr fun P => ev_forall.mpr fun B =>
    ev_imp.mpr fun hl => ev_imp.mpr fun hg => ev_imp.mpr fun hd =>
    ev_forall.mpr fun Y => ev_forall.mpr fun Q =>
    ev_imp.mpr fun hm => ev_imp.mpr fun hm' => ?_
  have ht : Near atTop (Z' 0 - Z 0) := tendsto_atTop_mono' _ ht hT
  have hp := C.H.setting.periodic
  obtain ⟨x, hx, hz⟩ := hc.exists_near hz
  obtain ⟨x', hx', hz'⟩ := hc.exists_near hz'
  obtain ⟨s, n, hs⟩ := recenter hp.pos (Z 0)
  let v : Hy (V 4) := tx (n • C.P) 0
  have hz : Near (𝓝 (tx s x)) (Z + v) :=
    (near_tx hs hz).congr (.of_forall fun {_} => by rw [← add_zero (sp Z), tx_add, tx_sp])
  have hz' : Near (𝓝 x') (sp (Z' + v)) := by simpa only [v, sp_add, sp_tx, add_zero]
  have ht : Near atTop ((Z' + v) 0) := by
    simpa only [← add_assoc, sub_add_cancel] using! ht.tendsto.atTop_add hs.tendsto
  have hs := long_aux hn ha hb hδ hε (by rw [sp_tx]; exact hr _ hx) (hr _ hx') hz hz' ht
    (hl.mono fun h => h.shift n)
    (by simpa only [gap_period hp])
    (by simpa only [sp_add, sp_tx, add_zero, Pi.add_apply, tx_zero,
      show ∀ i : ℤ, ∀ x, src (x + i • C.P) = src x from ha.zsmul])
    (hm.mono fun h => h.shift n) (hm'.mono fun h => h.shift n)
  simpa only [v, sp_add, sp_tx, add_zero, Pi.add_apply, tx_zero,
    show ∀ i : ℤ, ∀ x, sink (x + i • C.P) = sink x from hb.zsmul, ← label_shift,
    shift_zsmul hp.sheet, regionShift_zsmul hp.metric] using hs

end Stage

open Stage

abbrev stage {h : Sheet} {g : Met} {P R ξ} (H : h.Arena g P R ξ) : Stage :=
  ⟨_, _, _, _, _, H⟩

theorem arenaAPI [Lor.PathTheory] [ReachAPI] [TubeAPI]
    [BasinAPI] [ArenaWindowAPI] [GentleTransferAPI]
    [LabelAPI] [RayAPI] [LensAPI] : ArenaAPI where
  rail_open H := rail_open H
  incidence H d hd x hx y hy := by
    obtain ⟨w, rfl⟩ := Way.obtain_way hd
    exact incidence (C := stage H) (d := w) hx hy
  recv H d hd z hx p y hi := by
    obtain ⟨w, rfl⟩ := Way.obtain_way hd
    exact Light.receives (C := stage H) (d := w) hi hx
  emit_eq H d hd z hx p y hi := by
    obtain ⟨w, rfl⟩ := Way.obtain_way hd
    exact Light.send_eq (C := stage H) (d := w) hi hx
  aim_eq H d hd z hx p y hi hn := by
    obtain ⟨w, rfl⟩ := Way.obtain_way hd
    exact Light.target_eq (C := stage H) (d := w) hi hx hn
  emit_continuous H d hd x hx y hy := by
    obtain ⟨w, rfl⟩ := Way.obtain_way hd
    exact continuous (C := stage H) (d := w) hx hy
  emit_cd H k hc d hd x hx y hy hn := by
    obtain ⟨w, rfl⟩ := Way.obtain_way hd
    obtain ⟨_, hk, o⟩ := raise (C := stage H) k hc
    exact (regular (C := stage H) (d := w) o hx hy hn).of_le hk
  emit_deriv H d hd z hx p y hi hn hy v := by
    obtain ⟨w, rfl⟩ := Way.obtain_way hd
    exact (Light.differential (C := stage H) (d := w) hi hx hn hy).2 v
  emit_causal H d hd x hx y y' hy hc := by
    obtain ⟨w, rfl⟩ := Way.obtain_way hd
    exact le_of_go (C := stage H) (d := w) hx hy hc
  emit_chron H d hd x hx y y' hy hc := by
    obtain ⟨w, rfl⟩ := Way.obtain_way hd
    exact lt_of_go (C := stage H) (d := w) hx hy hc
  emit_future H x hx s y hy := future (C := stage H) hx hy
  emit_past H x hx s y hy := past (C := stage H) hx hy
  exclusive H z z' hz hz' hc d hd p y hi p' hi' := by
    obtain ⟨w, rfl⟩ := Way.obtain_way hd
    exact exclusive (C := stage H) (d := w) hi hz hi' hz' hc
  emit_lip H D hc hr c hc₀ hv d hd y hy x x' hx hx' := by
    obtain ⟨w, rfl⟩ := Way.obtain_way hd
    exact lip (C := stage H) (d := w) hc hr hc₀ hv hy hx hx'
  late H x hx y hy := late (C := stage H) hx hy
  emit_orbit H x hx q hq := send_orbit (C := stage H) hx hq
  partner_spec H z z' d hp p hu := by
    obtain ⟨w, rfl⟩ := Way.obtain_way hp.sign
    have g := Duo.ofPair (C := stage H) (d := w) hp
    exact g.spec hu
  partner_eq H z z' d hp p y hi p' hi' := by
    obtain ⟨w, rfl⟩ := Way.obtain_way hp.sign
    have g := Duo.ofPair (C := stage H) (d := w) hp
    rw [← w.rev_sign] at hi'
    have m : (stage H).Meeting w z z' p y p' := ⟨hi, hi'⟩
    exact m.eq g
  transverse H z z' d hp p y hi p' hi' := by
    obtain ⟨w, rfl⟩ := Way.obtain_way hp.sign
    have g := Duo.ofPair (C := stage H) (d := w) hp
    rw [← w.rev_sign] at hi'
    have m : (stage H).Meeting w z z' p y p' := ⟨hi, hi'⟩
    exact ⟨m.left g, m.right g, m.transverse g⟩
  partner_cd H k hc z z' d hp p hn := by
    obtain ⟨w, rfl⟩ := Way.obtain_way hp.sign
    have g := Duo.ofPair (C := stage H) (d := w) hp
    obtain ⟨_, hk, o⟩ := raise (C := stage H) k hc
    exact (g.regular o hn).of_le hk
  elbow H z hz p q hp hq hn := elbow (C := stage H) hz hp hq hn
  short H z hz v hv := short_contact (C := stage H) hz hv
  long_contact H src sink hn ha hb D hc hr δ ε hδ hε := long_contact (C := stage H) hn ha hb hδ hε hc hr
  not_chord H z z' hz hz' d hd p y hi p' hi' := by
    obtain ⟨w, rfl⟩ := Way.obtain_way hd
    exact not_chord (C := stage H) (d := w) hi hz hi' hz'

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Geometry.Sheet.GentleProof.arenaAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.GentleProof
