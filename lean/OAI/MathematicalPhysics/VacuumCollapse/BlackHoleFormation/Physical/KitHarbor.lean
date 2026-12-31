module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Welcome
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.KitHost
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBump
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorVacuumIso

/-!
# The smooth past collar
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
section
namespace Physical
open SmoothBranching SmoothBranching.Cone.Extensions SmoothBranching.Extensions

open _root_.Set _root_.Filter SmoothBranching.Glue SmoothBranching.NP Pulse.Old
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

/-!
## Straightening exactly in the seam chart
-/

section

lemma curtain {S : Set (V 4)} (c : IsClosed S) (P : V 4 → Prop) (near : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, P y) :
    ∃ t : V 4 → ℝ, ContDiff ℝ ∞ t ∧ (∀ x, t x ∈ Icc 0 1) ∧
    (∀ x ∈ S, t =ᶠ[𝓝 x] 1) ∧ (∀ x, ¬ P x → t =ᶠ[𝓝 x] 0) := by
  obtain ⟨t, c, v, e, d⟩ := (flat 4).exists_cutoff (t := {x | P x}) c
    (fun x hx => mem_interior_iff_mem_nhds.mpr (near x hx))
  exact ⟨t, contDiff_iff_contDiffAt.mpr (fun x => (cdAt_iff_contDiffAt (flat 4) line).mp
      (c.cdAt (reg_flat x) (by decide))),
    v, e, fun _ n => notMem_tsupport_iff_eventuallyEq.mp (fun k => n (d k))⟩

namespace Host
variable (h : Host) {x q : V 4}

lemma past_clock (hx : x ∈ h.A) : (window h.X h.s.past x).temporal (Pi.single 0 1) := by
  obtain ⟨_, r, e⟩ := h.hs.cone_past _ hx.1
  have sliced := (h.ha.past.margin _ hx.1).self_of_nhds.2.1
  rw [show window h.X h.s.past x = _ from e, Cone.scale_temporal _ r]
  exact sliced.temporal

lemma positive_rise {F : V 4 → V 4} (hw : W q = 0)
    (d : Here (flat 4) 41 F q)
    (eq : ∀ᶠ y in 𝓝 q, W y = 0 → F y = h.face y)
    (s : ∀ᶠ y in 𝓝 q, 0 < W y → F y ∈ cone) :
    0 < fderiv ℝ (Disk.gap ∘ F) q (inward q) := by
  obtain ⟨a, n⟩ : F q ∈ scri ∧ F q ≠ 0 := (eq.self_of_nhds hw).symm ▸ h.face_scri hw
  have g := Disk.cd (k := 1) a n
  have f := cdAt_flat_iff.mp (d.cd.of_le (show 1 ≤ (41 : ℕ∞ω) by decide))
  have nz : fderiv ℝ (Disk.gap ∘ F) q ≠ 0 := by
    rw [fderiv_comp q (g.differentiableAt one_ne_zero) (f.differentiableAt one_ne_zero)]
    intro e
    apply Disk.submersion a n
    ext v
    obtain ⟨w, rfl⟩ := mulVec_surjective_iff_det_ne.mpr
      (show (jacmat F q).det ≠ 0 from d.det) v
    rw [jacmat_mulVec, ← ContinuousLinearMap.comp_apply, e]
    rfl
  obtain ⟨r, rp, e⟩ := Disk.divide_pos (cd_W (collar_lt hw)) (g.comp _ f)
    (dW_ne hw) nz hw
    (eq.mono (fun _ e hw => by
      rw [Function.comp_apply, e hw]
      exact sub_eq_zero.mpr (h.face_scri hw).1.1.symm))
    (s.mono fun _ s p => sub_nonneg.mpr (s p))
  rw [e, smul_apply, dW hw]
  exact mul_pos rp one_pos

local notation "χ" => h.a.b.past.χ

lemma wet (hq : q ∈ h.seam) : ∀ᶠ y in 𝓝 q, W y = 0 → h.Rise χ y := by
  have b := h.ha.shape.past
  have l := h.seam_lo hq
  have d : Here (flat 4) 41 χ q :=
    ⟨cdAt_flat_iff.mpr ((b.chart l).1.of_le (by decide)), (b.chart l).2⟩
  have x : χ q ∈ h.A := by
    rw [(h.germ hq).self_of_nhds hq.1]
    exact (h.overlap (h.seam_ap hq)).mpr hq
  have s := h.hs.source_past x.1
  have tm := ((h.cozy _).in_chart h.hs.chart_past s).self_of_nhds.1.cont.tendsto.eventually_temporal
    tendsto_const_nhds (h.past_clock x)
  filter_upwards [d.eventually reg_flat, d.cd.continuousAt.eventually tm,
    d.cd.continuousAt.eventually (h.s.past.open_source.eventually_mem s),
    (h.germ hq).eventually_nhds, (h.ha.matchAP.scri l hq.1).eventually_nhds,
    (b.scri_cut l).eventually_nhds, (h.meet.lo _ l).eventually_nhds]
    with y d t s g c r e hw
  refine ⟨hw, c.mono (fun _ => And.left), g,
    h.positive_rise hw d g (r.mono fun _ h p => h.1.mpr p.le), ?_⟩
  rw [← window_congr e, window_comp (.chart h.hs.chart_past (by decide) s) d]
  intro v hv nv
  simpa [← jacmat_eq_jac, jacmat_mulVec] using t _ ((Cone.pull_causal _ d.det).mp hv)
    (mulVec_ne_zero (mulVec_injective_iff_det_ne.mpr d.det) nv)

structure Route (ψ : OpenPartialHomeomorph (V 4) (V 4)) : Prop where
  source : h.a.apFace ⊆ ψ.source
  chart : IsChart (flat 4) ∞ ψ.symm
  rise : ∀ q ∈ h.a.apFace, h.Rise ψ q
  germ : ∀ q ∈ h.seam, ψ =ᶠ[𝓝 q] χ

lemma route : ∃ ψ, h.Route ψ := by
  obtain ⟨F, f⟩ := h.draft_rise
  obtain ⟨t, c, v, one, zero⟩ := curtain h.closed_seam _ (fun _ => h.wet)
  let G q := F q + t q • (χ q - F q)
  have g q (hq : q ∈ h.a.apFace) : h.Rise G q := by
    by_cases r : h.Rise χ q
    · exact (f q hq).interpolate r c (v q)
    refine (f q hq).congr ?_
    filter_upwards [zero q (fun k => r (k hq.1))] with _ e
    simp [G, e]
  obtain ⟨ψ, s, e, ch⟩ := Here.along (by decide)
    (fun q hq => (g q hq).here) (h.localizes g)
  refine ⟨ψ, s, ch, by rw [e]; exact g, fun q hq => ?_⟩
  rw [e]
  filter_upwards [one q hq] with _ eq
  simp [G, eq]

end Host

end

/-!
## A single collar chart
-/

namespace Host

structure Gate (h : Host) (ψ : OpenPartialHomeomorph (V 4) (V 4))
    (e : OpenPartialHomeomorph (V 4) h.X.N) : Prop extends h.Route ψ where
  covers : scri ⊆ e.source
  valid : IsChart h.X.N 41 e.symm
  early : ∀ x ∈ h.A, e =ᶠ[𝓝 x] h.s.past
  late : ∀ x ∈ h.B, e =ᶠ[𝓝 x] h.ap ∘ ψ.symm

variable {h : Host} {ψ : OpenPartialHomeomorph (V 4) (V 4)}
  {e : OpenPartialHomeomorph (V 4) h.X.N} {x q : V 4}

namespace Route
variable (r : h.Route ψ)
include r

lemma B : h.B = ψ '' h.a.apFace :=
  image_congr fun _ hq => (r.rise _ hq).eq.symm

lemma face (hq : q ∈ h.a.apFace) : ψ q ∈ h.B :=
  r.B.symm ▸ mem_image_of_mem _ hq

lemma late_source : h.B ⊆ (ψ.symm.trans h.ap).source := by
  rw [r.B]
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨ψ.map_source (r.source hq),
    show h.ap.source (ψ.symm (ψ q)) from (ψ.left_inv (r.source hq)).symm ▸ h.door.source hq⟩

lemma glue (hx : x ∈ h.A ∩ closure h.B) :
    h.s.past =ᶠ[𝓝 x] h.ap ∘ ψ.symm := by
  obtain ⟨q, hq, rfl⟩ := (Set.ext_iff.mp r.B _).mp (h.overlap_closure hx.1 hx.2)
  have s := (h.overlap hq).mp ((r.rise _ hq).eq ▸ hx.1)
  rw [← ψ.map_nhds_eq (r.source hq)]
  apply eventually_map.mpr
  filter_upwards [r.germ q s, h.meet.lo q (h.seam_lo s), ψ.eventually_left_inverse (r.source hq)]
    with y e eq l
  rw [Function.comp_apply, l, e]
  exact eq

lemma sym_here (hx : x ∈ ψ.target) : Here (flat 4) 41 ψ.symm x :=
  ⟨(r.chart.cdAt hx).of_le (by decide), (r.chart.of_le (by decide)).det_jac_ne hx⟩

end Route

lemma joined {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [T2Space N]
    {A B : Set M} (ac : IsCompact A)
    {f : M → N}
    {p q : OpenPartialHomeomorph M N}
    (ap : A ⊆ p.source) (bq : B ⊆ q.source) (early : EqOn f p A) (late : EqOn f q B)
    {K : Set N} (c : IsClosed K) (maps : MapsTo q B K)
    (hit : ∀ x ∈ A, p x ∈ K → x ∈ B) : Localizes f (A ∪ B) := by
  intro x hx S s
  have loc {T : Set M} {g : OpenPartialHomeomorph M N}
      (sub : T ⊆ g.source) (eq : EqOn f g T) (mem : x ∈ T) :
      ∀ᶠ y in 𝓝 (f x), ∀ z ∈ T, f z = y → z ∈ S := by
    rw [eq mem, ← g.map_nhds_eq (sub mem), eventually_map]
    filter_upwards [s, g.open_source.mem_nhds (sub mem)] with _ sy gy z hz he
    exact (g.injOn (sub hz) gy ((eq hz).symm.trans he)).symm ▸ sy
  have b : ∀ᶠ y in 𝓝 (f x), ∀ z ∈ B, f z = y → z ∈ S := by
    by_cases k : f x ∈ K
    · exact loc bq late (hx.elim (fun a => hit x a (early a ▸ k)) id)
    filter_upwards [c.isOpen_compl.mem_nhds k] with _ n z hz he
    exact (n (((late hz).symm.trans he) ▸ maps hz)).elim
  have a : ∀ᶠ y in 𝓝 (f x), ∀ z ∈ A, f z = y → z ∈ S := by
    rcases hx with a | u
    · exact loc ap early a
    by_cases k : f x ∈ p '' A
    · obtain ⟨z, hz, e⟩ := k
      have vz := hit z hz ((e.trans (late u)).symm ▸ maps u)
      exact loc ap early ((q.injOn (bq vz) (bq u)
        (by rw [← late vz, early hz, e, late u])) ▸ hz)
    have cl := (ac.image_of_continuousOn (p.continuousOn.mono ap)).isClosed
    filter_upwards [cl.isOpen_compl.mem_nhds k] with _ n z hz he
    exact (n ⟨z, hz, (early hz).symm.trans he⟩).elim
  filter_upwards [a, b] with _ a b z hz using hz.elim (a z) (b z)

lemma gate (h : Host) : ∃ ψ e, h.Gate ψ e := by
  obtain ⟨ψ, r⟩ := h.route
  have : Nonempty h.X.N := ⟨h.ap 0⟩
  obtain ⟨f, a, b⟩ := pair_germs h.compact_A.isClosed isClosed_closure (fun _ => r.glue)
  have b' x (hx : x ∈ h.B) := b x (subset_closure hx)
  have s := (show h.A ⊆ _ from inter_subset_left).trans h.hs.source_past
  have reg x (hx : x ∈ h.A ∪ h.B) : Here h.X.N 41 f x := by
    rcases hx with l | u
    · exact (Here.chart h.hs.chart_past (by decide) (s l)).congr (a x l)
    · obtain ⟨m, n⟩ := r.late_source u
      exact ((Here.chart h.door.chart (by decide) n).comp (by decide)
        (r.sym_here m)).congr (b' x u)
  have maps : MapsTo (ψ.symm.trans h.ap) h.B h.K := by
    rw [r.B]
    rintro _ ⟨q, hq, rfl⟩
    change h.ap (ψ.symm (ψ q)) ∈ h.K
    rw [ψ.left_inv (r.source hq)]
    exact h.door.maps hq
  obtain ⟨e, c, rfl, ch⟩ := Here.along (by decide)
    (fun x hx => (reg x hx).eventually h.ok.reg)
    (joined h.compact_A s r.late_source (fun _ hx => (a _ hx).eq_of_nhds)
      (fun _ hx => (b' _ hx).eq_of_nhds) h.closed maps (fun _ => h.hit_of_K))
  exact ⟨ψ, e, r, h.cover.symm ▸ c, ch, a, b'⟩

namespace Gate
variable (g : h.Gate ψ e)
include g

lemma seam (hq : q ∈ h.a.apFace) : e ∘ ψ =ᶠ[𝓝 q] h.ap := by
  filter_upwards [ψ.eventually_left_inverse (g.source hq),
    (ψ.continuousAt (g.source hq)).eventually (g.late _ (g.face hq))] with y eq f
  exact f.trans (congrArg _ eq)

lemma image : e '' scri = h.s.minus h.a h.ap := by
  rw [h.cover, image_union,
    image_congr (show EqOn e h.s.past h.A from fun _ hx => (g.early _ hx).eq_of_nhds),
    g.B, ← image_comp,
    image_congr (show EqOn (e ∘ ψ) h.ap h.a.apFace from fun _ hq => (g.seam hq).eq_of_nhds)]
  rfl

lemma here (hx : x ∈ scri) : Here h.X.N 41 e x :=
  .chart g.valid (by decide) (g.covers hx)

lemma reg (hx : x ∈ scri) : ∀ᶠ y in 𝓝 x, Mix.Reg 1 (window h.X e) y :=
  (h.cozy _).window_reg (g.here hx) h.ok.reg

end Gate
end Host

/-!
## Reading the chart at Scri
-/

namespace Host
variable {h : Host} {ψ : OpenPartialHomeomorph (V 4) (V 4)}
  {e : OpenPartialHomeomorph (V 4) h.X.N} {x q : V 4}

local notation "D" => window h.X e
local notation "v" => h.X.Ω ∘ e
local notation "raw" => h.a.pastRaw.cone

namespace Gate
variable (g : h.Gate ψ e)
include g

lemma side (hx : x ∈ scri) :
    v x = 0 ∧ ∀ᶠ y in 𝓝 x, (y ∈ inside → 0 < v y) ∧ (x ≠ 0 → 0 < v y → y ∈ inside) := by
  rw [h.cover] at hx
  rcases hx with a | b
  · have s := h.hs.source_past a.1
    refine ⟨by rw [Function.comp_apply, (g.early _ a).eq_of_nhds]; exact (h.hs.side_past x s).2 a.2, ?_⟩
    filter_upwards [g.early _ a, h.s.past.open_source.eventually_mem s,
      eventually_all.mpr (fun n => h.hs.local_side _ a.1 n),
      (continuous_apply 0).continuousAt.eventually (gt_mem_nhds a.2.2)]
      with y eq s' i t
    rw [Function.comp_apply, eq]
    have w := h.hs.side_past _ s'
    exact ⟨w.1, fun n p => ⟨lt_of_le_of_ne ((i n).mp p.le)
      (fun eq => p.ne' (w.2 ⟨eq, t⟩)), t⟩⟩
  · rw [g.B] at b
    obtain ⟨q, hq, rfl⟩ := b
    have w : ∀ᶠ r in 𝓝 q, v (ψ r) = W r / h.a.R :=
      ((g.seam hq).fun_comp h.X.Ω).trans (h.door.omega q hq)
    refine ⟨by rw [w.self_of_nhds, hq.1, zero_div], ?_⟩
    rw [← ψ.map_nhds_eq (g.source hq), eventually_map]
    filter_upwards [w, (g.rise _ hq).side] with _ e i
    rw [e, div_pos_iff_of_pos_right h.pos]
    exact ⟨i.2.mpr, fun _ => i.2.mp⟩

lemma ap_match (hq : q ∈ h.a.apFace) : ∀ᶠ r in 𝓝 q,
    (D (ψ r)).pull (jacmat ψ r) = window h.X h.ap r ∧ v (ψ r) = W r / h.a.R := by
  have sx := g.covers (show ψ q ∈ scri from h.cover.symm ▸ Or.inr (g.face hq))
  have s := g.source hq
  filter_upwards [(g.seam hq).eventually_nhds, h.door.omega _ hq, ψ.open_source.mem_nhds s,
    (ψ.continuousAt s).eventually (e.open_source.eventually_mem sx)] with r eq w r' m
  have c := g.chart.of_le (show (41 : ℕ∞ω) ≤ ∞ by decide)
  rw [← window_comp (.chart g.valid (by decide) m) (.chart c (by decide) r')]
  exact ⟨window_congr eq, (congrArg h.X.Ω eq.self_of_nhds).trans w⟩

lemma temporal (hx : x ∈ scri) : (D x).temporal (Pi.single 0 1) := by
  rw [h.cover, g.B] at hx
  rcases hx with a | ⟨q, hq, rfl⟩
  · rw [window_congr (g.early _ a)]
    exact h.past_clock a
  · have d : (jacmat ψ q).det ≠ 0 := (Here.chart g.chart (by decide) (g.source hq)).det
    rw [← Cone.pull_temporal _ d, (g.ap_match hq).self_of_nhds.1]
    intro u hu nu
    rw [transpose_mulVec_dot, jacmat_mulVec]
    simpa using (g.rise _ hq).clock _ hu nu

lemma smooth (b : x ∈ h.B) :
    ∀ᶠ y in 𝓝 x, Mix.Reg ∞ D y ∧ ContDiffAt ℝ ∞ v y := by
  have hx : x ∈ scri := h.cover.symm ▸ Or.inr b
  have m : ψ.symm x ∈ h.a.apFace := by
    rw [g.B] at b
    obtain ⟨q, hq, rfl⟩ := b
    rwa [ψ.left_inv (g.source hq)]
  have s := g.late_source b
  have t := ψ.continuousAt_symm s.1
  have eq : ∀ᶠ y in 𝓝 x, D y = (window h.X h.ap (ψ.symm y)).pull (jacmat ψ.symm y) := by
    filter_upwards [(g.late x b).eventually_nhds,
      (ψ.symm.trans h.ap).open_source.mem_nhds s] with _ e m
    exact (window_congr e).trans
      (window_comp (.chart h.door.chart (by decide) m.2) (g.sym_here m.1))
  filter_upwards [g.reg hx, t.eventually (h.smooth_ap m), eq.eventually_nhds,
    ψ.open_target.mem_nhds s.1, (g.late x b).eventually_nhds] with y r a d s e
  have c := cdAt_flat_iff.mp (g.chart.cdAt s)
  exact ⟨⟨r.good, r.cont, ((a.1.cd.comp y c).pull (c.jacmat (by decide))).congr_of_eventuallyEq
    (d.mono fun _ e => congrArg Cone.g e)⟩,
    (a.2.comp y c).congr_of_eventuallyEq (EventuallyEq.fun_comp e h.X.Ω)⟩

end Gate
end Host

/-!
## Smooth gauges along the boundary
-/

namespace Host
variable {h : Host} {ψ : OpenPartialHomeomorph (V 4) (V 4)}
  {e : OpenPartialHomeomorph (V 4) h.X.N} {x q : V 4}

local notation "D" => window h.X e
local notation "v" => h.X.Ω ∘ e
local notation "raw" => h.a.pastRaw.cone

namespace Gate
variable (g : h.Gate ψ e)

def Fine (C : V 4 → Cone 4) (u : V 4 → ℝ) (x : V 4) :=
  ∀ᶠ y in 𝓝 x, Mix.Reg ∞ C y ∧ ContDiffAt ℝ ∞ u y

structure Hue (g : h.Gate ψ e) (C : V 4 → Cone 4) (u : V 4 → ℝ) (x : V 4) : Prop where
  fine : Fine C u x
  center : Refit (D x) (v x) (C x) (u x)
  physical : ∀ᶠ y in 𝓝 x, y ∈ inside → Refit (D y) (v y) (C y) (u y)

variable {C : V 4 → Cone 4} {u : V 4 → ℝ}

lemma Hue.congr {g : h.Gate ψ e} (m : g.Hue C u x)
    {C' u'} (e : C' =ᶠ[𝓝 x] C) (a : u' =ᶠ[𝓝 x] u) : g.Hue C' u' x where
  fine := by
    filter_upwards [m.fine, e.eventually_nhds, a.eventually_nhds] with _ f p q
    exact ⟨f.1.congr p, f.2.congr_of_eventuallyEq q⟩
  center := by rw [e.eq_of_nhds, a.eq_of_nhds]; exact m.center
  physical := by
    filter_upwards [m.physical, e, a] with _ r p q; rwa [p, q]

lemma late_hue (b : x ∈ h.B) : g.Hue D v x :=
  ⟨g.smooth b, .refl, Eventually.of_forall fun _ _ => .refl⟩

lemma phys_refit {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {c d} (eq : clear c s = clear d t) : Refit c s d t where
  exterior n := (n.not_ge hs.le).elim
  good _ := ⟨_, div_pos ht hs, (div_mul_cancel₀ _ hs.ne').symm,
    calc
      d = (clear d t).scale (t ^ 2) := by
        rw [clear, Cone.scale_scale, mul_inv_cancel₀ (pow_ne_zero _ ht.ne'), Cone.scale_one]
      _ = _ := by rw [← eq, clear, Cone.scale_scale, div_pow, div_eq_mul_inv]⟩

lemma raw_hue (a : x ∈ h.A) : g.Hue raw h.a.oldΩ x := by
  have m := h.ha.past.margin _ a.1
  have side := g.side a.2
  constructor
  · filter_upwards [m.eventually_nhds] with y m'
    obtain ⟨c, s, w, -⟩ := m'.self_of_nhds
    exact ⟨⟨s.good, c.continuousAt.tendsto.cone_ofSlice s (m'.mono fun _ k => k.2.1.isSymm), c⟩,
      w.div_const _⟩
  · obtain ⟨r, hp, d⟩ := h.hs.cone_past x a.1
    rw [window_congr (g.early _ a), side.1,
      show window h.X h.s.past x = _ from d,
      Hearth.oldΩ, (m.self_of_nhds.2.2.2.1 a.2).1, zero_div]
    exact ⟨fun _ => ⟨_, inv_pos.mpr (Real.sqrt_pos.2 hp), (mul_zero _).symm, by
        rw [inv_pow, Real.sq_sqrt hp.le, Cone.scale_scale, inv_mul_cancel₀ hp.ne', Cone.scale_one]⟩,
      id⟩
  · filter_upwards [m, side.2, (g.early _ a).eventually_nhds,
      h.s.past.open_source.mem_nhds (h.hs.source_past a.1)] with y m s eq src i
    have py : 0 < h.a.oldΩ y := div_pos (m.2.2.2.2 i).1 h.ha.mass
    have p := s.1 i
    apply phys_refit p py
    rw [Function.comp_apply, ← view_eq p, view,
      jac_congr (M := flat 4) (N := h.X.N) (f := e) (f' := h.s.past) eq, eq.self_of_nhds,
      h.hs.iso_past.cone y ⟨src, i⟩]
    change Cone.ofSlice (_ ^ 2 • _) = _
    rw [inv_pow, Cone.ofSlice_smul (inv_pos.mpr (sq_pos_of_pos py))]
    rfl

lemma blend {t : V 4 → ℝ} (cd : ContDiff ℝ ∞ t) (val : ∀ x, t x ∈ Icc 0 1)
    (hx : x ∈ scri) (r : Fine D v x) (m : g.Hue C u x) :
    g.Hue (fun y => Mix.cone (t y) (D y) (C y))
      (fun y => Mix.lerp (t y) (v y) (u y)) x := by
  obtain ⟨_, hp, -, eq⟩ := m.center.good (g.side hx).1.ge
  constructor
  · filter_upwards [Mix.regular (r.mono fun _ => And.left) (m.fine.mono fun _ => And.left)
      (Eventually.of_forall fun y => ⟨val y, cd.contDiffAt⟩) hp eq, r, m.fine] with _ h r c
    exact ⟨h, Mix.lerp_cd cd.contDiffAt r.2 c.2⟩
  · exact Mix.refit m.center r.self_of_nhds.1.good (val _)
  · filter_upwards [r, m.physical] with _ h f i using Mix.refit (f i) h.1.good (val _)

structure Ribbon (g : h.Gate ψ e) (C : V 4 → Cone 4) (u : V 4 → ℝ) : Prop where
  meets : ∀ x ∈ scri, g.Hue C u x
  zero : C =ᶠ[𝓝 0] raw ∧ u =ᶠ[𝓝 0] h.a.oldΩ
  late : ∀ x ∈ h.B, C =ᶠ[𝓝 x] D ∧ u =ᶠ[𝓝 x] v

lemma ribbon : ∃ C u, g.Ribbon C u := by
  let S := {x | Fine D v x}
  have os : IsOpen S := isOpen_iff_mem_nhds.mpr fun x (r : Fine D v x) =>
    Eventually.eventually_nhds r
  obtain ⟨t, c, val, one, zero⟩ := curtain
    ((h.compact_A.diff os).isClosed.union (isClosed_singleton (x := (0 : V 4))))
    (fun x => x ∉ closure h.B) fun x hx => by
      refine isClosed_closure.isOpen_compl.eventually_mem (show x ∉ closure h.B from ?_)
      intro cl
      rcases hx with ⟨a, n⟩ | z
      · exact n (g.smooth (h.overlap_closure a cl))
      · obtain rfl : x = 0 := z
        exact h.zero_B (h.overlap_closure h.zero_A cl)
  let C' y := Mix.cone (t y) (D y) (raw y)
  let u' y := Mix.lerp (t y) (v y) (h.a.oldΩ y)
  have raw_eq x (o : t =ᶠ[𝓝 x] 1) : C' =ᶠ[𝓝 x] raw ∧ u' =ᶠ[𝓝 x] h.a.oldΩ :=
    ⟨o.mono (fun _ e => by simp [C', e]), o.mono fun _ e => by simp [u', e]⟩
  have late x (b : x ∈ h.B) : C' =ᶠ[𝓝 x] D ∧ u' =ᶠ[𝓝 x] v := by
    have z := zero x (fun n => n (subset_closure b))
    exact ⟨z.mono (fun _ e => by simp [C', e]), z.mono fun _ e => by simp [u', e]⟩
  refine ⟨C', u', ?_, raw_eq 0 (one _ (.inr rfl)), late⟩
  intro x hx
  rcases (Set.ext_iff.mp h.cover _).mp hx with a | b
  · by_cases s : x ∈ S
    · exact g.blend c val hx s (g.raw_hue a)
    obtain ⟨p, q⟩ := raw_eq x (one x (.inl ⟨a, s⟩))
    exact (g.raw_hue a).congr p q
  · exact (g.late_hue b).congr (late x b).1 (late x b).2

end Gate
end Host

/-!
## Reading both marks
-/

namespace Host
variable {h : Host} {ψ : OpenPartialHomeomorph (V 4) (V 4)}
  {e : OpenPartialHomeomorph (V 4) h.X.N} {x q : V 4}

local notation "D" => window h.X e
local notation "v" => h.X.Ω ∘ e
local notation "raw" => h.a.pastRaw.cone

namespace Gate

variable {g : h.Gate ψ e} {C : V 4 → Cone 4} {u : V 4 → ℝ}
local notation "mat" => fun y => Cone.g (C y)

lemma Hue.zero (m : g.Hue C u x) (hx : x ∈ scri) : u x = 0 :=
  m.center.zero.mpr (g.side hx).1

lemma Fine.met (m : Fine C u x) :
    Coord.IsMetricAt 1 mat x ∧ ContDiffAt ℝ 1 u x :=
  let ⟨r, c⟩ := m.self_of_nhds
  ⟨⟨r.cd.of_le (by decide), m.mono (fun _ r => r.1.good.isSymm), r.good.det_ne⟩, c.of_le (by decide)⟩

lemma close (hx : x ∈ scri) (P : Set (V 4))
    (p : ∀ᶠ y in 𝓝 x, y ∈ inside → y ∈ P) : x ∈ closure (interior P) := by
  have t : Tendsto (fun r => tx r (sp x)) (𝓝[>] (x 0)) (𝓝 x) := by
    simpa only [ContinuousWithinAt, id_eq, tx_sp] using
      (continuousAt_id.tx (continuousAt_const (y := sp x))).continuousWithinAt
        (x := x 0) (s := Ioi (x 0))
  apply mem_closure_of_tendsto t
  filter_upwards [Ioo_mem_nhdsGT hx.2, t.eventually p.eventually_nhds] with r hr pr
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [pr, Disk.open_inside.mem_nhds
    (show tx r (sp x) ∈ inside from ⟨by simpa [hx.1] using hr.1, hr.2⟩)] with _ a b using a b

lemma Hue.same (m : g.Hue C u x) {C' u'} (m' : g.Hue C' u' x) (hx : x ∈ scri) :
    x ∈ closure (interior {y | Coord.pullback id mat y =
        Mix.factor (C' y) (C y) ^ 2 • (C' y).g ∧
      u y = Mix.factor (C' y) (C y) * u' y}) := by
  apply close hx
  filter_upwards [m'.fine, m.physical, m'.physical, (g.side hx).2] with y f p p' s i
  have a := s.1 i
  obtain ⟨r, hp, e, d⟩ := fit_mat ((p' i).pos.mpr a) ((p i).pos.mpr a)
    (congrArg Cone.g (((p' i).clear_eq a).symm.trans ((p i).clear_eq a)))
  exact show _ ∧ _ from by
    rw [Mix.factor_eq f.1.good hp.le d, Coord.pullback_id]
    exact ⟨d, e⟩

namespace Ribbon
variable (m : g.Ribbon C u) [News.Insignia.API] {p : V 4}
include m

lemma early (hp : p ∈ cyl) (t : h.m p 0 ≤ h.a.b.v) : News.Insignia mat u h.z h.σ p := by
  have a := (h.z_A hp).mpr t
  have c := g.raw_hue a
  have r := m.meets _ a.2
  have z := (h.mark.parametrizes.cd _ hp).of_le (show 2 ≤ (∞ : ℕ∞ω) by decide)
  have l := c.fine.self_of_nhds.1
  have b := r.fine.self_of_nhds.1
  have i := h.early _ hp t
  have ang : News.AngularAt h.σ p := let ⟨_, _, _, s⟩ := i; s.1
  exact (News.Insignia.gauge₁ hp c.fine.met.1 r.fine.met.1 c.fine.met.2 r.fine.met.2 z z
    contDiffAt_id (by rw [jacmat_id, Matrix.det_one]; exact one_ne_zero)
    ((Mix.factor_cd l b).of_le (by decide)) (Mix.factor_pos l.good b.good)
    (c.zero a.2) (r.same c a.2) (Eventually.of_forall fun _ => rfl) ang).mp i

lemma later (hp : p ∈ cyl) (t : h.a.b.v ≤ h.m p 0) : News.Insignia mat u h.z h.σ p := by
  have i := h.late _ hp t
  have ang : News.AngularAt h.σ p := let ⟨_, _, _, s⟩ := i; s.1
  have q : h.m p ∈ h.a.apFace := ⟨h.mark.bij.mapsTo hp, t⟩
  have z := m.meets _ (h.mark.parametrizes.bij.mapsTo hp).1
  have sm := h.smooth_ap q
  have metric := h.door.metric _ q
  have c : Coord.IsMetricAt 1 h.G (h.m p) :=
    (Fine.met sm).1.congr metric.symm
  have src := g.source q
  have d := Here.chart g.chart (by decide) src
  refine (News.Insignia.gauge₁ hp c z.fine.met.1
    ((cd_W (collar_lt q.1)).div_const h.a.R) z.fine.met.2
    ((h.mark.cd _ hp).of_le (by decide))
    ((h.mark.parametrizes.cd _ hp).of_le (by decide))
    ((cdAt_flat_iff.mp d.cd).of_le (by decide)) d.det
    (contDiffAt_const (c := (1 : ℝ))) one_pos
    (by rw [q.1, zero_div]) ?_ ?_ ang).mp i
  · apply subset_closure
    apply mem_interior_iff_mem_nhds.mpr
    obtain ⟨be, bw⟩ := m.late _ (g.face q)
    filter_upwards [metric, g.ap_match q, d.cd.continuousAt.eventually (be.and bw)]
    rintro y me ⟨a, b⟩ ⟨l, r⟩
    refine ⟨?_, (r.trans b).trans (one_mul _).symm⟩
    rw [Coord.pullback, l, one_pow, one_smul, ← me]
    exact congrArg Cone.g a
  · apply eventually_nhdsWithin_iff.mpr
    filter_upwards [(h.mark.cd _ hp).continuousAt.eventually (g.rise _ q).on_face]
      with p eq hp
    exact (eq (h.mark.bij.mapsTo hp)).trans (h.face_m hp)

lemma table : ∃ w k, News.Round mat u h.z w k ∧ News.Shear mat h.z w k h.σ := by
  have s p (hp : p ∈ cyl) := m.meets _ (h.mark.parametrizes.bij.mapsTo hp).1
  exact News.Insignia.table
    (fun p hp => (s p hp).fine.self_of_nhds.1.cd)
    (fun p hp => (s p hp).fine.self_of_nhds.1.good.isSymm)
    h.mark.parametrizes.cd
    (fun p hp => (s p hp).fine.self_of_nhds.2.differentiableAt (by decide))
    (fun p hp => (s p hp).zero (h.mark.parametrizes.bij.mapsTo hp).1)
    (fun p hp => (le_total _ _).elim (m.early hp) (m.later hp))

end Ribbon
end Gate
end Host

/-!
## The smooth past collar
-/

namespace Host
variable {h : Host} {ψ : OpenPartialHomeomorph (V 4) (V 4)}
  {e : OpenPartialHomeomorph (V 4) h.X.N} {x q : V 4}

local notation "D" => window h.X e
local notation "v" => h.X.Ω ∘ e
local notation "raw" => h.a.pastRaw.cone

namespace Gate

variable {g : h.Gate ψ e} {C : V 4 → Cone 4} {u : V 4 → ℝ}
local notation "matC" => fun y => Cone.g (C y)

structure Proper (h : Host) (e : OpenPartialHomeomorph (V 4) h.X.N)
    (C : V 4 → Cone 4) (u : V 4 → ℝ) (x : V 4) : Prop where
  src : x ∈ e.source
  reg : Mix.Reg ∞ C x
  time : (C x).temporal (Pi.single 0 1)
  cd : ContDiffAt ℝ ∞ u x
  body : x ∈ inside →
    0 < h.X.Ω (e x) ∧ Refit (window h.X e x) (h.X.Ω (e x)) (C x) (u x)

lemma Proper.slice (p : Proper h e C u x) : Cone.ofSlice (C x).g = C x :=
  p.reg.good.slice_eq p.time

lemma Proper.pos (p : Proper h e C u x) (i : x ∈ inside) : 0 < u x :=
  (p.body i).2.pos.mpr (p.body i).1

lemma Hue.proper (m : g.Hue C u x) (hx : x ∈ scri) :
    ∀ᶠ y in 𝓝 x, Proper h e C u y := by
  obtain ⟨_, r, -, eq⟩ := m.center.good (g.side hx).1.ge
  have tm : (C x).temporal (Pi.single 0 1) := by
    rw [eq, Cone.scale_temporal _ (sq_pos_of_pos r)]
    exact g.temporal hx
  filter_upwards [m.fine, m.physical, (g.side hx).2, e.open_source.mem_nhds (g.covers hx),
    m.fine.self_of_nhds.1.cont.tendsto.eventually_temporal tendsto_const_nhds tm]
    with _ f p s src t
  exact ⟨src, f.1, t, f.2, fun i => ⟨s.1 i, p i⟩⟩

namespace Ribbon
variable (m : g.Ribbon C u)
include m

lemma tip :
    (C 0).g = eta 4 ∧ fderiv ℝ u 0 = 0 ∧
    ∃ c : ℝ, c < 0 ∧ ∀ i j : Fin 4, pd i (pd j u) 0 = c * eta 4 i j := by
  obtain ⟨c, n, a⟩ := h.ha.past.hessian
  have ev : u =ᶠ[𝓝 0] h.a.M⁻¹ • h.a.f.Ω :=
    m.zero.2.trans (Eventually.of_forall fun _ => div_eq_inv_mul ..)
  rw [m.zero.1.eq_of_nhds, ev.fderiv_eq, fderiv_const_smul_field, Pi.smul_apply, h.ha.past.critical,
    smul_zero]
  refine ⟨h.ha.past.flat, rfl, _, mul_neg_of_pos_of_neg (inv_pos.mpr h.ha.mass) n, fun i j => ?_⟩
  have d : pd j u =ᶠ[𝓝 0] h.a.M⁻¹ • pd j h.a.f.Ω := by
    filter_upwards [ev.eventually_nhds] with _ e
    rw [Filter.EventuallyEq.pd_eq e, pd_const_smul, Pi.smul_apply]
  rw [d.pd_eq, pd_const_smul, a, mul_assoc, smul_eq_mul]

lemma harbor [CurvatureAPI] [News.Insignia.API] :
    ∃ R, Harbor h.X (h.s.minus h.a h.ap) h.f R e := by
  let R : News.Collar := ⟨interior {x | Proper h e C u x}, matC, u, h.z⟩
  have p {x} (hx : x ∈ R.U) : Proper h e C u x := interior_subset hx
  have sub : scri ⊆ R.U := fun x hx =>
    mem_interior_iff_mem_nhds.mpr ((m.meets x hx).proper hx)
  have src : R.body ⊆ e.source := fun _ hx => (p hx.1).src
  have iso : R.lor.IsoEmb h.X.g 40 R.body (h.X.Region univ) e := by
    refine ⟨⟨isOpen_interior.inter Disk.open_inside,
      fun _ hx => ⟨trivial, ((p hx.1).body hx.2).1⟩, g.valid.symm_cdOn.mono src, ?_,
      fun _ hx => (Here.chart g.valid (by decide) (src hx)).det⟩, e.injOn.mono src⟩
    rintro x ⟨hx, i⟩
    obtain ⟨pos, r⟩ := (p hx).body i
    change view h.X e x = Cone.ofSlice ((u x)⁻¹ ^ 2 • (C x).g)
    rw [view_eq pos, r.clear_eq pos, Cone.ofSlice_smul (sq_pos_of_pos (inv_pos.mpr ((p hx).pos i))),
      (p hx).slice, inv_pow]
    rfl
  have vac := iso.toLocalIso.ricciFlat (by decide) h.ok.einstein.ricciFlat reg_flat
  obtain ⟨flat, crit, hess⟩ := m.tip
  obtain ⟨w, k, r, s⟩ := m.table
  have valid : R.Valid h.f :=
    ⟨isOpen_interior, sub, fun _ hx => (p hx).reg.cd.contDiffWithinAt,
      fun _ hx => (p hx).reg.good.sliced (p hx).time,
      fun _ hx => (p hx).cd.contDiffWithinAt, fun _ hx => (p hx.1).pos hx.2,
      fun _ hx => (m.meets _ hx).zero hx, flat, crit, hess,
      (Lor.ricciFlat_flat.mp vac).2, h.mark.parametrizes, w, k, _, r, s, h.prim⟩
  refine ⟨R, valid, fun _ hx => (p hx).src, g.valid, g.image, fun _ hx => (g.side hx).1,
    fun _ hx => ((p hx.1).body hx.2).1,
    fun _ hx n => (g.side hx).2.mono (fun _ s => ⟨s.2 n, s.1⟩), ?_,
    iso.maps (mapsTo_univ ..)⟩
  intro x hx
  obtain ⟨_, r, -, eq⟩ := (m.meets _ hx).center.good (g.side hx).1.ge
  refine ⟨_, inv_pos.mpr (sq_pos_of_pos r), ?_⟩
  rw [show Cone.ofSlice (R.g x) = _ from (p (sub hx)).slice, eq, Cone.scale_scale,
    inv_mul_cancel₀ (sq_pos_of_pos r).ne', Cone.scale_one]
  rfl

end Ribbon
end Gate
end Host

public theorem provideWelcome [CurvatureAPI] [News.Insignia.API] : WelcomeAPI where
  harbor {a X K pp s G f} ha ok reg hs meet closed _ door reads := by
    obtain ⟨z, m, σ, mark, primitive, early, late⟩ := reads
    obtain ⟨i, left, cd⟩ := mark.smooth_inv
    let h : Host :=
      ⟨a, X, s, K, pp, G, f, σ, z, m, i, ha, ok, reg, hs, meet, closed, door, mark, left, cd,
        primitive, early, late⟩
    obtain ⟨_, e, g⟩ := h.gate
    obtain ⟨_, _, r⟩ := g.ribbon
    obtain ⟨R, v⟩ := r.harbor
    exact ⟨R, e, v, g.early _ h.zero_A⟩

public theorem provideCrossmark : Crossmark.API := Crossmark.provide

end Physical
end

public section
namespace Assembly.Main
attribute [scoped instance] BlackHoleFormation.Physical.provideWelcome
attribute [scoped instance] BlackHoleFormation.Physical.provideCrossmark
end Assembly.Main

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
