module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star.Gate.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Wrap
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GlueLayout
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManInverse
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced

/-!
# The singular leg: unfolding an exact roof

Application of the flat reference and trimming theorems. Take a
single sample — we won't need dependence on Cauchy data. On
assembling the canopy, recover the original quiet cap right through
the horizon cut. There are two routes for a would-be chart: via the
temporal middle box, and via the DN gauge. We build one chart through
the seam, intrinsically compatible with both patches and their sky.
The horizontal launching points are reached via the middle bottom,
whereas Scri is read via the DN gauge.

Highlights:

* `Pixel` expresses pointwise chart properties: positive conformal
  factor, matching oriented cones and defining function.
* `Route.recover`: criterion for the chart. For injectivity across
  the seam we only need the exact intersection property on *cores*.
* `routes`: use the boot trail in reverse and the optical gauge.
  Switch over at the gate height. The provisional side label and its
  tilted substitute match sufficiently at the center of the aperture
  to establish the pre/horizon properties. There is no need for the
  tilted label to stay fixed to high order off to the side.
* `canopy_ok`, `build`: readiness for assembly. Use exact middle and
  far references. For compatibility with the trim/markings used
  elsewhere in the exterior, invoke optical trimming on the middle
  reference.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star.Gate

set_option autoImplicit false

noncomputable section

section

open Attach Attach.Host Glue Attach.Boot Attach.Optics World.Panel Set Filter
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise

section

variable {k : ℕ} {v : Kite} {c : Canopy} {X Y : Tab} {r : Roof Y} {p : V 4}

/-! ## Joining chart routes -/

structure Pixel (v : Kite) (X : Tab) (f : V 4 → X.N) (p : V 4) : Prop where
  cd : CdAt (flat 4) X.N 2 f p
  det : (jac (flat 4) X.N f p).det ≠ 0
  factor : ∃ ρ : ℝ, 0 < ρ ∧ X.Ω (f p) = ρ * v.c.Ω p ∧
    (X.h.cone (f p)).pull (jac (flat 4) X.N f p) = (Cone.ofSlice (v.c.g p)).scale (ρ ^ 2)

lemma Pixel.patch {K : Set X.N} {e : OpenPartialHomeomorph X.N Y.N}
    {f : V 4 → X.N} {g : V 4 → Y.N}
    (h : Pixel v X f p) (hk : 2 ≤ k) (he : X.Patch Y k K e) (hf : f p ∈ K)
    (hg : g =ᶠ[𝓝 p] e ∘ f) : Pixel v Y g p := by
  have hs := he.source hf
  have cd : CdAt X.N Y.N 2 e (f p) :=
    (he.iso.cd.cdAt (e.open_source.mem_nhds hs)).of_le
      (by exact_mod_cast show 2 ≤ k + 1 by omega)
  have j := (jac_congr (M := flat 4) hg).trans
    (jac_comp (M := flat 4) p (cd.of_le one_le_two) (h.cd.of_le one_le_two))
  obtain ⟨ρ, hρ, Ω, cone⟩ := h.factor
  refine ⟨(cd.comp (M := flat 4) p h.cd).congr_of_eventuallyEq hg, ?_, ρ, hρ, ?_, ?_⟩
  · rw [j, Matrix.det_mul]
    exact mul_ne_zero (he.iso.det _ hs) h.det
  · rw [hg.eq_of_nhds, Function.comp_apply, he.omega _ hs, Ω]
  · rw [hg.eq_of_nhds, Function.comp_apply, j, Cone.pull_mul, he.iso.cone _ hs, cone]

variable {y : V 4 → ℝ} {m f : OpenPartialHomeomorph (V 4) (V 4)}

structure Route (v : Kite) (c : Canopy) (y : V 4 → ℝ)
    (m f : OpenPartialHomeomorph (V 4) (V 4)) : Prop where
  bridge : c.bridge = m.symm.trans f
  cont {p : V 4} : p ∈ sun v → ContinuousAt y p
  sign {p : V 4} : p ∈ sun v → 0 ≤ v.c.Ω p
  middle {p : V 4} : p ∈ sun v → c.G ≤ y p →
    p ∈ m.source ∧ m p ∈ c.mid.D ∧
    Pixel v c.midTab m p ∧ c.side (m p) ≤ 0 ∧
    (c.side (m p) = 0 ↔ p ∈ horizon v) ∧ (m p ∈ c.mid.exit ↔ y p = c.G)
  outer {p : V 4} : p ∈ sun v → y p ≤ c.G →
    p ∈ f.source ∧ f p ∈ c.far.D ∧ Pixel v c.farTab f p ∧
    Far.t (f p) ≤ 0 ∧ (Far.t (f p) = 0 ↔ p ∈ horizon v)
  hits {q : V 4} : q ∈ c.far.D → q 0 = 0 → Far.t q ≤ 0 →
    ∃ p ∈ sun v, y p ≤ c.G ∧ v.c.Ω p = 0 ∧ f p = q
  anchor {x} : v.R ≤ rad x → base v x ∈ wedge v.m v.R ∧
    x ∈ c.start ∧ c.G ≤ y (base v x) ∧ m (base v x) = tx 0 x

lemma Route.recover (h : Route v c y m f) (hk : 2 ≤ k) (hr : r.Placed k c) :
    ∃ φ, Image v c r φ := by
  let φ := fun p => if c.G < y p then r.mid (m p) else r.far (f p)
  have hi {p} (a : c.G < y p) : φ p = r.mid (m p) := ite_eq_left a
  have lo {p} (a : y p ≤ c.G) : φ p = r.far (f p) := ite_eq_right a.not_gt
  have seam {p} (hp : p ∈ sun v) (e : y p = c.G) :
      r.mid ∘ m =ᶠ[𝓝 p] r.far ∘ f := by
    obtain ⟨src, -, -, -, -, ex⟩ := h.middle hp e.ge
    filter_upwards [m.open_source.mem_nhds src,
      (m.continuousAt src).eventually (hr.match_germ _ (ex.mpr e))] with z hz he
    simpa [h.bridge, m.left_inv hz] using he
  have pixel {p} (hp : p ∈ sun v) : Pixel v Y φ p := by
    rcases lt_or_ge c.G (y p) with a | a
    · obtain ⟨-, mem, px, -⟩ := h.middle hp a.le
      exact px.patch hk hr.mid (c.mid_DW mem)
        (((h.cont hp).eventually (lt_mem_nhds a)).mono fun _ => hi)
    obtain ⟨-, mem, px, -⟩ := h.outer hp a
    refine px.patch hk hr.far (c.far_DW mem) ?_
    rcases a.eq_or_lt with e | e
    · filter_upwards [seam hp e] with z hz
      exact (lt_or_ge c.G (y z)).elim (fun b => (hi b).trans hz) lo
    exact ((h.cont hp).eventually (ge_mem_nhds e)).mono fun _ => lo
  have apart {p q} (hp : p ∈ sun v) (hq : q ∈ sun v)
      (a : c.G < y p) (b : y q ≤ c.G) : φ p ≠ φ q := by
    rw [hi a, lo b]
    intro e
    obtain ⟨-, mem, -, -, -, ex⟩ := h.middle hp a.le
    exact a.ne' (ex.mp (hr.exit (c.mid_DW mem) ⟨_, c.far_DW (h.outer hq b).2.1, e.symm⟩))
  refine ⟨φ, ?_, fun hp => (pixel hp).cd, fun hp => (pixel hp).det, h.sign,
    fun hp => (pixel hp).factor, ?_, ?_, ?_⟩
  · intro p hp q hq e
    rcases lt_or_ge c.G (y p) with a | a <;> rcases lt_or_ge c.G (y q) with b | b
    · obtain ⟨s, u, -⟩ := h.middle hp a.le
      obtain ⟨t, w, -⟩ := h.middle hq b.le
      rw [hi a, hi b] at e
      exact m.injOn s t (r.mid.injOn (hr.mid.source (c.mid_DW u))
        (hr.mid.source (c.mid_DW w)) e)
    · exact (apart hp hq a b e).elim
    · exact (apart hq hp b a e.symm).elim
    obtain ⟨s, u, -⟩ := h.outer hp a
    obtain ⟨t, w, -⟩ := h.outer hq b
    rw [lo a, lo b] at e
    exact f.injOn s t (r.far.injOn (hr.far.source (c.far_DW u))
      (hr.far.source (c.far_DW w)) e)
  · intro p hp
    rcases lt_or_ge c.G (y p) with a | a
    · obtain ⟨-, mem, -, s, z, -⟩ := h.middle hp a.le
      exact .inl ⟨_, mem, (hi a).symm, s, z⟩
    obtain ⟨-, mem, -, last⟩ := h.outer hp a
    exact .inr ⟨_, mem, (lo a).symm, last⟩
  · intro q hq t s
    obtain ⟨p, hp, b, Ω, rfl⟩ := h.hits hq t s
    exact ⟨_, hp, Ω, lo b, (h.outer hp b).2.2.2.2⟩
  · intro x hx
    obtain ⟨w, s, t, e⟩ := h.anchor hx
    refine ⟨w, s, ?_⟩
    change _ = r.mid _
    rw [← e]
    rcases t.eq_or_lt with t | t
    · exact (lo t.ge).trans (seam (.inr w) t.symm).eq_of_nhds.symm
    exact hi t

/-! ## Cone identification on the far patch

At positive height, use −height as common temporal differential to
check orientation. At Scri, use continuity and density.
-/

variable {d : Chart} {T t : ℝ}

def ratio (d : Chart) (T : ℝ) (p : V 4) :=
  1 / Far.denominator T 1 (d.Δ p) * (d.w p)⁻¹

section
open Cone.Extensions SmoothBranching.Extensions

variable (hv : v.Ok (k + 5000 + 50)) (hd : d.Ok v (k + 5000 + 20))
    (hr : Far.WorldReady k d.href T t)

local notation "F" => Lor.cone (Tab.h (Far.tab d.href T 1))
local notation "Q" p => (Cone.ofSlice (v.c.g p))

lemma agree {a b : Cone 4} (ga : a.Good) (gb : b.Good)
    {τ : V 4} (ha : a.temporal τ) (hb : b.temporal τ) (e : a.g = b.g) : a = b := by
  rw [← ga.ofTemporal_eq ha, ← gb.ofTemporal_eq hb, e]

include hv hd hr

lemma at_pos (hp : p ∈ d.collar v) (hc : d.Δ p ∈ Far.core T t)
    (pos : 0 < d.Δ p 0) :
    (F (d.Δ p)).pull (jacmat d.Δ p) = (Q p).scale (ratio d T p ^ 2) := by
  have dn := ((hr.vacuum _ hc).self_of_nhds pos).1
  have det := hd.det hp
  have ht : (fun q => d.Δ q 0) =ᶠ[𝓝 p] d.Y := hd.height hp
  obtain ⟨w, g, -⟩ := (hd.relates hp).self_of_nhds
  have sq := pow_pos (inv_pos.mpr w) 2
  have grad : (jacmat d.Δ p)ᵀ *ᵥ (-Pi.single 0 1) = fun j => pd j (-d.Y) p := by
    rw [Matrix.mulVec_neg, Matrix.mulVec_single_one]
    funext j
    rw [pd_neg, ← ht.pd_eq, pd_apply ((hd.cd hp).differentiableAt (by positivity))]
    rfl
  have eq : (Far.cone (d.href (d.Δ p)) (d.Δ p)).pull (jacmat d.Δ p) =
      (Q p).scale ((d.w p)⁻¹ ^ 2) := by
    have hs := (hv.vacuum hp.1).self_of_nhds.sliced.self_of_nhds.good
    refine agree (dn.good.pull det) (hs.scale sq)
      ((Cone.pull_temporal _ det).mpr (dn.temporal_neg_Y pos)) ?_ ?_
    · rw [Cone.scale_temporal _ sq, grad]
      exact hd.temporal hp (pos.trans_eq ht.eq_of_nhds)
    · rw [Cone.scale_g, Cone.ofSlice_g, g, inv_pow, inv_smul_smul₀ (pow_pos w 2).ne']
      rfl
  have dd := pow_pos (one_div_pos.mpr
    (Far.denominator_pos hr.G_pos zero_lt_one (d.Δ p))) 2
  rw [Far.tab_cone, Far.tab_h_mat, Far.hExt_pos pos, Far.cone_smul dd,
    Cone.pull_scale, eq, Cone.scale_scale, ratio, mul_pow]

omit hv in
lemma density (hT : T < d.G₀) (hp : p ∈ d.collar v) (hc : d.Δ p ∈ Far.core T t) :
    ∃ l : Filter (V 4), l.NeBot ∧ l ≤ 𝓝 p ∧
      ∀ᶠ z in l, z ∈ d.collar v ∧ d.Δ z ∈ Far.core T t ∧ 0 < d.Δ z 0 := by
  rcases hc.2.1.1.eq_or_lt with zero | pos
  · let b := fun s => tx s (sp (d.Δ p))
    have cb : Tendsto b (𝓝[>] 0) (𝓝 (d.Δ p)) := by
      have e : b 0 = d.Δ p := by rw [zero]; exact tx_sp _
      exact e ▸ (continuous_id.tx continuous_const).continuousWithinAt
    have hs := hd.maps hp
    have cd := (hd.cd_symm hs).continuousAt.tendsto
    rw [d.Δ.left_inv (hd.source hp)] at cd
    refine ⟨map (d.Δ.symm ∘ b) (𝓝[>] 0), inferInstance, cd.comp cb, eventually_map.mpr ?_⟩
    filter_upwards [Ioc_mem_nhdsGT hr.G_pos] with s h
    have spb : sp (b s) = _ := sp_tx ..
    have nz := spb.trans_ne hc.1
    have tb : Far.t (b s) = Far.t (d.Δ p) := by unfold Far.t; rw [spb]
    have mem : b s ∈ d.strip v := ⟨nz, ⟨h.1.le, h.2.trans hT.le⟩, tb.trans_le hs.2.2⟩
    rw [Function.comp_apply, d.Δ.right_inv (hd.target mem)]
    exact ⟨hd.maps_symm mem, ⟨nz, ⟨h.1.le, h.2⟩, tb.trans_le hc.2.2⟩, h.1⟩
  exact ⟨pure p, inferInstance, pure_le_nhds p, eventually_pure.mpr ⟨hp, hc, pos⟩⟩

lemma far_pixel [Far.FrameAPI] [Lor.PushAPI]
    (hT : T < d.G₀) (hp : p ∈ d.collar v) (hc : d.Δ p ∈ Far.core T t) :
    Pixel v (Far.tab d.href T 1) d.Δ p := by
  have den := Far.denominator_pos hr.G_pos zero_lt_one (d.Δ p)
  obtain ⟨w, -, Ω⟩ := (hd.relates hp).self_of_nhds
  have pos : 0 < ratio d T p := mul_pos (one_div_pos.mpr den) (inv_pos.mpr w)
  have cd : ContDiffAt ℝ 2 d.Δ p :=
    (hd.cd hp).of_le (by exact_mod_cast show 2 ≤ k + 5000 + 20 by omega)
  refine ⟨(cdAt_iff_contDiffAt (flat 4) (flat 4)).mpr cd, hd.det hp, _, pos, ?_, ?_⟩
  · change _ / _ = _
    rw [Ω, ratio, mul_assoc, inv_mul_cancel_left₀ w.ne']
    ring
  have rc : ContinuousAt (ratio d T) p :=
    (continuousAt_const.div ((Far.cd_denominator hc.1).continuousAt.comp cd.continuousAt)
      den.ne').mul ((hd.cd_w hp).continuousAt.inv₀ w.ne')
  obtain ⟨l, _, hl, event⟩ := density hd hr hT hp hc
  obtain ⟨U, ok, sub, -⟩ := hr.margin zero_lt_one
  obtain ⟨good, cont⟩ := Lor.goodOn_flat.mp ok.good
  have cp : ContinuousAt (fun p => (F (d.Δ p)).pull (jacmat d.Δ p)) p :=
    ((cont.continuousAt (ok.isOpen.mem_nhds (sub hc))).comp cd.continuousAt).tendsto.cone_pull
      (cd.jacmat (r := 1) (by norm_num)).continuousAt (good _ (sub hc)) (hd.det hp)
  have vac := (hv.vacuum hp.1).self_of_nhds
  have s := vac.sliced.self_of_nhds
  have cs : ContinuousAt (fun p => (Q p).scale (ratio d T p ^ 2)) p :=
    (vac.cd_g.continuousAt.tendsto.cone_ofSlice s
      (vac.sliced.mono fun _ h => h.isSymm)).cone_scale
      (rc.pow 2) s.good (pow_pos pos 2)
  exact tendsto_nhds_unique_of_eventuallyEq (cp.tendsto.mono_left hl) (cs.tendsto.mono_left hl)
    (event.mono fun _ h => at_pos hv hd hr h.1 h.2.1 h.2.2)

end

/-! ## The exact tent -/

def tent (d : Chart) (T : ℝ) (w : Web) (t : ℝ) : Canopy where
  G := T
  last := t
  len := 1
  m := w.B.gm
  side := w.B.A ∘ sp
  Z := w.B.Z
  bridge := w.trail.trans d.Δ
  h := d.href

lemma on_host (hp : p ∈ sun v) : p ∈ v.W :=
  hp.elim (fun a => .inl (.inl a.1)) Or.inr

variable {ε : ℝ} {l : V 4 → ℝ} {w : Web}
  (h : Adapter.Report v (bow v.a v.h) k d T l ε w)

local notation "G" => bow v.a v.h
local notation "D" => Adapter.bin v G d T l
local notation "C" => tent d T w t

include h

lemma middle_pixel (hp : p ∈ w.slab) (ho : 0 < v.c.Ω (w.trail p)) :
    Pixel v (C).midTab w.trail.symm (w.trail p) := by
  have tr := h.boot.trail hp
  have cd : CdAt (flat 4) (flat 4) 2 w.trail p :=
    (cdAt_iff_contDiffAt (flat 4) (flat 4)).mpr
      (tr.cd.of_le (by exact_mod_cast show 2 ≤ k + 5000 by omega))
  have ci := cd.symm one_le_two tr.source tr.det
  have j : jacmat w.trail p * jacmat w.trail.symm (w.trail p) = 1 :=
    mul_eq_one_comm.mp (jac_left_inv (cd.of_le one_le_two) (ci.of_le one_le_two)
      (w.trail.eventually_left_inverse tr.source))
  refine ⟨ci, Matrix.det_ne_zero_of_left_inverse j,
    _, inv_pos.mpr ho, (inv_mul_cancel₀ ho.ne').symm, ?_⟩
  change (Cone.ofSlice (w.B.gm (w.trail.symm (w.trail p)))).pull
    (jacmat w.trail.symm (w.trail p)) = _
  rw [w.trail.left_inv tr.source, tr.cone.self_of_nhds, ← Cone.pull_mul, j, Cone.pull_one]
  exact Cone.ofSlice_smul (pow_pos (inv_pos.mpr ho) 2) _

lemma low : (G).low < 0 := h.band.low_lo.trans (h.band.neg rfl)

lemma hi : 0 < w.B.hi := h.band.positive.trans h.hi

lemma belt (hp : p ∈ sun v) :
    p ∈ Adapter.belt v G ∧ l p ≤ 0 ∧ (l p = 0 ↔ p ∈ horizon v) := by
  have pocket {p} (hc : p ∈ v.K) (ha : v.a / 2 ≤ v.h p) : p ∈ (G).pocket v :=
    ⟨.inl hc, (sub_nonpos.mpr ha).trans (h.band.positive.trans h.band.gap).le⟩
  have zero (hh : p ∈ horizon v) : l p = 0 := by
    rw [h.pocket (pocket hh.1 hh.2.ge)]
    change max _ (_ - v.h p) = 0
    rw [hh.2, sub_self, max_eq_right (low h).le]
  rcases hp with ⟨hc, ha⟩ | hp
  · have mem := pocket hc ha
    have bound := max_le (low h).le (sub_nonpos.mpr ha)
    refine ⟨.inl mem, (h.pocket mem).trans_le bound, fun he => ⟨hc, ?_⟩, zero⟩
    exact ha.eq_of_not_lt (fun ha' => ((h.pocket mem).trans_lt
      (max_lt (low h) (sub_neg.mpr ha'))).ne he) |>.symm
  have neg := (h.low hp).trans_lt (low h)
  exact ⟨.inr hp, neg.le, fun he => (neg.ne he).elim, zero⟩

lemma labels_far (hp : p ∈ d.collar v) :
    (Far.t (d.Δ p) ≤ 0 ↔ p ∈ sun v) ∧ (Far.t (d.Δ p) = 0 ↔ p ∈ horizon v) := by
  have half := half_lt_self h.kite.width.1
  have zero (hh : p ∈ horizon v) : Far.t (d.Δ p) = 0 := by
    rw [(h.optics.label hp hh.1 (hh.2.trans_lt half).le).self_of_nhds, hh.2, sub_self]
  have done (hs : p ∈ sun v) (hl : Far.t (d.Δ p) < -(v.a / 2)) :=
    let hn := hl.trans (neg_neg_of_pos (half_pos h.kite.width.1))
    And.intro (iff_of_true hn.le hs) (Iff.intro (fun e => (hn.ne e).elim) zero)
  by_cases he : p ∈ wedge v.m v.R
  · exact done (.inr he) (h.optics.static hp he).self_of_nhds.2
  rcases hp.1.resolve_right he with hk | hu
  · rcases lt_or_ge v.a (v.h p) with a | a
    · exact done (.inl ⟨hk, (half.trans a).le⟩) (h.optics.low hp hk a).self_of_nhds
    rw [(h.optics.label hp hk a).self_of_nhds, sub_nonpos, sub_eq_zero]
    exact ⟨⟨fun b => .inl ⟨hk, b⟩, fun hs => (hs.resolve_right he).2⟩,
      fun b => ⟨hk, b.symm⟩, fun b => b.2.symm⟩
  exact ((hp.2.trans_lt h.optics.small.2).ne (h.optics.chamber hu).self_of_nhds).elim

lemma routes [Far.FrameAPI] [Lor.PushAPI]
    (ready : Far.WorldReady k d.href T t) (pos : 0 < t)
    (ident : ∀ x, v.R ≤ rad x → v.x x = x) :
    Route v C d.Y w.trail.symm d.Δ where
  bridge := rfl
  cont hp := (h.optics.cd_Y (on_host hp)).continuousAt
  sign hp := (h.optics.sign (on_host hp)).nonneg.mp (h.optics.nonneg (on_host hp))
  middle {p} hp hy := by
    obtain ⟨b, a, z⟩ := belt h hp
    have bin : p ∈ (D).K := ⟨b, hy⟩
    have bound := (h.boot.tilt.small bin).2.trans a
    obtain ⟨q, mem, rfl⟩ := h.boot.image.symm.subset ⟨bin, bound.trans (hi h).le⟩
    have tr := h.boot.trail mem
    have neg := (h.band.neg rfl).le
    have low := (tr.label.le_iff neg).mpr bound
    have st := low.trans_lt pos
    have hz := (tr.label.eq_iff neg).trans ((h.boot.tilt.zero bin).trans z)
    have ho := (h.optics.sign (on_host hp)).1.mp (h.band.pos.trans_le hy)
    rw [w.trail.left_inv tr.source]
    exact ⟨w.trail.map_source tr.source, ⟨mem.1, st⟩, middle_pixel h mem ho,
      low, hz, fun he => (tr.top.mp he.1).2, fun he => ⟨tr.top.mpr ⟨bin, he⟩, st.le⟩⟩
  outer {p} hp hy := by
    have col : p ∈ d.collar v := ⟨on_host hp, hy.trans h.small.le⟩
    have hs := h.optics.maps col
    obtain ⟨le, hz⟩ := labels_far h col
    have low := le.mpr hp
    have mem : d.Δ p ∈ (C).far.D :=
      ⟨hs.1, ⟨hs.2.1.1, (h.optics.height col).self_of_nhds.trans_le hy⟩, low.trans_lt pos⟩
    exact ⟨h.optics.source col, mem,
      far_pixel h.kite h.optics ready h.small col ((C).far_DW mem), low, hz⟩
  hits {q} hq hz ht := by
    have hs : q ∈ d.strip v :=
      ⟨hq.1, ⟨hq.2.1.1, hq.2.1.2.trans h.small.le⟩, ht.trans (half_pos h.kite.width.1).le⟩
    have col := h.optics.maps_symm hs
    have e := d.Δ.right_inv (h.optics.target hs)
    have y := (h.optics.height col).self_of_nhds
    rw [e, hz] at y
    exact ⟨_, (labels_far h col).1.mp (by rwa [e]), y.ge.trans h.band.pos.le,
      (h.optics.sign col.1).zero.mp y.symm, e⟩
  anchor {x} hx := by
    have e := ident x hx
    have shelf : v.R ≤ rad (v.x x) := e.symm ▸ hx
    have eq : base v x = v.post x := by
      rw [Kite.post_outer shelf, e, base, Static.bend, Static.bottom, sp_tx]; rfl
    have hl := (h.bottom_shelf shelf).trans (h.band.neg rfl)
    obtain ⟨bin, he⟩ := h.boot.bottom.mp (hl.trans (hi h)).le
    rw [eq]
    refine ⟨h.shelf shelf, ?_, bin.2, h.bottom_symm bin he⟩
    change w.B.A (sp (tx 0 x)) ≤ t
    rw [sp_tx]
    exact (hl.trans pos).le

/-! ## Applying the exact reference theorems -/

variable [Middle.ReferenceAPI]

lemma canopy_ok (hk : 100 ≤ k) {s : Trim}
    (cut : CutOK w.B w.B.gm w.B.Z s (w.B.A ∘ sp) t) :
    (C).Ok k := by
  have base := h.deck.geom.of_le (show k ≤ k + 5000 by omega) (by omega)
  refine Canopy.ok h.boot.gate.symm base.gap
    (base.mid_hi.trans base.radial.center).le cut zero_lt_one ?_
    (fun _ hp => base.vac ⟨hp.1, hp.2.trans base.mid_hi⟩)
    ?_ base.mark_mid ?_
  · obtain ⟨_, gt, _, out⟩ := Middle.Base.Accepts.self _ h.deck.far
    rw [h.boot.gate, h.boot.far] at out
    exact out.worldReady (by omega) (by omega)
      (((cut.low.trans base.low_mid).trans base.mid_hi).trans_le gt)
  · obtain ⟨_, M, hp, hm, -, he⟩ :=
      Middle.ReferenceAPI.runs (by omega) base
        (Middle.ReferenceAPI.end_static (by omega) base h.deck.static)
    obtain ⟨_, speed⟩ := he.exists
    exact ⟨M, hm, fun p hz => (speed p (Middle.Base.box_subset hp hz)).2.1⟩
  · intro z hz _
    obtain ⟨src, bridge⟩ := h.boot.bridge (hz.trans base.mid_hi).le
    rw [h.boot.gate, show (C).len = 1 by rfl, one_pow, one_smul]
    exact ⟨src, bridge.of_le (by omega)⟩

variable [Far.FrameAPI] [Lor.PushAPI] [RefOptAPI]

lemma build (hk : 100 ≤ k) {g : RadGraph} (hg : g.Reg 1 (Iic 0))
    {wide : Trim} (hw : wide.Good) (hc : wide.Covers g)
    (opt : w.B.Opt (fun θ => g.r (0, θ))) (he : v.d = v.e)
    (ident : ∀ x, v.R ≤ rad x → v.x x = x) :
    ∃ c s, Ready k g wide v c s := by
  obtain ⟨u, s, sub, cut, δ, angle⟩ :=
    (RefOptAPI.trim (by omega) h.deck.geom opt hg hw hc).exists
  have canopy := canopy_ok h hk cut
  have route := routes h canopy.ready (angle.pos.trans angle.small) ident
  refine ⟨_, _, ⟨_, by omega, h.kite⟩, canopy, cut.good, sub, ⟨δ, angle⟩,
    cut.bottom_le, cut.bottom_lt, ?_, fun roof => route.recover (by omega) roof⟩
  intro z hz
  change w.B.A (sp (tx 0 z)) ≤ u at hz
  rw [sp_tx] at hz
  have mem := ((hz.trans_lt cut.low).trans h.deck.geom.low_mid).trans h.deck.geom.mid_hi
  rw [he]
  filter_upwards [(h.deck.geom.region_open _).mem_nhds mem] using fun _ hm => h.deck.data hm

end

public theorem provider [Middle.ReferenceAPI] [Far.FrameAPI] [Lor.PushAPI]
    [RefOptAPI] [WrapAPI] : API where
  rechart := by
    intro k hk g hg wide hw hc m R d x α leg
    obtain ⟨a, cap, K, height, -, -, -, _, _, _, _, report, opt, -⟩ :=
      WrapAPI.wrap leg zero_lt_one
    exact ⟨a, cap, K, height, build report hk hg hw hc opt rfl
      (fun x hx => (leg.identity x hx).self_of_nhds)⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Star.Gate.provider

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star.Gate
