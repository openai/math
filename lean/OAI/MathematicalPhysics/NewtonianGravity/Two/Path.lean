module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.CrossBasic

import OAI.MathematicalPhysics.NewtonianGravity.Slice
import OAI.MathematicalPhysics.NewtonianGravity.ChainTo

@[expose] public section
noncomputable section

/-!
## Properties of families
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two

open Filter Triple
open scoped Topology ContDiff FastNormed Pair PortCache

variable {P Q : Type*} {d : ℕ}

/-! ### Open filters -/

section
variable [TopologicalSpace P]

/-- A filter with a basis of open sets. Typical examples here are neighborhoods
of a point or of a patch. -/
class OpenFilter (l : Filter P) : Prop where
  eventually_nhds : ∀ {r : P → Prop}, (∀ᶠ p in l, r p) → ∀ᶠ p in l, ∀ᶠ q in 𝓝 p, r q

instance (x : P) : OpenFilter (𝓝 x) := ⟨fun h => h.eventually_nhds⟩

instance (s : Set P) : OpenFilter (𝓝ˢ s) := ⟨fun h =>
  eventually_nhdsSet_iff_forall.mpr fun x hx =>
    (eventually_nhdsSet_iff_forall.mp h x hx).eventually_nhds⟩

theorem OpenFilter_principal {s : Set P} (hs : IsOpen s) : OpenFilter (𝓟 s) :=
  ⟨fun h _ hx => mem_of_superset (hs.mem_nhds hx) h⟩

instance : OpenFilter (atTop : Filter ℕ) := ⟨fun h =>
  h.mono fun x hx => by simpa only [nhds_discrete, eventually_pure]⟩

instance [TopologicalSpace Q] {l : Filter P} {r : Filter Q}
    [OpenFilter l] [OpenFilter r] : OpenFilter (l ×ˢ r) := by
  constructor
  intro _ h
  obtain ⟨p, hp, q, hq, hr⟩ := eventually_prod_iff.mp h
  exact eventually_prod_iff.mpr
    ⟨_, OpenFilter.eventually_nhds hp, _, OpenFilter.eventually_nhds hq, fun {_} hx {_} hy => by
      rw [nhds_prod_eq]; exact eventually_prod_iff.mpr ⟨p, hx, q, hy, hr⟩⟩

end

/-! ### Port paths -/

namespace PortPath

variable [TopologicalSpace P] [TopologicalSpace Q]
  {H K : Harbor} {m : P → M} {h j : P → ℝ} {x y : P → Port d} {l : Filter P}
  (a : PortPath H K m h j x y l)

include a

theorem mono {l' : Filter P} (hl : l' ≤ l) : PortPath H K m h j x y l' :=
  ⟨a.cont.filter_mono hl, a.safe.filter_mono hl, a.flow.filter_mono hl⟩

theorem exists_principal : ∃ s ∈ l, PortPath H K m h j x y (𝓟 s) := by
  obtain ⟨δ, hd⟩ := a.flow
  exact ⟨_, a.cont.and (a.safe.and hd), fun _ h => h.1, fun _ h => h.2.1, δ,
    fun _ h => h.2.2⟩

theorem eventually [OpenFilter l] : ∀ᶠ p in l, PortPath H K m h j x y (𝓝 p) := by
  obtain ⟨δ, hd⟩ := a.flow
  filter_upwards [OpenFilter.eventually_nhds a.cont, OpenFilter.eventually_nhds a.safe,
    OpenFilter.eventually_nhds hd] with p hc hs hd
  exact ⟨hc, hs, δ, hd⟩

theorem comp {r : Filter Q} {g : Q → P} (ht : Tendsto g r l)
    (hc : ∀ᶠ q in r, ContinuousAt g q) :
    PortPath H K (fun q => m (g q)) (fun q => h (g q)) (fun q => j (g q))
      (fun q => x (g q)) (fun q => y (g q)) r := by
  refine ⟨?_, ht.eventually a.safe, a.flow.comp ht hc⟩
  filter_upwards [hc, ht.eventually a.cont] with q hq hc
  obtain ⟨hm, hh, hj, hx, hy⟩ := hc
  exact ⟨hm.comp hq, hh.comp hq, hj.comp hq, hx.comp hq, hy.comp hq⟩

theorem congr [OpenFilter l] {m' : P → M} {h' j' : P → ℝ} {x' y' : P → Port d}
    (hm : m' =ᶠ[l] m) (hh : h' =ᶠ[l] h) (hj : j' =ᶠ[l] j)
    (hx : x' =ᶠ[l] x) (hy : y' =ᶠ[l] y) :
    PortPath H K m' h' j' x' y' l := by
  obtain ⟨δ, hd⟩ := a.flow
  refine ⟨?_, ?_, δ, ?_⟩
  · filter_upwards [a.cont, OpenFilter.eventually_nhds hm, OpenFilter.eventually_nhds hh,
      OpenFilter.eventually_nhds hj, OpenFilter.eventually_nhds hx,
      OpenFilter.eventually_nhds hy] with p hc hm hh hj hx hy
    obtain ⟨cm, ch, cj, cx, cy⟩ := hc
    exact ⟨cm.congr_of_eventuallyEq hm, ch.congr_of_eventuallyEq hh, cj.congr_of_eventuallyEq hj,
      cx.congr_of_eventuallyEq hx, cy.congr_of_eventuallyEq hy⟩
  · filter_upwards [a.safe, hm, hh, hj, hx, hy] with p h hm hh hj hx hy
    rwa [hm, hh, hj, hx, hy]
  · filter_upwards [hd, hm, hh, hj, hx, hy] with p h hm hh hj hx hy
    rwa [hm, hh, hj, hx, hy]

theorem congr_ports [OpenFilter l] {x' y' : P → Port d}
    (hx : x' =ᶠ[l] x) (hy : y' =ᶠ[l] y) : PortPath H K m h j x' y' l :=
  a.congr (EventuallyEq.refl ..) (EventuallyEq.refl ..) (EventuallyEq.refl ..) hx hy

end PortPath

theorem PortPath.congr_ports_eq [TopologicalSpace P]
    {H K : Harbor} {m : P → M} {h j : P → ℝ} {x y x' y' : P → Port d} {l : Filter P}
    (a : PortPath H K m h j x y l) (hx : ∀ p, x' p = x p) (hy : ∀ p, y' p = y p) :
    PortPath H K m h j x' y' l := by
  rwa [funext hx, funext hy]

/-! ### Families of crossed passages -/

namespace Cross

variable {H K : Harbor} {α : ℝ}

namespace Passes
variable {m : M} {h j : ℝ} {F : Cross d} {l : Filter (Port d)} {z : Port d}

theorem mono (a : F.Passes H K m h j α l) {l' : Filter (Port d)} (hl : l' ≤ l) :
    F.Passes H K m h j α l' :=
  ⟨a.ne, a.smooth.filter_mono hl, a.path.mono hl⟩

theorem exists_principal (a : F.Passes H K m h j α l) :
    ∃ s ∈ l, F.Passes H K m h j α (𝓟 s) := by
  obtain ⟨s, hs, hp⟩ := a.path.exists_principal
  exact ⟨_, inter_mem hs a.smooth, a.ne, fun _ h => h.2,
    hp.mono (principal_mono.mpr Set.inter_subset_left)⟩

theorem eventually [OpenFilter l] (a : F.Passes H K m h j α l) :
    ∀ᶠ z in l, F.Passes H K m h j α (𝓝 z) :=
  ((OpenFilter.eventually_nhds a.smooth).and a.path.eventually).mono
    fun _ h => ⟨a.ne, h.1, h.2⟩

theorem congr [OpenFilter l] (a : F.Passes H K m h j α l)
    {G : Cross d} (he : G =ᶠ[l] F) :
    G.Passes H K m h j α l :=
  ⟨a.ne, (a.smooth.and (OpenFilter.eventually_nhds he)).mono
      fun _ h => h.1.congr_of_eventuallyEq h.2,
    a.path.congr_ports (he.mono fun _ h => congrArg _ (src_congr h))
      (he.mono fun _ h => congrArg _ (dst_congr h))⟩

section
variable (a : F.Passes H K m h j α (𝓝 z))
include a

theorem contDiffAt : ContDiffAt ℝ ∞ F z := a.smooth.self_of_nhds

theorem diff : DifferentiableAt ℝ F z := a.contDiffAt.differentiableAt (by decide)

theorem safe_src : H.safe d m h (j, portScale α (F.src z)) :=
  a.path.safe.self_of_nhds.1

theorem safe_dst : K.safe d m h (j, portScale α (F.dst z)) :=
  a.path.safe.self_of_nhds.2

theorem pos : m.Pos := (H.slice a.safe_src .past).pos

theorem hd : d = 2 ∨ d = 3 := (H.slice a.safe_src .past).hd

end
end Passes

variable [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]

namespace Realizes
variable {m : P → M} {h j : P → ℝ} {F : P → Cross d} {l : Filter (P × Port d)}

section
variable (a : Realizes H K m h j α F l)

include a

theorem mono {l' : Filter (P × Port d)} (hl : l' ≤ l) :
    Realizes H K m h j α F l' :=
  ⟨a.ne, a.params.filter_mono hl, a.smooth.filter_mono hl, a.path.mono hl⟩

theorem exists_principal : ∃ s ∈ l, Realizes H K m h j α F (𝓟 s) := by
  obtain ⟨s, hs, hp⟩ := a.path.exists_principal
  exact ⟨_, inter_mem hs (a.params.and a.smooth), a.ne, fun _ h => h.2.1, fun _ h => h.2.2,
    hp.mono (principal_mono.mpr Set.inter_subset_left)⟩

theorem eventually [OpenFilter l] : ∀ᶠ z in l, Realizes H K m h j α F (𝓝 z) := by
  filter_upwards [OpenFilter.eventually_nhds a.params, OpenFilter.eventually_nhds a.smooth,
    a.path.eventually] with z hp hs ha
  exact ⟨a.ne, hp, hs, ha⟩

theorem congr [OpenFilter l] {G : P → Cross d}
    (he : ∀ᶠ z in l, G z.1 z.2 = F z.1 z.2) :
    Realizes H K m h j α G l :=
  ⟨a.ne, a.params, (a.smooth.and (OpenFilter.eventually_nhds he)).mono
      fun _ h => h.1.congr_of_eventuallyEq h.2,
    a.path.congr_ports (he.mono fun _ h => congrArg _ (src_congr h))
      (he.mono fun _ h => congrArg _ (dst_congr h))⟩

theorem comp {g : Q → P} {r : Filter (Q × Port d)}
    (ht : Tendsto (fun z : Q × Port d => (g z.1, z.2)) r l)
    (hg : ∀ᶠ z in r, ContDiffAt ℝ ∞ g z.1) :
    Realizes H K (fun q => m (g q)) (fun q => h (g q)) (fun q => j (g q)) α
      (fun q => F (g q)) r := by
  have hw : ∀ᶠ z in r, ContDiffAt ℝ ∞ (fun z : Q × Port d => (g z.1, z.2)) z :=
    hg.mono fun z h => (h.comp z contDiffAt_id.fst).prodMk contDiffAt_id.snd
  refine ⟨a.ne, ?_, ?_, a.path.comp ht (hw.mono fun _ h => h.continuousAt)⟩
  · filter_upwards [hg, ht.eventually a.params] with z hg hp
    exact ⟨hp.1.comp _ hg, hp.2.1.comp _ hg, hp.2.2.comp _ hg⟩
  · filter_upwards [hw, ht.eventually a.smooth] with z hw hs
    exact hs.comp z hw

theorem restrict {p : P} {r : Filter (Port d)} (ht : Tendsto (fun z => (p, z)) r l) :
    (F p).Passes H K (m p) (h p) (j p) α r :=
  ⟨a.ne, (ht.eventually a.smooth).mono
      (fun z hs => hs.comp z (contDiffAt_const.prodMk contDiffAt_id)),
    a.path.comp ht (Eventually.of_forall fun _ => continuousAt_const.prodMk continuousAt_id)⟩

end

section
variable {z : P × Port d} (a : Realizes H K m h j α F (𝓝 z))
include a

theorem contDiffAt : ContDiffAt ℝ ∞ (fun x : P × Port d => F x.1 x.2) z :=
  a.smooth.self_of_nhds

theorem passes : (F z.1).Passes H K (m z.1) (h z.1) (j z.1) α (𝓝 z.2) :=
  a.restrict (tendsto_const_nhds.prodMk_nhds tendsto_id)

end
end Realizes

theorem Passes.const {m : M} {h j : ℝ} {F : Cross d}
    {l : Filter (Port d)} {r : Filter (P × Port d)}
    (a : F.Passes H K m h j α l) (ht : Tendsto Prod.snd r l) :
    Realizes H K (fun _ => m) (fun _ => h) (fun _ => j) α (fun _ => F) r :=
  ⟨a.ne, Eventually.of_forall fun _ => ⟨contDiffAt_const, contDiffAt_const, contDiffAt_const⟩,
    (ht.eventually a.smooth).mono fun z h => h.comp z contDiffAt_snd,
    a.path.comp ht (Eventually.of_forall fun _ => continuousAt_snd)⟩

theorem Realizes.rescale {m : P → M} {h j : P → ℝ} {F : P → Cross d}
    {l r : Filter (P × Port d)} (a : Realizes H K m h j α F l)
    {α' β : ℝ} (e : α' * β = α)
    (ht : Tendsto (fun z => (z.1, portScale β⁻¹ z.2)) r l) :
    Realizes H K m h j α' (fun p => (F p).rescale β) r := by
  subst α
  obtain ⟨hα, hβ⟩ := mul_ne_zero_iff.mp a.ne
  have hw : ContDiff ℝ ∞ (fun z : P × Port d => (z.1, portScale β⁻¹ z.2)) :=
    contDiff_fst.prodMk (contDiff_portScale.comp contDiff_snd)
  refine ⟨hα, ht.eventually a.params, ?_, ?_⟩
  · filter_upwards [ht.eventually a.smooth] with z h
    have hh := h.comp z hw.contDiffAt
    exact contDiff_portScale.comp_contDiffAt z hh
  · apply (a.path.comp ht (Eventually.of_forall fun _ => hw.continuous.continuousAt)).congr_ports_eq
    · intro z
      rw [rescale_src _ hβ, portScale_mul]
    · intro z
      rw [rescale_dst, portScale_mul]

theorem Passes.rescale {m : M} {h j : ℝ} {F : Cross d} {l r : Filter (Port d)}
    (a : F.Passes H K m h j α l) {α' β : ℝ} (e : α' * β = α)
    (ht : Tendsto (portScale β⁻¹) r l) :
    (F.rescale β).Passes H K m h j α' r := by
  -- Add a dummy parameter to apply the family version.
  have b := a.const (r := 𝓝 (0 : ℝ) ×ˢ l) tendsto_snd
  exact (b.rescale e (tendsto_id.prodMap ht)).restrict (p := 0)
    (tendsto_const_nhds.prodMk tendsto_id)

end Cross

/-! ### Setting up the steering ball -/

theorem Station.Good.setup {S : Station} {σs : ℕ → ℝ} (h : S.Good) (hσ : SmallSpin σs)
    {R : ℝ} (hR : 0 < R) :
    ∀ᶠ n in atTop, (S.setup (σs n) R).Good := by
  have ht := (S.main.isOpen_safe 2).mem_nhds (x := (S.m, S.h, 0, 0)) h.safe
  have tc : ContinuousAt (fun v : ℝ × Center 2 => (S.m, S.h, v.1, v.2, (0 : Pair))) (0, 0) :=
    continuousAt_const.prodMk (continuousAt_const.prodMk
      (continuousAt_fst.prodMk (continuousAt_snd.prodMk continuousAt_const)))
  have top : ∀ᶠ v in 𝓝 ((0, 0) : ℝ × Center 2), S.main.safe 2 S.m S.h (v.1, v.2, 0) := tc ht
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp top
  have hr : Tendsto (fun n => R * σs n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hσ.tendsto.const_mul R
  filter_upwards [hr.eventually (gt_mem_nhds hδ),
    hσ.tendsto.eventually (Metric.ball_mem_nhds _ hδ)] with n hnr hnσ
  refine ⟨h, hσ.pos n, mul_pos hR (hσ.pos n), ?_⟩
  have hn : Tendsto (fun u => σs n * u) (𝓝 1) (𝓝 (σs n)) := by
    have hi : Tendsto (fun u : ℝ => u) (𝓝 1) (𝓝 1) := tendsto_id
    simpa only [mul_one] using hi.const_mul (σs n)
  have hn' : σs n ∈ Metric.ball 0 δ := hnσ
  have he : ∀ᶠ u in 𝓝 1, dist (σs n * u) 0 < δ := hn (Metric.isOpen_ball.mem_nhds hn')
  filter_upwards [he] with u hu x hx
  exact hball (y := (σs n * u, x)) (by
    rw [Prod.dist_eq]
    exact max_lt hu (by rw [dist_zero_right]; exact hx.trans_lt hnr))

namespace Setup

theorem spin_one (T : Setup) : T.spin 1 = T.σ := mul_one _

theorem spin_contDiff (T : Setup) {n : ℕ∞ω} : ContDiff ℝ n T.spin :=
  contDiff_const.mul contDiff_id

theorem Good.eventually_spin_pos {T : Setup} (h : T.Good) :
    ∀ᶠ u in 𝓝 1, 0 < T.spin u :=
  (lt_mem_nhds zero_lt_one).mono fun _ hu => mul_pos h.σ_pos hu

theorem Scaled.physical {T : Setup} {F : ℝ → Cross d} {p : ℝ × Port d}
    (a : T.Scaled F (𝓝 p)) :
    T.Realizes (fun u => (F u).rescale T.σ) (𝓝 (p.1, portScale T.σ p.2)) := by
  refine a.rescale (one_mul _) ?_
  have ht : ContinuousAt (fun z : ℝ × Port d => (z.1, portScale T.σ⁻¹ z.2))
      (p.1, portScale T.σ p.2) :=
    continuousAt_fst.prodMk (continuous_portScale.continuousAt.comp continuousAt_snd)
  simpa only [portScale_inv a.ne, Prod.mk.eta] using ht.tendsto

end Setup
end OAI.MathematicalPhysics.NewtonianGravity.Two

/-!
## Geometry of passages
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two

open Filter Triple
open scoped Topology ContDiff FastNormed Pair PortCache FrameCache

variable {P : Type*} {d : ℕ} {H K : Harbor}

/-! ### Single passages -/

/-- Actual positive-time passage between two safe port points.
The fee pair gives time and yaw. -/
structure PortHop (H K : Harbor) (m : M) (h j : ℝ) (x y : Port d) (δ : Pair) : Prop where
  left : H.safe d m h (j, x)
  right : K.safe d m h (j, y)
  hop : Hop m h (H.shore d .past m h (j, x)) (K.shore d .future m h (j, y)) δ
  time : 0 < δ.1

theorem Port.equator_self {x : Port 3} (hx : x.1.2 = 0) : equator 3 x = x := by
  refine Prod.ext (Prod.ext rfl ?_) rfl
  change -x.1.2 = x.1.2
  rw [hx, neg_zero]

namespace PortHop
variable {m : M} {h j : ℝ} {δ : Pair}

theorem pos {x y : Port d} (a : PortHop H K m h j x y δ) : m.Pos :=
  (H.slice a.left .past).pos

private theorem fixed {p q : RPt 3} (a : Hop m h p q δ) (hm : m.Pos) :
    mapR (flipAxis 3 2) p = p → mapR (flipAxis 3 2) q = q := by
  intro hp
  have hd : 3 = 2 ∨ 3 = 3 := Or.inr rfl
  have b := a.equator hm hd
  rw [hp] at b
  have c := (b.symm hm hd).trans a hm hd
  rw [neg_add_cancel] at c
  obtain ⟨_, _, hl, hr⟩ := (hop_zero_iff (t := 0)).mp c
  exact hl.symm.trans hr

private theorem plane_iff {x : Port 3} (hx : H.safe 3 m h (j, x)) (s : Side) :
    x.1.2 = 0 ↔ mapR (flipAxis 3 2) (H.shore 3 s m h (j, x)) = H.shore 3 s m h (j, x) := by
  refine ⟨fun he => ?_, H.normal_zero hx⟩
  rw [← H.shore_equator hx, Port.equator_self he]

theorem planar_iff {x y : Port 3} (a : PortHop H K m h j x y δ) :
    x.1.2 = 0 ↔ y.1.2 = 0 := by
  rw [plane_iff a.left .past, plane_iff a.right .future]
  exact ⟨fixed a.hop a.pos, fixed (a.hop.symm a.pos (.inr rfl)) a.pos⟩

theorem reflect {x y : Port 3} (a : PortHop H K m h j x y δ) :
    PortHop H K m h j (Port.equator 3 x) (Port.equator 3 y) δ := by
  refine ⟨H.safe_equator a.left, K.safe_equator a.right, ?_, a.time⟩
  rw [H.shore_equator a.left, K.shore_equator a.right]
  exact a.hop.equator a.pos (.inr rfl)

theorem incl {x y : Port 2} (a : PortHop H K m h j x y δ) (hj : j ≠ 0) :
    PortHop H K m h j (Port.incl x) (Port.incl y) δ := by
  have hx := H.safe_incl.mpr ⟨hj, a.left⟩
  have hy := K.safe_incl.mpr ⟨hj, a.right⟩
  refine ⟨hx, hy, ?_, a.time⟩
  rw [H.shore_incl hx, K.shore_incl hy]
  exact a.hop.plane a.pos

theorem of_incl {x y : Port 2} (a : PortHop H K m h j (Port.incl x) (Port.incl y) δ) :
    PortHop H K m h j x y δ := by
  refine ⟨(H.safe_incl.mp a.left).2, (K.safe_incl.mp a.right).2, ?_, a.time⟩
  have h := a.hop
  rw [H.shore_incl a.left, K.shore_incl a.right] at h
  exact (hop_planeIncl_iff a.pos).mp h

theorem plane {x y : Port 3} (a : PortHop H K m h j x y δ) (hx : x.1.2 = 0) :
    PortHop H K m h j (Port.plane x) (Port.plane y) δ := by
  apply of_incl
  rw [Port.incl_plane hx, Port.incl_plane (a.planar_iff.mp hx)]
  exact a

end PortHop

/-! ### Forms and planarity along port paths -/

namespace PortPath

section Forms

variable [NormedAddCommGroup P] [NormedSpace ℝ P]
  {m : M} {h j : ℝ} {x y : P → Port d} {p : P}
  (a : PortPath H K (fun _ => m) (fun _ => h) (fun _ => j) x y (𝓝 p))
  (hx : DifferentiableAt ℝ x p) (hy : DifferentiableAt ℝ y p)

include a hx hy

theorem ker (u : P) : fderiv ℝ x p u = 0 ↔ fderiv ℝ y p u = 0 := by
  obtain ⟨hl, hr⟩ := a.safe.self_of_nhds
  have h := a.flow.tangent hx hy.continuousAt (H.slice hl .past) (K.slice hr .future)
  exact (h.2.2 u).symm

theorem form (u v : P) :
    portForm d (fderiv ℝ y p u) (fderiv ℝ y p v) =
    portForm d (fderiv ℝ x p u) (fderiv ℝ x p v) := by
  obtain ⟨hl, hr⟩ := a.safe.self_of_nhds
  have h := a.flow.tangent hx hy.continuousAt (H.slice hl .past) (K.slice hr .future)
  exact congrArg (fun B : Symp.Bil P => B u v) h.2.1

end Forms

section Planarity

variable [TopologicalSpace P] {m : P → M} {h j : P → ℝ} {l : Filter P}

theorem fees {x y : P → Port d} (a : PortPath H K m h j x y l) :
    ∃ δ : P → Pair, ∀ᶠ p in l,
      ContinuousAt δ p ∧ PortHop H K (m p) (h p) (j p) (x p) (y p) (δ p) := by
  obtain ⟨δ, hδ⟩ := a.flow
  exact ⟨δ, (a.safe.and hδ).mono fun _ h => ⟨h.2.1, h.1.1, h.1.2, h.2.2.1, h.2.2.2⟩⟩

theorem of_fees {x y : P → Port d} {δ : P → Pair}
    (hc : ∀ᶠ p in l,
      ContinuousAt m p ∧ ContinuousAt h p ∧ ContinuousAt j p ∧
      ContinuousAt x p ∧ ContinuousAt y p)
    (hp : ∀ᶠ p in l,
      ContinuousAt δ p ∧ PortHop H K (m p) (h p) (j p) (x p) (y p) (δ p)) :
    PortPath H K m h j x y l :=
  ⟨hc, hp.mono (fun _ h => ⟨h.2.left, h.2.right⟩), δ,
    hp.mono fun _ h => ⟨h.1, h.2.hop, h.2.time⟩⟩

theorem incl {x y : P → Port 2} (a : PortPath H K m h j x y l)
    (hj : ∀ᶠ p in l, j p ≠ 0) :
    PortPath H K m h j (fun p => Port.incl (x p)) (fun p => Port.incl (y p)) l := by
  obtain ⟨_, hδ⟩ := a.fees
  refine of_fees ?_ ((hδ.and hj).mono fun _ h => ⟨h.1.1, h.1.2.incl h.2⟩)
  have c := Port.incl.continuous
  filter_upwards [a.cont] with _ h
  obtain ⟨cm, ch, cj, cx, cy⟩ := h
  exact ⟨cm, ch, cj, (ContinuousAt.chainTo cx) c.continuousAt, (ContinuousAt.chainTo cy) c.continuousAt⟩

variable {x y : P → Port 3} (a : PortPath H K m h j x y l)
include a

theorem planar_iff : ∀ᶠ p in l, ((x p).1.2 = 0 ↔ (y p).1.2 = 0) := by
  obtain ⟨_, hδ⟩ := a.fees
  exact hδ.mono fun _ h => h.2.planar_iff

theorem plane (hx : ∀ᶠ p in l, (x p).1.2 = 0) :
    PortPath H K m h j (fun p => Port.plane (x p)) (fun p => Port.plane (y p)) l := by
  obtain ⟨_, hδ⟩ := a.fees
  refine of_fees ?_ ((hδ.and hx).mono fun _ h => ⟨h.1.1, h.1.2.plane h.2⟩)
  have c := Port.plane.continuous
  filter_upwards [a.cont] with _ h
  obtain ⟨cm, ch, cj, cx, cy⟩ := h
  exact ⟨cm, ch, cj, (ContinuousAt.chainTo cx) c.continuousAt, (ContinuousAt.chainTo cy) c.continuousAt⟩

end Planarity

/-! ### Consequences in crossed coordinates -/

theorem sympAt {m : M} {h j α : ℝ} {F : Cross d} {z : Port d}
    (hp : PortPath H K (fun _ => m) (fun _ => h) (fun _ => j)
      (fun w => portScale α (F.src w)) (fun w => portScale α (F.dst w)) (𝓝 z))
    (hf : DifferentiableAt ℝ F z) :
    F.SympAt α z := by
  refine Cross.sympAt_of_tangent hf fun u v => ?_
  have l (u) := Dx_portScale α (Cross.Dx_src hf u)
  have r (u) := Dx_portScale α (Cross.Dx_dst hf u)
  have h := hp.form (l u).diff (r u).diff u v
  rwa [(l u).eq, (r u).eq, (l v).eq, (r v).eq, portScale_form, portScale_form] at h

theorem sympAt_one {m : M} {h j : ℝ} {F : Cross d} {z : Port d}
    (hp : PortPath H K (fun _ => m) (fun _ => h) (fun _ => j) F.src F.dst (𝓝 z))
    (hf : DifferentiableAt ℝ F z) :
    F.SympAt 1 z :=
  (hp.congr_ports_eq (fun _ => portScale_one _) (fun _ => portScale_one _)).sympAt hf

theorem transit_ne {m : M} {h j α : ℝ} {F : Cross d} {z : Port d}
    (hp : PortPath H K (fun _ => m) (fun _ => h) (fun _ => j)
      (fun w => portScale α (F.src w)) (fun w => portScale α (F.dst w)) (𝓝 z))
    (hf : DifferentiableAt ℝ F z) :
    F.transit z ≠ 0 := by
  have l := Dx_portScale α (Cross.Dx_src hf (0, 0, 1))
  have r := Dx_portScale α (Cross.Dx_dst hf (0, 0, 1))
  have h := hp.ker l.diff r.diff (0, 0, 1)
  rw [l.eq, r.eq] at h
  intro he
  have hr := h.mp (Prod.ext (smul_zero _) (Prod.ext rfl he))
  exact one_ne_zero (congrArg (·.2.1) hr : (1 : ℝ) = 0)

end PortPath

/-! ### Crossed passages -/

namespace Cross

variable {α : ℝ}

theorem Realizes.plane [NormedAddCommGroup P] [NormedSpace ℝ P]
    {m : P → M} {h j : P → ℝ} {F : P → Cross 3} {l : Filter (P × Port 3)}
    (a : Realizes H K m h j α F l) {r : Filter (P × Port 2)}
    (ht : Tendsto (fun z => (z.1, Port.incl z.2)) r l) :
    Realizes H K m h j α (fun p => (F p).plane) r := by
  have ci : ContDiff ℝ ∞ (fun z : P × Port 2 => (z.1, Port.incl z.2)) :=
    contDiff_fst.prodMk (Port.incl.contDiff.comp contDiff_snd)
  refine ⟨a.ne, ht.eventually a.params, ?_, ?_⟩
  · filter_upwards [ht.eventually a.smooth] with _ h
    exact ContDiffAt.chainTo (ContDiffAt.chainTo ci.contDiffAt h) Port.plane.contDiff.contDiffAt
  · have hp := a.path.comp ht (.of_forall fun _ => ci.continuous.continuousAt)
    exact hp.plane (.of_forall fun _ => smul_zero _)

namespace Passes
variable {m : M} {h j : ℝ}

section
variable {F : Cross d} {z : Port d} (a : F.Passes H K m h j α (𝓝 z))
include a

theorem sympAt : F.SympAt α z := a.path.sympAt a.diff

theorem transit_ne : F.transit z ≠ 0 := a.path.transit_ne a.diff

end

variable {F : Cross 3}

theorem planar_iff {z : Port 3} (a : F.Passes H K m h j α (𝓝 z)) :
    z.1.2 = 0 ↔ (F z).1.2 = 0 := by
  have h := a.path.planar_iff.self_of_nhds
  change α • z.1.2 = 0 ↔ α • (F z).1.2 = 0 at h
  rwa [smul_eq_zero_iff_right a.ne, smul_eq_zero_iff_right a.ne] at h

theorem planarAt {z : Port 3} (a : F.Passes H K m h j α (𝓝 z)) :
    F.PlanarAt z :=
  a.eventually.mono fun _ ha => ha.planar_iff.mp

theorem diag {z : Port 3} (a : F.Passes H K m h j α (𝓝 z)) (hz : z.1.2 = 0) :
    FrmLin.IsDiag (F.block z) ∧ (FrmLin.restrict (F.block z)).Good :=
  a.sympAt.diag a.ne a.planarAt hz

theorem push {p : Frm} {b : Pair} (a : F.Passes H K m h j α (𝓝 (p.pt b))) (hp : p.Good) :
    (F.push p b).Good :=
  a.sympAt.push a.ne a.planarAt hp

theorem plane {l : Filter (Port 3)} (a : F.Passes H K m h j α l)
    {r : Filter (Port 2)} (ht : Tendsto Port.incl r l) :
    F.plane.Passes H K m h j α r := by
  have b := a.const (r := 𝓝 (0 : ℝ) ×ˢ l) tendsto_snd
  exact (b.plane (tendsto_id.prodMap ht)).restrict (p := 0)
    (tendsto_const_nhds.prodMk tendsto_id)

end Passes

end Cross
end OAI.MathematicalPhysics.NewtonianGravity.Two
