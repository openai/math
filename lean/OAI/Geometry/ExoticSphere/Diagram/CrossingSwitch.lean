import OAI.Geometry.ExoticSphere.Diagram.CubeCharts

/-!
A local height perturbation switches a crossing between the two colors and reverses the intersection
sign at a protected point.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Diagram
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter
open Skein.FramedFamily Skein.FramedCurve
open scoped _root_.Manifold ContDiff _root_.Topology

namespace Sweep
open ComplexFrame
open Skein Skein.TangleCategory OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc
open Skein.SeparatingCut.Phases (unitDirection inPlane)
open LocalModels

namespace ProtectedSurface

namespace CrossingPerturbation

structure HeightProfile where
  g : ℝ → ℝ
  smoothAt (x) : SmoothAt R R g x
  pos (x) : 1 < g x
  transverseGraph : TransverseGraph (fun x => x / g x)

lemma exists_smooth_cutoff {s t : Set ℝ} (a : IsClosed s) (b : IsClosed t) (d : Disjoint s t) :
    ∃ f : ℝ → ℝ, (∀ x, SmoothAt R R f x) ∧ (∀ x, f x ∈ Icc 0 1) ∧
      f =ᶠ[𝓝ˢ s] 0 ∧ f =ᶠ[𝓝ˢ t] 1 := by
  have : T2Space R.X := inferInstanceAs (T2Space ℝ)
  have : SecondCountableTopology R.X := inferInstanceAs (SecondCountableTopology ℝ)
  exact FramedFamily.bump R a b d

lemma heightProfile : Nonempty HeightProfile := by
  obtain ⟨b, s, v, z, w⟩ := exists_smooth_cutoff (isClosed_Iic (a := (3 : ℝ)/4))
    (isClosed_singleton (x := 1)) (by simp; norm_num)
  let p (x : ℝ) := b x * (x + x - 2)
  let g (x : ℝ) := p x + p (-x) + 2
  have h (x) : SmoothAt R R p x :=
    (s x).mul ((smoothAt_id.add smoothAt_id).sub (smoothAt_const (B := R) (2 : ℝ)))
  have k (x) : SmoothAt R R g x :=
    ((h x).add (smoothAt_id.neg.comp_smoothMap (h _))).add (smoothAt_const (B := R) (2 : ℝ))
  have dead (x : ℝ) (n : x ≤ 3/4) : p x = 0 := by
    have a : b x = 0 := (z.filter_mono (nhds_le_nhdsSet n)).eq_of_nhds
    simp [p, a]
  have lower (x : ℝ) : -1/2 < p x := by
    obtain ⟨l, r⟩ := v x
    rcases le_or_gt x (3/4) with n|n
    · rw [dead x n]; norm_num

    unfold p
    rcases le_or_gt x 1 <;> nlinarith
  have high (x : ℝ) : 1 < g x := by unfold g; linarith [lower x, lower (-x)]
  have pos (x) : 0 < g x := lt_trans zero_lt_one (high x)
  have right : ∀ᶠ x in 𝓝 (1 : ℝ), x / g x = 1/2 := by
    rw [nhdsSet_singleton] at w
    filter_upwards [w, Ioi_mem_nhds zero_lt_one] with x e n
    rw [div_eq_iff (pos x).ne']
    unfold g
    change 0 < x at n
    rw [dead (-x) (by linarith)]
    unfold p
    rw [show b x = 1 from e]
    ring
  refine ⟨g, k, high, ?_, ?_, right, ?_, ?_, ?_⟩
  · simp only [div_eq_mul_inv]
    intro x; exact smoothAt_id.mul ((k x).inv (pos x).ne')
  · have c : Tendsto (fun x : ℝ => -x) (𝓝 (-1)) (𝓝 1) := by
      simpa using continuous_neg.tendsto (-1 : ℝ)
    filter_upwards [c.eventually right] with x e
    rw [show g (-x) = g x by simp [g, add_comm], neg_div] at e
    linarith
  · change MapsTo _ (Icc (-1 : ℝ) 1) (Ioo (-1 : ℝ) 1)
    rintro x ⟨l, r⟩
    exact ⟨(lt_div_iff₀ (pos x)).mpr (by linarith [high x]),
      (div_lt_iff₀ (pos x)).mpr (by linarith [high x])⟩
  · intro x
    rw [div_eq_iff (pos x).ne', zero_mul]

  · have a : (fun x => x / g x) =ᶠ[𝓝 (0 : ℝ)] fun x => x / 2 := by
      filter_upwards [Icc_mem_nhds (show -(3/4) < (0 : ℝ) by norm_num)
        (show (0:ℝ) < 3/4 by norm_num)] with x m
      simp [g, dead x m.2, dead (-x) (neg_le.mp m.1)]
    rw [a.deriv_eq]
    norm_num

namespace HeightProfile

variable (t : HeightProfile)

def f (x) := x / t.g x

def lift (z : Solid) : ℝ := z.1.2 * t.g z.1.1

def twist (z : Solid) : Solid := ((t.lift z, z.2), z.1.1 - t.lift z)

lemma ne (x) : t.g x ≠ 0 := (zero_lt_one.trans (t.pos x)).ne'

lemma axis (z : Solid) : (t.twist z).1 = 0 ↔ z.1.2 = 0 ∧ z.2 = 0 := by
  simp [twist, lift, Prod.mk_eq_zero, t.ne]

lemma plane (z : Solid) : (t.twist z).2 = 0 ↔ z.1.2 = t.f z.1.1 := by
  rw [f, eq_div_iff (t.ne _)]
  exact sub_eq_zero.trans eq_comm

lemma zero : t.twist 0 = 0 := by simp [twist, lift]

lemma unorientedChart (s : Set Solid) : UnorientedChart ambientSpace t.twist s := by
  let a (z : Solid) := z.2 + z.1.1
  let back (z : Solid) : Solid := ((a z, z.1.1 * (t.g (a z))⁻¹), z.1.2)
  have e : LeftInverse back t.twist := by
    intro x
    simp [back, a, twist, lift, t.ne]

  have k y : SmoothAt ambientSpace ambientSpace back y :=
    let h : SmoothAt ambientSpace R a y := smoothAt_snd.add smoothAt_fst.fst
    (h.pair (smoothAt_fst.fst.mul ((h.comp_smoothMap (t.smoothAt _)).inv (t.ne _)))).pair smoothAt_fst.snd
  refine ⟨fun y _ => here_left ?_ (k _) (Eventually.of_forall e) rfl, e.injective.injOn⟩
  have h : SmoothAt ambientSpace R t.lift y :=
    smoothAt_fst.snd.mul (smoothAt_fst.fst.comp_smoothMap (t.smoothAt _))
  exact (h.pair smoothAt_snd).pair (smoothAt_fst.fst.sub h)

end HeightProfile

structure CrossingChart {M : OpenManifold 3} (L : ProtectedSurface M) (o : Orientation.Field M)
    (x : M.X) where
  f : ℝ → ℝ
  transverseGraph : TransverseGraph f
  p : CubeEmbedding o
  zero : p.f (0 : Solid) = x
  blue_germ : ∀ᶠ y : Solid in 𝓝ˢ cube.block,
    p.f y ∈ TangleCategory.support L.blueFrame ↔ y.1.2 = 0 ∧ y.2 = 0
  smoothAt : ∀ᶠ y : Solid in 𝓝ˢ cube.block, p.f y ∈ L.surface ↔ y.1.2 = f y.1.1
  disjoint_other_points : Disjoint (L.protectedPoints \ {x}) p.area

variable {M : OpenManifold 3} [T2Space M.X] {L : ProtectedSurface M} {x : M.X}

lemma crossingChart (l : L.IsolatedPoint x) (o : Orientation.Field M) :
    Nonempty (CrossingChart L o x) := by
  obtain ⟨F, h, z, a, b⟩ := isolatedPoint_axes l
  obtain ⟨t⟩ := heightProfile

  have d : ∀ᶠ y in 𝓝 (0 : Solid), (F y ∈ L.surface ↔ y.2 = 0) ∧ F y ∉ L.protectedPoints \ {x} := by
    have k : Tendsto F (𝓝 0) (𝓝 x) := z ▸ h.continuous.tendsto
    filter_upwards [a, k.eventually l.soft, k.eventually
      (l.isolated.isClosed.isOpen_compl.mem_nhds (fun m => m.2 rfl))] with y e r s
    change L.definingFunction (F y) = y.2 at e
    rw [← e]
    exact ⟨⟨L.zero _, r⟩, s⟩
  have g := t.unorientedChart cube.block
  obtain ⟨r, n, h', c⟩ := reduce h
    (cube.compact.image_of_continuousOn
      (fun _ m => (g.localDiffeomorph _ m).continuous.continuousWithinAt))
    (b.and d)
  obtain ⟨p, u, e⟩ := (h'.comp g (mapsTo_image ..)).cubeEmbedding o
  have map := u.tendsto.eventually ((g.tendsto_nhdsSet (mapsTo_image ..)).eventually c)
  refine ⟨t.f, t.transverseGraph, p, ?_, ?_, ?_, ?_⟩
  · rw [e]
    change F (r • t.twist (u.g 0)) = _
    rw [u.seed, t.zero, smul_zero, z]
  · filter_upwards [map] with y m
    rw [e]
    change F (r • t.twist (u.g y)) ∈ TangleCategory.support L.blueFrame ↔ _
    refine m.1.trans ?_
    rw [Prod.smul_fst, smul_eq_zero, or_iff_right n.ne',
      t.axis, u.floor, u.zero]
  · filter_upwards [map] with y m
    rw [e]
    change F (r • t.twist (u.g y)) ∈ L.surface ↔ _
    rw [m.2.1, Prod.smul_snd, smul_eq_zero, or_iff_right n.ne',
      t.plane, u.floor]

  · apply disjoint_right.mpr
    rintro _ ⟨y, m, rfl⟩
    rw [e]
    exact (map.filter_mono (nhds_le_nhdsSet m)).self_of_nhds.2.2

structure Bump where
  b : ℝ → ℝ
  smoothAt (x : ℝ) : SmoothAt R R b x
  mild (x : ℝ) : 0 ≤ b x ∧ b x ≤ 1
  edge : ∀ x, x ∉ sides.op → b =ᶠ[𝓝 x] 0
  core : ∀ x ∈ Icc (-1/2 : ℝ) (1/2), b =ᶠ[𝓝 x] 1

lemma bump : Nonempty Bump := by
  obtain ⟨b, s, m, e, c⟩ := exists_smooth_cutoff
    (isOpen_Ioo (a := (-1 : ℝ)) (b := 1)).isClosed_compl
    (isClosed_Icc (a := (-1/2 : ℝ)) (b := 1/2))
    (by
      apply disjoint_right.mpr
      rintro _ ⟨l, r⟩ n
      exact n (by constructor <;> linarith))
  exact ⟨b, s, m, fun _ n => e.filter_mono (nhds_le_nhdsSet n),
    fun _ r => c.filter_mono (nhds_le_nhdsSet r)⟩

def stop (p : Bool) : ℝ := if p then 1/2 else -1/2

lemma stop_eq (p : Bool) : stop p = 1/2 ∨ stop p = -1/2 := by cases p <;> simp [stop]

namespace Bump

variable (a : Bump)

lemma center : a.b 0 = 1 := (a.core 0 (by constructor <;> norm_num)).eq_of_nhds

def lift (p : Bool) (t : ℝ) := -(stop p * a.b t)

def gauge (p : Bool) (z : Solid) : ℝ := z.2 - a.lift p z.1.1 * a.b z.2

lemma value (p) : a.lift p 0 = - stop p := by simp [lift, a.center]

lemma level (p t) : a.lift p t ∈ Icc (-1/2 : ℝ) (1/2) := by
  obtain ⟨l, r⟩ := a.mild t
  unfold lift
  rcases stop_eq p with h|h <;> rw [h] <;> constructor <;> linarith

lemma lift_smoothAt (p t) : SmoothAt R R (a.lift p) t :=
  ((smoothAt_const (B := R) _).mul (a.smoothAt _)).neg

lemma flat (p t) (n : t ∉ sides.op) : a.lift p =ᶠ[𝓝 t] 0 := by
  filter_upwards [a.edge t n] with r h
  simp [lift, show a.b r = 0 from h]

lemma smooth (p z) : SmoothAt ambientSpace R (a.gauge p) z :=
  smoothAt_snd.sub ((smoothAt_fst.fst.comp_smoothMap (a.lift_smoothAt _ _)).mul
    (smoothAt_snd.comp_smoothMap (a.smoothAt _)))

lemma base (p) : a.gauge p 0 = stop p := by simp [gauge, a.center, a.value]

lemma shape (p) (z : Solid) : a.gauge p z = 0 ↔ z.2 = a.lift p z.1.1 := by
  unfold gauge
  rw [sub_eq_zero]
  have v (h : z.2 ∈ Icc (-1/2 : ℝ) (1/2)) : a.b z.2 = 1 := (a.core _ h).eq_of_nhds
  constructor
  · intro e
    have r : z.2 ∈ Icc (-1/2 : ℝ) (1/2) := by
      obtain ⟨l, r⟩ := a.level p z.1.1
      obtain ⟨k, n⟩ := a.mild z.2
      rw [e]
      constructor <;> nlinarith
    rwa [v r, mul_one] at e
  · intro e
    rwa [v (by rw [e]; exact a.level ..), mul_one]

lemma through (p) (z : Solid) (h : a.gauge p z = 0) :
    (fun t => a.gauge p (z.1, t)) =ᶠ[𝓝 z.2] fun t => t - z.2 := by
  have e := (a.shape _ _).mp h
  filter_upwards [a.core z.2 (e ▸ a.level ..)] with t v
  simp [gauge, e, show a.b t = 1 from v]

lemma agrees_near_edge (p) (z : Solid) (n : z.1.1 ∉ sides.op ∨ z.2 ∉ sides.op) :
    a.gauge p =ᶠ[𝓝 z] Prod.snd := by
  rcases n with n|n
  · filter_upwards [(continuous_fst.fst.tendsto z).eventually (a.flat p _ n)] with w v
    simp [gauge, show a.lift p w.1.1 = 0 from v]

  · filter_upwards [(continuous_snd.tendsto z).eventually (a.edge _ n)] with w v
    simp [gauge, show a.b w.2 = 0 from v]

end Bump

omit [T2Space M.X] in
lemma rank_by_thread {h : M.X → ℝ} {z : ℝ} {g : ℝ → M.X}
    (s : SmoothAt M R h (g z)) (k : SmoothAt R M g z)
    (m : ∀ᶠ t in 𝓝 z, g t ∈ L.surface)
    (e : h ∘ g =ᶠ[𝓝 z] fun t => t - z) :
    rankTwo M h L.definingFunction (g z) := by
  rintro ⟨a, b⟩
  change ℝ at a b
  obtain ⟨v, r⟩ := L.regular _ m.self_of_nhds b
  let t : ℝ := a - diff M h (g z) v
  let w := derivAt R M g z t
  have p : diff M h (g z) w = t := by
    have d : derivAt R R (h ∘ g) z = ContinuousLinearMap.id ℝ ℝ := by
      rw [d_congr e, d_self]
      exact ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const z).fderiv
    rw [s.d_comp k] at d
    exact DFunLike.congr_fun d t
  have q : diff M L.definingFunction (g z) w = 0 := by
    have l : L.definingFunction ∘ g =ᶠ[𝓝 z] fun _ => 0 := m.mono fun _ => L.zero _
    have d : derivAt R R (L.definingFunction ∘ g) z = 0 := by erw [d_congr l,d_const]
    rw [(L.smoothAt _).d_comp k] at d
    exact DFunLike.congr_fun d t

  refine ⟨w+v, Prod.ext (?_ : diff M h (g z) (w+v) = a)
    (?_ : diff M L.definingFunction (g z) (w+v) = b)⟩
  · rw [map_add, p]; exact sub_add_cancel ..
  · rw [map_add, q, r, zero_add]

variable {o : Orientation.Field M}

namespace CrossingChart

variable (s : CrossingChart L o x)

def field := s.p.area ∩ L.surface

lemma compact : IsCompact s.field := (cubeEmbedding_compact _).inter L.compact

omit [T2Space M.X] in
lemma isolatedPoint_mem (l : L.IsolatedPoint x) : x ∈ s.field :=
  ⟨⟨_, cube.sub seed, s.zero⟩, L.sub l.prot⟩

def GaugeGerm (a : Bump) (b : Bool) (h : M.X → ℝ) : Prop :=
  ∀ z ∈ cube.block, s.p.f z ∈ L.surface → h ∘ s.p.f =ᶠ[𝓝 z] a.gauge b

lemma exists_gaugeGerm (a : Bump) (b : Bool) : ∃ h, s.GaugeGerm a b h := by
  obtain ⟨u, m, k⟩ := immersion_inj_near cube.compact
    (fun _ d => ((cubeEmbedding_unorientedChart s.p).localDiffeomorph _ d).immersionAt) s.p.inj
  change Set Solid at u
  have : Nonempty ambientSpace.X := ⟨(0 : Solid)⟩
  refine ⟨a.gauge b ∘ invFunOn s.p.f u, fun z d _ => ?_⟩
  filter_upwards [nhds_le_nhdsSet d m] with y e
  exact congrArg _ (k.leftInvOn_invFunOn e)

variable {s} {a : Bump} {b : Bool} {h : M.X → ℝ}

omit [T2Space M.X] in
lemma GaugeGerm.center (r : s.GaugeGerm a b h) (l : L.IsolatedPoint x) : h x = stop b := by
  have k := r (0 : Solid) (cube.sub seed) (by rw [s.zero]; exact L.sub l.prot)
  calc
    _ = h (s.p.f (0 : Solid)) := congrArg h s.zero.symm
    _ = a.gauge b 0 := k.eq_of_nhds
    _ = _ := a.base b

omit [T2Space M.X] in
lemma GaugeGerm.congr (r : s.GaugeGerm a b h) {g} (e : g =ᶠ[𝓝ˢ s.field] h) :
    s.GaugeGerm a b g :=
  fun z d m => ((e.filter_mono (nhds_le_nhdsSet ⟨⟨z, d, rfl⟩, m⟩)).comp_tendsto
    ((cubeEmbedding_unorientedChart s.p).localDiffeomorph z d).continuous.tendsto).trans (r z d m)

omit [T2Space M.X] in
lemma GaugeGerm.regularAt (r : s.GaugeGerm a b h) (l : L.IsolatedPoint x) :
    ∀ y ∈ s.field, L.RegularAt h y := by
  rintro _ ⟨⟨z, d, rfl⟩, m⟩
  change Solid at z
  have k := (cubeEmbedding_unorientedChart s.p).localDiffeomorph z d
  have e := r z d m
  have hsmooth : SmoothAt M R h (s.p.f z) :=
    (k.localDiffeoAt_inv.smoothAt.comp_smoothMap (a.smooth b _)).congr (k.lift (by
      filter_upwards [k.left, e] with w f g
      exact (congrArg (a.gauge b) f).trans g.symm))

  refine ⟨hsmooth, ?_, ?_⟩
  · intro n
    let i (t : ℝ) : Solid := (z.1, t)
    have si : SmoothAt R ambientSpace i z.2 := (smoothAt_const _).pair smoothAt_id
    refine rank_by_thread hsmooth (si.comp_smoothMap k.smoothAt) ?_ ?_
    · have q := s.smoothAt.filter_mono (nhds_le_nhdsSet d)
      have p := q.self_of_nhds.mp m
      filter_upwards [si.continuous.eventually q] with t w
      exact w.mpr p
    · exact (e.comp_tendsto si.continuous.tendsto).trans
        (a.through b z (e.eq_of_nhds.symm.trans n))
  · intro inE
    have v : s.p.f z = x := by_contra fun f =>
      disjoint_left.mp s.disjoint_other_points ⟨inE, f⟩ ⟨z, d, rfl⟩
    rw [v, r.center l]
    rcases stop_eq b with p|p <;> rw [p] <;> norm_num

omit [T2Space M.X] in
lemma GaugeGerm.bridge (r : s.GaugeGerm a b h) {c g} (q : s.GaugeGerm a c g) :
    h =ᶠ[𝓝ˢ (s.field ∩ (L.surface \ (s.p.f '' cube.center)))] g := by
  apply eventually_nhdsSet_iff_forall.mpr
  rintro _ ⟨⟨⟨z, d, rfl⟩, m⟩, _, n⟩
  change Solid at z

  have e := (s.smoothAt.filter_mono (nhds_le_nhdsSet d)).self_of_nhds.mp m
  have edge : z.1.1 ∉ sides.op ∨ z.2 ∉ sides.op := by
    by_contra! k
    have v : z.1.2 ∈ sides.op := by rw [e]; exact s.transverseGraph.inner d.1.1
    exact n ⟨z, ⟨⟨k.1, v⟩, k.2⟩, rfl⟩
  have r₁ := (r z d m).trans (a.agrees_near_edge b z edge)
  have r₂ := (q z d m).trans (a.agrees_near_edge c z edge)
  exact ((cubeEmbedding_unorientedChart s.p).localDiffeomorph z d).lift (r₁.trans r₂.symm)

lemma GaugeGerm.redHeight {t : L.TransverseCut} (r : s.GaugeGerm a b t.h) :
    RedHeight s.p t.coloredDiagram s.f (a.lift b) where
  smoothAt := a.lift_smoothAt b
  left := a.flat b _ (fun n => lt_irrefl _ n.1)
  right := a.flat b _ (fun n => lt_irrefl _ n.2)
  inner := fun {x} _ => by
    obtain ⟨l, k⟩ := a.level b x
    exact ⟨lt_of_lt_of_le (show (-1 : ℝ) < _ by norm_num) l,
      lt_of_le_of_lt k (show _ < (1:ℝ) by norm_num)⟩
  shape := by
    refine eventually_nhdsSet_iff_forall.mpr (fun z d => ?_)
    change Solid at z
    have h : ∀ᶠ y in 𝓝 z, s.p.f y ∈ L.surface → t.h (s.p.f y) = a.gauge b y := by
      by_cases m : s.p.f z ∈ L.surface
      · exact (r z d m).mono fun _ e _ => e

      filter_upwards [((cubeEmbedding_unorientedChart s.p).localDiffeomorph z
            d).continuous.eventually
        (L.compact.isClosed.isOpen_compl.mem_nhds m)] with y n using
        fun k => (n k).elim
    filter_upwards [s.smoothAt.filter_mono (nhds_le_nhdsSet d), h] with y k e
    change s.p.f y ∈ TangleCategory.support t.red ↔ _
    rw [t.supp_red, ← a.shape, ← k]
    exact ⟨fun m => ⟨m.1, (e m.1).symm.trans m.2⟩,
      fun m => ⟨m.1, (e m.1).trans m.2⟩⟩

variable [SecondCountableTopology M.X] (s)

lemma low (l : L.IsolatedPoint x) (a : Bump) (t : L.TransverseCut) :
    ∃ u : L.TransverseCut, s.GaugeGerm a false u.h ∧ EqOn u.h t.h (L.protectedPoints \ {x}) := by
  obtain ⟨g, q⟩ := s.exists_gaugeGerm a false
  obtain ⟨u, r, k⟩ := spread_two s.compact l.isolated
    (fun y m => by
      by_cases e : y = x
      · exact Or.inl (by rw [e]; exact s.isolatedPoint_mem l)
      exact Or.inr ⟨m, e⟩)
    (q.regularAt l) (fun y m => t.regularAt y (L.sub m.1)) (by
      unfold field
      rw [disjoint_iff_inter_eq_empty.mp (s.disjoint_other_points.symm.mono_left inter_subset_left),
        nhdsSet_empty]; exact eventually_bot)
  exact ⟨u, q.congr r, fun _ m => (k.filter_mono (nhds_le_nhdsSet m)).eq_of_nhds⟩

lemma high (l : L.IsolatedPoint x) {u : L.TransverseCut} (r : s.GaugeGerm a false u.h) :
    ∃ v : L.TransverseCut, s.GaugeGerm a true v.h ∧ EqOn v.h u.h (L.protectedPoints \ {x}) ∧
      RedConnected o u.coloredDiagram v.coloredDiagram := by
  obtain ⟨g, q⟩ := s.exists_gaugeGerm a true
  obtain ⟨v, d, k⟩ := spread_two s.compact (L.compact.diff (cubeEmbedding_open s.p))
    (fun y m => by
      by_cases e : y ∈ s.p.f '' cube.center
      · exact Or.inl ⟨image_mono cube.sub e, L.sub m⟩
      exact Or.inr ⟨L.sub m, e⟩)
    (q.regularAt l) (fun y m => u.regularAt y m.1) (q.bridge r)
  refine ⟨v, q.congr d, ?_, ?_⟩
  · intro y m
    have n := disjoint_left.mp s.disjoint_other_points m
    exact (k.filter_mono (nhds_le_nhdsSet ⟨L.sub m.1,
      fun w => n (image_mono cube.sub w)⟩)).eq_of_nhds
  · have e : LocalSwitch s.p u.coloredDiagram v.coloredDiagram :=
      ⟨rfl, u.red_off_region v (k.symm.filter_mono
        (nhdsSet_mono (fun _ m => ⟨m.2, m.1⟩)))⟩
    exact .rel _ _ (.switch ⟨s.p, e, s.blue_germ, _, _, _, s.transverseGraph, r.redHeight,
      (q.congr d).redHeight,by rw [a.value,a.value]; norm_num [stop]⟩)

end CrossingChart

end CrossingPerturbation

open CrossingPerturbation

theorem LocalInvariance.signInvariance {M : OpenManifold 3} [T2Space M.X]
    [SecondCountableTopology M.X]
    {o : Orientation.Field M} {L : ProtectedSurface M} (h : L.LocalInvariance o) {x}
      (l : L.IsolatedPoint x) :
    L.SignInvariance o x := by
  intro t w like
  obtain ⟨s⟩ := crossingChart l o
  obtain ⟨a⟩ := CrossingPerturbation.bump
  obtain ⟨u, r, d⟩ := s.low l a t
  obtain ⟨v, q, k, c⟩ := s.high l r
  suffices ∀ y : L.TransverseCut, (∀ z ∈ L.protectedPoints \ {x}, 0 < t.h z ↔ 0 < y.h z) →
      RedConnected o u.coloredDiagram y.coloredDiagram from
    .trans _ _ _ (.symm _ _ (this t (fun _ _ => Iff.rfl))) (this w like)
  intro y e
  by_cases p : 0 < y.h x
  · refine .trans _ _ _ c (h.equiv v y ?_)
    intro z m
    by_cases n : z = x
    · rw [n, q.center l]
      norm_num [stop, p]
    rw [(k.trans d) ⟨m, n⟩]
    exact e z ⟨m, n⟩
  · refine h.equiv u y ?_
    intro z m
    by_cases n : z = x
    · rw [n, r.center l]
      norm_num [stop, p]
    rw [d ⟨m, n⟩]
    exact e z ⟨m, n⟩

end ProtectedSurface
end Sweep
end Diagram

end

end OAI.Geometry.ExoticSphere
