module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Mix.Rime
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Solo.SingleProof
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Mix

open scoped Names

open_stabilization_methods

/-!
# Pair interactions: geometry and assembly

Cd–Cf, Hj and Xp. Select **closed** allowed footprint S for a pair:
circulate the deployment cells clipped at a cap.
Transversality gives non-characteristic interaction phases there.
Find common aperture of single packets *after* windows, so
the cells will definitely catch the pair interaction. Pick compact
sets on which to request good single demodulation; for genericity
we needn't even leave the requested window.

Supply synthetic knob families of the single waves and of the
background. On S, even through echoes, the joint demodulated estimates
are the ones required by the interaction solver in Kiln.

Request waves from Single, use Kiln via Rime, and assemble BeamAPI.

* `Path.play` both signed solutions.
* `Duo`, `pbh`: PBH beat.
* `Chorus`, `generic`: mixed waveform through variations.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Generic SmoothBranching.Generic.Waves

open Set Filter SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg Branching.WJ SmoothBranching.WJ EAlg.Reduced Test SmoothBranching.CVec Branching.Generic.Waves.Focus SmoothBranching.Generic.Waves.Focus
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed WaveFast

sb_fix_matrix

local notation "X" => V 4
local notation "H" => Ten ℂ

open Branching.Stab SmoothBranching.Stab SmoothBranching.Stab.Laser Branching.Stab.Laser SmoothBranching.Stab.Laser.Ray Branching.Stab.Laser.Ray Branching.Wedge SmoothBranching.Wedge Cal SmoothBranching.Bichar

open Matrix in
lemma angled {g : Mat 4 4} (hg : Lorentz g) {x y} (hx : Wav g x) (hy : Wav g y)
    (h : dir (sp x) ≠ dir (sp y)) : bil g⁻¹ x y ≠ 0 := by
  intro e
  have ne : x ≠ 0 := fun t => by simpa [t] using hx.neg
  obtain ⟨d, rfl⟩ := hg.inv.collinear hx.null.le ne hy.null.le e
  have t := hy.neg
  rw [mulVec_smul, Pi.smul_apply, smul_eq_mul] at t
  have pos : 0 < d := lt_of_not_ge fun u => (mul_nonneg_of_nonpos_of_nonpos u hx.neg.le).not_gt t
  rw [sp_smul, dir_smul pos] at h
  exact h rfl

lemma tilted {g : Mat 4 4} (hg : Lorentz g) {x y} (hx : Wav g x) (hy : Wav g y)
    (h : dir (sp x) ≠ dir (sp y)) {d a b : ℝ} (hd : d ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    symb (d • g⁻¹) (a • x + b • y) ≠ 0 := by
  rw [symb_bil, smul_bil, bil_add_self hg.inv.isSymm, bil_smul_smul, hx.null, bil_smul_smul,
    hy.null, mul_zero, mul_zero, zero_add, add_zero, bil_smul_left, bil_smul_right]
  exact mul_ne_zero hd (mul_ne_zero two_ne_zero
    (mul_ne_zero ha (mul_ne_zero hb (angled hg hx hy h))))

/-! ## Participants -/

structure Course (e : Env) where
  s : Show e.θ
  M : Mold
  laser : Bool
  a : ℝ

section
variable {e : Env} {c : Course e}

structure Baton (c : Course e) where
  l : Pose
  d : Deployment
  U : Set X

abbrev Course.τ (c : Course e) := c.s.toTake
abbrev Course.t (c : Course e) : X := tx c.s.P 0
abbrev Baton.r (i : Baton c) : Solo.Rig e :=
  ⟨c.s, c.M, i.l, i.d, c.laser⟩

abbrev Baton.F (i : Baton c) := i.r.f
abbrev Baton.φ (i : Baton c) := i.r.φ

variable {i j : Baton c} {x : X}

lemma Baton.step (i : Baton c) (k : ℤ) : i.F.step k = k • c.t := by
  have h := tx_smul c.s.P (0 : V 3) (k : ℝ)
  rw [smul_zero, Int.cast_smul_eq_zsmul] at h
  exact h

lemma Baton.phase (i : Baton c) : Function.Periodic i.φ c.t := by
  intro x
  rw [← one_smul ℤ c.t, ← i.step]
  exact congrArg i.l.f (Fleet.phase_add ..)

lemma Baton.k (i : Baton c) (n : ℤ) : Function.Periodic i.F.k (n • c.t) := by
  rw [← i.step]
  intro x
  have h : (fun x => i.F.phase (x + i.F.step n)) = i.F.phase := funext fun x => i.F.phase_add x n
  funext a
  unfold Fleet.k grad pd
  rw [← fderiv_comp_add_right, h]

structure Primed (i : Baton c) : Prop extends i.r.Solid where
  valid : e.θ.Valid
  cloud : Packet.Cloud c.s c.M i.l i.d i.U 1
  pitch {l} : i.F.size l ≤ 2 → deriv i.l.f l.1 ≠ 0

lemma primed [SiteCore] [SiteData] [Stage] [StoryAPI] [HeaderFace] [Frame.ReadingAPI]
    [Cusp.Engine] [Gear.Climate] [Tracks] [RegularityAPI]
    (g : i.r.SetUp) (q : Packet.Cloud c.s c.M i.l i.d i.U 1) : Primed i :=
  let s := StoryAPI.story (StoryAPI.rendered.mp g.rendered).1
  ⟨g.solid s.coord_zero_iff, g.vocal.valid, q, g.pitch⟩

structure OnPath (i : Baton c) (x : X) : Prop where
  zone : x ∈ i.r.zone
  lane : x ∈ i.F.lanes
  size : i.F.size (i.F.label x) ≤ 2

namespace Primed

variable (p : Primed i)
include p

lemma here (h : OnPath i x) : x ∈ i.r.D := p.toSolid.lanes h.zone h.lane

lemma ne (h : OnPath i x) : x ≠ c.τ.tip.tip (x 0) :=
  mt (p.toSolid.tip x).mpr (p.toSolid.not_red (p.here h))

lemma cd (h : OnPath i x) : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ i.φ y := by
  have k := p.toSolid.core
  filter_upwards [k.openD.mem_nhds (p.here h), k.toGeometry.lanes_open.mem_nhds h.lane]
    with y d l using p.setup.valid.pose.cd.contDiffAt.comp y (k.smooth.phase l (.inl d))

lemma wav (h : OnPath i x) : Wav (i.F.g x) (i.F.k x) := p.toSolid.core.wav h.lane

lemma grad (h : OnPath i x) :
    ∃ a : ℝ, a ≠ 0 ∧ SmoothBranching.grad i.φ x = a • i.F.k x := by
  refine ⟨deriv i.l.f (i.F.phase x), p.pitch h.size, ?_⟩
  have g := p.setup.valid.pose.cd.contDiffAt (x := i.F.phase x)
  have k := p.toSolid.core.smooth.phase h.lane (.inl (p.here h))
  have d := (g.differentiableAt (by decide)).hasDerivAt.comp_hasFDerivAt x
    (k.differentiableAt (by decide)).hasFDerivAt
  funext b
  unfold SmoothBranching.grad pd
  exact congrArg (· (Pi.single b 1)) d.fderiv

lemma cross (q : Primed j) (h : OnPath i x) (k : OnPath j x)
    (ne : dir (sp (i.F.k x)) ≠ dir (sp (j.F.k x))) :
    let A := psym (readU (state c.τ x))
    symb A (SmoothBranching.grad i.φ x + SmoothBranching.grad j.φ x) ≠ 0 ∧
    symb A (SmoothBranching.grad i.φ x + -SmoothBranching.grad j.φ x) ≠ 0 := by
  obtain ⟨d, hd, e⟩ := p.crossing.principal x (p.here h)
  have a : psym (readU (state c.τ x)) = d • (i.F.g x)⁻¹ := by
    refine Eq.trans ?_ e
    change _ = (Test.l c.τ x).a
    rw [Test.l_eq]; rfl
  have l := (p.toSolid.core.reg (p.toSolid.zone_field h.zone)).sliced_near.self_of_nhds.toLorentz
  obtain ⟨_, u, f⟩ := p.grad h
  obtain ⟨_, v, g⟩ := q.grad k
  rw [a, f, g, ← neg_smul]
  exact ⟨tilted l (p.wav h) (q.wav k) ne hd u v,
    tilted l (p.wav h) (q.wav k) ne hd u (neg_ne_zero.mpr v)⟩

lemma event {b} (hb : 0 < b) : i.l.e ∈ i.F.tree b :=
  let ⟨_, h⟩ := p.setup.valid.at_event
  i.F.skin_tree _ (.inl (h.wing (lt_of_eq_of_lt (Fleet.size_zero _) hb)))

lemma cap : i.U ⊆ c.M.cap 1 :=
  fun _ hx => lt_trans (p.cloud.inside (subset_closure hx)) (by norm_num : (-1:ℝ)<1)

lemma move (y : Hy X) (h : Ev (y ∈ c.M.cap 1)) : ∃ k : Hy ℤ, Here c.M (y + k • c.t) := by
  obtain ⟨k, s⟩ := p.toSolid.period_shift y
  refine ⟨-k, h.mono fun g => lt_of_eq_of_lt (p.built.periodic.zsmul _ y) g, ?_⟩
  simpa only [← i.step, Fleet.step_neg, ← sub_eq_add_neg]

lemma bright : IsOpen {x | Bright c.τ c.M x} := by
  have e : {x | Bright c.τ c.M x} = c.M.cap 1 ∩ {x | i.r.τ.view.coord x ≠ 0} :=
    Set.ext fun x => and_congr_right fun _ => not_congr (p.toSolid.tip x).symm
  rw [e]
  exact (isOpen_lt p.built.smooth.continuous continuous_const).inter
    (isOpen_ne_fun p.toSolid.coord continuous_const)

end Primed

/-! ## Pair footprint -/

def circle (c : Course e) (L : Set X) := {x | ∃ y ∈ L, ∃ n : ℤ, y + n • c.t = x}

lemma circle_mono (c : Course e) : Monotone (circle c) := by
  rintro _ _ h _ ⟨y, a, n, rfl⟩
  exact ⟨y, h a, n, rfl⟩

lemma circle_add (c : Course e) (L) : x + c.t ∈ circle c L ↔ x ∈ circle c L := by
  constructor
  · rintro ⟨y, a, n, h⟩
    exact ⟨y, a, n-1, by rw [sub_smul, one_smul, ←add_sub_assoc, h, add_sub_cancel_right]⟩
  · rintro ⟨y, a, n, rfl⟩
    exact ⟨y, a, n+1, by rw [add_smul, one_smul, add_assoc]⟩

open scoped Pointwise in
lemma circle_closed (c : Course e) {L} (h : IsCompact L) : IsClosed (circle c L) := by
  have e : circle c L = L + (AddSubgroup.zmultiples c.t : Set X) := by
    ext x
    constructor
    · rintro ⟨y, a, n, rfl⟩
      exact ⟨y, a, _, AddSubgroup.mem_zmultiples_iff.mpr ⟨_, rfl⟩, rfl⟩
    · rintro ⟨y, a, _, h, rfl⟩
      obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp h
      exact ⟨y, a, n, rfl⟩
  rw [e]
  exact AddSubgroup.isClosed_of_discreteTopology.add_left_of_isCompact h

def hall (i j : Baton c) (S : Set X) : Hall e.θ := ⟨c.s, c.M, S, i.φ, j.φ⟩

abbrev overlap (i j : Baton c) (b) := i.F.tree b ∩ j.F.tree b
abbrev single (i j : Baton c) := Pose.SingleHit (cap c.laser) c.s.site.shell i.l j.l

structure Path (i j : Baton c) (b : ℝ) (S : Set X) : Prop where
  first : Primed i
  second : Primed j
  thin : 0 < b
  closed : IsClosed S
  step (x : X) : x+c.t ∈ S ↔ x ∈ S
  cover : c.M.cap 1 ∩ overlap i j b ⊆ S
  support : S ⊆ overlap i j c.a
  left {x : X} : x ∈ S → OnPath i x
  right {x : X} : x ∈ S → OnPath j x
  angle {x : X} : x ∈ S → dir (sp (i.F.k x)) ≠ dir (sp (j.F.k x))
  single : single i j → S ⊆ circle c i.U
  apart : i.l.Apart c.s.site.shell j.l → S = ∅

variable {b : ℝ} {S : Set X}

namespace Path

variable (p : Path i j b S)
include p

lemma stage : StageSet (hall i j S) where
  valid := p.first.valid
  built := p.first.built
  tip x h := (p.first.toSolid.tip x).mp ((p.first.red x).mpr h)
  openD := p.first.bright
  move := p.first.move
  closed := p.closed
  sub := fun _ h => ⟨h.1, p.first.ne (p.left h.2)⟩
  left h := p.first.cd (p.left h.2)
  right h := p.second.cd (p.right h.2)

lemma meet (e : i.l.e = j.l.e) : i.l.e ∈ (hall i j S).U :=
  let h := p.first.cap p.first.cloud.event
  ⟨h, p.cover ⟨h, p.first.event p.thin, e.symm ▸ p.second.event p.thin⟩⟩

lemma exit (h : Mix.single i j) (hx : x ∈ Packet.stripe c.M) : x ∉ S := by
  intro e
  obtain ⟨y, m, n, rfl⟩ := p.single h e
  exact (lt_of_eq_of_lt (p.first.built.periodic.zsmul n y)
    (p.first.cloud.inside (subset_closure m))).not_gt hx.1

end Path

/-! ## Cells and compact requests -/

structure Request (i : Baton c) (A : Set X) : Prop where
  compact : IsCompact A
  inside : A ⊆ c.M.cap 1.65
  seen : ∃ η, 0 < η ∧ ∀ x ∈ A, Deployment.Seen i.F 1 η x

lemma seen_mono {w w' η η'} (g : Deployment.Seen i.F w η x) (v : w ≤ w') (u : η' ≤ η) :
    Deployment.Seen i.F w' η' x :=
  let ⟨_, a, b, c, d⟩ := g
  ⟨_, a, b.trans_le v, u.trans c, u.trans d⟩

lemma Request.empty (i : Baton c) : Request i ∅ :=
  ⟨isCompact_empty, empty_subset _, 1, one_pos, by simp⟩

lemma Request.union {A B} (a : Request i A) (b : Request i B) : Request i (A ∪ B) :=
  let ⟨_, u, f⟩ := a.seen
  let ⟨_, v, g⟩ := b.seen
  ⟨a.compact.union b.compact, union_subset a.inside b.inside,
    _, lt_min u v, fun x h => h.elim (fun k => seen_mono (f x k) le_rfl (min_le_left ..))
      (fun k => seen_mono (g x k) le_rfl (min_le_right ..))⟩

lemma seen_step (p : Primed i) {η} (h : Deployment.Seen i.F (min c.a 1) η x)
    (z : x ∈ c.M.cap 1.65) (n : ℤ) :
    x+n • c.t ∈ i.F.tree c.a ∧ OnPath i (x+n • c.t) := by
  rw [← i.step]
  obtain ⟨_, a, w, -⟩ := h
  have g := a.add n
  refine ⟨g.tree (lt_of_lt_of_le w (min_le_left ..)), ?_, g.lanes, ?_⟩
  · exact lt_of_eq_of_lt (p.toSolid.step n x) (lt_trans z (by norm_num : (1.65:ℝ) < 1.9))
  · rw [Fleet.label_add]
    exact w.le.trans (min_le_of_right_le (by norm_num))

structure Reserve (i j : Baton c) (b : ℝ) (A B : Set X) : Prop where
  left : Request i A
  right : Request j B
  path : ∃ S, Path i j b S ∧ S ⊆ circle c A ∧ S ⊆ circle c B

lemma compact_union {F : ℤ → Set X} {s : Set ℤ} (h : s.Finite) (k : ∀ n, IsCompact (F n))
    (m : ∀ n, (F n).Nonempty → n ∈ s) : IsCompact (⋃ n, F n) := by
  have e : ⋃ n, F n = ⋃ n ∈ s, F n :=
    Subset.antisymm
      (iUnion_subset fun n x p => mem_iUnion₂.mpr ⟨n, m n ⟨x, p⟩, p⟩)
      (iUnion₂_subset fun n _ => subset_iUnion _ n)
  rw [e]
  exact h.isCompact_biUnion fun n _ => k n

lemma reserve [Stage] [DeployAPI] (g : Rendered e c.laser c.s) (ha : 0 < c.a)
    (p : Primed i) (q : Primed j) (h : Pose.Pair c.s.site.shell i.l j.l) :
    ∀ᶠ b in 𝓝[>] (0 : ℝ), ∃ A B, Reserve i j b A B := by
  obtain ⟨K₀, r⟩ := DeployAPI.pair g p.setup.valid q.setup.valid h (lt_min ha one_pos)
    (p.cloud.isOpen.mem_nhds p.cloud.event)
  obtain ⟨η, hη, v⟩ := r.view
  let L := fun n => K₀ n ∩ {x | c.M.f x ≤ 1}
  let A := ⋃ n, L n
  let B := ⋃ n, (· + i.F.step n) '' L n
  have cp n : IsCompact (L n) := (r.compact n).inter_right
    (isClosed_le p.built.smooth.continuous continuous_const)
  have a : IsCompact A := compact_union r.finite cp (fun _ ⟨x, t⟩ => ⟨x, t.1⟩)
  have z n {x} (m : x ∈ L n) : x ∈ c.M.cap 1.65 := lt_of_le_of_lt (show _ ≤ _ from m.2) (by norm_num : (1:ℝ)<1.65)
  have y n {x} (m : x ∈ L n) : x+i.F.step n ∈ c.M.cap 1.65 :=
    lt_of_eq_of_lt (p.toSolid.step n x) (z n m)
  have l : Request i A := by
    refine ⟨a, iUnion_subset (fun n _ => z n), η, hη, ?_⟩
    intro x hx
    obtain ⟨n, m⟩ := mem_iUnion.mp hx
    exact seen_mono (i := i) (v n x m.1).1 (min_le_right ..) le_rfl

  have l' : Request j B := by
    refine ⟨compact_union r.finite (fun n => (cp n).image (by fun_prop)) ?_, ?_, η, hη, ?_⟩
    · exact fun _ ⟨_, x, m, _⟩ => ⟨x, m.1⟩
    · exact iUnion_subset fun n => image_subset_iff.mpr (fun _ => y n)
    · intro x hx
      obtain ⟨n, t, m, rfl⟩ := mem_iUnion.mp hx
      exact seen_mono (i := j) (v n t m.1).2 (min_le_right ..) le_rfl

  have each x (hx : x ∈ circle c A) : (x ∈ overlap i j c.a ∧ x ∈ circle c B) ∧
      OnPath i x ∧ OnPath j x ∧ dir (sp (i.F.k x)) ≠ dir (sp (j.F.k x)) := by
    obtain ⟨u, w, m, rfl⟩ := hx
    obtain ⟨n, k⟩ := mem_iUnion.mp w
    have e : (u+i.F.step n)+(m-n) • c.t = u+m • c.t := by
      rw [sub_smul, i.step]; abel
    obtain ⟨s, t⟩ := seen_step p (v n u k.1).1 (z n k) m
    obtain ⟨s', t'⟩ := seen_step q (v n u k.1).2 (y n k) (m-n)
    rw [e] at s' t'
    refine ⟨⟨⟨s, s'⟩, _, mem_iUnion.mpr ⟨n, u, k, rfl⟩, _, e⟩, t, t', ?_⟩
    rw [i.k m, ← e, j.k (m-n)]
    exact r.transverse k.1

  filter_upwards [r.covers, self_mem_nhdsWithin] with b cv hb

  refine ⟨A, B, l, l', circle c A, ?_, subset_rfl, fun x k => (each x k).1.2⟩
  refine ⟨p, q, hb, circle_closed c a, fun _ => circle_add c A, ?_, fun x k => (each x k).1.1,
    fun k => (each _ k).2.1, fun k => (each _ k).2.2.1, fun k => (each _ k).2.2.2, ?_, ?_⟩
  · rintro x ⟨(m : c.M.f x < 1), ⟨u, s⟩, v, t⟩
    have k : c.M.f (x-i.F.step u) ≤ 1 :=
      le_of_eq_of_le ((p.toSolid.step u).sub_eq x) m.le
    refine ⟨_, mem_iUnion.mpr ⟨u-v, interior_subset (cv (u-v) _ ?_ s ?_), k⟩, u,
      by rw [← i.step, sub_add_cancel]⟩
    · exact (p.built.inside _ (k.trans (by norm_num))).le.trans
        (by norm_num : (0.133:ℝ) ≤ 0.1335)
    · rw [Fleet.step_sub, ←add_sub_assoc, sub_add_cancel]
      exact t
  · exact fun g => circle_mono c (iUnion_subset fun n x m => (r.single g n x m.1).2)
  · intro g
    apply eq_empty_of_forall_notMem
    rintro _ ⟨_, u, _, rfl⟩
    obtain ⟨n, m, -⟩ := mem_iUnion.mp u
    rw [r.apart g] at m
    exact m

variable {ι : Type} [Finite ι]

lemma Request.all {A : ι → Set X} (h : ∀ z, Request i (A z)) :
    Request i (⋃ z, A z) := by
  suffices ∀ s : Set ι, Request i (⋃ z ∈ s, A z) by simpa using this univ
  intro s
  induction s, s.toFinite using Set.Finite.induction_on with
  | empty => simpa using Request.empty i
  | @insert z s _ _ ih => rw [biUnion_insert]; exact (h z).union ih

structure Parade (I : ι → Baton c) (b : ℝ) (A : ι → Set X) : Prop where
  thin : b ∈ Ioc 0 c.a
  request (z) : Request (I z) (A z)
  pair (z w) : Pose.Pair c.s.site.shell (I z).l (I w).l →
    ∃ S, Path (I z) (I w) b S ∧ S ⊆ circle c (A z) ∧ S ⊆ circle c (A w)

theorem parade [Stage] [DeployAPI] (g : Rendered e c.laser c.s) (ha : 0 < c.a)
    {I : ι → Baton c} (p : ∀ z, Primed (I z)) : ∃ b A, Parade I b A := by
  let P z w := Pose.Pair c.s.site.shell (I z).l (I w).l
  have e : ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ z w, ∃ A B, Request (I z) A ∧ Request (I w) B ∧
      (P z w → Reserve (I z) (I w) b A B) := by
    refine eventually_all.mpr fun z => eventually_all.mpr fun w => ?_
    by_cases h : P z w
    · filter_upwards [reserve g ha (p z) (p w) h] with b ⟨_, _, k⟩ using
        ⟨_, _, k.left, k.right, fun _ => k⟩

    · exact .of_forall fun _ => ⟨_, _, Request.empty _, Request.empty _, fun j => (h j).elim⟩
  obtain ⟨b, r, hb⟩ := (e.and (Ioc_mem_nhdsGT ha)).exists
  choose A B m using r
  refine ⟨b, fun z => ⋃ w, A z w ∪ B w z, hb,
    fun z => Request.all fun w => (m z w).1.union (m w z).2.1, fun z w h => ?_⟩
  obtain ⟨S, t, u, v⟩ := ((m z w).2.2 h).path
  exact ⟨S, t, u.trans (circle_mono c fun _ k => mem_iUnion.mpr ⟨w, .inl k⟩),
    v.trans (circle_mono c fun _ k => mem_iUnion.mpr ⟨z, .inr k⟩)⟩

/-! ## Joint echo and local analysis -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {L : E ≃L[ℝ] E}

def Area (f : Hy (Tune E)) (x : X) :=
  ∀ y : Hy X, Near (𝓝 x) y → AllJetAt .base 1 f (0, y)

lemma Area.move {t} {f : Hy (Tune E)} (h : Ev (Rings t L f)) (k : Area f x) : Area f (x+t) := by
  intro y n
  have g := k (y-t) (by simpa using n.sub (.const t))
  let F : E × X → E × X := fun p => (L p.1, p.2-t)
  have e : AllJetAt .base 1 f (F (0, y)) := by simpa [F]
  refine (e.comp_centered (f := F) ?_).congr ?_
  · refine (((center (0, y)).fst.map L.toContinuousLinearMap).prodMk (center (0, y)).snd).congr ?_
    exact .of_forall (.of_forall fun p => by simp [F])
  filter_upwards [h] with _ j
  exact .of_forall (fun ⟨s, z⟩ => by simpa [F] using j s (z-t))

lemma Area.period {t} {f : Hy (Tune E)} (h : Ev (Rings t L f)) :
    Function.Periodic (Area f) t := by
  have g : Ev (Rings (-t) L.symm f) := by
    filter_upwards [h] with _ k s y
    simpa using (k (L.symm s) (y + -t)).symm
  exact fun y => propext ⟨fun q => by simpa using q.move g, Area.move h⟩

abbrev Rail (E : Type) := E × X → State

abbrev Course.zone (c : Course e) := c.M.D c.s.view 2 2

structure Tempo (c : Course e) (L : E ≃L[ℝ] E) (z : Hy (Rail E)) : Prop where
  base : Ev (∀ x, z (0, x) = Test.state c.τ x)
  echo : Ev (Rings c.t L z)
  area {x : X} : x ∈ c.zone → ∀ y : Hy X, Near (𝓝 x) y → AllJetAt .base 1 z (0, y)

structure Strut (i : Baton c) (b : ℝ) (A : Set X) (L : E ≃L[ℝ] E) (f : Hy (Tune E)) : Prop where
  support : Ev (∀ x ∈ c.M.cap 1, sp x ≠ (c.s.site.shell.red (x 0)).1 →
    x ∉ i.F.tree b → quiet f x)
  echo : Ev (Rings c.t L f)
  area {x : X} : x ∈ A → Area (demod (i.φ ∘ Prod.snd) f) x

variable {A B : Set X} {z : Hy (Rail E)} {f g : Hy (Tune E)}

lemma Strut.circle (h : Strut i b A L f) (hx : x ∈ circle c A) :
    Area (demod (i.φ ∘ Prod.snd) f) x := by
  obtain ⟨x, k, n, rfl⟩ := hx
  rw [(Area.period (L := L) ?_).zsmul n]
  · exact h.area k
  filter_upwards [h.echo] with _ t s y
  simp only [demod, Function.comp_apply, i.phase y, t s y]

abbrev roll (z : Rail E) (f g : Tune E) : Roll E := ⟨z, f, g⟩

namespace Path

variable (p : Path i j b S)
include p

lemma zone (hx : x ∈ S) : x ∈ c.zone := p.first.inner (p.first.here (p.left hx))

lemma locate {y : Hy X} (h : On (hall i j S).U y) : ∃ x ∈ S, Near (𝓝 x) y := by
  obtain ⟨x, n⟩ := p.first.toSolid.std y (h.1.mono fun k =>
    (show c.M.f y < 1 from k.1).le.trans (by norm_num)) h.2
  exact ⟨x, n.closed p.closed (h.1.mono fun k => k.2), n⟩

omit p in
lemma phase_cont {φ : E × X → ℝ} {q} (h : ContDiffAt ℝ ∞ φ q) :
    ContinuousAt (phaseJ φ) q :=
  (ev_const.mp (phaseJ_all (AllJetAt.of_near (b := .base) h (.const q)) 0).cd).continuousAt

variable (t : Tempo c L z) (a : Strut i b A L f) (d : Strut j b B L g)
include t a d

lemma staged : Staged (hall i j S) (roll z f g) := by
  refine ⟨p.stage, t.base, ?_⟩
  filter_upwards [a.support, d.support] with _ u v y h k
  have n : sp y ≠ _ := mt (p.stage.tip y) h.2
  by_cases e : y ∈ i.F.tree b
  · exact .inr (v y h.1 n (fun r => k (p.cover ⟨h.1, e, r⟩)))
  · exact .inl (u y h.1 n e)

theorem play [ReducedAPI] (l : S ⊆ circle c A) (r : S ⊆ circle c B) :
    ∃ m n, Pairing (hall i j S) (roll z f g) L m n := by
  refine pair (p.staged t a d) ?_ p.step (fun y h => ?_)
  · filter_upwards [t.echo, a.echo, d.echo] with _ w u v using
      ⟨w, fun _ => i.phase, fun _ => j.phase, u, v⟩
  obtain ⟨x, hx, n⟩ := p.locate h
  have zone := p.zone hx
  have hz := p.first.background.smooth zone
  have nz : Near (𝓝 (Test.state c.τ x)) (z (0, y)) :=
    (n.map hz.continuousAt).congr (t.base.mono fun k => (k y).symm)

  have good := p.first.background.good_state (((c.M.mem_D ..).mp zone).1)
  have joint := t.area zone y n
  have u := a.circle (l hx) y n
  have v := d.circle (r hx) y n
  have ix := p.left hx
  have jx := p.right hx
  have cross := p.first.cross p.second ix jx (p.angle hx)
  have ci := (p.first.cd ix).self_of_nhds.comp ((0:E), x) contDiffAt_snd
  have cj := (p.second.cd jx).self_of_nhds.comp ((0:E), x) contDiffAt_snd
  have nx := (Near.const (0:E)).prodMk n
  have ni := nx.map (phase_cont ci)
  have nj := nx.map (phase_cont cj)
  have hi := AllJetAt.of_near (b := .base) ci nx
  have hj := AllJetAt.of_near (b := .base) cj nx
  refine ⟨⟨⟨hi, hj, joint, _, nz.prodMk (ni.prodMk nj), good, cross.1⟩, u, v⟩,
    ⟨hi, hj.neg, joint, _, nz.prodMk (ni.prodMk (nj.neg.congr ?_)), good, cross.2⟩, u, ?_⟩
  · exact .of_forall (phaseJ_neg _ _).symm
  · exact (v.map mirror).congr (.of_forall (demod_mirror _ _).eventuallyEq)

end Path

/-! ## Returning full widths -/

open Packet

section
variable {θ : Turf} {s : Show θ} {M : Mold} {l : Pose} {d : Deployment}
variable {a b' : ℝ} {u : Hy Single} {U : Set X}

lemma stamp_mono {T T' time} {v : Hy Field} (h : StampOn s M T time v) (sub : T ⊆ T') :
    StampOn s M T' time v :=
  ⟨h.jet, h.red, h.support.mono fun k x m n r => k x m n (mt (fun t => sub t) r)⟩

lemma good_mono (h : Packet.Good s M l d b' u) (le : b' ≤ a) :
    Packet.Good s M l d a u :=
  ⟨h.size, h.page, stamp_mono h.stamp (Fleet.tree_mono _ le)⟩

lemma lock_mono {t col u k} (h : PBH.Lock s M b' l d t col U u k) (le : b' ≤ a) :
    PBH.Lock s M a l d t col U u k :=
  ⟨fun w => good_mono (h.good w) le, h.regular, h.limit, h.hit⟩

lemma exit_mono {v} (h : Exit s M l d b' v) (le : b' ≤ a) :
    Exit s M l d a v :=
  let ⟨_, p, q, r⟩ := h
  ⟨_, p, q, r.mono fun k x m => ⟨fun n => (k x m).1 (le.trans_lt n), (k x m).2⟩⟩

lemma manifests_mono [Tracks] {C fr u} (h : Manifests s M C b' l d U fr u) (le : b' ≤ a) :
    Manifests s M C a l d U fr u where
  good w := good_mono (h.good w) le
  exit w := exit_mono (h.exit w) le
  backs w := ⟨fun k v => stamp_mono ((h.backs w).mode k v) (Fleet.tree_mono _ le),
    (h.backs w).agrees⟩
  tag := h.tag
  active := h.active
  phase := h.phase
  muted x m r := h.muted x m (fun t => r (Fleet.tree_mono _ le t))
  flash := h.flash

end

/-! ## PBH family -/

namespace Duo

def plain (c : Course e) : Rail ℝ := Test.state c.τ ∘ Prod.snd
abbrev idCLE := ContinuousLinearEquiv.refl ℝ ℝ
abbrev tune (f : Solo.Wave) : Tune ℝ := f ∘ Prod.snd

lemma tempo (h : Test.Background c.s c.M) : Tempo c idCLE (plain c) where
  base := .of_forall (fun _ => rfl)
  echo := .of_forall (fun _ => h.echo)
  area hx _ n := extend (AllJetAt.of_near (h.smooth hx) n)

variable [Cusp.Engine]

abbrev Star (i : Baton c) (b : ℝ) (A : Set X) (t : Target) (col : Bool) :=
  Solo.PBHReady c.s c.M b i.l i.d t col i.U A

variable {t t' : Target} {col col' : Bool} {u v : Bool → Hy Single} {k k' : Ten ℝ}
  {w w' : Hy Solo.Wave}

lemma Star.strut (h : Star i b A t col u k w) : Strut i b A idCLE (tune w) where
  support := h.base.support.mono fun s x m n r => (s x m n r).mono fun _ e _ => e
  echo := h.base.echo.mono fun r _ => r
  area hx y n :=
    let ⟨_, m, e⟩ := h.base.demod _ (.inr hx)
    extend (e y (n m))

lemma Star.reading {l r : Baton c} (h : Star i b A t col u k w) (a) :
    Reading (hall l r S) (tune w) (color col a) (1, 0) (u a).2 where
  cost := by ugrow []
  energy := (h.clear a).energy
  val := by
    filter_upwards [h.re, h.im] with _ re im
    rw [ink, pluck_base]
    cases a
    · exact re.trans (funext fun _ => (color_re _ _).symm)
    · refine im.trans (funext fun x => ?_)
      rw [Function.comp_apply, color_im]
      split <;> rfl

variable [Gear.Climate] [Tracks] [Cut] [CertifyAPI] [FadesAPI]
variable (voc : Vocal c.s c.s.toTake c.M)
include voc

lemma join (l : Star i b A t col u k w) (r : Star j b B t' col' v k' w')
    {m n : Hy (Tune ℝ)} (p : Pairing (hall i j S) (roll (plain c) (tune w) (tune w')) idCLE m n) (a d) :
    Joined c.s c.M (u a) (v d) (record (color col a) (color col' d) m n) :=
  CertifyAPI.pair voc (l.clear a) (r.clear d) (p.blend (l.reading a) (r.reading d))

lemma apart (l : Star i b A t col u k w) (r : Star j b B t' col' v k' w')
    (p : Path i j b S) (h : Pose.Apart c.s.site.shell i.l j.l) (a d) :
    Joined c.s c.M (u a) (v d) 0 := by
  have s := p.staged (tempo p.first.background) l.strut r.strut
  simpa only [record_zero] using join voc l r (s.empty (p.apart h) idCLE) a d

lemma contact [ReducedAPI] (l : Star i b A t false u k w) (r : Star j b B t' true v k' w')
    (p : Path i j b S) (a : S ⊆ circle c A) (d : S ⊆ circle c B) (eq : i.l.e = j.l.e) :
    ∃ f, PBH.Contact c.s c.M c.a i.l j.l i.d j.d i.l.e i.U j.U u v k k' f := by
  obtain ⟨m, n, h⟩ := p.play (tempo p.first.background) l.strut r.strut a d
  have jn := join voc l r h
  refine ⟨beats m n, jn, fun a b => h.stamp (color false a) (color true b) p.support,
    fun _ e => h.regular p.first.cap p.first.cloud.compact _ (e.mono fun y => y.1), ?_⟩
  have hx := p.meet eq
  have lead := h.leading hx l.reading r.reading l.lock.limit
    (show Stack.leading _ i.l.e k' from eq.symm ▸ r.lock.limit)
  have g : readU (Test.state c.τ i.l.e) = encode (c.s.site.shell.i i.l.e) := by
    rw [Test.state_eq]
    change i.r.u i.l.e = encode (c.s.site.i i.l.e)
    rw [Solo.Rig.u_encode, voc.west ((p.first.built.inside _
      ((show c.M.f _ < 1 from hx.1).le.trans (by norm_num))).le)]
    exact p.first.background.good ((show c.M.f _ < 1 from hx.1).trans (by norm_num))
  change Stack.leading _ _ (cross (readU (Test.state c.τ i.l.e)) (SmoothBranching.grad i.r.φ i.r.pose.e)
    (-(SmoothBranching.grad j.r.φ i.l.e)) _ _) at lead
  have z : SmoothBranching.grad j.r.φ i.l.e = j.l.q c.s.site.shell i.l.e := eq.symm ▸ p.second.toSolid.grad_event
  rw [g, p.first.toSolid.grad_event, z] at lead
  exact lead

omit [Finite ι] in
lemma family [ReducedAPI] {I : ι → Baton c} {R : ι → Set X} (p : Parade I b R)
    {T : ι → Target} {C : ι → Bool} {g : ι → Bool → Hy Single} {k : ι → Ten ℝ}
    {W : ι → Hy Solo.Wave}
    (h : ∀ z, Star (I z) b (R z) (T z) (C z) (g z) (k z) (W z)) :
    PBH.Family c.s c.M c.a (fun z => (I z).l) (fun z => (I z).d) T C (fun z => (I z).U) g k where
  packet z := lock_mono (h z).lock p.thin.2
  pair {z w} l r y e := by
    obtain ⟨_, q, a, d⟩ := p.pair z w y
    exact contact voc (l ▸ h z) (r ▸ h w) q a d e
  apart {z w} y t :=
    let ⟨_, q, _⟩ := p.pair z w y
    apart voc (h z) (h w) q t

end Duo

variable [SiteCore] [SiteData] [Stage] [StoryAPI] [HeaderFace] [Frame.ReadingAPI]
  [Cusp.Engine] [Gear.Climate] [Tracks] [RegularityAPI] [DeployAPI] [SingleAPI]
  [ReducedAPI] [Cut] [CertifyAPI] [FadesAPI]

theorem pbh {s : Show e.θ} {M : Mold} {l : ι → Pose} {d : ι → Deployment}
    {t : ι → Target} (col : ι → Bool) (g : Rendered e false s) (v : Vocal s s.toTake M)
    (p : ∀ z, Setup e false s M (l z) (d z)) (q : ∀ z, (t z).Valid s.site.shell (l z))
    {U : ι → Set X} (r : ∀ z, Cloud s M (l z) (d z) (U z) 1) {a : ℝ} (ha : 0 < a) :
    ∃ u k, PBH.Family s M a l d t col U u k := by
  let c : Course e := ⟨s, M, false, a⟩
  let I : ι → Baton c := fun z => ⟨l z, d z, U z⟩
  obtain ⟨b, R, h⟩ := parade (I := I) g ha fun z => primed ⟨g, v, p z⟩ (r z)
  have one z : ∃ u k w, Duo.Star (I z) b (R z) (t z) (col z) u k w :=
    SingleAPI.pbh _ g v (p z) (q z) h.thin.1 (r z)
      (h.request z).compact (h.request z).inside (h.request z).seen
  choose u k w hw using one
  exact ⟨u, k, Duo.family v h hw⟩

end

open Packet

/-! ## Synthetic family with a knob for each voice

This affine family has exact twisted echo, all jets after demodulation
with the fixed shaft, true first variations, and an exact aggregate
direction for comparison with the varying phase of each single wave.
-/

namespace Chorus

variable (C : Choir)
abbrev Knob := Fin C.n → ℂ
abbrev cost : Hy ℝ := K ^ (C.r+1)

lemma cost_ne [UIdx] : cost C ≠ 0 := pow_ne_zero _ K_pos.ne'

def tap (k : Fin C.n) : Hy (Cx (Knob C)) :=
  cost C • LinearMap.single ℝ (fun _ => ℂ) k

def pulse : Hy (Knob C) := K • (1 : Knob C)

lemma tap_val [UIdx] (k w) : tap C k w = cost C • Pi.single k w := rfl

lemma tap_sum [UIdx] : ∑ k, tap C k 1 = K ^ C.r • pulse C := by
  simp only [tap_val, ← Finset.smul_sum, pulse, cost, pow_succ, mul_smul]
  congr 2
  funext k
  simp [Finset.sum_apply, Pi.single_apply]

lemma pulse_bound : ‖pulse C‖ ≲[.base] K := by
  simp only [pulse, norm_smul]
  ugrow []

lemma tap_bound (k : Fin C.n) (w : ℂ) :
    ‖((0:ℝ), tap C k w)‖ ≲[poly] 1 := by
  have e : cost C ≲[poly] 1 := (Budget.PowClosed.const _) K_poly
  simp only [tap_val, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _) ]
  simp only [norm_smul]
  ugrow [e]

def Twist (L : Knob C ≃L[ℝ] Knob C) :=
  ∀ u k, L u k = u k * (C.voice k).z

lemma Twist.tap {L} (h : Twist C L) [UIdx] (k w) :
    L (tap C k w) = tap C k (w * (C.voice k).z) := by
  rw [tap_val, tap_val, map_smul]
  congr 1
  funext a
  rw [h]
  by_cases e : a = k <;> simp [e]

lemma twist {θ : Turf} {τ : Take θ} (h : C.OK τ) : ∃ L, Twist C L := by
  have n (k) : (C.voice k).z ≠ 0 :=
    norm_pos_iff.mp (by rw [(h k).rate]; exact Real.exp_pos _)
  let T : Knob C ≃ₗ[ℝ] Knob C := {
    toFun := fun u k => u k * (C.voice k).z
    invFun := fun v k => v k / (C.voice k).z
    left_inv := fun u => funext fun k => mul_div_cancel_right₀ _ (n k)
    right_inv := fun v => funext fun k => div_mul_cancel₀ _ (n k)
    map_add' := fun _ _ => funext fun _ => add_mul ..
    map_smul' := fun r u => funext fun k => smul_mul_assoc r (u k) _
  }
  exact ⟨T.toContinuousLinearEquiv, fun _ _ => rfl⟩

abbrev Parts (F : Type) [AddCommGroup F] [Module ℝ F] := Fin C.n → Cx (X → F)

section synth
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [UIdx] (f : X → F) (d : Parts C F)

def slope (x : X) : Knob C →L[ℝ] F :=
  LinearMap.toContinuousLinearMap {
    toFun u := (cost C)⁻¹ • ∑ k, d k (u k) x
    map_add' := by simp [Finset.sum_add_distrib]
    map_smul' r u := by simp only [Pi.smul_apply, map_smul, RingHom.id_apply, ← Finset.smul_sum]; rw [smul_comm]
  }

def riff (q : Knob C × X) := f q.2 + slope C d q.2 q.1

lemma riff_zero (x) : riff C f d (0, x) = f x := by simp [riff]
lemma knob_eq (x) : knob (riff C f d) x = slope C d x :=
  ((slope C d x).hasFDerivAt.const_add (f x)).fderiv

lemma slope_tap (k w x) : slope C d x (tap C k w) = d k w x := by
  rw [tap_val, map_smul]
  change _ • ((cost C)⁻¹ • ∑ a, d a ((Pi.single k w : Knob C) a) x) = _
  rw [smul_inv_smul₀ (cost_ne C), Finset.sum_eq_single k, Pi.single_eq_same]
  · exact fun a _ e => by simp [e]
  · simp

lemma dt (e x) : HasDerivAt (riff C f d ∘ along e x) (slope C d x e) 0 := by
  simpa only [Function.comp_def, along, riff, map_smul] using hasDerivAt_linearize (f x) (slope C d x e)

lemma slope_pulse (x) : slope C d x (pulse C) = K⁻¹ ^ C.r • ∑ k, d k 1 x := by
  have e : ∑ k, d k 1 x = K ^ C.r • slope C d x (pulse C) := by
    rw [← map_smul, ← tap_sum, map_sum]
    simp only [slope_tap]
  rw [e, inv_pow, inv_smul_smul₀ (pow_ne_zero _ K_pos.ne')]

lemma echo {t} {L} (h : Twist C L) (a : Function.Periodic f t)
    (b : ∀ k x w, d k w (x+t) = d k (w*(C.voice k).z) x) :
    Rings t L (riff C f d) := by
  intro u x
  change f _ + (cost C)⁻¹ • (∑ k, d k (u k) (x+t)) = f x + (cost C)⁻¹ • (∑ k, d k (L u k) x)
  simp only [a x, b, h u]

end synth

lemma split {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d : Cx (X → F)) (w x) :
    d w x = w.re • d (Solo.pole false) x - w.im • d (Solo.pole true) x :=
  congrFun (Solo.pole_span d w) x

lemma area {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Hy (X → F)} {d : Hy (Parts C F)} {y : Hy X} (T : Hy (X → F →ₗ[ℝ] F))
    (p : AllJetAt .base 1 (fun x => T x (f x)) y)
    (a : ∀ k (w : ℂ), AllJetAt .base (cost C) (fun x => T x (d k w x)) y) :
    AllJetAt .base 1 (fun q => T q.2 (riff C f d q)) (0, y) := by
  have h : AllJetAt .base (1 * cost C)
      (fun q : Knob C × X => ∑ k, T q.2 (d k (q.1 k) q.2)) (0, y) := by
    apply AllJetAt.sum
    intro k _
    have i : AllJetAt .base 1 (fun q : Knob C × X => q.1) (0, y) := by
      simpa using (center (b := .base) ((0 : Knob C), y)).fst
    have j := i.map (ContinuousLinearMap.proj k)
    refine (((j.map Complex.reCLM).smul (extend (a k (Solo.pole false)))).sub
      ((j.map Complex.imCLM).smul (extend (a k (Solo.pole true))))).congr ?_
    exact .of_forall (.of_forall fun q => by dsimp only; rw [split (d k), map_sub, map_smul, map_smul]; rfl)

  have hh := h.const_smul (c := (cost C)⁻¹) .rfl
  have e [UIdx] := inv_mul_cancel₀ (cost_ne C)
  simp only [one_mul, e] at hh
  refine ((extend p).add hh).congr (.of_forall (.of_forall fun q => ?_))
  dsimp only
  rw [riff, map_add]
  change _ + T q.2 ((cost C)⁻¹ • ∑ k, d k (q.1 k) q.2) = _
  rw [map_smul, map_sum]; rfl

local notation "U" => Ten ℝ

def moved (u v : X → U) (q : Sample) :=
  encode (decode (u q.2) + q.1 • fderiv ℝ decode (u q.2) (v q.2))

lemma moved_cd {u v : X → U} {x} (hg : Reduced.Good (u x))
    (a : ContDiffAt ℝ ∞ u x) (d : ContDiffAt ℝ ∞ v x) :
    ContDiffAt ℝ ∞ (moved u v) (0, x) := by
  have dec : ContDiffAt ℝ ∞ decode (u x) := decode_cd contDiffAt_id
  have i := a.comp ((0:ℝ), x) contDiffAt_snd
  refine encode_cd ((decode_cd i).add (contDiffAt_fst.smul
    (((dec.fderiv_right (m := ∞) (by decide)).comp (f := u ∘ Prod.snd) ((0:ℝ), x) i).clm_apply
      (d.comp ((0:ℝ), x) contDiffAt_snd)))) ?_
  simp only [zero_smul, add_zero]
  exact (sliced_decode _).mpr hg

lemma match_moved [UIdx] (u v : X → U) (r : ℕ) (y) (hg : Reduced.Good (u y))
    {g : Sample → U} (a : g (0, y) = u y)
    (d : HasDerivAt (fun s => g (s, y)) (K⁻¹ ^ r • v y) 0) :
    Same y g (moved u v ∘ resize r) := by
  rw [resize_eq]
  let k := K⁻¹ ^ r
  have h : HasDerivAt (fun s => moved u v (k*s, y)) (k • v y) 0 := by
    have p : HasDerivAt (fun s => moved u v (s, y)) (v y) (k*0) :=
      (mul_zero k).symm ▸ Solo.Chord.encode_der (u y) (v y) hg
    simpa using! p.scomp 0 ((hasDerivAt_id' (0:ℝ)).const_mul k)

  refine ⟨d.differentiableAt, h.differentiableAt, ?_, d.deriv.trans h.deriv.symm⟩
  simpa [moved, encode_decode hg]

/-! ## State family -/

variable {C} {e : Env} {c : Course e} {L : Knob C ≃L[ℝ] Knob C} [Tracks]

structure Bed (c : Course e) (L : Knob C ≃L[ℝ] Knob C)
    (z : Hy (Rail (Knob C))) : Prop extends Tempo c L z where
  tap (k) (w : ℂ) : Ev (∀ x, HasDerivAt (z ∘ along (tap C k w) x)
    (dstate c.τ ((C.voice k).song c.τ w) x) 0)
  pulse {x : X} : x ∈ c.zone → ∀ y : Hy X, Near (𝓝 x) y →
    AllJetAt .base 1 (z ∘ ray (pulse C)) (0, y)
  lit {x : X} : x ∈ c.zone → Lit x (readU ∘ z ∘ ray (Chorus.pulse C))
    (Waves.background c.s.I (C.metric c.τ) ∘ freeze C.r)

lemma bed (h : Twist C L) (p : Background c.s c.M)
    (d : ∀ k, EchoVariation c.s c.M (C.voice k).z ((C.voice k).song c.τ)) :
    ∃ z, Bed c L z := by
  let f := Test.state c.τ
  let tags : Parts C Test.State := fun k => (d k).linear.mk' _
  let df := fun x => ∑ k, tags k 1 x
  let u := readU ∘ f
  let v := readU ∘ df
  have a {x} (hx : x ∈ c.zone) : ContDiffAt ℝ ∞ f x := p.smooth hx
  have b {x} (hx : x ∈ c.zone) : ContDiffAt ℝ ∞ df x :=
    ContDiffAt.sum fun k _ => (d k).smooth 1 hx
  let z : Hy (Rail (Knob C)) := riff C f tags
  have light {x} (hx : x ∈ c.zone) (y : Hy X) (n : Near (𝓝 x) y) :
      AllJetAt .base 1 (z ∘ ray (pulse C)) (0, y) := by
    have sf : AllJetAt .base 1 Prod.fst ((0:ℝ), y) :=
      .of_near contDiffAt_fst ((Near.const _).prodMk n)
    have df' := extend (E := ℝ) (a := 0) (AllJetAt.of_near (b := .base) (b hx) n)
    have t := sf.smul (df'.const_smul (c := K⁻¹ ^ C.r)
      (B := 1) (by ugrow [bounded (b := .base) (clock C.r)]))
    simp only [mul_one] at t
    refine ((extend (AllJetAt.of_near (a hx) n)).add t).congr (.of_forall (.of_forall fun q => ?_))
    simp only [z, Function.comp_apply, ray, riff, map_smul, slope_pulse]; rfl

  have Ux x : u x = c.τ.u.uncurry x := by
    simp only [u, f, Function.comp_apply, Test.state_eq]; rfl
  have Vx x : v x = (C.song c.τ).u.uncurry x := by
    let P : Song e.θ →ₗ[ℝ] U :=
      ⟨⟨fun s => s.u.uncurry x, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    change readU (∑ k, tags k 1 x) = P (∑ k, _)
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    change readU (dstate _ _ _) = _
    rw [dstate_eq]; rfl
  have bg : Waves.background c.s.I (C.metric c.τ) = moved u v := by
    funext q
    rw [moved, Ux, Vx]; rfl

  refine ⟨z, ⟨.of_forall (riff_zero C f tags), ?_, ?_⟩, ?_, @light, ?_⟩
  · refine .of_forall (echo C f tags h p.echo (fun k x w => ?_))
    simpa only [Int.cast_one, one_mul, zpow_one] using! (d k).twist w x 1
  · intro x hx y n
    exact area C (fun _ => LinearMap.id) (.of_near (a hx) n)
      (fun k w => (AllJetAt.of_near ((d k).smooth w hx) n).mono (by
        have t : Ev (1 ≤ cost C) := .of_forall (one_le_pow₀ one_le_K)
        ugrow [t]))
  · intro k w
    refine .of_forall (fun x => ?_)
    simpa only [slope_tap] using! dt C f tags (tap C k w) x
  · intro x hx
    have hg : Reduced.Good (u x) := p.good_state (((c.M.mem_D ..).mp hx).1)
    have cu : ContDiffAt ℝ ∞ u x := readU.contDiff.contDiffAt.comp x (a hx)
    have near : ∀ᶠ y in 𝓝 x, Reduced.Good (u y) :=
      cu.continuousAt.eventually (isOpen_good.eventually_mem hg)
    have cd := moved_cd (v := v) hg cu
      (readU.contDiff.contDiffAt.comp x (b hx))
    rw [bg]
    refine lit_same ((lit_resize x C.r).post (g := moved u v)
      (by rw [freeze_zero]; exact cd.of_le (by decide)))
      (((light hx x (.const x)).map readU 1).cd)
      (.of_forall (near.mono fun y hy => match_moved u v C.r y hy ?_ ?_))
    · simp only [Function.comp_apply, origin, z, riff_zero]; rfl
    · simpa only [slope_pulse, map_smul] using!
        readU.hasFDerivAt.comp_hasDerivAt 0 (dt C f tags (pulse C) y)

/-! ## Single families -/

variable [Cusp.Engine] {i j : Baton c} {b : ℝ}

structure Lead (C : Choir) where
  fr : Fin 2 → X
  G : DuoSet C
  f : Fin 2 → Hy Solo.Wave
  d : Fin 2 → Hy (Parts C H)

variable {s t : Lead C}

abbrev Held (i : Baton c) (b : ℝ) (s : Lead C) :=
  Solo.ModeReady c.s c.M b i.l i.d C i.U s.fr s.G s.f (fun a k => s.d a k)

abbrev Lead.carrier (s : Lead C) := s.G.carrier

abbrev Lead.key (s : Lead C) (a : Fin 2) : Hy Key := Mix.key s.carrier C.r a
abbrev Lead.riff (s : Lead C) (a : Fin 2) : Hy (Tune (Knob C)) := Chorus.riff C (s.f a) (s.d a)

omit [Tracks] [Cusp.Engine] in
lemma silent [UIdx] {f} {d : Parts C H} {x} (p : f =ᶠ[𝓝 x] 0)
    (q : ∀ k w, d k w =ᶠ[𝓝 x] 0) : quiet (riff C f d) x := by
  have m : ∀ᶠ y in 𝓝 x, ∀ k w, d k w y = 0 := by
    refine eventually_all.mpr fun k => ?_
    filter_upwards [q k (Solo.pole false), q k (Solo.pole true)] with y a b w
    rw [split, a, b]; simp
  filter_upwards [p, m] with y u r v
  change f y + (cost C)⁻¹ • (∑ k, d k (v k) y) = _
  simp [r, u]

omit [Tracks] [Cusp.Engine] in
lemma many {ι : Type} [Finite ι] {p : Hy (ι → Prop)} (h : ∀ i : ι, Ev (p i)) :
    Ev (∀ i, p i) :=
  eventually_all.mpr h

namespace Held

variable (h : Held i b s) (a : Fin 2)
include h

lemma strut (u : Twist C L) : Strut i b i.U L (s.riff a) where
  support := by
    have p : Ev (∀ k w, Solo.Footprint c.s c.M (i.F.tree b) (s.d a k w)) :=
      many fun k => (h.tag a k).support
    filter_upwards [(h.base a).support, p] with _ r t x g n e using
      silent (r x g n e) (fun k w => t k w x g n e)
  echo := by
    have p : Ev (∀ k x w, s.d a k w (x+c.t) = s.d a k (w*(C.voice k).z) x) :=
      many fun k => (h.tag a k).twist
    filter_upwards [(h.base a).echo, p] with _ r t using echo C (s.f a) (s.d a) u r t
  area hx y n := by
    refine area C (f := s.f a) (d := s.d a) (fun x => untone (i.φ x) • LinearMap.id) ?_ ?_
    · obtain ⟨_, m, k⟩ := (h.base a).demod _ (subset_closure hx)
      exact k y (n.mem m)
    intro k w
    obtain ⟨_, m, p⟩ := (h.tag a k).demod w _ (subset_closure hx)
    exact p y (n.mem m)

variable {l r : Baton c} {S : Set X}

lemma reading :
    Reading (hall l r S) (s.riff a) 1 (1, 0) (s.G.single a).2 where
  cost := by ugrow []
  energy := (h.clear a).energy
  val := by
    filter_upwards [h.re a] with _ e
    rw [ink, pluck_base, e]
    funext x
    simp [tint_val, Lead.riff, riff_zero]

lemma stamp (k) (w : ℂ) :
    Reading (hall l r S) (s.riff a) 1 (0, tap C k w) (s.G.variation a k w) where
  cost := tap_bound C k w
  energy := (h.shade a k).energy w
  val := by
    filter_upwards [h.dre a k] with _ e
    rw [ink, pluck_aim, e]
    funext x
    simp [tint_val, Lead.riff, knob_eq, slope_tap]

lemma display (p : Primed i) {y} (hy : y ∈ i.U) {x} (n : Near (𝓝 y) x) :
    Display (pulse C) (i.φ ∘ Prod.snd) (s.riff a) (s.key a) x := by
  refine Mix.display p.cloud.isOpen h.manifests.phase ?_ hy (h.manifests.active y hy) n
  filter_upwards [h.agrees a] with _ e x hx
  refine ⟨(riff_zero ..).trans (e x hx).1, (dt C _ _ _ x).congr_deriv ?_⟩
  rw [slope_pulse, (e x hx).2, inv_pow, inv_smul_smul₀ (pow_ne_zero _ K_pos.ne')]

end Held

/-! ## Matchups -/

abbrev Tracks2 (C : Choir) := Fin 2 → Fin 2 → Hy (Tune (Knob C))

variable {S : Set X} {z : Hy (Rail (Knob C))} {m n : Tracks2 C}

abbrev pairCast (i j : Baton c) (S : Set X) (s t : Lead C) (a d : Fin 2)
    (z : Hy (Rail (Knob C))) : Hy (Cast (Knob C)) :=
  (hall i j S).cast (roll z (s.riff a) (t.riff d))

structure Dance (i j : Baton c) (b : ℝ) (S : Set X) (s t : Lead C)
    (L : Knob C ≃L[ℝ] Knob C) (z : Hy (Rail (Knob C))) (m n : Tracks2 C) : Prop where
  path : Path i j b S
  single : single i j
  meet : i.l.e = j.l.e
  matchU : i.U = j.U
  twist : Twist C L
  bed : Bed c L z
  left : Held i b s
  right : Held j b t
  pair (a d : Fin 2) :
    Pairing (hall i j S) (roll z (s.riff a) (t.riff d)) L (m a d) (n a d)

def signal (s t : Lead C) (m n : Tracks2 C) : PairSignal where
  plus a d := crown (pulse C) (s.key a) (t.key d) (m a d)
  minus a d := crown (pulse C) (s.key a) (t.key d).reverse (n a d)

namespace Dance

variable (h : Dance i j b S s t L z m n)
include h

lemma tuneup (a d) {y} (hy : y ∈ i.U) {x : Hy X} (u : Near (𝓝 y) x)
    (p : On (hall i j S).U x) :
    Tuneup (pairCast i j S s t a d z) (pulse C) (s.key a) (t.key d) x ∧
    Tuneup (pairCast i j S s t a d z).flip (pulse C) (s.key a) (t.key d).reverse x := by
  have zone := h.path.zone (u.closed h.path.closed (p.1.mono fun k => k.2))
  exact (h.pair a d).retune p (pulse_bound C) (h.left.display a h.path.first hy u)
    (h.right.display d h.path.second (h.matchU ▸ hy) u) (h.bed.pulse zone x u)

lemma right_active : ∀ x ∈ i.U, t.carrier.Active x := by
  rw [h.matchU]
  exact h.right.manifests.active

lemma muted {x} (hx : x ∉ overlap i j c.a) : (signal s t m n).Muted x :=
  let u : x ∉ S := fun k => hx (h.path.support k)
  fun a d => ⟨(h.pair a d).pos.muted h.path.closed u, (h.pair a d).neg.muted h.path.closed u⟩

variable [ReducedAPI]

lemma active {x} (hx : x ∈ i.U) : (signal s t m n).Active x :=
  let p := h.path.first
  let u := p.cloud.isOpen.mem_nhds hx
  fun a d =>
    ⟨(h.pair a d).pos.active h.path.closed p.cap
      (fun _ y _ z k => (h.tuneup a d y z k).1) u,
    (h.pair a d).neg.active h.path.closed p.cap
      (fun _ y _ z k => (h.tuneup a d y z k).2) u⟩

lemma flash : (signal s t m n).Flash C.r s.carrier t.carrier c.s.I (C.metric c.τ) i.l.e := by
  intro a d
  have y := h.path.first.cloud.event
  have p := h.path.meet h.meet
  exact (h.pair a d).neg.spark p (h.left.manifests.active _ y) (h.right_active _ y)
    h.left.manifests.flash (h.meet.symm ▸ h.right.manifests.flash)
    (h.tuneup a d y (.const _) (on_const p)).2 (h.bed.lit (h.path.zone p.2))

variable [Gear.Climate] [Cut] [CertifyAPI] [FadesAPI]

lemma matchup (v : Vocal c.s c.τ c.M) (r : Music c.s c.M C) :
    Matchup c.s c.M C c.a i.l j.l i.d j.d i.U s.G t.G (signal s t m n) where
  active _ := h.active
  muted _ _ := h.muted
  flash := h.flash
  link a d := by
    have p := h.path.first
    have k := h.pair a d
    refine ⟨record 1 1 (m a d) (n a d), fun w => reel 1 1 (m a d) (n a d) (tap C w),
      CertifyAPI.pair v (h.left.clear a) (h.right.clear d)
        (k.blend (h.left.reading a) (h.right.reading d)), ?_, k.stamp _ _ h.path.support, ⟨?_, ?_⟩, ?_⟩
    · intro w
      exact CertifyAPI.shade (r.input w) (h.left.shade a w) (h.right.shade d w)
        (k.shade (h.left.reading a) (h.right.reading d) (tap C w)
          (h.left.stamp a w) (h.right.stamp d w) (h.bed.tap w) (.of_forall (h.twist.tap C w)))

    · exact fun w x => (k.card 1 1 (tap_bound C w x)).stampOn k.toStageSet h.path.support
    · exact k.agrees p.cap p.cloud.compact h.left.manifests.active h.right_active
        (pulse C) (fun w => tap C w) (.of_forall (tap_sum C)) _ (by intro; rfl) (by intro; rfl)
    · exact (k.card_base 1 1).off.mono fun u _ hx =>
        (u _ (h.path.exit h.single hx)).self_of_nhds

end Dance

variable [Gear.Climate] [ReducedAPI] [Cut] [CertifyAPI] [FadesAPI] [LawAPI] [RegularityAPI]

theorem dance (v : Vocal c.s c.τ c.M) (r : Music c.s c.M C)
    (p : Path i j b S) (h : single i j) (e : i.l.e = j.l.e) (u : i.U = j.U)
    (l : Held i b s) (g : Held j b t) :
    ∃ sig, Matchup c.s c.M C c.a i.l j.l i.d j.d i.U s.G t.G sig := by
  obtain ⟨L, w⟩ := twist C r.ok
  obtain ⟨z, a⟩ := bed w p.first.background (echoVariation v r)
  choose m n k using fun α β =>
    p.play a.toTempo (l.strut α w) (g.strut β w) (p.single h) (u ▸ p.single h)
  have d : Dance i j b S s t L z m n := ⟨p, h, e, u, w, a, l, g, k⟩
  exact ⟨_, d.matchup v r⟩

end Chorus

variable [SiteCore] [SiteData] [Stage] [StoryAPI] [HeaderFace] [Frame.ReadingAPI]
  [Cusp.Engine] [Gear.Climate] [Tracks] [RegularityAPI] [DeployAPI] [SingleAPI]
  [ReducedAPI] [Cut] [CertifyAPI] [FadesAPI] [LawAPI]
variable {e : Env} {ι : Type} [Finite ι]

open Chorus

theorem generic {s : Show e.θ} {M : Mold} {C : Choir} {l : ι → Pose} {d : ι → Deployment}
    {y : X} {fr : ι → Fin 2 → X} (g : Rendered e true s)
    (v : Vocal s s.toTake M) (r : Music s M C)
    (p : ∀ i, Setup e true s M (l i) (d i)) (meet : ∀ i, (l i).e = y)
    (screen : ∀ i, IsScreen (body (encode (s.I y))) ((l i).q s.site.shell y) (fr i))

    {U : Set X} (q : ∀ i, Cloud s M (l i) (d i) U 1)
    (pre : ∀ i, ∀ x ∈ closure U, x 0 < (l i).z 0)
    {a : ℝ} (ha : 0 < a) :
    ∃ G, Ensemble s M C a l d fr U G := by
  let c : Course e := ⟨s, M, true, a⟩
  let I : ι → Baton c := fun i => ⟨l i, d i, U⟩
  obtain ⟨b, _, h⟩ := parade (I := I) g ha fun i => primed ⟨g, v, p i⟩ (q i)
  have one i : ∃ t : Lead C, fr i = t.fr ∧ Held (I i) b t := by
    obtain ⟨G, f, d, u⟩ := SingleAPI.mode g v (p i) r h.thin.1 (q i) (pre i)
      ((meet i).symm ▸ screen i)
    exact ⟨⟨fr i, G, f, fun a => fun k => d a k⟩, rfl, u⟩
  choose t e k using one
  refine ⟨fun i => (t i).G, fun i => ?_, ?_⟩
  · rw [e i]
    exact manifests_mono (k i).manifests h.thin.2
  intro i j p q
  obtain ⟨_, path, -⟩ := h.pair i j p
  exact dance v r path q ((meet i).trans (meet j).symm) rfl (k i) (k j)

omit [Finite ι] in
theorem beam_provider : BeamAPI where
  pbh col g v p t := ⟨1, one_pos, fun q _ h => pbh col g v p t q h⟩
  generic g v r p e s := ⟨1, one_pos, fun q pre _ h => generic g v r p e s q pre h⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Generic.Waves.Mix.beam_provider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Mix
