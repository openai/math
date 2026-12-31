module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Glue.Tab
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManScalar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManGlueGerms
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Glue.Topology
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorVacuumIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRestrict

/-!
# Charts and margins
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open SmoothBranching

open Set Filter SmoothBranching.Glue
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

/-!
## Charts along a set
-/

@[expose] public section

open Topology

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- The inverse-continuity half of an embedding. -/
def Localizes (f : M → N) (A : Set M) : Prop :=
  ∀ x ∈ A, ∀ S ∈ 𝓝 x, ∀ᶠ y in 𝓝 (f x), ∀ z ∈ A, f z = y → z ∈ S

lemma localizes_compact [T2Space N] {A : Set M} (hc : IsCompact A)
    {f : M → N} (cf : ContinuousOn f A) (hf : InjOn f A) : Localizes f A := by
  intro x hx S hS
  have e := ((hc.diff isOpen_interior).image_of_continuousOn
    (cf.mono (sdiff_subset (t := interior S)))).isClosed
  have en : f x ∉ f '' (A \ interior S) := by
    rintro ⟨z, ⟨hz, n⟩, eq⟩
    exact n ((hf hz hx eq).symm ▸ mem_interior_iff_mem_nhds.mpr hS)
  filter_upwards [e.isOpen_compl.mem_nhds en] with y hy z hz eq
  exact interior_subset (by_contra fun n => hy ⟨z, ⟨hz, n⟩, eq⟩)

lemma pair_germs [SecondCountableTopology M] [RegularSpace M]
    {Y : Type*} [Nonempty Y] {f g : M → Y} {A B : Set M}
    (ha : IsClosed A) (hb : IsClosed B)
    (e : ∀ x ∈ A ∩ B, f =ᶠ[𝓝 x] g) :
    ∃ h, (∀ x ∈ A, h =ᶠ[𝓝 x] f) ∧ (∀ x ∈ B, h =ᶠ[𝓝 x] g) := by
  let P x h := (x ∈ A → h =ᶠ[𝓝 x] f) ∧ (x ∈ B → h =ᶠ[𝓝 x] g)
  obtain ⟨h, r⟩ := glue_germs (S := A ∪ B) P (by
    intro x hx
    by_cases a : x ∈ A
    · refine ⟨f, ?_⟩
      by_cases b : x ∈ B
      · filter_upwards [(e x ⟨a, b⟩).eventually_nhds] with _ eq _ using ⟨fun _ => .rfl, fun _ => eq⟩
      filter_upwards [hb.isOpen_compl.mem_nhds b] with _ n _ using ⟨fun _ => .rfl, fun b => (n b).elim⟩
    · refine ⟨g, ?_⟩
      filter_upwards [ha.isOpen_compl.mem_nhds a] with _ n _ using ⟨fun a => (n a).elim, fun _ => .rfl⟩)
    (fun _ hx _ _ p q => hx.elim (fun a => (p.1 a).trans (q.1 a).symm)
      (fun b => (p.2 b).trans (q.2 b).symm))
  exact ⟨h, fun x a => let ⟨_, p, e⟩ := r x (.inl a); e.trans (p.1 a),
    fun x b => let ⟨_, p, e⟩ := r x (.inr b); e.trans (p.2 b)⟩

structure Here (X : Mfd 4) (k : ℕ∞ω) (f : V 4 → X) (x : V 4) : Prop where
  cd : CdAt (flat 4) X k f x
  det : (jac (flat 4) X f x).det ≠ 0

namespace Here

variable {X : Mfd 4} {k : ℕ∞ω} {f g : V 4 → X} {x : V 4}

lemma chart {p : OpenPartialHomeomorph (V 4) X} (ch : IsChart X k p.symm)
    (hk : 1 ≤ k) (hx : x ∈ p.source) : Here X k p x :=
  ⟨ch.symm_cdAt hx, (ch.of_le hk).det_jac_symm_ne hx⟩

lemma eventually (h : Here X 41 f x) (r : Reg X 41) : ∀ᶠ y in 𝓝 x, Here X 41 f y := by
  filter_upwards [h.cd.eventually reg_flat r (by decide),
    h.cd.eventually_det_ne (by decide) h.det] with _ c d using ⟨c, d⟩

lemma comp (hk : 1 ≤ k) {χ : V 4 → V 4} (h : Here X k f (χ x)) (c : Here (flat 4) k χ x) :
    Here X k (f ∘ χ) x :=
  ⟨h.cd.comp _ c.cd, by
    rw [jac_comp _ (h.cd.of_le hk) (c.cd.of_le hk), Matrix.det_mul]
    exact mul_ne_zero h.det c.det⟩

lemma congr (h : Here X k f x) (e : g =ᶠ[𝓝 x] f) : Here X k g x :=
  ⟨h.cd.congr_of_eventuallyEq e, by rw [jac_congr e]; exact h.det⟩

lemma along {A : Set (V 4)} (hk : 1 ≤ k)
    (h : ∀ x ∈ A, ∀ᶠ y in 𝓝 x, Here X k f y) (l : Localizes f A) :
    ∃ e : OpenPartialHomeomorph (V 4) X, A ⊆ e.source ∧ ⇑e = f ∧ IsChart X k e.symm := by
  obtain ⟨e, s, d, rfl⟩ := Glue.exists_oph isOpen_interior
    (fun x hx => mem_interior_iff_mem_nhds.mpr (h x hx))
    (fun x hx =>
      let p := (h x hx).self_of_nhds
      let ⟨e, he, eq, _⟩ := p.cd.local_inverse' hk p.det
      ⟨e, he, eventuallyEq_of_mem (univ_mem) (fun _ _ => congrFun eq.symm _)⟩) l
  refine ⟨e, s, rfl, ?_, fun _ hx => (interior_subset (d hx)).cd.cdWithinAt⟩
  intro y hy
  have hx := e.map_target hy
  have p := interior_subset (d hx)
  rw [← e.right_inv hy]
  exact (p.cd.symm hk hx p.det).cdWithinAt

lemma compact {A : Set (V 4)} (hc : IsCompact A) (r : Reg X 41)
    (h : ∀ x ∈ A, Here X 41 f x) (inj : InjOn f A) :
    ∃ e : OpenPartialHomeomorph (V 4) X, A ⊆ e.source ∧ ⇑e = f ∧ IsChart X 41 e.symm :=
  along (by decide) (fun x hx => (h x hx).eventually r) (localizes_compact hc
    (fun x hx => (h x hx).cd.continuousAt.continuousWithinAt) inj)

lemma realize (h : Here X 41 f x) (r : Reg X 41) :
    ∃ e : OpenPartialHomeomorph (V 4) X, x ∈ e.source ∧ ⇑e = f ∧ IsChart X 41 e.symm := by
  obtain ⟨e, s, d⟩ := compact (A := {x}) isCompact_singleton r
    (by exact fun _ he => (mem_singleton_iff.mp he).symm ▸ h) (injOn_singleton f x)
  exact ⟨e, s rfl, d⟩

end Here

end

/-!
## Tracking positive regularity of the unphysical metric on margins
-/

@[expose] public section

def Warm (X : Tab) (K : Set X.N) : Prop :=
  ∀ x ∈ K, ∃ U, x ∈ U ∧ X.h.Regular 1 U

variable {X Y : Tab} {K L : Set X.N}

lemma Warm.union (h : Warm X K) (h' : Warm X L) : Warm X (K ∪ L) :=
  fun x hx => hx.elim (h x) (h' x)

lemma Warm.global (h : Warm X K) (reg : Reg X.N (40 + 1)) :
    ∃ U, K ⊆ U ∧ X.h.Regular 1 U := by
  refine ⟨{x | ∃ U, x ∈ U ∧ X.h.Regular 1 U}, h,
    Lor.regular_of_locally (reg.of_le (by decide)) ?_ (fun _ => id)⟩
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨U, hx, hr⟩
  exact mem_of_superset (hr.isOpen.mem_nhds hx) fun _ hy => ⟨U, hy, hr⟩

lemma Warm.patch (h : Warm X K) {e : OpenPartialHomeomorph X.N Y.N}
    (he : X.Patch Y 40 K e) (reg : Reg Y.N (40 + 1)) : Warm Y (e '' K) := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨U, hxU, hu⟩ := h x hx
  have o := e.open_source.inter hu.isOpen
  exact ⟨_, mem_image_of_mem _ (show x ∈ e.source ∩ U from ⟨he.source hx, hxU⟩),
    ((he.iso.toLocalIso.mono o inter_subset_left
      (mapsTo_univ ..)).of_le (by decide)).regular_image
      (hu.mono o inter_subset_right) (reg.of_le (by decide))⟩

lemma warm_of_one (h : X.Margin 0 40 K) (one : ∀ x, X.Ω x = 1) : Warm X K := by
  obtain ⟨U, ok, sub, -⟩ := h
  intro x hx
  rw [← Tab.g_eq_of_one one]
  exact ⟨X.Region U, ⟨sub hx, (one x).symm ▸ one_pos⟩, ok.einstein.toRegular.of_le (by decide)⟩

end

/-!
## Changing conformal gauge in a tab
-/

@[expose] public section

/-- A change of tab fields preserving the physical spacetime and
boundary cones (pointwise). On the exterior we only track sign. -/
structure Refit (c : Cone 4) (u : ℝ) (d : Cone 4) (v : ℝ) : Prop where
  good (hu : 0 ≤ u) : ∃ r : ℝ, 0 < r ∧ v = r * u ∧ d = c.scale (r ^ 2)
  exterior : u < 0 → v < 0

namespace Refit
variable {c d : Cone 4} {u v : ℝ}

lemma refl : Refit c u c u :=
  ⟨fun _ => ⟨_, one_pos, (one_mul _).symm, by rw [one_pow, Cone.scale_one]⟩, id⟩

lemma nonneg (h : Refit c u d v) : 0 ≤ v ↔ 0 ≤ u := by
  constructor
  · exact fun hv => le_of_not_gt fun hu => (h.exterior hu).not_ge hv
  · intro hu
    obtain ⟨_, hr, rfl, -⟩ := h.good hu
    exact mul_nonneg hr.le hu

lemma pos (h : Refit c u d v) : 0 < v ↔ 0 < u := by
  rcases lt_or_ge u 0 with hu | hu
  · exact iff_of_false (h.exterior hu).not_gt hu.not_gt
  obtain ⟨_, hr, rfl, -⟩ := h.good hu
  exact mul_pos_iff_of_pos_left hr

lemma zero (h : Refit c u d v) : v = 0 ↔ u = 0 := by
  rw [le_antisymm_iff, le_antisymm_iff, h.nonneg,
    ← not_lt, h.pos, not_lt]

lemma pull (h : Refit c u d v) (A : Mat 4 4) : Refit (c.pull A) u (d.pull A) v := by
  refine ⟨fun hu => ?_, h.exterior⟩
  obtain ⟨r, hr, rfl, rfl⟩ := h.good hu
  exact ⟨_, hr, rfl, by rw [Cone.pull_scale]⟩

lemma unpull {A : Mat 4 4} (h : Refit (c.pull A) u (d.pull A) v) (ha : A.det ≠ 0) :
    Refit c u d v := by
  refine ⟨fun hu => ?_, h.exterior⟩
  obtain ⟨r, hr, rfl, e⟩ := h.good hu
  exact ⟨_, hr, rfl, (Cone.pull_eq_iff ha).mp (by rw [Cone.pull_scale]; exact e)⟩

end Refit

structure Reset (X : Tab) where
  h : Lor X.N
  Ω : X.N → ℝ

namespace Reset
variable {X : Tab} {K : Set X.N}

abbrev tab (r : Reset X) : Tab := ⟨X.N, r.h, r.Ω⟩

structure Good (r : Reset X) (K : Set X.N) : Prop where
  refit (x) : Refit (X.h.cone x) (X.Ω x) (r.h.cone x) (r.Ω x)
  warm : Warm r.tab K
  cd : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, CdAt X.N line 2 r.Ω y

namespace Good
variable {r : Reset X} (h : r.Good K)
include h

lemma phys {x} (hp : 0 < X.Ω x) : r.tab.g.cone x = X.g.cone x := by
  obtain ⟨a, ha, e, d⟩ := (h.refit x).good hp.le
  rw [Tab.g_cone, Tab.g_cone, ite_eq_left hp, ite_eq_left ((h.refit x).pos.mpr hp)]
  change (r.h.cone x).scale (r.Ω x ^ 2)⁻¹ = _
  rw [e, d, Cone.scale_scale,
    mul_pow, mul_inv_rev, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ ha.ne'), mul_one]

lemma margin [Lor.PushAPI] (ok : X.Ok 0 40 univ) (hc : IsClosed K) : r.tab.Margin 0 40 K := by
  obtain ⟨V, sub, reg⟩ := h.warm.global ok.reg
  let U := V ∩ interior {y | CdAt X.N line 2 r.Ω y}
  have o : IsOpen U := reg.isOpen.inter isOpen_interior
  have reg' := reg.mono o inter_subset_left
  refine Tab.Ok.margin
    ⟨ok.min, ok.max, ok.reg, o, reg'.toGoodOn, reg'.pushOn,
      fun _ hx => interior_subset hx.2, ?_⟩
    (fun _ hx => ⟨sub hx, mem_interior_iff_mem_nhds.mpr (h.cd _ hx)⟩) hc
  have eq : r.tab.Region U = X.Region U :=
    Set.ext fun x => and_congr_right fun _ => (h.refit x).pos
  rw [eq]
  exact (ok.mono o (subset_univ _)).einstein.congr (fun _ hx => h.phys hx.2)

end Good
end Reset

end

/-!
## Gluing warm margins along a compact coordinate seam
-/

variable {X Y : Tab}

/-- Cut down after gluing, to globalize positive regularity. -/
lemma trim [CurvatureAPI] [Lor.PushAPI] {K : Set X.N}
    (hx : X.Ok 0 40 univ) (w : Warm X K) (hc : IsClosed K) (hn : K.Nonempty) :
    ∃ Y, ∃ e, X.Patch Y 40 K e ∧ Y.Ok 0 40 univ ∧ Y.h.Regular 1 univ := by
  obtain ⟨U, sub, h⟩ := w.global hx.reg
  let Y : Tab :=
    ⟨X.N.restrict h.isOpen, ⟨X.h.cone ∘ Subtype.val⟩, X.Ω ∘ Subtype.val⟩
  let e : OpenPartialHomeomorph Y.N X.N := X.N.valOpen h.isOpen (hn.mono sub)
  have tar : e.target = U := valOpen_target ..
  have hi : Y.Copy X 40 e :=
    ⟨⟨⟨e.open_source, e.mapsTo, fun y _ => (cdAt_val _ (hx.reg y.val)).cdWithinAt,
      fun y _ => by
        change (X.h.cone y.val).pull (jac (X.N.restrict _) X.N Subtype.val y) = X.h.cone y.val
        rw [jac_val, Cone.pull_one],
      fun y _ => by
        change (jac (X.N.restrict _) X.N Subtype.val y).det ≠ 0
        rw [jac_val, Matrix.det_one]; exact one_ne_zero⟩, e.injOn⟩, fun _ _ => rfl⟩
  have reg : Reg Y.N (40 + 1) := hx.reg.restrict _
  have low := reg.of_le (by decide : (2 : ℕ∞ω) ≤ 40 + 1)
  have hy : Y.h.Regular 1 univ :=
    (hi.iso.toLocalIso.of_le (by decide)).regular (tar.symm ▸ h) low
  have src : K ⊆ e.target := tar.symm ▸ sub
  refine ⟨Y, e.symm, ⟨hi.symm, src, ?_⟩,
    ⟨hx.min, hx.max, reg, isOpen_univ, hy.toGoodOn, hy.pushOn,
      fun y _ => (hx.cd y.val trivial).restrict _, ?_⟩, hy⟩
  · have eq : e.symm '' K = e ⁻¹' K := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        rwa [mem_preimage, e.right_inv (src hx)]
      · exact fun hy => ⟨_, hy, e.left_inv trivial⟩
    rw [eq]
    exact hc.preimage continuous_subtype_val
  · have openP : IsOpen (Y.Region univ) := hx.einstein.isOpen.preimage continuous_subtype_val
    exact (hi.phys.toLocalIso.mono openP (subset_univ _) (fun _ hy => hy)).einstein
      (by decide) hx.einstein low

variable {p : OpenPartialHomeomorph (V 4) X.N} {q : OpenPartialHomeomorph (V 4) Y.N}

lemma overlap {A : Set (V 4)} (xp : IsChart X.N 41 p.symm) (yp : IsChart Y.N 41 q.symm)
    (sp : A ⊆ p.source) (sq : A ⊆ q.source)
    (eq : ∀ a ∈ A, ∀ᶠ b in 𝓝 a, Y.Ω (q b) = X.Ω (p b) ∧
      (Y.h.inChart q.symm).cone b = (X.h.inChart p.symm).cone b) :
    ∃ e, X.Copy Y 40 e ∧ MapsTo p A e.source ∧
      ∀ a ∈ A, e ∘ p =ᶠ[𝓝 a] q := by
  let T : Tab := ⟨flat 4, X.h.inChart p.symm, X.Ω ∘ p⟩
  have cp : T.Copy X 40 p := ⟨X.h.isoEmb_chart_symm xp, fun _ _ => rfl⟩
  let S := interior {b | Y.Ω (q b) = X.Ω (p b) ∧
      (Y.h.inChart q.symm).cone b = (X.h.inChart p.symm).cone b}
  let r := q.restrOpen S isOpen_interior
  have i := (Y.h.isoEmb_chart_symm (k := 40) yp).mono r.open_source inter_subset_left r.mapsTo
  have cr : T.Copy Y 40 r :=
    ⟨⟨⟨i.isOpen, i.mapsTo, i.cd, fun b hb =>
      (i.cone b hb).trans (interior_subset hb.2).2, i.det⟩, i.injOn⟩,
      fun _ hb => (interior_subset hb.2).1⟩
  refine ⟨p.symm.trans r, cp.symm.trans cr, fun a ha => ⟨p.map_source (sp ha), ?_⟩, ?_⟩
  · change p.symm (p a) ∈ r.source
    rw [p.left_inv (sp ha)]
    exact ⟨sq ha, mem_interior_iff_mem_nhds.mpr (eq a ha)⟩
  · intro a ha
    filter_upwards [p.open_source.mem_nhds (sp ha)] with b hb
    exact congrArg q (p.left_inv hb)

public lemma warm_stick [CurvatureAPI] [Lor.PushAPI] [SpliceAPI]
    {K : Set X.N} {L : Set Y.N}
    (mx : X.Margin 0 40 K) (my : Y.Margin 0 40 L)
    (wx : Warm X K) (wy : Warm Y L)
    (xp : IsChart X.N 41 p.symm) (yp : IsChart Y.N 41 q.symm)
    {A : Set (V 4)} (ac : IsCompact A) (an : A.Nonempty)
    (sp : A ⊆ p.source) (sq : A ⊆ q.source)
    (mp : MapsTo p A K) (mq : MapsTo q A L)
    (eq : ∀ a ∈ A, ∀ᶠ b in 𝓝 a, Y.Ω (q b) = X.Ω (p b) ∧
      (Y.h.inChart q.symm).cone b = (X.h.inChart p.symm).cone b)
    (only : ∀ a ∈ A, ∀ᶠ b in 𝓝 a, p b ∈ K → q b ∈ L → b ∈ A) :
    ∃ Z, ∃ f g, X.Patch Z 40 K f ∧ Y.Patch Z 40 L g ∧
      Z.Ok 0 40 univ ∧ Z.h.Regular 1 univ ∧
      (∀ a ∈ A, f ∘ p =ᶠ[𝓝 a] g ∘ q) ∧ f '' K ∩ g '' L = (g ∘ q) '' A := by
  obtain ⟨e, he, se, germ⟩ := overlap xp yp sp sq eq
  have pk : p '' A ⊆ K := image_subset_iff.mpr mp
  have pc := (ac.image_of_continuousOn (p.continuousOn.mono sp)).isClosed
  have ec := ((ac.image_of_continuousOn (p.continuousOn.mono sp)).image_of_continuousOn
    (e.continuousOn.mono se.image_subset)).isClosed
  have maps : MapsTo e (p '' A) L := by
    rintro _ ⟨a, ha, rfl⟩
    change (e ∘ p) a ∈ L
    rw [(germ a ha).self_of_nhds]
    exact mq ha
  have only' : ∀ x ∈ p '' A, ∀ᶠ y in 𝓝 x, y ∈ K → e y ∈ L → y ∈ p '' A := by
    rintro _ ⟨a, ha, rfl⟩
    rw [← p.map_nhds_eq (sp ha), eventually_map]
    filter_upwards [germ a ha, only a ha] with b hb ho hk hl
    exact mem_image_of_mem _ (ho hk (hb ▸ hl))
  have kn := (an.image p).mono pk
  obtain ⟨Z, f, g, ok, xf, yg, eg, hit⟩ := SpliceAPI.stick mx my kn
    ((an.image q).mono mq.image_subset) he pk maps se.image_subset
    (inter_subset_left.trans pc.closure_subset) (inter_subset_left.trans ec.closure_subset) only'
  have both a (ha : a ∈ A) : f ∘ p =ᶠ[𝓝 a] g ∘ q :=
    ((eg _ (mem_image_of_mem p ha)).comp_tendsto (p.continuousAt (sp ha))).trans
      ((germ a ha).fun_comp g)
  have seam : f '' K ∩ g '' L = (g ∘ q) '' A := by
    rw [hit, ← image_comp]
    exact image_congr (fun a ha => (both a ha).self_of_nhds)
  obtain ⟨Z', i, hi, ok', reg⟩ := trim ok ((wx.patch xf ok.reg).union (wy.patch yg ok.reg))
    (xf.closed.union yg.closed) ((kn.image f).mono subset_union_left)
  refine ⟨Z', f.trans i, g.trans i, xf.trans hi subset_union_left, yg.trans hi subset_union_right,
    ok', reg, fun a ha => (both a ha).fun_comp i, ?_⟩
  change (i ∘ f) '' K ∩ (i ∘ g) '' L = (i ∘ (g ∘ q)) '' A
  rw [image_comp, image_comp i g, ← i.injOn.image_inter (subset_union_left.trans hi.source)
    (subset_union_right.trans hi.source), seam, ← image_comp]

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical
