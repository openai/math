import OAI.Geometry.Manifold.RadialOrientation
import OAI.Geometry.Skein.FramedCurve.Tangents
import OAI.Geometry.Skein.FramedFamily.TransverseVelocity

/-!
Arcs and circles present compact curves equipped with transverse vector fields.
-/

namespace OAI.Geometry.Skein.FramedCurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily

open Manifold.Surface

inductive CurveShape where
| edge
| loop
deriving DecidableEq, Repr

abbrev seg := Set.Icc (0 : ℝ) 1

lemma seg_zero : (0 : ℝ) ∈ seg := left_mem_Icc.mpr zero_le_one

lemma seg_one : (1 : ℝ) ∈ seg := right_mem_Icc.mpr zero_le_one

lemma seg_nhds_zero : 𝓝[seg] (0 : ℝ) = 𝓝[≥] 0 := nhdsWithin_Icc_eq_nhdsGE zero_lt_one

lemma seg_nhds_one : 𝓝[seg] (1 : ℝ) = 𝓝[≤] 1 := nhdsWithin_Icc_eq_nhdsLE zero_lt_one

namespace CurveShape
open Manifold.Cutting

abbrev dom : CurveShape → OpenManifold 1
| .edge => { X := ℝ, atlas := R.atlas }
| .loop => { X := Circle, atlas := smoothCircle.atlas }

abbrev span : (j : CurveShape) → Set j.dom.X
| .edge => seg
| .loop => univ

def dir : (j : CurveShape) → Orientation.Field j.dom
| .edge => Manifold.Orientation.realOrientation
| .loop => Manifold.Orientation.circleOrientation

variable (j : CurveShape)

lemma compact : IsCompact j.span :=
  match j with
  | .edge => isCompact_Icc
  | .loop => (isCompact_univ (X := Circle))

lemma connected : IsConnected j.span :=
  match j with
  | .edge => isConnected_Icc zero_le_one
  | .loop => (isConnected_univ (α := Circle))

end CurveShape

/-- Compact embedding filter. -/
lemma compact_map {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] [T2Space B]
    {s : Set A} {f : A → B} {x : A} (cs : IsCompact s) (hf : ContinuousOn f s)
    (inj : InjOn f s) (hx : x ∈ s) :
    map f (𝓝[s] x) = 𝓝[f '' s] (f x) := by
  refine le_antisymm ((hf x hx).tendsto_nhdsWithin (mapsTo_image _ _)) ?_
  intro v hv
  obtain ⟨u, o, xu, uv⟩ := mem_nhdsWithin.mp (show f ⁻¹' v ∈ 𝓝[s] x from hv)
  have c := ((cs.diff o).image_of_continuousOn (hf.mono sdiff_subset)).isClosed
  refine mem_nhdsWithin.mpr ⟨_, c.isOpen_compl, ?_, ?_⟩
  · rintro ⟨y, ⟨ys, yu⟩, e⟩
    exact yu ((inj ys hx e).symm ▸ xu)
  · rintro _ ⟨w, y, ys, rfl⟩
    exact uv ⟨by_contradiction fun yu => w ⟨_, ⟨ys, yu⟩, rfl⟩, ys⟩

variable {n : ℕ}

def ImmersedArc (M : OpenManifold n) (f : ℝ → M.X) : Prop :=
  ∀ x ∈ seg, ImmersionAt R M f x

structure EmbeddedArc (M : OpenManifold n) (j : CurveShape) (f : j.dom.X → M.X) : Prop where
  reg : ∀ x ∈ j.span, ImmersionAt j.dom M f x
  inj : InjOn f j.span

variable {M : OpenManifold n} {s : Set M.X} {j : CurveShape}

lemma ImmersedArc.ct {f} (h : ImmersedArc M f) : ContinuousOn f seg :=
  fun x hx => (h x hx).continuous.continuousWithinAt

lemma ImmersedArc.le {f} (h : ImmersedArc M f) {x} (hx : x ∈ seg) (m : f '' seg ⊆ s) :
    map f (𝓝[seg] x) ≤ 𝓝[s] (f x) :=
  (h.ct _ hx).tendsto_nhdsWithin (mapsTo_iff_image_subset.mpr m)

/-- Endpoints in the parameter domain. -/
def CurveShape.ends : (j : CurveShape) → Set j.dom.X
| .edge => {0,1}
| .loop => ∅

lemma CurveShape.ends_sub (j : CurveShape) : j.ends ⊆ j.span := by
  cases j
  · rintro _ (rfl | eq); exact seg_zero
    rw [mem_singleton_iff] at eq; subst eq; exact seg_one
  · exact empty_subset _

lemma CurveShape.nhds {x} (hx : x ∈ j.span) (e : x ∉ j.ends) : j.span ∈ 𝓝 x := by
  cases j
  · simp only [CurveShape.ends, mem_insert_iff, mem_singleton_iff, not_or] at e
    exact Icc_mem_nhds (lt_of_le_of_ne hx.1 (Ne.symm e.1)) (lt_of_le_of_ne hx.2 e.2)
  · exact univ_mem

lemma CurveShape.local_line (j : CurveShape) (x : j.dom.X) :
    ∃ (f : ℝ → j.dom.X) (a : ℝ), f a = x ∧ LocalDiffeoAt R j.dom f a := by
  cases j
  · exact ⟨_, x, rfl, localDiffeoAt_id⟩
  · obtain ⟨a, e⟩ := Circle.exp_surjective x
    exact ⟨Circle.exp, a, e, Manifold.Orientation.positive_circ.regular _⟩

namespace EmbeddedArc

variable {f : j.dom.X → M.X}

lemma immersedArc {f} (h : EmbeddedArc M .edge f) : ImmersedArc M f := h.reg

lemma ct (h : EmbeddedArc M j f) : ContinuousOn f j.span :=
  fun x hx => (h.reg x hx).continuous.continuousWithinAt

lemma compact (h : EmbeddedArc M j f) : IsCompact (f '' j.span) :=
  j.compact.image_of_continuousOn h.ct

lemma connected (h : EmbeddedArc M j f) : IsConnected (f '' j.span) :=
  j.connected.image _ h.ct

variable [T2Space M.X]

lemma map_span (h : EmbeddedArc M j f) {x} (hx : x ∈ j.span) :
    map f (𝓝[j.span] x) = 𝓝[f '' j.span] (f x) :=
  compact_map j.compact h.ct h.inj hx

lemma interiorPoint (h : EmbeddedArc M j f) {x} (hx : x ∈ j.span) (e : x ∉ j.ends) :
    InteriorPoint M (f '' j.span) (f x) := by
  obtain ⟨g, a, rfl, u⟩ := j.local_line x
  refine ⟨f ∘ g, a, rfl, (h.reg _ hx).comp u.immersionAt, ?_⟩
  rw [← map_map, u.map, ← h.map_span hx, nhdsWithin_eq_nhds.mpr (CurveShape.nhds hx e)]

lemma endpoint (h : EmbeddedArc M j f) {x} (hx : x ∈ j.ends) :
    Endpoint M (f '' j.span) (f x) := by
  cases j
  · change x = 0 ∨ x ∈ ({1} : Set ℝ) at hx
    rw [mem_singleton_iff] at hx
    rcases hx with rfl|rfl
    · exact ⟨f, 0, rfl, h.reg _ seg_zero, (by rw [← seg_nhds_zero]; exact h.map_span seg_zero)⟩
    · exact endpoint' (h.reg _ seg_one) (by rw [← seg_nhds_one]; exact h.map_span seg_one)
  · exact hx.elim

lemma curveSet (h : EmbeddedArc M j f) : CompactCurve M (f '' j.span) := by
  refine ⟨h.compact, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  by_cases e : x ∈ j.ends
  · exact .inr (h.endpoint e)
  exact .inl (h.interiorPoint hx e)

lemma endpoints_eq (h : EmbeddedArc M j f) : endpoints M (f '' j.span) = f '' j.ends := by
  ext y
  constructor
  · intro t
    obtain ⟨x, hx, rfl⟩ := Endpoint.mem t
    exact ⟨x, by_contradiction fun e => Endpoint.not_interiorPoint t (h.interiorPoint hx e), rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact h.endpoint hx

end EmbeddedArc

lemma curve_germ_eq {u : Set M.X} {x : M.X}
    (hu : LocallyEmbedded M u x) (hs : LocallyEmbedded M s x) (le : 𝓝[u] x ≤ 𝓝[s] x)
    (e : x ∈ endpoints M u → x ∈ endpoints M s) : u =ᶠ[𝓝 x] s := by
  apply nhdsWithin_eq_iff_eventuallyEqSet.mp
  rcases hu with ⟨f,a,rfl,h,k⟩ | t
  · rw [← k]
    exact hs.full h (k.le.trans le)
  · have tu := e t
    obtain ⟨f, a, rfl, h, k⟩ := t
    rw [← k]
    exact Endpoint.ray tu h (k.le.trans le)

lemma CompactCurve.eq_of_sub [T2Space M.X] {u : Set M.X} (hu : CompactCurve M u)
    (hs : CompactCurve M s)
    (ne : u.Nonempty) (conn : IsPreconnected s)
    (le : u ⊆ s) (e : endpoints M u ⊆ endpoints M s) : u = s := by
  have right : IsClosed (s \ u) := isClosed_iff_frequently.mpr fun x freq =>
    ⟨isClosed_iff_frequently.mp hs.compact.isClosed _ (freq.mono fun _ => And.left), fun hx =>
      freq ((curve_germ_eq (hu.curve x hx) (hs.curve x (le hx)) (nhdsWithin_mono x le) (fun h => e h)).mono
        fun _ eq h => h.2 ((iff_of_eq eq).mpr h.1))⟩
  apply Subset.antisymm le
  intro x hx
  by_contra h
  obtain ⟨y, _, a, _, b⟩ := isPreconnected_closed_iff.mp conn _ _ hu.compact.isClosed right
    (by grind) (ne.mono (subset_inter le Subset.rfl)) ⟨x, hx, hx, h⟩
  exact b a

lemma EmbeddedArc.eq_of_sub [T2Space M.X] {f} (h : EmbeddedArc M j f) (hs : CompactCurve M s)
    (conn : IsPreconnected s) (sub : f '' j.span ⊆ s) (e : MapsTo f j.ends (endpoints M s)) :
    f '' j.span = s :=
  h.curveSet.eq_of_sub hs h.connected.nonempty conn sub (h.endpoints_eq.symm ▸ e.image_subset)

end

end OAI.Geometry.Skein.FramedCurve

namespace OAI.Geometry.Skein.FramedCurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily

variable {n : ℕ} {M : OpenManifold n} {f : ℝ → M.X} {s : Set M.X}

lemma profile_seg {p : Manifold.Collars.IncreasingDiffeo} (h : p 0 = 0) (k : p 1 = 1) :
    BijOn p seg seg :=
  have e : p '' seg = seg := (p.iso.image_Icc 0 1).trans (congrArg₂ Icc h k)
  ⟨mapsTo_iff_image_subset.mpr e.subset, p.inj.injOn, e.symm.subset⟩

lemma immersedArc_of {a b : ℝ} (p : Manifold.Collars.IncreasingDiffeo) (h : p 0 = a) (k : p 1 = b)
    (r : ∀ x ∈ Icc a b, ImmersionAt R M f x) :
    ImmersedArc M (f ∘ p) :=
  fun x hx => (r _ ⟨h ▸ p.mono hx.1, k ▸ p.mono hx.2⟩).comp (p.localDiffeoAt x).immersionAt

lemma immersedArc_image {a b : ℝ} (p : Manifold.Collars.IncreasingDiffeo) (h : p 0 = a)
    (k : p 1 = b) :
    (f ∘ p) '' seg = f '' Icc a b := by
  rw [image_comp, (show p '' seg = Icc a b from (p.iso.image_Icc ..).trans (congrArg₂ Icc h k))]

lemma ImmersedArc.left (r : ImmersedArc M f) (sub : f '' seg ⊆ s) :
    map f (𝓝[≥] 0) ≤ 𝓝[s] (f 0) :=
  seg_nhds_zero ▸ r.le seg_zero sub

lemma ImmersedArc.right (r : ImmersedArc M f) (sub : f '' seg ⊆ s) :
    map f (𝓝[≤] 1) ≤ 𝓝[s] (f 1) :=
  seg_nhds_one ▸ r.le seg_one sub

lemma ImmersedArc.ends (r : ImmersedArc M f)
    {g h : ℝ → M.X} (rg : ImmersionAt R M g 0) (rh : ImmersionAt R M h (1 : ℝ))
    (g0 : g 0 = f 0) (h1 : h 1 = f 1)
    (lg : map g (𝓝[≥] 0) ≤ map f (𝓝[≥] 0))
    (lh : map h (𝓝[≤] 1) ≤ map f (𝓝[≤] 1)) :
    ∃ (f' : ℝ → M.X) (p : Manifold.Collars.IncreasingDiffeo), p 0 = 0 ∧ p 1 = 1 ∧
      EqOn f' (f ∘ p) seg ∧ ImmersedArc M f' ∧
      f' =ᶠ[𝓝 0] g ∧ f' =ᶠ[𝓝 1] h := by
  obtain ⟨-, u, u0, eu⟩ := reparam_GE rg (r _ seg_zero) g0 lg
  obtain ⟨-, v, v1, ev⟩ := reparam_LE rh (r _ seg_one) h1 lh
  obtain ⟨p, pu, pv⟩ := u.splice_germs v zero_lt_one (by simp [u0, v1])
  have p0 := pu.eq_of_nhds.trans u0
  have p1 := pv.eq_of_nhds.trans v1
  let f' x := if x < 0 then g x else if 1 < x then h x else f (p x)
  have eq : EqOn f' (f ∘ p) seg :=
    fun x hx => by simp [f',not_lt.mpr hx.1,not_lt.mpr hx.2]
  have L : f' =ᶠ[𝓝 0] g := by
    filter_upwards [pu, eventually_nhdsWithin_iff.mp eu, eventually_lt_nhds zero_lt_one] with x e w
      hx
    rcases lt_or_ge x 0 with lt|le
    · simp [f', lt]
    rw [eq ⟨le, hx.le⟩, w le, comp_apply, comp_apply, e]
  have R : f' =ᶠ[𝓝 1] h := by
    filter_upwards [pv, eventually_nhdsWithin_iff.mp ev, eventually_gt_nhds zero_lt_one] with x e w
      hx
    rcases lt_or_ge 1 x with lt|le
    · simp [f', lt, not_lt.mpr hx.le]
    rw [eq ⟨hx.le, le⟩, w le, comp_apply, comp_apply, e]
  refine ⟨f', p, p0, p1, eq, fun x hx => ?_, L, R⟩
  rcases hx.1.eq_or_lt with rfl|lt
  · exact rg.congr L.symm
  rcases hx.2.eq_or_lt with rfl|gt
  · exact rh.congr R.symm
  exact (immersedArc_of p p0 p1 r x hx).congr
    ((show ∀ᶠ y in 𝓝 x, y ∈ seg from Icc_mem_nhds lt gt).mono fun _ h => (eq h).symm)

namespace CurveShape

def flip : (j : CurveShape) → j.dom.X → j.dom.X
| .edge => fun x => 1-x
| .loop => Inv.inv

lemma negative (j : CurveShape) :
    Manifold.Orientation.PreservesOrientation j.dir j.dir.neg j.flip := by
  cases j
  · exact Manifold.Orientation.negative_real (f := fun x => 1 - x) (by fun_prop) (by simp)
  · exact Manifold.Orientation.negative_reflect_circ

lemma invol (j : CurveShape) : Involutive j.flip := by
  cases j
  · exact fun x : ℝ => sub_sub_cancel 1 x
  · exact fun x : Circle => inv_inv x

lemma flip_bij (j : CurveShape) : BijOn j.flip j.span j.span := by
  have m : MapsTo j.flip j.span j.span := by
    cases j
    · exact fun x hx => ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩
    · exact fun _ _ => trivial
  exact ⟨m, j.invol.injective.injOn, fun _ hx => ⟨_, m hx, j.invol _⟩⟩

lemma flip_here (j : CurveShape) (x) : LocalDiffeoAt j.dom j.dom j.flip x := j.negative.regular x

lemma flip_zero : edge.flip 0 = 1 := sub_zero (1 : ℝ)

lemma flip_one : edge.flip 1 = 0 := sub_self (1 : ℝ)

end CurveShape

lemma flip_image {j : CurveShape} (f : j.dom.X → M.X) :
    (f ∘ j.flip) '' j.span = f '' j.span := by
  rw [image_comp, j.flip_bij.image_eq]

lemma flip_image' (f : ℝ → M.X) : (f ∘ CurveShape.edge.flip) '' seg = f '' seg :=
  flip_image (j := .edge) f

lemma ImmersedArc.flip (r : ImmersedArc M f) : ImmersedArc M (f ∘ CurveShape.edge.flip) :=
  fun x hx => (r _ (CurveShape.edge.flip_bij.1 hx)).comp (CurveShape.edge.flip_here x).immersionAt

lemma EmbeddedArc.flip {j : CurveShape} {f} (c : EmbeddedArc M j f) :
    EmbeddedArc M j (f ∘ j.flip) :=
  ⟨fun x hx => (c.reg _ (j.flip_bij.1 hx)).comp (j.flip_here x).immersionAt,
    c.inj.comp j.flip_bij.injOn j.flip_bij.1⟩

end

end OAI.Geometry.Skein.FramedCurve

namespace OAI.Geometry.Skein.FramedCurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily

open Real

/-- Unit-speed in turns. -/
def spin (x : ℝ) := Circle.exp (2*π*x)

lemma spin_positive :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
      Manifold.Orientation.circleOrientation spin :=
  Manifold.Orientation.PreservesOrientation.comp (Manifold.Orientation.positive_real
    (f := fun x => 2*π*x) (by fun_prop)
    (by simpa [deriv_const_mul_field] using Real.two_pi_pos)) Manifold.Orientation.positive_circ

lemma spin_here (x) : LocalDiffeoAt R CurveShape.loop.dom spin x := spin_positive.regular x

lemma spin_eq {x y} : spin x = spin y ↔ ∃ m : ℤ, x = y + m := by
  rw [spin, spin, Circle.exp_eq_exp]
  refine exists_congr fun m => ?_
  rw [mul_comm (m : ℝ), ← mul_add, mul_right_inj' two_pi_pos.ne']

lemma spin_period : Periodic spin 1 :=
  fun x => spin_eq.mpr ⟨1, by simp⟩

lemma spin_bij : BijOn spin (Ioc 0 1) univ := by
  refine ⟨fun _ _ => trivial, ?_, ?_⟩
  · intro x hx y hy e
    obtain ⟨m, M⟩ := spin_eq.mp e
    have l : -1 < m := by
      exact_mod_cast (show (-1 : ℝ) < m by linarith [hx.1, hy.2])
    have u : m < 1 := by
      exact_mod_cast (show (m : ℝ) < 1 by linarith [hy.1, hx.2])
    obtain rfl : m = 0 := by omega
    simpa using M
  · rw [SurjOn, show spin '' Ioc 0 1 = range spin from
      zero_add (1 : ℝ) ▸ spin_period.image_Ioc zero_lt_one 0]
    intro x _
    obtain ⟨y, rfl⟩ := Circle.exp_surjective x
    exact ⟨y/(2*π), by rw [spin, mul_div_cancel₀ _ two_pi_pos.ne']⟩

lemma spin_loop {X : Type} (f : ℝ → X) (k : f =ᶠ[𝓝 0] fun x => f (x+1)) :
    ∃ g : Circle → X, ∀ x ∈ seg, f =ᶠ[𝓝 x] g ∘ spin := by
  let g := f ∘ invFunOn spin (Ioc 0 1)
  have e : EqOn f (g ∘ spin) (Ioc 0 1) :=
    fun _ hx => congrArg f (spin_bij.injOn.leftInvOn_invFunOn hx).symm
  have e0 : f =ᶠ[𝓝 0] g ∘ spin := by
    filter_upwards [k, Ioo_mem_nhds (show (-1 : ℝ) < 0 by simp) zero_lt_one] with x hx hy
    rcases lt_or_ge 0 x with h|h
    · exact e ⟨h, hy.2.le⟩
    rw [hx, e (show x+1 ∈ Ioc 0 1 from ⟨by linarith [hy.1], by linarith⟩), comp_apply, spin_period]
    rfl
  refine ⟨g, fun x hx => ?_⟩
  rcases hx.1.eq_or_lt with rfl|h
  · exact e0
  rcases hx.2.eq_or_lt with rfl|h'
  · have t : Tendsto (fun x : ℝ => x-1) (𝓝 1) (𝓝 0) := by
      have ct : Continuous (fun x : ℝ => x-1) := by fun_prop
      simpa [ContinuousAt] using ct.continuousAt (x := 1)
    filter_upwards [t.eventually k, t.eventually e0] with x a b
    have z : spin x = spin (x-1) := spin_eq.mpr ⟨1, by simp⟩
    simp only [sub_add_cancel] at a
    rw [comp_apply, z, ← a, b]
    rfl
  · filter_upwards [Ioc_mem_nhds h h'] with y hy using e hy

variable {n : ℕ} {M : OpenManifold n} {f : ℝ → M.X} {s : Set M.X}

lemma ImmersedArc.periodic (r : ImmersedArc M f) (k : f =ᶠ[𝓝 0] fun x => f (x+1))
    (i : InjOn f (Ioc 0 1)) :
    ∃ g, EmbeddedArc M .loop g ∧ g '' CurveShape.loop.span = f '' seg := by
  obtain ⟨g, e⟩ := spin_loop f k
  have cover : ∀ x : Circle, ∃ y ∈ seg, spin y = x :=
    fun _ => (image_mono Ioc_subset_Icc_self) (spin_bij.surjOn (mem_univ _))
  refine ⟨g, ⟨?_, ?_⟩, ?_⟩
  · intro x _
    obtain ⟨y, hy, rfl⟩ := cover x
    exact ((r y hy).congr (e y hy)).of_localDiffeoAt_comp (spin_here y)
  · intro x _ y _
    obtain ⟨u, hu, rfl⟩ := spin_bij.surjOn (mem_univ x)
    obtain ⟨v, hv, rfl⟩ := spin_bij.surjOn (mem_univ y)
    intro he
    apply congrArg spin (i hu hv _)
    rw [(e _ (Ioc_subset_Icc_self hu)).eq_of_nhds, (e _ (Ioc_subset_Icc_self hv)).eq_of_nhds]
    exact he
  · have se : spin '' seg = CurveShape.loop.span :=
      Set.ext fun x => ⟨fun _ => trivial, fun _ => cover x⟩
    rw [← se, ← image_comp]
    exact (EqOn.image_eq fun x hx => (e x hx).eq_of_nhds).symm

private lemma unequal (i : InjOn f (Ioc 0 1)) :
    map f (𝓝[≥] 0) ≠ map f (𝓝[≤] 1) := by
  obtain ⟨d, hd, d1⟩ := exists_between (show (0 : ℝ) < 1 by simp)
  intro e
  have t : f '' Ioc d 1 ∈ map f (𝓝[≥] 0) := by
    rw [e]
    exact image_mem_map (Ioc_mem_nhdsLE d1)
  have T : ∀ᶠ x in 𝓝[>] (0 : ℝ), f x ∈ f '' Ioc d 1 :=
    nhdsWithin_mono _ Ioi_subset_Ici_self t
  have P : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioc 0 d := Ioc_mem_nhdsGT hd
  obtain ⟨x, hx, y, hy, e⟩ := (P.and T).exists
  have eq := i ⟨hd.trans hy.1, hy.2⟩ ⟨hx.1, hx.2.trans d1.le⟩ e
  exact hy.1.not_ge (eq.symm ▸ hx.2)

lemma InteriorPoint.faces {a : ℝ}
    (m : InteriorPoint M s (f a)) (h : ImmersionAt R M f a)
    (l : Filter.map f (𝓝[≥] a) ≤ 𝓝[s] (f a)) :
    ∃ g : ℝ → M.X, g a = f a ∧ ImmersionAt R M g a ∧ Filter.map g (𝓝 a) = 𝓝[s] (f a) ∧
      Filter.map f (𝓝[≥] a) = Filter.map g (𝓝[≥] a) := by
  obtain ⟨c, b, e, k, C⟩ := m
  rcases split_GE h k e.symm (l.trans C.ge) with p|p
  · let t := Manifold.Collars.IncreasingDiffeo.translate (b-a)
    have ta : t a = b := by dsimp [t,Manifold.Collars.IncreasingDiffeo.translate]; linarith
    have ma : Filter.map t (𝓝 a) = 𝓝 b := ta ▸ (t.localDiffeoAt a).map
    exact ⟨c ∘ t,by simpa [ta],ImmersionAt.comp (ta.symm ▸ k) (t.localDiffeoAt a).immersionAt,
      by rw [← map_map,ma,C],
      by rw [← map_map,t.map_GE,ta,p]⟩
  · let t := Manifold.Collars.IncreasingDiffeo.translate (-b-a)
    let u := Neg.neg ∘ t
    have ta : -(t a) = b := by dsimp [t,Manifold.Collars.IncreasingDiffeo.translate]; linarith
    have ua : u a = b := ta
    have U : LocalDiffeoAt R R u a :=
      (Manifold.Collars.IncreasingDiffeo.here_neg _).comp (t.localDiffeoAt a)
    have ma : Filter.map u (𝓝 a) = 𝓝 b := ua ▸ U.map
    exact ⟨c ∘ u,by simpa [ua],ImmersionAt.comp (ua.symm ▸ k) U.immersionAt,
      by rw [← map_map,ma,C],
      by rw [← map_map]; unfold u; rw [← map_map,t.map_GE,Manifold.Collars.IncreasingDiffeo.neg_GE,ta,p]⟩

lemma ImmersedArc.close (r : ImmersedArc M f) (e : f 0 = f 1) (i : InjOn f (Ioc 0 1))
    (sub : f '' seg ⊆ s) (c : LocallyEmbedded M s (f 0)) :
    ∃ g, EmbeddedArc M .loop g ∧ g '' CurveShape.loop.span = f '' seg := by
  have L := r.left sub
  have R := r.right sub
  have m : InteriorPoint M s (f 0) := c.resolve_right fun t =>
    have L' := t.ray (r _ seg_zero) L
    have R' := (show Endpoint M s (f 1) by rwa [← e]).ray' (r _ seg_one) R
    unequal i (by rw [L', R', e])
  obtain ⟨g, e0, q, C, P⟩ := m.faces (r _ seg_zero) L
  have K : map f (𝓝[≤] 1) = map g (𝓝[≤] 0) :=
    (split_LE (r _ seg_one) q (e0.trans e).symm (by rwa [C, e])).resolve_right
      (fun k => unequal i (P.trans k.symm))
  let t := Manifold.Collars.IncreasingDiffeo.translate (-1)
  have t1 : t 1 = 0 := by simp [t,Manifold.Collars.IncreasingDiffeo.translate]
  obtain ⟨f', p, p0, p1, eq, r', l, u⟩ := r.ends q
    (h := g ∘ t)
    (ImmersionAt.comp (t1.symm ▸ q) (t.localDiffeoAt _).immersionAt)
    e0 (by simp [t1, e0, e]) P.ge
    (by rw [← map_map, t.map_LE, t1, K])
  have k : f' =ᶠ[𝓝 0] fun x => f' (x+1) := by
    have ct : Tendsto (fun x : ℝ => x+1) (𝓝 0) (𝓝 1) := by
      simpa [ContinuousAt] using (show Continuous (fun x : ℝ => x+1) by fun_prop).continuousAt
        (x := 0)

    filter_upwards [l, ct.eventually u] with x a b
    rw [a, b, comp_apply, show t (x+1) = x by simp [t, Manifold.Collars.IncreasingDiffeo.translate]]
  have ip : InjOn f' (Ioc 0 1) := by
    have m : MapsTo p (Ioc 0 1) (Ioc 0 1) := fun x hx =>
      ⟨p0 ▸ p.strict hx.1, p1 ▸ p.mono hx.2⟩
    exact (i.comp p.inj.injOn m).congr (eq.mono Ioc_subset_Icc_self).symm
  have E : f' '' seg = f '' seg :=
    eq.image_eq.trans (immersedArc_image p p0 p1)
  rw [← E]
  exact r'.periodic k ip

end

end OAI.Geometry.Skein.FramedCurve

namespace OAI.Geometry.Skein.FramedCurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily

open Classical
variable {m n : ℕ}

/-- A compact curve set with framing vector, no orientation. -/
structure TransverseField (M : OpenManifold m) (s : Set M.X) (v : M.X → ModelSpace M) : Prop where
  curveSet : CompactCurve M s
  along : ∀ x ∈ s, VelocityAlong M M id v s x
  out : ∀ x ∈ s, v x ∉ tangent M s x

/-- A closed (endpoint-free) framed link. -/
structure Ribbon (M : OpenManifold m) where
  s : Set M.X
  v : M.X → ModelSpace M
  transverseField : TransverseField M s v
  interiorPoint : ∀ x ∈ s, InteriorPoint M s x
  zero : ∀ x ∉ s, v x = 0

variable {M : OpenManifold m} {N : OpenManifold n}
variable {s : Set M.X} {v : M.X → ModelSpace M} {x : M.X}

namespace TransverseField

lemma compact (h : TransverseField M s v) : IsCompact s := h.curveSet.compact

lemma curve (h : TransverseField M s v) : ∀ y ∈ s, LocallyEmbedded M s y := h.curveSet.curve

lemma empty (M : OpenManifold m) (v : M.X → ModelSpace M) : TransverseField M ∅ v :=
  ⟨⟨isCompact_empty, fun _ h => h.elim⟩, fun _ h => h.elim, fun _ h => h.elim⟩

lemma sub (h : TransverseField M s v) {u} (g : CompactCurve M u) (le : u ⊆ s) :
    TransverseField M u v :=
  ⟨g, fun y hy => (h.along y (le hy)).mono
    (mem_of_superset self_mem_nhdsWithin le),
   fun y hy t => h.out y (le hy) (tangent_mono (nhdsWithin_mono _ le) t)⟩

lemma congr (h : TransverseField M s v) {w} (e : EqOn v w s) : TransverseField M s w :=
  ⟨h.curveSet, fun y hy => (h.along y hy).congr EventuallyEq.rfl
    (eventually_mem_nhdsWithin.mono fun _ h => e h),
   fun y hy => e hy ▸ h.out y hy⟩

lemma glue (cs : IsCompact s)
    (h : ∀ y ∈ s, ∃ t w, TransverseField M t w ∧ t =ᶠ[𝓝 y] s ∧ w =ᶠ[𝓝[s] y] v) :
    TransverseField M s v := by
  have aux (y) (hy : y ∈ s) :
      LocallyEmbedded M s y ∧ VelocityAlong M M id v s y ∧ v y ∉ tangent M s y := by
    obtain ⟨t, w, k, e, q⟩ := h y hy
    have yt : y ∈ t := Eq.mpr e.eq_of_nhds hy
    exact ⟨(k.curve y yt).congr e, ((k.along y yt).mono (by
      rw [← nhdsWithin_eq_iff_eventuallyEqSet.mpr e]
      exact self_mem_nhdsWithin)).congr EventuallyEq.rfl q,
      by rw [← tangent_congr e, ← q.eq_of_nhdsWithin hy]; exact k.out y yt⟩
  exact ⟨⟨cs, fun y hy => (aux y hy).1⟩, fun y hy => (aux y hy).2.1,
    fun y hy => (aux y hy).2.2⟩

end TransverseField

lemma along_desc {p : ℕ} {P : OpenManifold p} {t : Set N.X} {f : M.X → N.X}
    (i : ImmersionAt M N f x) (le : 𝓝[t] (f x) ≤ map f (𝓝[s] x)) (hx : f x ∈ t)
    {g w} (h : VelocityAlong M P (g ∘ f) (w ∘ f) s x) :
    VelocityAlong N P g w t (f x) := by
  obtain ⟨r, a, e⟩ := i.ret
  have x0 : r (f x) = x := e.eq_of_nhds
  have rle := map_mono (m := r) le
  rw [map_map, map_congr (e.filter_mono nhdsWithin_le_nhds), map_id] at rle
  have q : f ∘ r =ᶠ[𝓝[t] (f x)] id :=
    le (show _ ∈ map f (𝓝[s] x) from (e.filter_mono nhdsWithin_le_nhds).fun_comp f)
  exact (VelocityAlong.pre (by rwa [x0]) a.smoothGermWithin hx (rle self_mem_nhdsWithin)).congr
    (q.fun_comp g) (q.fun_comp w)

lemma CompactCurve.image [T2Space N.X] (h : CompactCurve M s) {f}
    (i : ∀ x ∈ s, ImmersionAt M N f x) (j : InjOn f s) :
    CompactCurve N (f '' s) := by
  have c : ContinuousOn f s := fun x hx => (i x hx).continuous.continuousWithinAt
  refine ⟨h.compact.image_of_continuousOn c, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (h.curve x hx).map (i x hx) (compact_map h.compact c j hx)

lemma tangent_map_eq {t} {f} (i : ImmersionAt M N f x)
    (q : map f (𝓝[s] x) = 𝓝[t] (f x)) :
    tangent N t (f x) = (tangent M s x).map (derivAt M N f x).toLinearMap := by
  ext v
  constructor
  · intro hv
    obtain ⟨w, rfl⟩ := tangent_within i (q.ge.trans (map_mono nhdsWithin_le_nhds)) hv
    exact ⟨_, mem_tangent_of_map_mem i q.ge hv, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact tangent_map i.smoothAt q.le hw

lemma CompactCurve.transverseField_image [T2Space N.X] (h : CompactCurve M s) {f}
    (i : ∀ x ∈ s, ImmersionAt M N f x) (j : InjOn f s)
    {w} (hw : ∀ x ∈ s, VelocityAlong M N f (w ∘ f) s x)
    (out : ∀ x ∈ s, ∀ u ∈ tangent M s x, derivAt M N f x u ≠ w (f x)) :
    TransverseField N (f '' s) w := by
  have c : ContinuousOn f s := fun x hx => (i x hx).continuous.continuousWithinAt
  refine ⟨h.image i j, ?_, ?_⟩
  · rintro _ p
    obtain ⟨x, hx, rfl⟩ := p
    exact along_desc (i x hx) (compact_map h.compact c j hx).ge
      (mem_image_of_mem f hx) (hw x hx)
  · rintro _ ⟨x, hx, rfl⟩
    rw [tangent_map_eq (i x hx) (compact_map h.compact c j hx)]
    rintro ⟨u, hu, e⟩
    exact out x hx u hu e

lemma TransverseField.image [T2Space N.X] (h : TransverseField M s v) {f}
    (i : ∀ x ∈ s, ImmersionAt M N f x) (j : InjOn f s)
    {w} (hw : ∀ x ∈ s, w (f x) = derivAt M N f x (v x)) :
    TransverseField N (f '' s) w := by
  apply h.curveSet.transverseField_image i j
  · intro x hx
    exact ((h.along x hx).post hx (i x hx).smoothAt).congr EventuallyEq.rfl
      (eventually_mem_nhdsWithin.mono fun y hy => (hw y hy).symm)
  · intro x hx u hu e
    exact h.out x hx ((i x hx).inj (e.trans (hw x hx)) ▸ hu)

/-- Descend data along an injection. -/
def through {X Y Z : Type*} [Zero Z] (s : Set X) (f : X → Y) (u : X → Z) (y : Y) : Z :=
  if h : y ∈ f '' s then u h.choose else 0

lemma through_eq {X Y Z : Type*} [Zero Z] {s : Set X} {f : X → Y}
    (j : InjOn f s) (u : X → Z) {x} (hx : x ∈ s) : through s f u (f x) = u x := by
  have p := mem_image_of_mem f hx
  rw [through, dite_eq_left p, j p.choose_spec.1 hx p.choose_spec.2]

namespace Ribbon

variable (a : Ribbon M)

lemma compact : IsCompact a.s := a.transverseField.compact

lemma curveSet : CompactCurve M a.s := a.transverseField.curveSet

lemma along : ∀ y ∈ a.s, VelocityAlong M M id a.v a.s y := a.transverseField.along

lemma out : ∀ y ∈ a.s, a.v y ∉ tangent M a.s y := a.transverseField.out

def empty (M : OpenManifold m) : Ribbon M where
  s := ∅
  v := 0
  transverseField := TransverseField.empty ..
  interiorPoint := fun _ h => h.elim
  zero := fun _ _ => rfl

variable {a}

lemma ext {b : Ribbon M} (hs : a.s = b.s) (hv : EqOn a.v b.v a.s) : a = b := by
  have v : a.v = b.v := funext fun x => by
    by_cases h : x ∈ a.s
    · exact hv h
    exact (a.zero x h).trans (b.zero x (hs ▸ h)).symm
  cases a; cases b; congr

def ofTransverseField (s : Set M.X) (v : M.X → ModelSpace M) (h : TransverseField M s v)
    (mid : ∀ x ∈ s, InteriorPoint M s x) :
    Ribbon M where
  s := s
  v := s.indicator v
  transverseField := h.congr (fun _ hx => (indicator_of_mem hx v).symm)
  interiorPoint := mid
  zero := fun _ hx => indicator_of_notMem hx v

lemma ofTransverseField_v {h : TransverseField M s v} {mid} (hx : x ∈ s) :
    (ofTransverseField s v h mid).v x = v x := indicator_of_mem hx v

variable [T2Space N.X] {f : M.X → N.X}

def map (a : Ribbon M) (f : M.X → N.X) (i : ∀ x ∈ a.s, ImmersionAt M N f x) (j : InjOn f a.s) :
    Ribbon N where
  s := f '' a.s
  v := through a.s f (fun x => derivAt M N f x (a.v x))
  transverseField := a.transverseField.image i j (fun _ hx => through_eq j _ hx)
  interiorPoint := by
    rintro _ ⟨x, hx, rfl⟩
    exact (a.interiorPoint x hx).map (i x hx)
      (compact_map a.compact (fun y hy => (i y hy).continuous.continuousWithinAt) j hx)
  zero := fun _ hx => dite_eq_right hx

lemma map_s {i : ∀ x ∈ a.s, ImmersionAt M N f x} {j} :
    (a.map f i j).s = f '' a.s := rfl

lemma map_v {i : ∀ x ∈ a.s, ImmersionAt M N f x} {j} (hx : x ∈ a.s) :
    (a.map f i j).v (f x) = derivAt M N f x (a.v x) := through_eq j
      (fun x => derivAt M N f x (a.v x)) hx

end Ribbon

end

end OAI.Geometry.Skein.FramedCurve
