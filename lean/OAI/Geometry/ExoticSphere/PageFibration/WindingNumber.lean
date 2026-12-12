import OAI.Geometry.ExoticSphere.PageFibration.AngularCoordinates
import OAI.Geometry.Manifold.StraighteningChords

/-!
The absolute angular sweep of a Jordan curve about a point detects its inner region.
-/

/-! Angular sweep about a point. For a `SimpleLoop` tracing a smooth Jordan curve, angle sweep
in absolute value detects enclosure. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace PageFibration
open Set Function Filter _root_.Topology Skein.FramedCurve

open Manifold.PlanarIsotopy Metric

/-- Unit direction of a vector (arbitrary at zero). -/
def unitDirection (z : ℂ) : Circle :=
  if h : z = 0 then 1 else
  ⟨z / ‖z‖, mem_sphere_zero_iff_norm.2 <| by simp [h]⟩

lemma unitDirection_val {z : ℂ} (h : z ≠ 0) : (unitDirection z : ℂ) = z / ‖z‖ := by
  simp [unitDirection, h]

lemma unitDirection_circle (z : Circle) : unitDirection z = z := by
  ext
  simp [unitDirection_val]

lemma unitDirection_mul {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    unitDirection (z*w) = unitDirection z * unitDirection w := by
  apply Subtype.ext
  change (_ : ℂ) = (unitDirection z : ℂ) * unitDirection w
  rw [unitDirection_val (mul_ne_zero hz hw), unitDirection_val hz, unitDirection_val hw, norm_mul,
    Complex.ofReal_mul, div_mul_div_comm]

lemma unitDirection_continuousAt {z : ℂ} (hz : z ≠ 0) : ContinuousAt unitDirection z := by
  rw [Topology.IsEmbedding.subtypeVal.continuousAt_iff]
  have h : ContinuousAt (fun z : ℂ => z / (‖z‖ : ℂ)) z :=
    continuousAt_id.div (by fun_prop) (by simpa)
  exact h.congr
    (by filter_upwards [eventually_ne_nhds hz] with _ h using (unitDirection_val h).symm)

lemma unitDirection_continuous {X : Type} [TopologicalSpace X] {s : Set X} {f : X → ℂ}
    (c : ContinuousOn f s) (h : ∀ x ∈ s, f x ≠ 0) :
    ContinuousOn (unitDirection ∘ f) s :=
  fun x hx => (unitDirection_continuousAt (h x hx)).comp_continuousWithinAt (c x hx)

def directionFrom (p z : ℂ) := unitDirection (z-p)

/-- Angular sweep around a point. -/
structure Winding (p : ℂ) (f : ℝ → ℂ) (r : ℝ) : Prop where
  continuous : ContinuousOn f seg
  avoids : p ∉ f '' seg
  angleChange : AngleChange (directionFrom p ∘ f) r

variable {p q : ℂ} {f g : ℝ → ℂ} {r s : ℝ}

lemma directionFrom_continuous (cf : ContinuousOn f seg) (h : p ∉ f '' seg) :
    ContinuousOn (directionFrom p ∘ f) seg :=
  unitDirection_continuous (cf.sub continuousOn_const) (fun x hx => sub_ne_zero.mpr fun e => h
      ⟨x, hx, e⟩)

lemma has_winding (cf : ContinuousOn f seg) (h : p ∉ f '' seg) :
    ∃ r, Winding p f r := by
  obtain ⟨r, a⟩ := has_angleChange (directionFrom_continuous cf h)
  exact ⟨r, cf, h, a⟩

lemma Winding.congr (h : Winding p f r) (e : EqOn f g seg) : Winding p g r :=
  ⟨h.continuous.congr e.symm, e.image_eq ▸ h.avoids, h.angleChange.congr fun _ hx => congrArg
      (directionFrom p) (e hx)⟩

lemma Winding.unique (h : Winding p f r) (k : Winding p f s) : r = s :=
  h.angleChange.unique k.angleChange

lemma Winding.int (h : Winding p f r) (e : f 0 = f 1) : ∃ n : ℤ, r = n :=
  h.angleChange.int (congrArg (directionFrom p) e)

lemma Winding.ne {t} (h : Winding p f r) (ht : t ∈ seg) : f t ≠ p :=
  fun e => h.avoids ⟨_, ht, e⟩

lemma Winding.reverse (h : Winding p f r) : Winding p (fun t => f (1-t)) (-r) :=
  ⟨h.continuous.comp (by fun_prop) seg_rev, fun ⟨_, ht, e⟩ => h.ne (seg_rev ht) e,
      h.angleChange.reverse⟩

lemma Winding.concat (h : Winding p f r) (k : Winding p g s) (e : f 1 = g 0) :
    Winding p (concat f g) (r+s) :=
  ⟨concat_continuous h.continuous k.continuous e, by simp [concat_image e,h.avoids,k.avoids],
    by rw [concat_post]; exact h.angleChange.concat k.angleChange (congrArg _ e)⟩

lemma winding_directionFrom {a : ℝ → Circle} (h : AngleChange a r) (p : ℂ) :
    Winding p (fun t => p + (a t : ℂ)) r := by
  refine ⟨continuousOn_const.add (continuous_subtype_val.comp_continuousOn h.continuous), ?_, ?_⟩
  · rintro ⟨t, _, e⟩
    simp at e
  · exact h.congr fun _ _ => by simp [directionFrom,unitDirection_circle]

/-- Move both loop and center. -/
lemma Winding.carry {p : ℝ → ℂ} {F : ℝ → ℝ → ℂ}
    (start : Winding (p 0) (F 0) r)
    (cp : ContinuousOn p seg) (cf : ContinuousOn (uncurry F) (seg ×ˢ seg))
    (avoids : ∀ x ∈ seg, p x ∉ F x '' seg) (e : ∀ x ∈ seg, F x 0 = F x 1) :
    Winding (p 1) (F 1) r := by
  refine ⟨cf.comp (f := fun t => (1, t)) (by fun_prop) (fun _ ht => ⟨seg_one, ht⟩),
    avoids _ seg_one, ?_⟩
  apply AngleChange.homotopy (h := fun x => directionFrom (p x) ∘ F x) start.angleChange
  · exact unitDirection_continuous (cf.sub (cp.comp continuousOn_fst fun _ hx => hx.1)) fun x hx =>
      sub_ne_zero.mpr fun t => avoids _ hx.1 ⟨_, hx.2, t⟩
  · intro x hx
    simp only [comp_apply, e x hx, e 0 seg_zero, div_self']

lemma Winding.across (h : Winding p f r) (e : f 0 = f 1) {u : Set ℂ}
    (hu : IsPathConnected u) (hp : p ∈ u) (hq : q ∈ u)
    (sep : u ⊆ (f '' seg)ᶜ) : Winding q f r := by
  obtain ⟨γ, k⟩ := hu.joinedIn p hp q hq

  let P : ℝ → ℂ := γ ∘ projIcc 0 1 zero_le_one
  have P0 : P 0 = p := by simp [P]
  have P1 : P 1 = q := by simp [P]
  rw [← P1]
  exact Winding.carry (F := fun _ => f) (by rwa [P0])
    (γ.continuous.comp continuous_projIcc).continuousOn
    (h.continuous.comp continuousOn_snd fun _ hx => hx.2)
    (fun _ _ => sep (k _)) (fun _ _ => e)

section Map

variable {u : ℂ → ℂ}

/-- Transported winding of a unit loop. -/
def Index (u : ℂ → ℂ) (p q : ℂ) (s : ℝ) : Prop :=
  Winding q (fun t => u (p + spin t)) s

lemma Winding.index_map (h : Winding p f r) (e : f 0 = f 1)
    (cu : ContinuousOn u {p}ᶜ) (avoid : ∀ x, x ≠ p → u x ≠ q)
    (k : Index u p q s) :
    Winding q (u ∘ f) (r*s) := by
  let a := directionFrom p ∘ f
  let F (x t : ℝ) :=
    p + ((1-x + x * ‖f t - p‖ : ℝ) : ℂ) * (a t : ℂ)
  have F0 : F 0 = fun t => p + (a t : ℂ) := by ext t; simp [F]
  have F1 : EqOn (F 1) f seg := by
    intro t ht
    have n : f t - p ≠ 0 := sub_ne_zero.mpr (h.ne ht)
    simp [F, a, directionFrom, unitDirection_val n]
    rw [mul_div_cancel₀ _ (by simpa), add_sub_cancel]
  have away (x) (hx : x ∈ seg) (t) (ht : t ∈ seg) : F x t ≠ p := by
    have l : 0 < ‖f t - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (h.ne ht))
    have n : 0 < 1-x + x * ‖f t - p‖ := by
      rcases hx.2.eq_or_lt with rfl|h
      · simpa using l
      exact add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg hx.1 l.le)
    simp [F]
    exact_mod_cast n.ne'

  have c : ContinuousOn (uncurry F) (seg ×ˢ seg) := by
    have cf :=
      h.continuous.comp continuousOn_snd (fun _ hz => hz.2 : MapsTo Prod.snd (seg ×ˢ seg) seg)
    have ca := h.angleChange.continuous.comp continuousOn_snd
      (fun _ hz => hz.2 : MapsTo Prod.snd (seg ×ˢ seg) seg)
    exact continuousOn_const.add
      ((Complex.continuous_ofReal.comp_continuousOn ((continuousOn_const.sub continuousOn_fst).add
        (continuousOn_fst.mul (cf.sub continuousOn_const).norm))).mul
        (continuous_subtype_val.comp_continuousOn ca))
  have c0 : Continuous (fun z : Circle => u (p + z)) :=
    cu.comp_continuous (by fun_prop) (fun _ => by simp)
  let U (x : Circle) := directionFrom q (u (p + x))
  have cU : Continuous U := continuous_iff_continuousAt.mpr fun z =>
    (unitDirection_continuousAt (sub_ne_zero.mpr (avoid _ (by simp)))).comp (f := fun z : Circle => u (p+z) - q)
      (c0.sub continuous_const).continuousAt
  have nonhit (x) (hx : x ∈ seg) : q ∉ (u ∘ F x) '' seg :=
    fun ⟨_, ht, ht'⟩ => avoid _ (away _ hx _ ht) ht'
  have h0 : Winding q (u ∘ F 0) (r*s) := by
    have n := nonhit 0 seg_zero
    rw [F0] at n ⊢
    exact ⟨c0.comp_continuousOn h.angleChange.continuous, n,
      h.angleChange.post (congrArg (directionFrom p) e) cU k.3⟩
  exact (Winding.carry (p := fun _ => q) (F := fun x => u ∘ F x) h0 continuousOn_const
    (cu.comp c fun _ hz => away _ hz.1 _ hz.2) nonhit
    (fun x hx => by simp [F,a,e])).congr (fun _ ht => congrArg u (F1 ht))

lemma Index.of_homeo (u : ℂ ≃ₜ ℂ) (p : ℂ) : ∃ s, Index u p (u p) s :=
  has_winding (u.continuous.comp (continuous_const.add
    (continuous_subtype_val.comp spin_cont))).continuousOn
    (fun ⟨x, _, hx⟩ => by simpa using u.injective hx)

lemma Index.abs_homeo (u : ℂ ≃ₜ ℂ) (h : Index u p (u p) s) : |s| = 1 := by
  obtain ⟨t, k⟩ := Index.of_homeo u.symm (u p)
  rw [u.symm_apply_apply] at k
  unfold Index at *
  have st : s*t = 1 := by
    have j := h.index_map (by simp [spin_zero, spin_one])
      u.symm.continuous.continuousOn
      (fun x hx e => hx (by rw [← e, u.apply_symm_apply])) k
    exact j.unique ((winding_directionFrom angleChange_spin p).congr
        (fun _ _ => (u.symm_apply_apply _).symm))
  exact h.angleChange.unit_of_mul k.angleChange (by simp [spin_zero, spin_one])
    (by simp [spin_zero, spin_one]) st

/-- Winding invariant up to sign under a plane homeomorphism. -/
lemma Winding.map_abs (h : Winding p f r) (e : f 0 = f 1) (u : ℂ ≃ₜ ℂ) :
    ∃ s, Winding (u p) (u ∘ f) s ∧ |s| = |r| := by
  obtain ⟨s, k⟩ := Index.of_homeo u p
  exact ⟨_, h.index_map e u.continuous.continuousOn (fun _ n => u.injective.ne n) k,
    by rw [abs_mul,k.abs_homeo,mul_one]⟩

end Map

lemma winding_const {p z : ℂ} (h : z ≠ p) : Winding p (fun _ => z) 0 :=
  ⟨continuousOn_const, fun ⟨_, _, e⟩ => h e, angleChange_const (directionFrom p z)⟩

lemma winding_convex (cf : ContinuousOn f seg) (e : f 0 = f 1)
    {s : Set ℂ} (hs : Convex ℝ s) (m : MapsTo f seg s) (n : p ∉ s) : Winding p f 0 := by
  let F (x : ℝ) (t : ℝ) := (1-x) • f 0 + x • f t
  have F0 : F 0 = fun _ => f 0 := by ext; simp [F]
  have F1 : F 1 = f := by ext; simp [F]
  have ne : f 0 ≠ p := fun h => n (h ▸ m seg_zero)
  rw [← F1]
  refine Winding.carry (p := fun _ => p) (F := F) (by rw [F0]; exact winding_const ne)
    continuousOn_const ?_ ?_ (fun _ _ => by simp [F, e])
  · exact ((continuousOn_const.sub continuousOn_fst).smul continuousOn_const).add
      (continuousOn_fst.smul (cf.comp continuousOn_snd (fun _ hz => hz.2)))
  · rintro x hx ⟨t, ht, rfl⟩
    exact n (hs (m seg_zero) (m ht) (sub_nonneg.mpr hx.2) hx.1 (by ring))

variable {c : Set ℂ}

lemma Winding.zero_deep (h : Winding p f r) (e : f 0 = f 1)
    (hc : SmoothJordanCurve (f '' seg)) (hp : p ∈ outerRegion (f '' seg)) : r = 0 := by

  obtain ⟨a, u⟩ := hc.straightensCurve
  obtain ⟨s, k, t⟩ := h.map_abs e a.toHomeomorph
  have m : MapsTo (a ∘ f) seg (closedBall 0 1) := by
    intro x hx
    have h : f x ∈ closedRegion (f '' seg) := hc.subset_closedRegion ⟨x, hx, rfl⟩
    rw [u.closedRegion_eq] at h
    exact h
  have n : a p ∉ closedBall 0 1 := by
    rw [outerRegion, u.closedRegion_eq] at hp; exact hp
  have : s = 0 := k.unique (winding_convex k.continuous (congrArg a e) (convex_closedBall ..) m n)
  exact abs_eq_zero.mp (t.symm.trans (by simp [this]))

lemma innerRegion_angleChange (hf : SimpleLoop f) (hc : SmoothJordanCurve (f '' seg)) :
    ∃ r, |r| = 1 ∧ ∀ p ∈ innerRegion (f '' seg), Winding p f r := by
  obtain ⟨a, u⟩ := hc.straightensCurve
  let z := a.symm 0
  have hz : z ∈ innerRegion (f '' seg) := by
    rw [u.innerRegion_eq]
    simp [z]
  obtain ⟨r, h⟩ := has_winding hf.continuous hz.2
  refine ⟨r, ?_, fun p hp => h.across hf.ends
    (hc.open_innerRegion.isConnected_iff_isPathConnected.mp hc.connected_innerRegion) hz hp
      (fun _ hx => hx.2)⟩
  obtain ⟨s, k, t⟩ := h.map_abs hf.ends a.toHomeomorph
  change Winding (a z) (a ∘ f) s at k
  rw [show a z = 0 by simp [z]] at k
  rw [← t]

  have race : SimpleLoop (a ∘ f) := hf.map a.continuous.continuousOn a.injective.injOn
  have sph : (a ∘ f) '' seg = sphere 0 1 := by
    rw [image_comp]
    exact u
  have E : ∀ x : Circle, directionFrom 0 x = x := fun x => by simp [directionFrom,unitDirection_circle]
  have loop : SimpleLoop (directionFrom 0 ∘ a ∘ f) := by
    apply race.map
    · exact unitDirection_continuous (continuousOn_id.sub continuousOn_const)
        (fun x hx => sub_ne_zero.mpr fun e => k.avoids (e ▸ hx))
    · rw [sph]
      intro x hx y hy e
      exact congrArg Subtype.val ((E ⟨x, hx⟩).symm.trans (e.trans (E ⟨y, hy⟩)))
  exact loop.unit_angleChange (by
    rw [image_comp, sph]
    exact Subset.antisymm (subset_univ _) (fun x _ => ⟨x, x.prop, E x⟩)) k.angleChange

lemma Winding.abs_innerRegion (h : Winding p f r) (hf : SimpleLoop f)
    (hc : SmoothJordanCurve (f '' seg)) (hp : p ∈ innerRegion (f '' seg)) : |r| = 1 := by
  obtain ⟨s, k, t⟩ := innerRegion_angleChange hf hc
  rw [h.unique (t p hp), k]

lemma Winding.mem_innerRegion (h : Winding p f r) (hf : SimpleLoop f)
    (hc : SmoothJordanCurve (f '' seg)) : p ∈ innerRegion (f '' seg) ↔ r ≠ 0 := by
  constructor
  · intro hp
    exact abs_ne_zero.mp (by rw [h.abs_innerRegion hf hc hp]; norm_num)
  · intro n
    exact ⟨by_contra fun hp => n (h.zero_deep hf.ends hc hp), h.avoids⟩

lemma Winding.recap {c d : ℝ → ℂ} {e : ℝ}
    (cf : ContinuousOn f seg) (cc : ContinuousOn c seg) (cd : ContinuousOn d seg)
    (c0 : c 0 = f 1) (c1 : c 1 = f 0) (d0 : d 0 = f 1) (d1 : d 1 = f 0)
    (h : Winding p (PageFibration.concat f c) r)
    (hc : Winding q c s) (hd : Winding q d e)
    {u : Set ℂ} (hu : IsPathConnected u) (hp : p ∈ u) (hq : q ∈ u)
    (sepC : u ⊆ (c '' seg)ᶜ) (sepD : u ⊆ (d '' seg)ᶜ) :
    Winding p (PageFibration.concat f d) (r - s + e) := by
  let b := fun t => c (1-t)
  have endb : b 1 = d 0 := by simp [b,c0,d0]
  have diff :=
    (hc.reverse.concat hd endb).across (by simp [concat_zero, concat_one, c1, d1]) hu hq hp
    (by
      rw [concat_image endb]
      rintro x hx (⟨t,ht,he⟩ | he)
      · exact sepC hx ⟨_, seg_rev ht, he⟩
      · exact sepD hx he)
  obtain ⟨x, hx⟩ := has_winding cf (p := p) (by
    have := h.avoids
    rw [concat_image c0.symm] at this
    exact fun hx => this (.inl hx))

  obtain ⟨y, hy⟩ := has_winding cc (sepC hp)
  obtain ⟨z, hz⟩ := has_winding cd (sepD hp)
  rw [show r - s + e = x + z by
    linarith [h.unique (hx.concat hy c0.symm),
      diff.unique (hy.reverse.concat hz endb)]]
  exact hx.concat hz d0.symm

end PageFibration

end

end OAI.Geometry.ExoticSphere

/-! ## Winding about a capped chord -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace PageFibration
open Set Function Filter Skein.FramedCurve Manifold.PlanarIsotopy

/-- Path tracing a chord between tips. -/
structure DiskArc (r : ℝ) (f : ℝ → ℂ) : Prop where
  continuous : ContinuousOn f seg
  chord : Manifold.PlanarIsotopy.DiskArc r (f '' seg)
  left : f 0 ∈ boundaryCircle r
  right : f 1 ∈ boundaryCircle r
  distinct : f 0 ≠ f 1

structure ClosedArc (r : ℝ) (f g : ℝ → ℂ) : Prop extends PageFibration.DiskArc r f where
  continuousOn : ContinuousOn g seg
  start : g 0 = f 1
  finish : g 1 = f 0
  outside : MapsTo g seg (openDisk r)ᶜ

variable {r : ℝ} {f g : ℝ → ℂ} {p q : ℂ}

lemma dip_of_reed (h : ProperArc ComplexPlane (openDisk r) f)
    (chord : Manifold.PlanarIsotopy.DiskArc r (f '' seg)) :
    PageFibration.DiskArc r f :=
  ⟨h.embeddedArc.ct, chord, chord.toRadialCurve.ends_boundaryCircle ⟨mem_image_of_mem _ seg_zero,
        h.left⟩,
    chord.toRadialCurve.ends_boundaryCircle ⟨mem_image_of_mem _ seg_one, h.right⟩, h.distinct⟩

namespace ClosedArc

lemma ends (h : ClosedArc r f g) : concat f g 0 = concat f g 1 := by
  rw [concat_zero, concat_one, h.finish]

lemma has (h : ClosedArc r f g) (hp : p ∈ openDisk r \ (f '' seg)) :
    ∃ k, Winding p (concat f g) k := by
  apply has_winding (concat_continuous h.continuous h.continuousOn h.start.symm)
  rw [concat_image h.start.symm]
  rintro (m | ⟨t,ht,rfl⟩)
  · exact hp.2 m
  · exact h.outside ht hp.1

lemma clear (h : ClosedArc r f g) : openDisk r ⊆ (g '' seg)ᶜ :=
  fun _ x ⟨_, m, e⟩ => h.outside m (e.symm ▸ x)

lemma origin (h : ClosedArc r f g) : ∃ w, Winding 0 g w :=
  has_winding h.continuousOn (h.clear (Metric.mem_ball_self h.chord.pos))

end ClosedArc

namespace DiskArc

private lemma polarPoint_winding {d : ℝ → ℝ} (ct : ContinuousOn d seg) (pos : 0 < r) :
    Winding 0 (fun t => polarPoint (spin (d t)) r) (d 1 - d 0) := by
  refine ⟨(show ContinuousOn (fun _ => r) seg from continuousOn_const).smul
    (continuous_subtype_val.comp_continuousOn (spin_cont.comp_continuousOn ct)),
    ?_, _, ct, ?_, rfl⟩
  · rintro ⟨t, -, e⟩
    have n := polarPoint_norm (spin (d t)) pos.le
    change polarPoint _ _ = 0 at e
    rw [e, norm_zero] at n
    exact pos.ne n
  · intro t _
    simp only [comp_apply, directionFrom, sub_zero]
    refine Subtype.ext ?_
    have n := polarPoint_norm (spin (d t)) pos.le
    rw [unitDirection_val (norm_pos_iff.mp (by rwa [n])), n]
    simp only [polarPoint, Complex.real_smul]
    rw [mul_div_cancel_left₀ _ (by exact_mod_cast pos.ne')]

private lemma polar_choice (h : PageFibration.DiskArc r f) {d : ℝ → ℝ} (ct : ContinuousOn d seg)
    (l : polarPoint (spin (d 0)) r = f 1) (u : polarPoint (spin (d 1)) r = f 0) :
    ClosedArc r f (fun t => polarPoint (spin (d t)) r) :=
  ⟨h, (polarPoint_winding ct h.chord.pos).continuous, l, u, fun _ _ => boundaryCircle_not
      (polarPoint_boundaryCircle _ h.chord.pos)⟩

/-- There exist literal rim caps. -/
lemma cap_exists (h : PageFibration.DiskArc r f) :
    ∃ g, ClosedArc r f g ∧ MapsTo g seg (boundaryCircle r) := by
  obtain ⟨x, ex⟩ := of_mem_boundaryCircle h.right
  obtain ⟨y, ey⟩ := of_mem_boundaryCircle h.left
  obtain ⟨a, rfl⟩ := PageFibration.spin_surj x
  obtain ⟨b, rfl⟩ := PageFibration.spin_surj y
  exact ⟨_, h.polar_choice (d := fun t => (1-t)*a+t*b) (by fun_prop)
    (by simpa) (by simpa),fun _ _ => polarPoint_boundaryCircle _ h.chord.pos⟩

variable {a : Topology.Schoenflies.PlaneDiffeomorph} {w : CircleLift}

private def top (r) := polarPoint (spin (1/4)) r

private lemma polarPoint_re (t r : ℝ) :
    (polarPoint (spin t) r).re = r * Real.cos (2*Real.pi*t) := by
  have k : (spin t : ℂ).re = Real.cos (2*Real.pi*t) := Complex.exp_ofReal_mul_I_re _
  simp [polarPoint, k]

private lemma low : polarPoint (spin (-(1/4))) r = -top r := by
  rw [show -((1 : ℝ)/4) = 1/4 - 1/2 by norm_num, PageFibration.spin_sub, spin_half]
  simp [top, polarPoint, div_neg]

private lemma tip_pair (hr : 0 < r) {z : ℂ} (m : z ∈ verticalDiameter r)
    (hz : z ∈ boundaryCircle r) :
    z = top r ∨ z = -top r := by
  have re : (top r).re = 0 := by
    rw [top, polarPoint_re, show 2*Real.pi*(1/4) = Real.pi/2 by ring, Real.cos_pi_div_two, mul_zero]
  have k := (congrArg (· ^ 2) (mem_boundaryCircle.mp hz)).trans
    (congrArg (· ^ 2) (mem_boundaryCircle.mp (show top r ∈ boundaryCircle r from polarPoint_boundaryCircle _ hr))).symm
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply,
    m.2, re, add_right_inj] at k
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show z.im^2 = (top r).im^2 by simpa [sq]) with e|e
  · exact .inl (Complex.ext (m.2.trans re.symm) e)
  · exact .inr (Complex.ext (by rw [m.2, Complex.neg_re, re, neg_zero]) e)

private structure Straightening (r : ℝ) (f : ℝ → ℂ) (a : Topology.Schoenflies.PlaneDiffeomorph)
    (w : CircleLift) :
    Prop
    extends RadialNearCircle r a w where
  hung : a '' (f '' seg) = verticalDiameter r
  up : a (f 1) = top r

private lemma north (h : PageFibration.DiskArc r f) : ∃ a w, Straightening r f a w := by
  obtain ⟨p, w, k, eq⟩ := h.chord.straighten
  have onlip := k.atTime_radialNearCircle 1
  have m : atTime p 1 (f 1) ∈ verticalDiameter r := eq ▸
    mem_image_of_mem _ (mem_image_of_mem _ seg_one)
  rcases tip_pair k.pos m (onlip.map_boundaryCircle h.right) with e|e
  · exact ⟨_, _, onlip, eq, e⟩
  obtain ⟨q, v, z, neg, fix⟩ := radialIsotopy_half k.pos
  refine ⟨_, _, onlip.trans (z.atTime_radialNearCircle 1), ?_, ?_⟩
  · exact (image_comp (atTime q 1) (atTime p 1) _).trans (by rw [eq, fix])
  · change atTime q 1 (atTime p 1 (f 1)) = _
    rw [neg _ (verticalDiameter_sub m), e, neg_neg]

private lemma Straightening.down (n : Straightening r f a w) (h : PageFibration.DiskArc r f) :
    a (f 0) = -top r :=
  (tip_pair n.pos (n.hung ▸ mem_image_of_mem a (mem_image_of_mem f seg_zero))
    (n.map_boundaryCircle h.left)).resolve_left
    (fun e => h.distinct (a.injective (e.trans n.up.symm)))

private lemma side_formula (h : ClosedArc r f g) (n : Straightening r f a w)
    (hp : p ∈ openDisk r \ (f '' seg))
    {v k} (cap : Winding 0 g v) (wind : Winding p (concat f g) k)
    {d : ℝ → ℝ} (ct : ContinuousOn d seg) (start : d 0 = 1/4)
    (finish : polarPoint (spin (d 1)) r = -top r)
    {S : Set ℂ} (conv : Convex ℝ S) (pipe : verticalDiameter r ⊆ S)
    (snug : ∀ t ∈ seg, polarPoint (spin (d t)) r ∈ S) (off : a p ∉ S) :
    v - k = w.symm (d 1) - w.symm (1/4) := by
  let c t := polarPoint (spin (w.symm (d t))) r
  have act t : a (c t) = polarPoint (spin (d t)) r := by
    rw [show c t = polarPoint _ _ from rfl, n.val, ← w.symm.act_spin, w.act_right]
  have ca := w.symm.smooth.continuous.comp_continuousOn ct
  have alt : ClosedArc r f c :=
    h.toDiskArc.polar_choice ca
      (a.injective ((act _).trans (by rw [start]; exact n.up.symm)))
      (a.injective ((act _).trans (finish.trans (n.down h.toDiskArc).symm)))
  have swept := polarPoint_winding ca n.pos
  have loop :=
    Winding.recap h.continuous h.continuousOn alt.continuousOn h.start h.finish alt.start alt.finish
    wind cap swept
    ((convex_ball (0 : ℂ) r).isPathConnected ⟨_, hp.1⟩) hp.1
    (Metric.mem_ball_self n.pos) h.clear alt.clear
  obtain ⟨s, mapped, abs⟩ := loop.map_abs alt.ends a.toHomeomorph
  have z : s = 0 := by
    apply mapped.unique
    apply winding_convex mapped.continuous (congrArg a.toHomeomorph alt.ends) conv _ off
    rw [mapsTo_iff_image_subset, image_comp, concat_image alt.start.symm, image_union]
    apply union_subset
    · change a '' (f '' seg) ⊆ S
      rwa [n.hung]
    · rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      change a (c t) ∈ S
      rw [act]
      exact snug _ ht
  rw [z, abs_zero] at abs
  have eq := abs_eq_zero.mp abs.symm
  simp only [comp_apply, start] at eq
  linarith

private def angleDifference (w : CircleLift) := w.symm (3/4) - w.symm (1/4)

private lemma winding_formula (h : ClosedArc r f g) (n : Straightening r f a w)
    (hp : p ∈ openDisk r \ (f '' seg))
    {v k} (cap : Winding 0 g v) (wind : Winding p (concat f g) k) :
    (a p ∈ east r ∧ v-k = angleDifference w) ∨
      (a p ∈ west r ∧ v-k = angleDifference w - 1) := by
  rcases side_cases (n.away n.hung hp) with e|e
  · refine .inl ⟨e, ?_⟩
    let d t := (1 : ℝ)/4 + t/2
    have last : d 1 = -(1/4)+1 := by norm_num [d]
    have finish : polarPoint (spin (d 1)) r = -top r := by rw [last,spin_period,low]
    unfold angleDifference
    rw [show (3 : ℝ)/4 = d 1 by norm_num [d]]
    refine side_formula h n hp cap wind (S:={z : ℂ | z.re ≤ 0}) (by unfold d; fun_prop)
      (by norm_num [d]) finish (convex_halfSpace_le Complex.reCLM.toLinearMap.isLinear 0)
      (fun _ hz => hz.2.le) ?_ (not_le.mpr (show 0 < (a p).re from e.2))
    rintro t ⟨l, u⟩
    change (polarPoint (spin (d t)) r).re ≤ 0
    rw [polarPoint_re]
    refine mul_nonpos_of_nonneg_of_nonpos n.pos.le
      (Real.cos_nonpos_of_pi_div_two_le_of_le ?_ ?_)
    · unfold d; nlinarith [Real.pi_pos]
    · unfold d; nlinarith [Real.pi_pos]
  · refine .inr ⟨e, ?_⟩
    let d t := (1 : ℝ)/4 - t/2
    have last : d 1 = -(1/4) := by norm_num [d]
    have finish : polarPoint (spin (d 1)) r = -top r := by rw [last,low]
    unfold angleDifference
    rw [show (3 : ℝ)/4 = d 1 + 1 by norm_num [d], w.symm.step]
    rw [show ∀ x y : ℝ, x+1-y-1 = x-y by intros; ring]
    refine side_formula h n hp cap wind (S:={z : ℂ | 0 ≤ z.re}) (by unfold d; fun_prop)
      (by norm_num [d]) finish (convex_halfSpace_ge Complex.reCLM.toLinearMap.isLinear 0)
      (fun _ hz => hz.2.ge) ?_ (not_le.mpr (show (a p).re < 0 from e.2))
    rintro t ⟨l, u⟩
    change 0 ≤ (polarPoint (spin (d t)) r).re
    rw [polarPoint_re]
    refine mul_nonneg n.pos.le
      (Real.cos_nonneg_of_neg_pi_div_two_le_of_le ?_ ?_)
    · unfold d; nlinarith [Real.pi_pos]
    · unfold d; nlinarith [Real.pi_pos]

end DiskArc

namespace ClosedArc

variable (h : ClosedArc r f g) {v k l : ℝ}
include h

lemma dichotomy (hp : p ∈ openDisk r \ (f '' seg)) (hq : q ∈ openDisk r \ (f '' seg))
    (wk : Winding p (concat f g) k) (wl : Winding q (concat f g) l) :
    (DiskArc.Separates r (f '' seg) p q ∧ |k-l| = 1) ∨
    (¬ DiskArc.Separates r (f '' seg) p q ∧ k = l) := by
  obtain ⟨_, cap⟩ := h.origin
  obtain ⟨a, w, n⟩ := h.toDiskArc.north
  rw [← sep_image_iff n.toRadialNearCircle n.hung]
  rcases DiskArc.winding_formula h n hp cap wk with ⟨e,pe⟩|⟨e,pe⟩ <;>
    rcases DiskArc.winding_formula h n hq cap wl with ⟨d,qd⟩|⟨d,qd⟩
  · refine .inr ⟨fun z => z.notMem_component ?_, by linarith⟩
    rwa [east_component e]
  · exact .inl ⟨east_sep n.pos e d, by rw [show k-l = -1 by linarith]; norm_num⟩
  · exact .inl ⟨(east_sep n.pos d e).symm, by rw [show k-l = 1 by linarith]; norm_num⟩
  · refine .inr ⟨fun z => z.notMem_component ?_, by linarith⟩
    rwa [west_component e]

lemma diff (sep : DiskArc.Separates r (f '' seg) p q)
    (wk : Winding p (concat f g) k) (wl : Winding q (concat f g) l) :
    |k-l| = 1 := by
  rcases h.dichotomy sep.first sep.second wk wl with d|d
  · exact d.2
  · exact (d.1 sep).elim

end ClosedArc
end PageFibration

end

end OAI.Geometry.ExoticSphere
