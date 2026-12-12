import OAI.Geometry.ExoticSphere.PageCuts.AlternatingItineraries
import OAI.Geometry.Manifold.CurveTransport
import OAI.Geometry.Manifold.PlanarMulticurve.CurveClasses

/-!
Cutting at the real axis records arcs in the two half-planes and their endpoints.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace PageCuts
open Manifold.Gluing Set Function Filter
open Skein.FramedFamily Manifold.PlanarIsotopy Pages.PlanarCurves Skein.FramedCurve
  Manifold.PlanarMulticurve
open scoped _root_.Topology

def signedHeight : Bool → (ℂ →L[ℝ] ℝ)
| false => Complex.imCLM
| true => -Complex.imCLM

lemma signedHeight_false (z : ℂ) : signedHeight false z = z.im := rfl

lemma signedHeight_true (z : ℂ) : signedHeight true z = -z.im := rfl

lemma signedHeight_not (d : Bool) (z : ℂ) : signedHeight (!d) z = -signedHeight d z := by
  cases d
  · rfl
  · exact (neg_neg _).symm

lemma signedHeight_real (d : Bool) (x : ℝ) : signedHeight d x = 0 := by
  cases d <;> simp [signedHeight]

lemma abs_signedHeight (d : Bool) (z : ℂ) : |signedHeight d z| = |z.im| := by
  cases d
  · rfl
  · exact abs_neg _

def pointAtHeight (d : Bool) (x t : ℝ) : ℂ := ⟨x, if d then -t else t⟩

lemma pointAtHeight_zero (d : Bool) (x : ℝ) : pointAtHeight d x 0 = x := by
  cases d <;> simp [pointAtHeight] <;> rfl

lemma pointAtHeight_re (d : Bool) (x t : ℝ) : (pointAtHeight d x t).re = x := rfl

lemma signedHeight_pointAtHeight (d : Bool) (x t : ℝ) :
    signedHeight d (pointAtHeight d x t) = t := by
  cases d <;> simp [pointAtHeight, signedHeight]

lemma pointAtHeight_signedHeight (d : Bool) (z : ℂ) :
    pointAtHeight d z.re (signedHeight d z) = z := by
  cases d
  · rfl
  · simp [pointAtHeight, signedHeight]

lemma real_of_signedHeight_zero {d : Bool} {z : ℂ} (h : signedHeight d z = 0) : (z.re : ℂ) = z := by
  rw [← pointAtHeight_zero d, ← h, pointAtHeight_signedHeight]

open scoped ContDiff in
lemma pointAtHeight_imm (d : Bool) (x t : ℝ) :
    ImmersionAt R ComplexPlane (pointAtHeight d x) t := by
  have E : signedHeight d ∘ pointAtHeight d x = id := funext fun _ => signedHeight_pointAtHeight ..
  refine ImmersionAt.of_comp (C := R) (g := signedHeight d) ?_ ?_ ?_
  · rw [E]; exact localDiffeoAt_id.immersionAt
  · apply smoothAt_of_global
    have : ContDiff ℝ ∞ (pointAtHeight d x) := by
      cases d <;> unfold pointAtHeight <;>
        simp only [Complex.mk_eq_add_mul_I, Bool.false_eq_true, ↓reduceIte,
          show Complex.ofReal = Complex.ofRealCLM from rfl] <;> fun_prop
    exact this.contMDiff
  · exact smoothAt_of_global (signedHeight d).contDiff.contMDiff _

def halfSpace (d : Bool) := {z : ℂ | 0 < signedHeight d z}

def half (c : Set ℂ) (d : Bool) := c ∩ {z | 0 ≤ signedHeight d z}

def tracks (c : Set ℂ) := Complex.ofReal ⁻¹' c

variable {n : ℕ} {c : Set ℂ}

lemma hole_real {z : ℂ} (h : z ∈ punctures n) : (z.re : ℂ) = z := by
  obtain ⟨i, rfl⟩ := h
  simp

lemma halfSpace_subset_puncturedPlane (n) (d) : halfSpace d ⊆ puncturedPlane n :=
  fun z hz hole => lt_irrefl (0 : ℝ) (calc
    0 < signedHeight d z := hz
    _ = 0 := (hole_real hole ▸ signedHeight_real d z.re))

lemma open_halfSpace (d : Bool) : IsOpen (halfSpace d) :=
  isOpen_lt continuous_const (signedHeight d).continuous

lemma dry_iff {z : ℂ} {d : Bool} :
    z ∈ half c d \ halfSpace d ↔ z ∈ c ∧ signedHeight d z = 0 :=
  ⟨fun h => ⟨h.1.1, le_antisymm (le_of_not_gt h.2) h.1.2⟩,
   fun ⟨hx, e⟩ => ⟨⟨hx, e.ge⟩, fun q => ne_of_lt q e.symm⟩⟩

lemma dry_real (d) {x : ℝ} : (x : ℂ) ∈ half c d \ halfSpace d ↔ x ∈ tracks c := by
  rw [dry_iff, signedHeight_real, and_iff_left rfl]
  rfl

lemma union_halves (c : Set ℂ) (d : Bool) : half c d ∪ half c (!d) = c := by
  unfold half
  ext z
  simp only [mem_union, mem_inter_iff, mem_ofPred, signedHeight_not, ← and_or_left, neg_nonneg]
  rw [and_iff_left (le_total _ _)]

lemma other_side (c : Set ℂ) (d) : half c (!d) ⊆ (halfSpace d)ᶜ := by
  rintro z ⟨_, hz⟩
  have : 0 ≤ -signedHeight d z := signedHeight_not d z ▸ hz
  exact (neg_nonneg.mp this).not_gt

lemma real_lagoon {x : ℝ} (h : SmoothJordanCurve c) (hx : (x : ℂ) ∈ innerRegion c) :
    (∃ a ∈ tracks c, a ≤ x) ∧ (∃ b ∈ tracks c, x ≤ b) := by
  have go (s : Set ℝ) (p : IsPreconnected s) (m : x ∈ s) (q : ¬ s ⊆ Complex.re '' closedRegion c) :
      ∃ a ∈ tracks c, a ∈ s := by
    by_contra! k
    have sep : Complex.ofReal '' s ⊆ cᶜ := by
      rintro _ ⟨a, ha, rfl⟩ t
      exact k a t ha
    have sub := h.in_innerRegion (p.image _ Complex.continuous_ofReal.continuousOn) sep
      ⟨_, mem_image_of_mem _ m, hx⟩
    exact q (fun a ha => ⟨_, (sub (mem_image_of_mem _ ha)).1, rfl⟩)
  have cp := h.compact_closedRegion.image Complex.continuous_re
  constructor
  · exact go _ isPreconnected_Iic self_mem_Iic (fun q => not_bddBelow_Iic _ (cp.bddBelow.mono q))
  · exact go _ isPreconnected_Ici self_mem_Ici (fun q => not_bddAbove_Ici _ (cp.bddAbove.mono q))

lemma tracks_ne (p : EssentialCurve n c) : (tracks c).Nonempty := by
  obtain ⟨z, hz, m⟩ := p.inside
  obtain ⟨a, ha, _⟩ := (real_lagoon p.smoothJordanCurve ((hole_real m).symm ▸ hz)).1
  exact ⟨a, ha⟩

lemma circle_regular (h : SmoothJordanCurve c) {z : ℂ} (hz : z ∈ c) :
    InteriorPoint ComplexPlane c z := by
  obtain ⟨f, k, rfl⟩ := h.exists_loop
  obtain ⟨x, rfl⟩ := hz
  rw [← image_univ]
  exact k.interiorPoint (mem_univ _) (notMem_empty _)

def Uniform (c : Set ℂ) (δ : ℝ) :=
  ∀ z : ℂ, |z.im| < δ → (z ∈ c ↔ z.re ∈ tracks c)

structure TransverseCut (n : ℕ) (c : Set ℂ) : Prop where
  pearl : EssentialCurve n c
  uniform : ∃ δ, 0 < δ ∧ Uniform c δ

namespace TransverseCut

variable (h : TransverseCut n c)
include h

lemma pointAtHeight_map {x : ℝ} (m : x ∈ tracks c) (d : Bool) :
    map (pointAtHeight d x) (𝓝 0) = 𝓝[c] (x : ℂ) := by
  obtain ⟨δ, p, u⟩ := h.uniform
  have k := pointAtHeight_imm d x 0
  rw [← pointAtHeight_zero d]
  apply LocallyEmbedded.full (.inl (circle_regular h.pearl.smoothJordanCurve
        ((pointAtHeight_zero d x).symm ▸ m))) k
  refine le_inf k.continuous (le_principal_iff.mpr ?_)
  change ∀ᶠ y in 𝓝 0, pointAtHeight d x y ∈ c
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr p) p] with y hy
  exact (u _ (by rw [← abs_signedHeight d, signedHeight_pointAtHeight]; exact abs_lt.mpr hy)).mpr m

lemma surf (d : Bool) : ProperCurve ComplexPlane (halfSpace d) (half c d) := by
  apply properCurve_of (h.pearl.smoothJordanCurve.compact.inter_right
      (isClosed_le continuous_const (signedHeight d).continuous))
  · rintro z ⟨hz, p⟩
    apply (circle_regular h.pearl.smoothJordanCurve hz.1).congr
    filter_upwards [(open_halfSpace d).mem_nhds p] with y hy
    exact propext (and_iff_left (show 0 ≤ signedHeight d y from le_of_lt hy)).symm
  · have pre (x : ℝ) :
        pointAtHeight d x ⁻¹' {z | 0 ≤ signedHeight d z} = Ici 0 := by ext; simp [signedHeight_pointAtHeight]
    intro z hz
    obtain ⟨m, e⟩ := dry_iff.mp hz
    obtain ⟨x, rfl⟩ : z ∈ range Complex.ofReal := ⟨z.re, real_of_signedHeight_zero e⟩
    refine ⟨pointAtHeight d x, 0, pointAtHeight_zero d x, pointAtHeight_imm d x 0, ?_⟩
    rw [nhdsWithin, ← pre x, map_inf_principal_preimage, h.pointAtHeight_map m d,
        nhdsWithin, nhdsWithin, inf_assoc, inf_principal]
    rfl

lemma finite : (tracks c).Finite := by
  have p := h.surf false
  refine (p.toCompactCurve.finite_endpoints.image Complex.re).subset ?_
  rw [p.ends]
  exact fun _ m => ⟨_, (dry_real false).mpr m, rfl⟩

lemma grounded (d) : MeetsBoundary (halfSpace d) (half c d) := by
  intro z mz
  by_contra k
  have sub : connectedComponentIn (half c d) z ⊆ c :=
    (connectedComponentIn_subset _ _).trans inter_subset_left
  have p := h.surf d
  have cc : CompactCurve ComplexPlane c :=
    ⟨h.pearl.smoothJordanCurve.compact, fun _ m => .inl (circle_regular h.pearl.smoothJordanCurve
          m)⟩
  have eq := (p.component mz).toCompactCurve.eq_of_sub cc ⟨_, mem_connectedComponentIn mz⟩
    h.pearl.smoothJordanCurve.connected.isPreconnected sub (by
      rw [(p.component mz).ends]
      exact fun x m => False.elim (k ⟨x, m⟩))
  obtain ⟨x, m⟩ := tracks_ne h.pearl
  rw [eq] at k
  exact k ⟨_, m, ((dry_real d).mpr m).2⟩

lemma exists_knits (d : Bool) (x : tracks c) :
    ∃ y : tracks c, PairedEnds (halfSpace d) (half c d) (x : ℝ) (y : ℝ) := by
  obtain ⟨f, r, L, e⟩ := (h.surf d).properArc ((dry_real d).mpr x.property)
  have k := r.pairedEnds (e ▸ connectedComponentIn_subset _ _)
  rw [L] at k
  have R := real_of_signedHeight_zero (dry_iff.mp k.symm.1).2
  have m : (f 1).re ∈ tracks c := (dry_real d).mp (R.symm ▸ k.symm.1)
  refine ⟨⟨_, m⟩, ?_⟩
  simpa only [R] using k

def mate (d : Bool) (x : tracks c) : tracks c :=
  (h.exists_knits d x).choose

lemma mate_connected (d) (x) :
    PairedEnds (halfSpace d) (half c d) (x.val : ℝ) ((h.mate d x).val : ℝ) :=
  (h.exists_knits d x).choose_spec

lemma mate_det {d : Bool} (x : tracks c) {y : ℂ} (k : PairedEnds (halfSpace d) (half c d)
      (x : ℝ) y) :
    ((h.mate d x).val : ℂ) = y := by
  obtain ⟨f, r, L, R, e⟩ := (h.surf d).pairedEnds_properArc (h.mate_connected d x)
  rw [← R]
  exact (h.surf d).pairedEnds_det r (by rw [e]; exact connectedComponentIn_subset _ _) (L.symm ▸ k)

lemma mate_ne (d) (x) : h.mate d x ≠ x :=
  fun e => (h.mate_connected d x).2.2 (congrArg (fun v : tracks c => (v.val : ℂ)) e.symm)

lemma twice (d) : Involutive (h.mate d) :=
  fun x => Subtype.ext (Complex.ofReal_injective (h.mate_det _ (h.mate_connected d x).symm))

end TransverseCut

def halfComponent (c : Set ℂ) (d : Bool) (x : tracks c) :=
  connectedComponentIn (half c d) (x.val : ℂ)

lemma base (d) (x : tracks c) : (x.val : ℂ) ∈ halfComponent c d x :=
  mem_connectedComponentIn ((dry_real d).mpr x.property).1

lemma halfComponent_sub {d} {x : tracks c} : halfComponent c d x ⊆ half c d :=
  connectedComponentIn_subset _ _

lemma halfComponent_eq {d} {x y : tracks c} {z} (m : z ∈ halfComponent c d x)
    (k : z ∈ halfComponent c d y) :
    halfComponent c d x = halfComponent c d y :=
  (connectedComponentIn_eq m).trans (connectedComponentIn_eq k).symm

namespace TransverseCut

variable (h : TransverseCut n c)
include h

lemma halfComponent_regular (d) (x : tracks c) :
    ProperCurve ComplexPlane (halfSpace d) (halfComponent c d x) :=
  (h.surf d).component (halfComponent_sub (base d x))

lemma arches {d} {z} (m : z ∈ half c d) : ∃ x, z ∈ halfComponent c d x := by
  obtain ⟨y, hy, o⟩ := h.grounded d z m
  have dry := dry_iff.mp ⟨connectedComponentIn_subset _ _ hy, o⟩
  have real := real_of_signedHeight_zero dry.2
  have tr : y.re ∈ tracks c := show (y.re : ℂ) ∈ c from real.symm ▸ dry.1
  refine ⟨⟨_, tr⟩, ?_⟩
  unfold halfComponent
  simpa only [real, ← connectedComponentIn_eq hy] using mem_connectedComponentIn m

lemma ends {d} {x y : tracks c} :
    (y.val : ℂ) ∈ halfComponent c d x ↔ y = x ∨ y = h.mate d x := by
  constructor
  · intro m
    by_cases e : (x.val : ℂ) = (y.val : ℂ)
    · exact .inl (Subtype.ext (Complex.ofReal_injective e.symm))
    · exact .inr (Subtype.ext (Complex.ofReal_injective (h.mate_det x
        ⟨(dry_real d).mpr x.property, ⟨m, ((dry_real d).mpr y.property).2⟩, e⟩).symm))
  · rintro (rfl|rfl)
    · exact base d _
    · exact (h.mate_connected d _).2.1.1

lemma disjoint_arcs {d} {x y : tracks c} (ne : y ≠ x) (di : y ≠ h.mate d x) :
    Disjoint (halfComponent c d x) (halfComponent c d y) :=
  disjoint_left.mpr fun _ m k =>
    (h.ends.mp (show (y.val : ℂ) ∈ halfComponent c d x from (halfComponent_eq k m) ▸ base d y)).elim
      ne di

lemma active (P : tracks c → Prop) (move : ∀ d x, P x → P (h.mate d x))
    (x) (hx : P x) (y) : P y := by
  by_contra hy
  have transfer {d x y} (m : (y.val : ℂ) ∈ halfComponent c d x) : P x ↔ P y := by
    rcases h.ends.mp m with rfl|rfl
    · exact .rfl
    · exact ⟨move d x, fun k => h.twice d x ▸ move d _ k⟩
  let u (Q : tracks c → Prop) := ⋃ x : {x // Q x}, ⋃ d, halfComponent c d x.val
  let R := fun x => ¬P x
  have : Finite (tracks c) := h.finite
  have cl Q : IsClosed (u Q) :=
    isClosed_iUnion_of_finite (fun _ => isClosed_iUnion_of_finite fun d =>
      (h.halfComponent_regular d _).compact.isClosed)
  have inc {Q : tracks c → Prop} {d} {x} (m : Q x) : halfComponent c d x ⊆ u Q :=
    subset_iUnion₂_of_subset ⟨x, m⟩ d Subset.rfl
  have cover : c ⊆ u P ∪ u R := by
    have cover' d : half c d ⊆ u P ∪ u R := by
      intro z m
      obtain ⟨x, k⟩ := h.arches m
      exact (em (P x)).imp (fun s => inc s k) (fun s => inc s k)
    exact (union_halves c false).symm.subset.trans (union_subset (cover' _) (cover' _))
  obtain ⟨z, hz, j, k⟩ :=
    isPreconnected_closed_iff.mp h.pearl.smoothJordanCurve.connected.isPreconnected
    _ _ (cl P) (cl R) cover ⟨_, x.property, inc hx (base false x)⟩ ⟨_, y.property, inc hy (base false y)⟩
  obtain ⟨⟨a, pa⟩, d, m⟩ := mem_iUnion₂.mp j
  obtain ⟨⟨b, rb⟩, e, l⟩ := mem_iUnion₂.mp k
  change z ∈ halfComponent c d a at m
  change z ∈ halfComponent c e b at l
  rcases show e = d ∨ e = !d by cases e <;> cases d <;> decide with rfl|rfl
  · exact rb ((transfer ((halfComponent_eq l m) ▸ base _ b)).mp pa)
  · have real :=
      real_of_signedHeight_zero (dry_iff.mp ⟨halfComponent_sub m, other_side c d
            (halfComponent_sub l)⟩).2
    let t : tracks c := ⟨z.re, show (z.re : ℂ) ∈ c from real.symm ▸ hz⟩
    have t₁ : (t.val : ℂ) ∈ halfComponent c d a := real.symm ▸ m
    have t₂ : (t.val : ℂ) ∈ halfComponent c (!d) b := real.symm ▸ l
    exact rb ((transfer t₂).mpr ((transfer t₁).mp pa))

end TransverseCut

section

private theorem root_exists {f g : ℝ → ℂ}
    (cf : ContinuousOn f seg) (cg : ContinuousOn g seg)
    (sep : Disjoint (f '' seg) (g '' seg)) :
    ∃ r : C(ℝ × ℝ, ℂ), ∀ x ∈ seg, ∀ y ∈ seg,
      r (x, y) ≠ 0 ∧ r (x, y)^2 = f x - g y := by
  let p := projIcc (0 : ℝ) 1 zero_le_one
  let F : C(ℝ × ℝ, ℂ) := ⟨fun z => f (p z.1) - g (p z.2),
    ((cf.domRestrict.comp continuous_projIcc).comp continuous_fst).sub
    ((cg.domRestrict.comp continuous_projIcc).comp continuous_snd)⟩
  have ne (z) : F z ≠ 0 :=
    sub_ne_zero.mpr fun e => disjoint_left.mp sep
      (mem_image_of_mem _ (p z.1).property) ⟨_, (p z.2).property, e.symm⟩
  have hw : Complex.exp (Complex.log (F 0) / 2) ^ 2 = F 0 := by
    rw [pow_two, ← Complex.exp_add, add_halves, Complex.exp_log (ne _)]
  obtain ⟨r, ⟨-, e⟩, -⟩ :=
    (isCoveringMapOn_npow 2 (by norm_num)).existsUnique_continuousMap_lifts F hw ne
  refine ⟨r, fun x hx y hy => ?_⟩
  have k : r (x, y)^2 = f (p x) - g (p y) := congrFun e (x, y)
  refine ⟨fun h => ne (x, y) ((congrFun e (x, y)).symm.trans ?_), ?_⟩
  · simp [h]
  · simpa only [p, projIcc_of_mem _ hx, projIcc_of_mem _ hy] using k

private def slope (d) := Complex.reCLM + signedHeight d

private lemma slope_ne (d) {z : ℂ} (h : 0 ≤ signedHeight d (z ^ 2)) (ne : z ≠ 0) :
    slope d z ≠ 0 := by
  change z.re + signedHeight d z ≠ 0
  have p := Complex.normSq_pos.mpr ne
  rw [Complex.normSq_apply] at p
  intro e
  have q : (z.re + signedHeight d z) ^ 2 = 0 := by rw [e]; ring
  cases d <;>
    simp only [pow_two, signedHeight_false, signedHeight_true, Complex.mul_im] at h q e <;>
    nlinarith

private lemma same_end {q : ℝ → ℝ} (ct : Continuous q) (ne : ∀ x ∈ seg, q x ≠ 0) :
    0 < q 0 ↔ 0 < q 1 := by
  have k {x y} (hx : x ∈ seg) (hy : y ∈ seg) (h : 0 < q x) : 0 < q y := by
    by_contra! l
    obtain ⟨z, hz, e⟩ := isPreconnected_Icc.intermediate_value hy hx ct.continuousOn ⟨l, h.le⟩
    exact ne z hz e
  exact ⟨k seg_zero seg_one, k seg_one seg_zero⟩

/-- Two disjoint arcs in the closed half-plane ending at the axis do not define an interleaving. -/
theorem interleave (d) {f g : ℝ → ℂ}
    (cf : ContinuousOn f seg) (cg : ContinuousOn g seg)
    (sep : Disjoint (f '' seg) (g '' seg))
    (F : ∀ x ∈ seg, 0 ≤ signedHeight d (f x)) (G : ∀ y ∈ seg, 0 ≤ signedHeight d (g y))
    {x x' y y' : ℝ}
    (f₀ : f 0 = x) (f₁ : f 1 = x') (g₀ : g 0 = y) (g₁ : g 1 = y') :
    (y < x ↔ y < x') ↔ (y' < x ↔ y' < x') := by
  obtain ⟨r, R⟩ := root_exists cf cg sep
  let A i j := 0 < slope d (r (i, j))
  let B i j := 0 < slope (!d) (r (i, j))
  have nzA {j} (hj : j ∈ seg) {v : ℝ} (e : g j = v) :
      ∀ i ∈ seg, slope d (r (i, j)) ≠ 0 :=
    fun i hi => slope_ne d (by rw [(R i hi j hj).2, map_sub, e, signedHeight_real, sub_zero]; exact F i hi)
      (R i hi j hj).1
  have nzB {i} (hi : i ∈ seg) {u : ℝ} (e : f i = u) :
      ∀ j ∈ seg, slope (!d) (r (i, j)) ≠ 0 :=
    fun j hj => slope_ne _ (by
      rw [(R i hi j hj).2, signedHeight_not, map_sub, e, signedHeight_real, zero_sub, neg_neg]
      exact G j hj) (R i hi j hj).1
  have ax {j} (hj : j ∈ seg) {v : ℝ} (e : g j = v) : A 0 j ↔ A 1 j :=
    same_end (by fun_prop) (nzA hj e)
  have ay {i} (hi : i ∈ seg) {u : ℝ} (e : f i = u) : B i 0 ↔ B i 1 :=
    same_end (by fun_prop) (nzB hi e)
  have corner {i j} (hi : i ∈ seg) (hj : j ∈ seg)
      {u v : ℝ} (e : f i = u) (e' : g j = v) :
      v < u ↔ (A i j ↔ B i j) := by
    have sq (z : ℂ) : (z ^ 2).re = slope d z * slope (!d) z := by
      change _ = (z.re + signedHeight d z) * (z.re + signedHeight (!d) z)
      rw [signedHeight_not, pow_two, Complex.mul_re]
      cases d <;> simp only [signedHeight_false, signedHeight_true] <;> ring
    have eq : (r (i,j) ^ 2).re = u - v := by rw [(R i hi j hj).2, e, e']; rfl
    unfold A B
    rw [← sub_pos, ← eq, sq, mul_pos_iff]
    have n := nzA hj e' i hi
    have m := nzB hi e j hj
    clear * - n m
    grind
  rw [corner seg_zero seg_zero f₀ g₀, corner seg_one seg_zero f₁ g₀,
      corner seg_zero seg_one f₀ g₁, corner seg_one seg_one f₁ g₁,
      ax seg_zero g₀, ax seg_one g₁, ay seg_zero f₀, ay seg_one f₁]
  tauto

end

theorem TransverseCut.noncross (h : TransverseCut n c) (d) {x y}
    (ne : y ≠ x) (di : y ≠ h.mate d x) :
    (y < x ↔ y < h.mate d x) ↔ (h.mate d y < x ↔ h.mate d y < h.mate d x) := by
  obtain ⟨f, p, l, r, e⟩ := (h.surf d).pairedEnds_properArc (h.mate_connected d x)
  obtain ⟨g, q, l', r', e'⟩ := (h.surf d).pairedEnds_properArc (h.mate_connected d y)
  change f '' seg = halfComponent c d x at e
  change g '' seg = halfComponent c d y at e'
  refine interleave d p.embeddedArc.ct q.embeddedArc.ct ?_ ?_ ?_ l r l' r'
  · rw [e, e']; exact h.disjoint_arcs ne di
  · exact fun _ m => (halfComponent_sub (e.subset (mem_image_of_mem _ m))).2
  · exact fun _ m => (halfComponent_sub (e'.subset (mem_image_of_mem _ m))).2

theorem halfSpace_isotopy (d : Bool) {s t : Set ℂ}
    (a : ProperCurve ComplexPlane (halfSpace d) s) (b : ProperCurve ComplexPlane (halfSpace d) t)
    (ga : MeetsBoundary (halfSpace d) s) (gb : MeetsBoundary (halfSpace d) t)
    (same : ∀ z ∉ halfSpace d, s =ᶠ[𝓝 z] t)
    (pairs : ∀ x y, PairedEnds (halfSpace d) s x y → PairedEnds (halfSpace d) t x y) :
    IsotopicWithin ComplexPlane (halfSpace d) s t := by
  let z := pointAtHeight d 0 1
  have cp : IsCompact (insert z (s ∪ t)) := (a.compact.union b.compact).insert z
  obtain ⟨r, inc⟩ := cp.isBounded.subset_ball z
  let u := halfSpace d ∩ Metric.ball z r
  have sub : u ⊆ halfSpace d := inter_subset_left
  have basin : BoundedDomain u := boundedDomain_convex
    ((open_halfSpace d).inter Metric.isOpen_ball)
    ⟨z, show 0 < signedHeight d z by simp [z, signedHeight_pointAtHeight], inc (mem_insert _ _)⟩
    (((convex_Ioi _).linear_preimage (signedHeight d).toLinearMap).inter (convex_ball _ _))
    (Metric.isBounded_ball.subset inter_subset_right)
  have cut {v} (l : v ⊆ s ∪ t) (k : ProperCurve ComplexPlane (halfSpace d) v) :
      ProperCurve ComplexPlane u v :=
    ⟨k.toCompactCurve, k.ends.trans (Subset.antisymm (sdiff_subset_sdiff Subset.rfl sub)
      (fun _ h => ⟨h.1, fun m => h.2 ⟨m, inc (.inr (l h.1))⟩⟩))⟩
  have gr {v} (k : MeetsBoundary (halfSpace d) v) : MeetsBoundary u v :=
    fun _ h => (k _ h).mono (sdiff_subset_sdiff Subset.rfl sub)
  refine (match_properCurve basin (cut subset_union_left a) (cut subset_union_right b)
    (gr ga) (gr gb) ?_ ?_).mono sub
  · apply eventually_nhdsSet_iff_forall.mpr
    intro x hx
    by_cases m : x ∈ halfSpace d
    · have nx : x ∉ s ∪ t := fun l => hx ⟨m, inc (.inr l)⟩
      filter_upwards [(a.compact.union b.compact).isClosed.isOpen_compl.mem_nhds nx] with y ny
      exact propext ⟨fun h => (ny (.inl h)).elim, fun h => (ny (.inr h)).elim⟩
    exact same x m
  · intro x y k
    have off {p} (m : p ∈ s \ u) : p ∉ halfSpace d :=
      fun h => m.2 ⟨h, inc (.inr (.inl m.1))⟩
    have j := pairs x y ⟨⟨k.1.1, off k.1⟩, ⟨k.2.1.1, off k.symm.1⟩, k.2.2⟩
    exact ⟨sdiff_subset_sdiff Subset.rfl sub j.1, sdiff_subset_sdiff Subset.rfl sub j.2.1, j.2.2⟩

theorem TransverseCut.match_halves (h : TransverseCut n c) {c' : Set ℂ} (h' : TransverseCut n c')
    (tr : tracks c = tracks c')
    (pairs : ∀ d x y, PairedEnds (halfSpace d) (half c d) x y → PairedEnds (halfSpace d)
        (half c' d) x y) :
    IsotopicWithin ComplexPlane (puncturedPlane n) c c' := by
  have side (d) : IsotopicWithin ComplexPlane (halfSpace d) (half c d) (half c' d) := by
    refine halfSpace_isotopy d (h.surf d) (h'.surf d) (h.grounded d) (h'.grounded d) ?_ (pairs d)
    obtain ⟨δ, p, u⟩ := h.uniform
    obtain ⟨δ', p', u'⟩ := h'.uniform
    intro z nz
    have b := lt_of_le_of_lt (le_of_not_gt nz) (lt_min p p')
    filter_upwards [((signedHeight d).continuous.tendsto z).eventually (gt_mem_nhds b)] with y by'
    apply propext
    change (y ∈ c ∧ 0 ≤ signedHeight d y) ↔ (y ∈ c' ∧ 0 ≤ signedHeight d y)
    by_cases m : 0 ≤ signedHeight d y
    · have e : |y.im| < min δ δ' := by rw [← abs_signedHeight d, abs_of_nonneg m]; exact by'
      rw [u y (lt_min_iff.mp e).1, u' y (lt_min_iff.mp e).2, tr]
    · simp only [m, and_false]
  have one := (side false).union (other_side c false)
  have two := (side true).union (other_side c' true)
  rw [union_halves, union_comm] at one
  rw [union_halves] at two
  exact (one.mono (halfSpace_subset_puncturedPlane n false)).trans
    (two.mono (halfSpace_subset_puncturedPlane n true))

end PageCuts

end

end OAI.Geometry.ExoticSphere
