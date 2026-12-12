import OAI.Geometry.ExoticSphere.AnnularWords.AngularCoordinates
import OAI.Geometry.Skein.FramedCurve.Arcs
import OAI.Geometry.Skein.FramedFamily.FramedPoints
import OAI.Geometry.Skein.FramedFamily.IsotopyStability

/-!
Matching orientation signs lets a diffeomorphism carry one finite framed configuration to another in
a plane chart or on the torus.
-/

/-! ## Moving finite framed configurations in a chart or on a torus -/

namespace OAI.Geometry.Tangle.FramedPoints

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Manifold.TangentOrientation
open Set Function Filter _root_.Topology
open Skein Skein.TangleCategory Skein.FramedFamily

variable {Y : Manifold.Collars.OrientedManifold 2} {p q : Configuration Y}

def sign (p : Configuration Y) (hand : Bool) (x : Y.X) : Bool :=
  if positiveAt p x then hand else !hand

lemma count_sign (p : Configuration Y) (hand b : Bool) :
    2 * (Fintype.card {i : ↥p.sites // sign p hand i = b} : ℤ) =
      p.sites.card + (if hand = b then charge p else -charge p) := by
  let c : Y.X → ℤ := fun x => if positiveAt p x then 1 else -1
  have cs : ∑ i : ↥p.sites, c i = charge p := by
    change ∑ i ∈ p.sites.attach, _ = _
    exact Finset.sum_attach p.sites c
  let s : ℤ := if hand = b then 1 else -1
  rw [Fintype.card_subtype, ← Finset.sum_boole, Finset.mul_sum]
  have e (i : ↥p.sites) :
      2 * (if sign p hand i = b then (1 : ℤ) else 0) = 1 + s * c i := by
    unfold c s sign
    cases hand <;> cases b <;> cases positiveAt p i <;> decide
  simp_rw [e]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, cs]
  by_cases h : hand = b <;> simp [s, h]

lemma sign_true (p : Configuration Y) (x : Y.X) : sign p true x = positiveAt p x := by
  unfold sign; cases positiveAt p x <;> rfl

lemma exists_sign_preserving_equiv (hand : Bool)
    (card : p.sites.card = q.sites.card)
    (cost : charge q = cond hand (charge p) (-charge p)) :
    ∃ e : ↥p.sites ≃ ↥q.sites, ∀ i : ↥p.sites, sign p hand i = positiveAt q (e i) := by
  let f (i : ↥p.sites) := sign p hand i
  let g (i : ↥q.sites) := sign q true i
  have eq (b : Bool) :
      Fintype.card {i // f i = b} = Fintype.card {j // g j = b} := by
    suffices 2 * (Fintype.card {i // f i = b} : ℤ) = 2 * Fintype.card {j // g j = b} by omega
    unfold f g
    rw [count_sign, count_sign, cost, card]
    cases hand <;> cases b <;> simp
  let efib (b : Bool) : {i // f i = b} ≃ {j // g j = b} :=
    Fintype.equivOfCardEq (eq b)
  refine ⟨.ofFiberEquiv efib, fun i =>
    (Equiv.ofFiberEquiv_map efib i).symm.trans (sign_true ..)⟩

section Orientation

def siteOrientation (p : Configuration Y) (hand : Bool) (x : Y.X) (m : x ∈ p.sites) :=
  map (p.atSite x m) 2 ((cond hand Y.orientation Y.orientation.neg).field x)

lemma siteOrientation_eq (p : Configuration Y) (hand : Bool) (x : Y.X) (m : x ∈ p.sites) :
    siteOrientation p hand x m = cond (sign p hand x) (standardOrientation 2)
      (-(standardOrientation 2)) := by
  classical
  have e :
      siteOrientation p true x m = cond (positiveAt p x) (standardOrientation 2)
        (-(standardOrientation 2)) := by
    cases h : positiveAt p x
    · refine (Orientation.eq_or_eq_neg _ (standardOrientation 2)
          (by simp [Skein.Euclidean])).resolve_left ?_
      intro u
      have : positiveAt p x = true := by rw [positiveAt,decide_eq_true_eq]; exact ⟨m,u⟩
      cases h.symm.trans this
    · rw [positiveAt, decide_eq_true_eq] at h
      exact h.choose_spec
  cases hand
  · rw [show siteOrientation p false x m = -siteOrientation p true x m from map_neg _ _, e]
    unfold sign
    cases positiveAt p x
    · exact neg_neg (standardOrientation 2)
    · rfl
  · rwa [sign_true]

abbrev coordinates := ℝ × ℝ

abbrev planeModel :=
  Manifold.Orientation.VectorSpace coordinates (Manifold.Orientation.finrank_eq_of_basis
      Manifold.Orientation.pairBasis)

abbrev planeOrientation := Manifold.Orientation.basisOrientation Manifold.Orientation.pairBasis

/-- Pulled-back frame at a site, carrying the chart derivative. -/
structure LocalFrame (p : Configuration Y) (j : coordinates → Y.X) (hand : Bool)
    (a : coordinates) where
  equiv : coordinates ≃L[ℝ] Skein.Euclidean 2
  pullback_eq : pullFrame planeModel (B := Y.toOpenManifold) j p.w a = equiv.toContinuousLinearMap
  positive : map equiv 2 Manifold.Orientation.pairBasis.orientation =
    cond (sign p hand (j a)) (standardOrientation 2) (-(standardOrientation 2))

def localFrame (p : Configuration Y) {j : coordinates → Y.X} {hand : Bool}
    (pos : Manifold.Orientation.PreservesOrientation planeOrientation
        (cond hand Y.orientation Y.orientation.neg) j)
    {a : coordinates} (m : j a ∈ p.sites) : LocalFrame p j hand a where
  equiv := (AtlasOrientation.derivativeEquiv (pos.regular a)).trans (p.atSite _ m)
  pullback_eq := by rw [pullFrame_eq,FramedPoints.w,dite_eq_left m]; rfl
  positive := by
    rw [show Manifold.Orientation.pairBasis.orientation = planeOrientation.field a from rfl,
        ← map_trans]
    exact (congrArg (map _ 2) (pos.preserves a)).trans (siteOrientation_eq _ _ _ m)

open Module in
lemma frame_det {j k : coordinates → Y.X} {hand : Bool} {a b : coordinates}
    (A : LocalFrame p j hand a) (B : LocalFrame q k true b)
    (h : sign p hand (j a) = positiveAt q (k b)) :
    0 < (A.equiv.trans B.equiv.symm).toContinuousLinearMap.det := by
  have e :
      map (A.equiv.trans B.equiv.symm) 2 Manifold.Orientation.pairBasis.orientation =
        Manifold.Orientation.pairBasis.orientation := by
    rw [← map_trans, A.positive, h, ← sign_true q, ← B.positive, map_symm,
      Equiv.symm_apply_apply]
  rwa [Manifold.Orientation.RightFirst.shift_basis,
      Basis.orientation_comp_linearEquiv_eq_iff_det_pos] at e

end Orientation

lemma frames_of_sites {k : Y.X → Y.X}
    (ik : Injective k) (e : ↥p.sites ≃ ↥q.sites)
    (h : ∀ i : ↥p.sites, k i = (e i : Y.X))
    (d : ∀ i : ↥p.sites, pullFrame Y.toOpenManifold k q.w i = p.w i) :
    pullFrame Y.toOpenManifold k q.w = p.w := by
  funext x
  by_cases hx : x ∈ p.sites
  · exact d ⟨x, hx⟩
  have hy : k x ∉ q.sites := by
    intro hy
    obtain ⟨i, hi⟩ := e.surjective ⟨k x, hy⟩
    have hix : (i : Y.X) = x := by apply ik; rw [h,hi]
    exact hx (hix ▸ i.property)
  rw [pullFrame_eq, FramedPoints.w, dite_eq_right hy, FramedPoints.w, dite_eq_right hx]
  rfl

lemma isotopy_positive (r : CompactIsotopy Y.toOpenManifold)
    (v : Orientation.Field Y.toOpenManifold) :
    Manifold.Orientation.PreservesOrientation v v (r.f 1) :=
  letI : PreconnectedSpace R.X := inferInstanceAs (PreconnectedSpace ℝ)
  Manifold.Orientation.PreservesOrientation.along (P := R) (fun t => r.f t) isPreconnected_univ
    (fun _ _ _ => r.smooth _) (fun t _ x => r.localDiffeoAt t x)
    (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) (by rw [r.start]; exact .identity _)

lemma frame_commutes {j₁ j₂ : coordinates → Y.X} {hand : Bool} {x y : coordinates}
    (A : LocalFrame p j₁ hand x) (B : LocalFrame q j₂ true y)
    (hj₁ : LocalDiffeoAt planeModel Y.toOpenManifold j₁ x)
    (hj₂ : LocalDiffeoAt planeModel Y.toOpenManifold j₂ y)
    {f : Y.X → Y.X} (hf : LocalDiffeoAt Y.toOpenManifold Y.toOpenManifold f (j₁ x))
    {r : coordinates → coordinates} (hr : LocalDiffeoAt planeModel planeModel r x)
    (er : r x = y)
    (dr : derivAt planeModel planeModel r x = (A.equiv.trans B.equiv.symm).toContinuousLinearMap)
    (sq : f ∘ j₁ =ᶠ[𝓝 x] j₂ ∘ r) :
    f (j₁ x) = j₂ y ∧ pullFrame Y.toOpenManifold f q.w (j₁ x) = p.w (j₁ x) := by
  subst y
  refine ⟨sq.eq_of_nhds, hj₁.cancel.mp ?_⟩
  rw [hj₁.smoothAt.pullFrame_comp hf.smoothAt, pullFrame_germ _ sq,
    ← hr.smoothAt.pullFrame_comp hj₂.smoothAt, A.pullback_eq, pullFrame_eq, B.pullback_eq, dr]
  exact ContinuousLinearMap.ext fun _ => B.equiv.apply_symm_apply _

/-- Realization in a single chart. First apply the involution `k` of the appropriate sign, then
an ambient isotopy. -/
theorem exists_framed_diffeomorphism (hand : Bool)
    {j : coordinates → Y.X} (pos : Manifold.Orientation.PreservesOrientation planeOrientation
        Y.orientation j)
    {U : Set coordinates} (op : IsOpen U) (conn : IsPreconnected U) (inj : InjOn j U)
    {k : Y.X → Y.X} (iv : Involutive k)
    (pk : Manifold.Orientation.PreservesOrientation Y.orientation
        (cond hand Y.orientation Y.orientation.neg) k)
    (cover₁ : ∀ i : ↥p.sites, k i ∈ j '' U)
    (cover₂ : ∀ i : ↥q.sites, (i : Y.X) ∈ j '' U)
    (e : ↥p.sites ≃ ↥q.sites)
    (signs : ∀ i : ↥p.sites, sign p hand i = positiveAt q (e i)) :
    ∃ s : CompactIsotopy Y.toOpenManifold, s.Within (j '' U) ∧
      (∀ i : ↥p.sites, s.f 1 (k i) = (e i : Y.X)) ∧
      pullFrame Y.toOpenManifold (s.f 1 ∘ k) q.w = p.w := by
  have sel (i : ↥p.sites) : ∃ x ∈ U, (k ∘ j) x = i := by
    obtain ⟨x, hx, h⟩ := cover₁ i
    exact ⟨x, hx, by rw [comp_apply, h, iv]⟩
  have sel' (i : ↥p.sites) : ∃ y ∈ U, j y = e i := cover₂ (e i)
  choose x hx ex using sel
  choose y hy ey using sel'
  have px := pos.comp pk
  let A (i : ↥p.sites) := localFrame p px (a := x i) (by rw [ex]; exact i.property)
  let B (i : ↥p.sites) :=
    localFrame q (hand := true) pos (a := y i) (by rw [ey]; exact (e i).property)
  let D (i : ↥p.sites) : coordinates →L[ℝ] coordinates := (A i).equiv.trans (B i).equiv.symm
  have dpos (i : ↥p.sites) : 0 < (D i).det :=
    frame_det (A i) (B i) (by rw [ex, ey]; exact signs i)
  have ix : Injective x := by
    intro i i' h; apply Subtype.ext; rw [←ex, ←ex, h]
  have iy : Injective y := by
    intro i i' h; apply e.injective; apply Subtype.ext; rw [←ey, ←ey, h]
  obtain ⟨r, hr, dr⟩ :=
    AffineGerms.move (by simp [coordinates]) op conn x y ix iy hx hy D dpos
  obtain ⟨s, hs, es⟩ :=
    hr.through (B := Y.toOpenManifold) op Subset.rfl (fun _ _ => pos.regular _) inj
  let f := s.f 1 ∘ k
  have pf :
      Manifold.Orientation.PreservesOrientation Y.orientation
        (cond hand Y.orientation Y.orientation.neg) f :=
    pk.comp (isotopy_positive s _)
  have good (i : ↥p.sites) :
      f i = (e i : Y.X) ∧ pullFrame Y.toOpenManifold f q.w i = p.w i := by
    rw [←ey, ←ex]
    apply frame_commutes (A i) (B i) (px.regular _) (pos.regular _) (pf.regular _)
      (r := r.f 1) (r.localDiffeoAt 1 _) (dr i).1 (dr i).2.1
    filter_upwards [op.mem_nhds (hx i)] with z hz
    exact (congrArg (s.f 1) (iv (j z))).trans (es 1 z hz)
  exact ⟨s, hs, fun i => (good i).1, frames_of_sites ((s.f 1).injective.comp iv.injective)
    e (fun i => (good i).1) (fun i => (good i).2)⟩

variable (M : ExoticSphere.AnnularWords.Models)

def openSquare : Set coordinates := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1

private lemma exists_covering_arc (t : Set Circle) (h : t.Finite) :
    ∃ f : ℝ → Circle, Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
      Manifold.Orientation.circleOrientation f ∧
      InjOn f (Ioo 0 1) ∧ t ⊆ f '' (Ioo 0 1) := by
  have many : (FramedCurve.spin '' Ioc 0 1).Infinite :=
    (Ioc_infinite zero_lt_one).image FramedCurve.spin_bij.injOn
  have free : ∃ a, a ∉ t := by
    by_contra! hall
    exact many (h.subset (fun x _ => hall x))
  obtain ⟨a, ha⟩ := free
  let b := a / FramedCurve.spin 1
  refine ⟨_, FramedCurve.spin_positive.comp (Manifold.Orientation.positive_rotation b), ?_, ?_⟩
  · exact fun _ hx _ hy e => FramedCurve.spin_bij.injOn (Ioo_subset_Ioc_self hx)
      (Ioo_subset_Ioc_self hy) (mul_left_cancel e)
  · intro x hx
    obtain ⟨y, hy, e⟩ := FramedCurve.spin_bij.surjOn (mem_univ (b⁻¹ * x))
    have et : b * FramedCurve.spin y = x := by rw [e,mul_inv_cancel_left]
    have hne : y ≠ 1 := by
      rintro rfl
      exact ha (by rwa [← et, div_mul_cancel] at hx)
    exact ⟨y, ⟨hy.1, hy.2.lt_of_ne hne⟩, et⟩

lemma exists_covering_torus_chart (t : Set M.torus.X) (h : t.Finite) :
    ∃ j : coordinates → M.torus.X,
      Manifold.Orientation.PreservesOrientation planeOrientation M.torus.orientation j ∧
        InjOn j openSquare ∧ t ⊆ j '' openSquare := by
  obtain ⟨f, pf, fi, fc⟩ := exists_covering_arc _ (h.image Prod.fst)
  obtain ⟨g, pg, gi, gc⟩ := exists_covering_arc _ (h.image Prod.snd)
  have clock :
      Manifold.Orientation.PreservesOrientation planeOrientation
        (Manifold.Orientation.leftFirst Manifold.Orientation.realOrientation
          Manifold.Orientation.realOrientation) id :=
    (Manifold.Orientation.positive_axis_prod Manifold.Orientation.realBasis Manifold.Orientation.realBasis).inverse (fun _ => rfl) surjective_id
  have sw :
      Manifold.Orientation.PreservesOrientation planeOrientation
        (Manifold.Orientation.rightFirst Manifold.Orientation.realOrientation
          Manifold.Orientation.realOrientation) Prod.swap := by
    have hsw :=
      clock.comp (Manifold.Orientation.positive_swap_head_tail Manifold.Orientation.realOrientation
          Manifold.Orientation.realOrientation)
    exact hsw
  refine ⟨fun z => (f z.2, g z.1), by rw [M.torus_dir]; exact sw.comp (pf.prod pg), ?_, ?_⟩
  · exact fun _ hx _ hy e => Prod.ext (gi hx.1 hy.1 (congrArg Prod.snd e))
      (fi hx.2 hy.2 (congrArg Prod.fst e))
  · intro z hz
    obtain ⟨y, hy, ey⟩ := fc (mem_image_of_mem Prod.fst hz)
    obtain ⟨x, hx, ex⟩ := gc (mem_image_of_mem Prod.snd hz)
    exact ⟨(x, y), ⟨hx, hy⟩, Prod.ext ey ex⟩

private lemma torus_involution (hand : Bool) :
    ∃ k : M.torus.X → M.torus.X, Involutive k ∧
      Manifold.Orientation.PreservesOrientation M.torus.orientation
        (cond hand M.torus.orientation M.torus.orientation.neg) k := by
  cases hand
  · refine ⟨Prod.map Inv.inv id, fun z => Prod.ext (inv_inv z.1) rfl, ?_⟩
    have h :=
      Manifold.Orientation.negative_reflect_circ.prod
        (Manifold.Orientation.PreservesOrientation.identity Manifold.Orientation.circleOrientation)
    rw [Manifold.Orientation.rightFirst_neg_left] at h
    rw [M.torus_dir]
    exact h
  · exact ⟨id, fun _ => rfl, Manifold.Orientation.PreservesOrientation.identity _⟩

theorem exists_torus_diffeomorphism (p q : Configuration M.torus) (hand : Bool)
    (card : p.sites.card = q.sites.card)
    (cost : charge q = cond hand (charge p) (-charge p)) :
    ∃ f : M.torus.X → M.torus.X,
      Manifold.Orientation.PreservesOrientation M.torus.orientation
        (cond hand M.torus.orientation M.torus.orientation.neg) f ∧
      Bijective f ∧ pullFrame M.torus.toOpenManifold f q.w = p.w := by
  obtain ⟨e, se⟩ := exists_sign_preserving_equiv hand card cost
  obtain ⟨k, iv, pk⟩ := torus_involution M hand
  obtain ⟨j, pos, inj, c⟩ := exists_covering_torus_chart M _
    ((p.sites.finite_toSet.image k).union q.sites.finite_toSet)
  have op : IsOpen openSquare := isOpen_Ioo.prod isOpen_Ioo
  have conn : IsPreconnected openSquare := isPreconnected_Ioo.prod isPreconnected_Ioo
  obtain ⟨s, _, _, h⟩ := exists_framed_diffeomorphism hand pos op conn inj iv pk
    (fun i => c (.inl (mem_image_of_mem k i.property)))
    (fun i => c (.inr i.property)) e se
  exact ⟨_, pk.comp (isotopy_positive s _), (s.f 1).bijective.comp iv.bijective, h⟩

end

end OAI.Geometry.Tangle.FramedPoints
