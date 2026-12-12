import OAI.Geometry.Manifold.MulticurveEndpoints
import OAI.Geometry.Manifold.RegularCurves
import OAI.Topology.GermGluing

/-!
Normal charts extend a transport along an embedded planar arc to a neighborhood of the arc.
-/

namespace OAI.Geometry.Manifold.PlanarIsotopy

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Skein.FramedFamily Skein.FramedCurve
open Set Function Filter
open scoped _root_.Manifold ContDiff _root_.Topology

/-- Oriented tube using ambient plane coordinates. -/
def normalChart (f : ℝ → ℂ) (z : ℂ) :=
 f z.re + z.im • (Complex.I * deriv f z.re)

lemma normalChart_center (f : ℝ → ℂ) (t : ℝ) : normalChart f t = f t := by simp [normalChart]

variable {f g : ℝ → ℂ} {t : ℝ}

lemma normalChart_germ (e : f =ᶠ[𝓝 t] g) : normalChart f =ᶠ[𝓝 (t : ℂ)] normalChart g := by
 have h : Tendsto Complex.re (𝓝 (t : ℂ)) (𝓝 t) := Complex.continuous_re.continuousAt
 filter_upwards [h.eventually e, h.eventually e.deriv] with z hz hd
 rw [normalChart, normalChart, hz, hd]

lemma normalChart_localDiffeoAt (r : ImmersionAt R ComplexPlane f t) :
    Skein.FramedFamily.LocalDiffeoAt ComplexPlane ComplexPlane (normalChart f) (t : ℂ) := by
 have near : ∀ᶠ x in 𝓝 t, ContDiffAt ℝ ∞ f x := r.smoothAt.mono fun _ h => h.contDiffAt
 have deriv_sm {x} (h : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (deriv f) x :=
    (h.fderiv_right (by simp)).clm_apply contDiffAt_const
 have s : SmoothAt ComplexPlane ComplexPlane (normalChart f) (t : ℂ) := by
   have h : Tendsto Complex.re (𝓝 (t : ℂ)) (𝓝 t) := Complex.continuous_re.continuousAt
   change ∀ᶠ z : ℂ in 𝓝 (t : ℂ), ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (normalChart f) z
   filter_upwards [h.eventually near] with z hz
   change ContDiffAt ℝ ∞ f z.re at hz
   exact ((hz.comp z Complex.reCLM.contDiff.contDiffAt).add
      (Complex.imCLM.contDiff.contDiffAt.smul
        (contDiffAt_const.mul ((deriv_sm hz).comp z Complex.reCLM.contDiff.contDiffAt)))).contMDiffAt
 apply s.localDiffeoAt_inj _ rfl
 have m : DifferentiableAt ℝ (fun z : ℂ => Complex.I * deriv f z.re) (t : ℂ) :=
   (contDiffAt_const.mul ((deriv_sm near.self_of_nhds).comp
       (t:ℂ) Complex.reCLM.contDiff.contDiffAt)).differentiableAt (by simp)
 have has := (((near.self_of_nhds.differentiableAt (by simp)).hasDerivAt.hasFDerivAt).comp
    (t : ℂ) Complex.reCLM.hasFDerivAt).add (Complex.imCLM.hasFDerivAt.smul m.hasFDerivAt)
 have nz : deriv f t ≠ 0 := by
   have j : Injective (fderiv ℝ f t) := by
     rw [← mfderiv_eq_fderiv]
     exact r.inj
   exact fun z => one_ne_zero (j (z.trans (map_zero _).symm))
 have eval (v : ℂ) :
     derivAt ComplexPlane ComplexPlane (normalChart f) (t : ℂ) v = v * deriv f t := by
   rw [show derivAt ComplexPlane ComplexPlane (normalChart f) (t : ℂ) =
       _ from mfderiv_eq_fderiv.trans has.fderiv]
   simp
   change (v.re : ℂ) * _ + (v.im : ℂ) * (Complex.I * deriv f t) = _
   rw [← mul_assoc, ← add_mul, Complex.re_add_im]
 change Injective (fun v : ℂ => (derivAt ComplexPlane ComplexPlane (normalChart f) (t : ℂ) v : ℂ))
 exact fun x y k => mul_right_cancel₀ nz ((eval x).symm.trans (k.trans (eval y)))

lemma normalChart_chart (r : EmbeddedArc ComplexPlane .edge f) :
    ∃ a : Topology.Schoenflies.SmoothCurves.PlaneChart, (a : ℂ → ℂ) = normalChart f ∧
      ∀ t ∈ seg, (t : ℂ) ∈ a.source := by
 have cp : IsCompact ((↑) '' seg : Set ℂ) :=
   isCompact_Icc.image Complex.continuous_ofReal
 have loc : ∀ z ∈ ((↑) '' seg : Set ℂ), PlanarIsotopy.LocalDiffeoAt (normalChart f) z := by
   rintro _ ⟨t, m, rfl⟩
   exact normalChart_localDiffeoAt (r.reg t m)
 have inj : InjOn (normalChart f) ((↑) '' seg : Set ℂ) := by
   rintro _ ⟨v, m, rfl⟩ _ ⟨w, n, rfl⟩ e
   rw [normalChart_center, normalChart_center] at e
   rw [r.inj m n e]
 obtain ⟨a, l, e⟩ := LocalDiffeomorphism.exists_partialDiffeomorph_of_isCompact cp _
      (fun z => loc _ z.property) inj
 exact ⟨a, e, fun _ m => l ⟨_, m, rfl⟩⟩

/-- Extend prescribed transport on an arc into a neighborhood. Where the parameters already
agree we get identity as germ. -/
lemma arc_transport (r : EmbeddedArc ComplexPlane .edge f) (p : EmbeddedArc ComplexPlane .edge g) :
    ∃ F : ℂ → ℂ, (∀ x ∈ f '' seg, PlanarIsotopy.LocalDiffeoAt F x) ∧
      (∀ t ∈ seg, F (f t) = g t) ∧
      ∀ t ∈ seg, f =ᶠ[𝓝 t] g → F =ᶠ[𝓝 (f t)] id := by
 obtain ⟨a, e, l⟩ := normalChart_chart r
 have center (t : ℝ) : a (t : ℂ) = f t := (congrFun e _).trans (normalChart_center _ t)
 have tar {t} (m : t ∈ seg) : f t ∈ a.target :=
    center t ▸ a.mem_target (l t m)
 have back {t} (m : t ∈ seg) : a.symm (f t) = (t : ℂ) := by
    rw [← center]; exact a.symm_apply_apply (l t m)
 refine ⟨normalChart g ∘ a.symm, ?_, fun t m => by rw [comp_apply, back m, normalChart_center], ?_⟩
 · rintro _ ⟨t, m, rfl⟩
   have h : PlanarIsotopy.LocalDiffeoAt (normalChart g) (a.symm (f t)) := by
     rw [back m]
     exact normalChart_localDiffeoAt (p.reg t m)
   exact (a.symm.isLocalDiffeomorphAt _ _ _ (tar m)).comp _ _ h
 · intro t m germ
   have h : Tendsto a.symm (𝓝 (f t)) (𝓝 (t : ℂ)) :=
      (back m) ▸ a.symm.toOpenPartialHomeomorph.continuousAt (tar m)
   filter_upwards [h.eventually (normalChart_germ germ.symm),
     a.open_target.mem_nhds (tar m)] with x hx k
   exact hx.trans ((congrFun e _).symm.trans (a.apply_symm_apply k))

lemma imm_dim_of_open {m n} {A : OpenManifold m} {B : OpenManifold n}
    {j : A.X → B.X} {x} (r : ImmersionAt A B j x) (le : 𝓝 (j x) ≤ map j (𝓝 x)) :
    m = n := by
 obtain ⟨g, s, l⟩ := r.ret
 have back : j ∘ g =ᶠ[𝓝 (j x)] id :=
    le ((show ∀ᶠ y in map j (𝓝 x), j (g y) = y from
        l.mono (fun _ e => congrArg j e)))
 have z : g (j x) = x := l.eq_of_nhds
 apply LocalDiffeoAt.dim (f := j) (x := x) (A := A) (B := B)
 apply r.smoothAt.localDiffeoAt
 refine ⟨r.inj, fun v => ⟨derivAt B A g (j x) v, ?_⟩⟩
 have m : SmoothAt A B j (g (j x)) := by rw [z]; exact r.smoothAt
 have dEq := m.d_comp s
 rw [z, d_congr (A := B) (B := B) back, d_id] at dEq
 exact DFunLike.congr_fun dEq.symm v

lemma curve_not_interior {n} {A : OpenManifold n} {s x} (dim : n ≠ 1) (h : LocallyEmbedded A s x) :
    x ∉ interior s := by
 intro hx
 have e := nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hx)
 rcases h with ⟨a,t,rfl,m,k⟩|⟨a,t,rfl,m,k⟩
 · exact dim (imm_dim_of_open m (k.trans e).ge).symm
 · exact dim (imm_dim_of_open m ((k.trans e).ge.trans
       (map_mono nhdsWithin_le_nhds))).symm

lemma curve_hole {u s : Set ℂ} (h : CompactCurve ComplexPlane s) (op : IsOpen u) (ne : u.Nonempty) :
    (u \ s).Nonempty :=
   sdiff_nonempty.mpr fun sub =>
     let ⟨x, p⟩ := ne
     curve_not_interior (by decide) (h.curve _ (sub p)) ((interior_maximal sub op) p)

end

end OAI.Geometry.Manifold.PlanarIsotopy

namespace OAI.Geometry.Manifold.PlanarIsotopy

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Skein.FramedFamily Skein.FramedCurve
open Set Function Filter
open scoped _root_.Manifold ContDiff _root_.Topology

local instance : T2Space ComplexPlane.X := inferInstanceAs (T2Space ℂ)

variable {u s t : Set ℂ}

private lemma aligned {f g : ℝ → ℂ} (p : ProperArc ComplexPlane u f)
    (q : ProperArc ComplexPlane u g)
    (l : f 0 = g 0) (r : f 1 = g 1)
    (same : (f '' seg) =ᶠ[𝓝 (f 0)] (g '' seg) ∧
            (f '' seg) =ᶠ[𝓝 (f 1)] (g '' seg)) :
    ∃ j : ℝ → ℂ, ProperArc ComplexPlane u j ∧ j '' seg = g '' seg ∧
      f =ᶠ[𝓝 0] j ∧ f =ᶠ[𝓝 1] j := by
 have e0 (a : ℝ) (m : a ∈ seg) (eq : f a = g a)
     (e : (f '' seg) =ᶠ[𝓝 (f a)] (g '' seg)) :
     map f (𝓝[seg] a) ≤ map g (𝓝[seg] a) :=
   ((p.embeddedArc.map_span m).trans ((nhdsWithin_eq_iff_eventuallyEqSet.mpr e).trans
       ((congrArg (fun x => 𝓝[g '' seg] x) eq).trans (q.embeddedArc.map_span m).symm))).le
 obtain ⟨j, c, x, y, k, h, e, d⟩ := q.embeddedArc.immersedArc.ends
    (p.embeddedArc.reg 0 seg_zero) (p.embeddedArc.reg 1 seg_one) l r
    (seg_nhds_zero ▸ e0 0 seg_zero l same.1)
    (seg_nhds_one ▸ e0 1 seg_one r same.2)
 have bij := profile_seg x y
 have eq : j '' seg = g '' seg := by rw [k.image_eq,image_comp,bij.image_eq]
 have rj : EmbeddedArc ComplexPlane .edge j :=
    ⟨h, (q.embeddedArc.inj.comp bij.injOn bij.mapsTo).congr k.symm⟩
 exact ⟨j, q.properCurve.properArc_of_edge rj eq, eq, e.symm, d.symm⟩

private structure LocalCurveMatching (u t c : Set ℂ) (F : ℂ → ℂ) : Prop where
 loc : ∀ x ∈ c, PlanarIsotopy.LocalDiffeoAt F x
 inj : InjOn F c
 preservesInterior : ∀ x ∈ c, F x ∈ u ↔ x ∈ u
 range : MapsTo F c t
 near : F =ᶠ[𝓝ˢ (c ∩ uᶜ)] id
 fills : ∀ z ∈ F '' c, F '' c = connectedComponentIn t z

private lemma LocalCurveMatching.congr {c} {F G} (h : LocalCurveMatching u t c F)
    (e : G =ᶠ[𝓝ˢ c] F) :
    LocalCurveMatching u t c G := by
 have k : EqOn G F c := fun _ x => (e.filter_mono (nhds_le_nhdsSet x)).eq_of_nhds
 exact ⟨fun _ x => IsLocalDiffeomorphAt.congr (h.loc _ x) (e.filter_mono (nhds_le_nhdsSet x)),
    h.inj.congr k.symm, fun x m => by rw [k m]; exact h.preservesInterior x m,
    fun _ m => by rw [k m]; exact h.range m,
    (e.filter_mono (nhdsSet_mono inter_subset_left)).trans h.near,
    by rw [k.image_eq]; exact h.fills⟩

private lemma fit_part
    (a : ProperCurve ComplexPlane u s) (b : ProperCurve ComplexPlane u t) (ga : MeetsBoundary u s)
    (same : s =ᶠ[𝓝ˢ uᶜ] t)
    (pairs : ∀ x y, PairedEnds u s x y → PairedEnds u t x y)
    {c} (hc : c ∈ connectedComponentIn s '' s) : ∃ F, LocalCurveMatching u t c F := by
 obtain ⟨f, p, rfl⟩ := a.meetsBoundary_piece ga hc
 have sub : f '' seg ⊆ s := by
    obtain ⟨_, _, e⟩ := hc
    rw [← e]; exact connectedComponentIn_subset _ _
 obtain ⟨g, q, l, r, eq⟩ := b.pairedEnds_properArc (pairs _ _ (p.pairedEnds sub))
 have sub' : g '' seg ⊆ t := by rw [eq]; exact connectedComponentIn_subset _ _
 have germ {z} (m : z ∈ f '' seg) (n : z ∈ g '' seg) (d : z ∉ u) :
     (f '' seg) =ᶠ[𝓝 z] (g '' seg) := by
   rw [a.eq_component p.properCurve p.embeddedArc.connected.isPreconnected m sub,
       b.eq_component q.properCurve q.embeddedArc.connected.isPreconnected n sub']
   exact (a.toCompactCurve.component_germ (sub m)).symm.trans
     ((same.filter_mono (nhds_le_nhdsSet (show z ∈ uᶜ from d))).trans
       (b.toCompactCurve.component_germ (sub' n)))
 obtain ⟨j, h, e, k, w⟩ := aligned p q l.symm r.symm
   ⟨germ ⟨_, seg_zero, rfl⟩ ⟨_, seg_zero, l⟩ p.left,
    germ ⟨_, seg_one, rfl⟩ ⟨_, seg_one, r⟩ p.right⟩
 obtain ⟨F, loc, act, id⟩ := arc_transport p.embeddedArc h.embeddedArc
 have img : F '' (f '' seg) = g '' seg := by
    rw [← image_comp, ← e]
    exact image_congr (fun x m => act x m)
 refine ⟨_, loc, ?_, ?_, mapsTo_iff_image_subset.mpr (by rw [img]; exact sub'), ?_, ?_⟩
 · rintro _ ⟨x, m, rfl⟩ _ ⟨y, n, rfl⟩ d
   rw [act x m, act y n] at d
   rw [h.embeddedArc.inj m n d]
 · rintro _ ⟨x, m, rfl⟩
   rw [act x m]
   rcases m.1.eq_or_lt with rfl|lo
   · exact iff_of_false h.left p.left
   rcases m.2.eq_or_lt with rfl|hi
   · exact iff_of_false h.right p.right
   exact iff_of_true (h.maps ⟨lo, hi⟩) (p.maps ⟨lo, hi⟩)
 · change F =ᶠ[𝓝ˢ (f '' seg \ u)] _
   rw [p.ends_eq]
   apply mem_nhdsSet_iff_forall.mpr
   rintro x (rfl|rfl : x = _ ∨ x = _)
   · exact id _ seg_zero k
   · exact id _ seg_one w
 · rw [img, eq]
   exact fun _ m => connectedComponentIn_eq m

private lemma fit_all
    (o : IsOpen u) (a : ProperCurve ComplexPlane u s)
    (parts : ∀ c ∈ connectedComponentIn s '' s, ∃ F, LocalCurveMatching u t c F) :
    ∃ F, F =ᶠ[𝓝ˢ uᶜ] id ∧ ∀ x ∈ s, LocalCurveMatching u t (connectedComponentIn s x) F := by
 let : NormalSpace ComplexPlane.X := inferInstanceAs (NormalSpace ℂ)
 choose! G h using parts
 have pair : ∀ c ∈ connectedComponentIn s '' s,
              ∀ d ∈ connectedComponentIn s '' s, G c =ᶠ[𝓝ˢ (c ∩ d)] G d := by
   rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩
   apply mem_nhdsSet_iff_forall.mpr
   rintro z ⟨m, n⟩
   rw [connectedComponentIn_eq m, connectedComponentIn_eq n]
   exact EventuallyEq.rfl
 have cl : ∀ c ∈ connectedComponentIn s '' s, IsClosed c := by
   rintro _ ⟨x, m, rfl⟩; exact (a.component m).compact.isClosed
 obtain ⟨J, e⟩ := Topology.GermGluing.finite (s := fun c => c) a.toCompactCurve.finite cl G pair id
 have fits (x) (m : x ∈ s) : LocalCurveMatching u t (connectedComponentIn s x) J :=
    (h _ ⟨_, m, rfl⟩).congr (e _ ⟨_, m, rfl⟩)
 have near : J =ᶠ[𝓝ˢ (s ∩ uᶜ)] id := by
    apply mem_nhdsSet_iff_forall.mpr
    rintro x ⟨m, n⟩
    exact (fits x m).near.filter_mono
      (nhds_le_nhdsSet (show x ∈ connectedComponentIn s x ∩ uᶜ from
        ⟨mem_connectedComponentIn m, n⟩))
 obtain ⟨F, l, r⟩ := Topology.GermGluing.pair a.compact.isClosed o.isClosed_compl near
 exact ⟨_, r, fun _ m => (fits _ m).congr
    (l.filter_mono (nhdsSet_mono (connectedComponentIn_subset _ _)))⟩

private lemma match_core (w : BoundedDomain u)
    (a : ProperCurve ComplexPlane u s) (ga : MeetsBoundary u s) (gb : MeetsBoundary u t)
    (same : s =ᶠ[𝓝ˢ uᶜ] t)
    {F} (fixed : F =ᶠ[𝓝ˢ uᶜ] id)
    (h : ∀ x ∈ s, LocalCurveMatching u t (connectedComponentIn s x) F) :
    IsotopicWithin ComplexPlane u s t := by
 have dry {x} (n : x ∉ u) : F x = x :=
    (fixed.filter_mono (nhds_le_nhdsSet (show x ∈ uᶜ from n))).eq_of_nhds
 have eq {x} (m : x ∈ s) :
     F '' connectedComponentIn s x = connectedComponentIn t (F x) :=
   (h _ m).fills _ ⟨_, mem_connectedComponentIn m, rfl⟩
 have inj : InjOn F s := by
   intro x m y n e
   obtain ⟨z, k, p⟩ := ga x m
   have hz : z ∈ F '' connectedComponentIn s x := ⟨_, k, dry p⟩
   rw [eq m, e, ← eq n] at hz
   obtain ⟨v, k', rfl⟩ := hz
   rw [dry (mt ((h _ n).preservesInterior _ k').mpr p)] at k
   exact (h _ m).inj (mem_connectedComponentIn m)
     (by rw [connectedComponentIn_eq k, ← connectedComponentIn_eq k']
         exact mem_connectedComponentIn n) e
 have img : F '' s = t := by
   apply Subset.antisymm
   · rintro _ ⟨x, m, rfl⟩
     exact (h _ m).range (mem_connectedComponentIn m)
   · intro y n
     obtain ⟨z, k, p⟩ := gb y n
     have m : z ∈ s :=
        (iff_of_eq (same.filter_mono (nhds_le_nhdsSet (show z ∈ uᶜ from p))).eq_of_nhds).mpr
          (connectedComponentIn_subset t y k)
     exact image_mono (connectedComponentIn_subset s z)
       (by rw [eq m,dry p,← connectedComponentIn_eq k]
           exact mem_connectedComponentIn n)
 obtain ⟨q, l, e⟩ := w.extend_isotopy a.compact.isClosed (ga.connected w.preconnected_compl)
    (curve_hole a.toCompactCurve w.isOpen w.connected.nonempty)
    (fun x m => (h _ m).loc x (mem_connectedComponentIn m)) fixed inj
    (fun x m => ((h _ m.1).preservesInterior x (mem_connectedComponentIn m.1)).mpr m.2)
 exact ⟨q, l, (image_congr (fun _ x =>
     (e.filter_mono (nhds_le_nhdsSet x)).eq_of_nhds)).trans img⟩

/-- The planar system-of-arcs isotope lemma. -/
theorem match_properCurve (w : BoundedDomain u)
    (a : ProperCurve ComplexPlane u s) (b : ProperCurve ComplexPlane u t)
    (ga : MeetsBoundary u s) (gb : MeetsBoundary u t)
    (same : s =ᶠ[𝓝ˢ uᶜ] t)
    (pairs : ∀ x y, PairedEnds u s x y → PairedEnds u t x y) :
    IsotopicWithin ComplexPlane u s t :=
 let ⟨_, fixed, h⟩ := fit_all w.isOpen a (fun _ => fit_part a b ga same pairs)
 match_core w a ga gb same fixed h

theorem match_properArcs (w : BoundedDomain u)
    {ι : Type} [Finite ι] {f g : ι → ℝ → ℂ}
    (p : ∀ i, ProperArc ComplexPlane u (f i)) (q : ∀ i, ProperArc ComplexPlane u (g i))
    (sep : Pairwise (fun i j => Disjoint (f i '' seg) (f j '' seg)))
    (sep' : Pairwise (fun i j => Disjoint (g i '' seg) (g j '' seg)))
    (same : ∀ i, (f i '' seg) =ᶠ[𝓝ˢ uᶜ] (g i '' seg)) :
    IsotopicWithin ComplexPlane u (⋃ i, f i '' seg) (⋃ i, g i '' seg) := by
 have a := ProperCurve.iUnion (fun i => (p i).properCurve) sep
 refine match_properCurve w a (ProperCurve.iUnion (fun i => (q i).properCurve) sep')
   (MeetsBoundary.iUnion (fun i => (p i).meetsBoundary))
   (MeetsBoundary.iUnion (fun i => (q i).meetsBoundary)) ?_ ?_
 · have E : ∀ᶠ x in 𝓝ˢ uᶜ, ∀ i, x ∈ f i '' seg ↔ x ∈ g i '' seg :=
      eventually_all.mpr (fun i => (same i).mono fun _ e => iff_of_eq e)
   exact E.mono fun _ e =>
      propext (mem_iUnion.trans ((exists_congr e).trans mem_iUnion.symm))
 · intro x y k
   obtain ⟨i, h⟩ := mem_iUnion.mp k.1.1
   have dry {z} (m : z ∈ f i '' seg) (n : z ∉ u) : z ∈ g i '' seg :=
     (iff_of_eq ((same i).filter_mono
       (nhds_le_nhdsSet (show z ∈ uᶜ from n))).eq_of_nhds).mp m
   have e := a.eq_component (p i).properCurve (p i).embeddedArc.connected.isPreconnected h
               (subset_iUnion (fun i => f i '' seg) i)
   have hx := dry h k.1.2
   exact ⟨⟨mem_iUnion.mpr ⟨_, hx⟩, k.1.2⟩,
      ⟨(q i).embeddedArc.connected.isPreconnected.subset_connectedComponentIn hx
        (subset_iUnion (fun i => g i '' seg) i) (dry (e.symm ▸ k.2.1.1) k.2.1.2), k.2.1.2⟩, k.2.2⟩

theorem match_properArc (w : BoundedDomain u) {f g}
    (p : ProperArc ComplexPlane u f) (q : ProperArc ComplexPlane u g)
    (same : (f '' seg) =ᶠ[𝓝ˢ uᶜ] (g '' seg)) :
    IsotopicWithin ComplexPlane u (f '' seg) (g '' seg) := by
 simpa only [iUnion_const] using match_properArcs w (fun _ : Unit => p) (fun _ => q)
   (fun _ _ n => (n (Subsingleton.elim _ _)).elim) (fun _ _ n => (n (Subsingleton.elim _ _)).elim) (fun _ => same)

end

end OAI.Geometry.Manifold.PlanarIsotopy
