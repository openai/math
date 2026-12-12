import Mathlib.Analysis.Calculus.Deriv.MeanValue
import OAI.Geometry.Skein.Projection.CurveDiagram

/-!
The implicit function theorem gives local graphs over regular fibers and two branches meeting at a
fold. Compactness and isolation imply finiteness of generic fibers.
-/

namespace OAI.Geometry.Skein.Projection

noncomputable section

open scoped ContDiff _root_.Topology Classical
open Set Filter
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
  {σ : J→FramedCurve} {p : J} {w : Space}

open FramedCurve
variable {C : J×Space→ℝ} {f : J×Space→TransversePlane} {r : ℝ} {a b : ℝ}

def coordinateMap (C : J×Space→ℝ) (f : J×Space→TransversePlane) (z : J×Space) := (C z, f z)

structure LocalCoordinate (σ : J→FramedCurve) (p : J) (w : Space) (C : J×Space→ℝ)
    (f : J×Space→TransversePlane) :
    Prop where
 mem : w ∈ (σ p).support
 equations_cOne : IsCOneAt f (p, w)
 coordinate_cOne : IsCOneAt C (p, w)
 mem_iff : ∀ᶠ z in 𝓝 (p, w), z.2 ∈ (σ z.1).support ↔ f z = 0
 deriv_eq : ∀ᶠ z in 𝓝 (p, w), z.2 ∈ (σ z.1).support→ fiberDeriv f z = (σ z.1).conormal z.2
 transverse : fiberDeriv C (p, w) (tangent ((σ p).conormal w)) ≠ 0

omit [FiniteDimensional ℝ J] in
lemma fiberDeriv_coordinateMap (c : IsCOneAt C (p, w)) (d : IsCOneAt f (p, w)) (q : Space) :
  fiberDeriv (coordinateMap C f) (p, w) q = (fiberDeriv C (p, w) q, fiberDeriv f (p, w) q) := by
  rw [show fiberDeriv (coordinateMap C f) (p, w) = _ from
    ((hasFiberDeriv (c.differentiableAt one_ne_zero)).prodMk
       (hasFiberDeriv (d.differentiableAt one_ne_zero))).fderiv]; rfl

structure CurveChart (σ : J→FramedCurve) (p : J) (w : Space) (C : J×Space→ℝ) (g : J×ℝ → Space)
    (r : ℝ) :
    Prop where
  root : g (p, r) = w
  coordinate_cOne : IsCOneAt C (p, w)
  chart_cOne : IsCOneAt g (p, r)
  left_inv : ∀ᶠ y in 𝓝 (p, w), y.2 ∈ (σ y.1).support → g (y.1, C y) = y.2
  mem_curve : ∀ᶠ z in 𝓝 (p, r), g z ∈ (σ z.1).support
  right_inv : ∀ᶠ z in 𝓝 (p, r), C (z.1, g z) = z.2
  derivative : ∀ᶠ z in 𝓝 (p, r),
     fiberDeriv C (z.1, g z) (tangent ((σ z.1).conormal (g z))) •
       fiberDeriv g z 1 = tangent ((σ z.1).conormal (g z))

open ContinuousLinearMap

lemma LocalCoordinate.exists_chart (h : LocalCoordinate σ p w C f) (k : C (p, w) = r) :
     ∃ g, CurveChart σ p w C g r := by
 let b : ℝ→Space := fun i => (i, 0)
 obtain ⟨g, rfl, t, s, v⟩ :=
   implicit_equation (H := coordinateMap C f) (h.coordinate_cOne.prodMk h.equations_cOne)
    (by
      intro w' l; rw [fiberDeriv_coordinateMap h.coordinate_cOne h.equations_cOne _] at l
      change _ = (0, 0) at l
      rw [h.deriv_eq.self_of_nhds h.mem] at l
      obtain ⟨u, b⟩ := Prod.mk.inj l
      exact (smul_eq_zero.mp ((ker_vector_parallel b _).trans (by rw [u,zero_smul]))).resolve_left h.transverse)
    (b := b) (show IsCOneAt b r from contDiffAt_id.prodMk contDiffAt_const)
    (Prod.ext k (h.mem_iff.self_of_nhds.mp h.mem))

 have lt : Tendsto (fun z => (z.1, g z)) (𝓝 (p, r)) (𝓝 (p, g (p, r))) :=
    continuousAt_fst.prodMk t.continuousAt
 have m : ∀ᶠ z in 𝓝 (p, r), g z ∈ (σ z.1).support := by
    filter_upwards [lt.eventually h.mem_iff, s] with z x y
    exact x.mpr (congrArg Prod.snd y)
 refine ⟨_, rfl, h.coordinate_cOne, t, ?_, m, s.mono fun _ e => congrArg Prod.fst e, ?_⟩
 · have u : Tendsto (fun z => ((z.1, C z), z.2)) (𝓝 (p, g (p, r))) (𝓝 ((p, r), g (p, r))) := by
     simpa only [k] using
       ((continuousAt_fst.prodMk h.coordinate_cOne.continuousAt).prodMk continuousAt_snd).tendsto
   filter_upwards [h.mem_iff, u.eventually v] with z x y using
     fun n => y (Prod.ext rfl (x.mp n))
 filter_upwards [eventually_eventually_nhds.mpr s, m, t.eventually (by decide),
    lt.eventually (h.equations_cOne.eventually (by decide)), lt.eventually h.deriv_eq,
    lt.eventually (h.coordinate_cOne.eventually (by decide))]
   with z r₁ m t n d c
 obtain ⟨p, a⟩ := z
 have hd := ((hasFiberDeriv (c.differentiableAt one_ne_zero)).prodMk
   (hasFiberDeriv (n.differentiableAt one_ne_zero))).comp a
      (hasFiberDeriv (t.differentiableAt one_ne_zero))
 have l : (fun z => coordinateMap C f (p, g (p, z))) =ᶠ[𝓝 a] b :=
   (continuousAt_const.prodMk continuousAt_id).tendsto.eventually r₁
 have dy := hd.congr_of_eventuallyEq l.symm
 have e : HasFDerivAt b (inl ℝ ℝ TransversePlane) a :=
   (hasFDerivAt_id a).prodMk (hasFDerivAt_const ..)
 obtain ⟨u, v⟩ : fiberDeriv C (p, g (p, a)) (fiberDeriv g (p, a) 1) = 1 ∧
   fiberDeriv f (p, g (p, a)) (fiberDeriv g (p, a) 1) = 0 :=
    Prod.mk.inj (congrArg (fun t => t 1) (dy.unique e))
 rw [d m] at v
 rw [ker_vector_parallel v, u, one_smul]

def cx (z : J×Space) : ℝ := z.2.1

omit [FiniteDimensional ℝ J] in
omit [NormedAddCommGroup J] [NormedSpace ℝ J] in
lemma fiberDeriv_x (z : J×Space) (t : Space) : fiberDeriv cx z t = t.1 := by
 change (fderiv ℝ ⇑(fst ℝ ℝ TransversePlane) z.2) _ = _; rw [((ContinuousLinearMap.fst ℝ ℝ TransversePlane).hasFDerivAt (x := z.2) :
    HasFDerivAt (fun y : Space => y.1) _ _).fderiv];rfl

def cy (z : J×Space) : ℝ := z.2.2.1

omit [FiniteDimensional ℝ J] in
omit [NormedAddCommGroup J] [NormedSpace ℝ J] in
lemma fiberDeriv_y (z : J×Space) (t : Space) :
   fiberDeriv cy z t = t.2.1 := by
   have :
       fiberDeriv cy z = (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
         (ContinuousLinearMap.snd ℝ ℝ TransversePlane) :=
     (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ TransversePlane)).hasFDerivAt (x := z.2)).fderiv
   rw [this];rfl

/-- An extension with nonvanishing derivative along the arrow forces nonvanishing for *any*
differentiable extension. -/
lemma chart_of_vy_ne_zero {m : Space → ℝ} {f}

    (e : (σ p).simpleFold w)
    (s : ∀ᶠz in 𝓝 w, z ∈ (σ p).support→m z = vx ((σ p).conormal z))
    (c : DifferentiableAt ℝ m w)
    (h : LocalCoordinate σ p w cy f) :
    fderiv ℝ m w (tangent ((σ p).conormal w)) ≠ 0 := by
 obtain ⟨q, r, m', g⟩ := e
 obtain ⟨g', l⟩ := h.exists_chart rfl
 let a := w.2.1
 let F (x : ℝ) := g' (p, x)
 have dg : HasFDerivAt F (fiberDeriv g' (p, a)) a :=
    hasFiberDeriv (l.chart_cOne.differentiableAt one_ne_zero)

 have t : F a = w := l.root
 have dp : Tendsto F (𝓝 a) (𝓝 w) := t ▸ dg.continuousAt
 have k : q ∘ F=ᶠ[𝓝 a] m ∘ F := by
   filter_upwards [(continuousAt_const (y := p) |>.prodMk continuousAt_id).tendsto.eventually
       l.mem_curve,
         dp.eventually m', dp.eventually s] with x a b d using
     (b a).trans (d a).symm
 have j :=
   (((t.symm ▸ r.hasFDerivAt : HasFDerivAt _ (fderiv ℝ q w) _).comp a dg).congr_of_eventuallyEq
       k.symm).unique
   ((t.symm ▸ c.hasFDerivAt : HasFDerivAt _ (fderiv ℝ m w) _).comp a dg)
 suffices fderiv ℝ q w (tangent ((σ p).conormal w)) = fderiv ℝ m w (tangent ((σ p).conormal w)) by exact this ▸ g
 have sl : fiberDeriv cy (p, F a) _ • fiberDeriv g' (p, a) 1 = tangent ((σ p).conormal (F a)) :=
   l.derivative.self_of_nhds
 rw [t] at sl
 rw [←sl, map_smul, map_smul]
 exact congrArg _ (congrArg (fun t => t 1) j)

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

open scoped ContDiff _root_.Topology Classical
open Set Filter
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
  {σ : J→FramedCurve} {p : J} {w : Space}

variable {a : ℝ} {b : TransversePlane}

open FramedCurve

/-- On a regular branch. -/
structure RegularChart (σ : J→FramedCurve) (p : J) (a : ℝ) (b : TransversePlane)
    (g : J×ℝ→TransversePlane) :
    Prop where
  root : g (p, a) = b
  chart_cOne : IsCOneAt g (p, a)
  mem_and_direction : ∀ᶠ z in 𝓝 (p, a), (z.2, g z) ∈ (σ z.1).support ∧
     ((σ z.1).curve.direction (z.2, g z) = some (decide (0 < vx ((σ p).conormal (a, b)))))
  unique : ∀ᶠ z in 𝓝 (p, a, b), z.2 ∈ (σ z.1).support → g (z.1, z.2.1) = z.2.2
  derivative_y : (fiberDeriv g (p, a) 1).1 = (σ p).slope (a, b)

omit [FiniteDimensional ℝ J] [NormedSpace ℝ J] in
lemma locally_constant_sign {g : J→ℝ}
    (c : ContinuousAt g p) (d : g p ≠ 0) : ∀ᶠ q in 𝓝 p, signOption (g q) =
      some (decide (0 < g p)) := by
 rcases lt_or_gt_of_ne d with n|n
 · exact (c.tendsto.eventually (gt_mem_nhds n)).mono fun q k => by
      simp [signOption, k.ne, not_lt_of_gt k, not_lt_of_gt n]
 exact (c.tendsto.eventually (lt_mem_nhds n)).mono fun q k=>by simp [signOption,k.ne',k,n]

lemma regular_chart (s : exists_localParametrization σ p (a, b)) (t : b ∈ (σ p).fiber a)
 (d : vx ((σ p).conormal (a, b)) ≠ 0) :
 ∃ g, RegularChart σ p a b g := by

 obtain ⟨f, c, v, f₁⟩ := s
 have hd : fiberDeriv f (p, a, b) = (σ p).conormal (a, b) := f₁.self_of_nhds t
 have n : IsCOneAt f (p, a, b) := c.self_of_nhds.of_le (by simp)
 have k : LocalCoordinate σ p (a, b) cx f :=
   ⟨t, n, contDiffAt_snd.fst, v, f₁, ((fiberDeriv_x ..).trans_ne d)⟩
 obtain ⟨g, h⟩ := k.exists_chart (rfl : cx (p, a, b) = a)
 refine ⟨fun z => (g z).2, congrArg Prod.snd h.root, h.chart_cOne.snd, ?_,
     h.left_inv.mono (fun _ l w => congrArg Prod.snd (l w)), ?_⟩
 · have l :
       ∀ᶠ z in 𝓝 (p, a, b), signOption (vx (fiberDeriv f z)) =
         some (decide (0 < vx ((σ p).conormal (a, b)))) := by
     rw [←hd]
     apply locally_constant_sign (vx_contDiff (continuous_fiberDeriv (n := 1)
           (c.self_of_nhds.of_le (by exact WithTop.coe_le_coe.2 le_top)))).continuousAt
     rwa [hd]
   have u:Tendsto (fun z=>(z.1,g z)) (𝓝 (p,a)) (𝓝 (p,a,b)):=by rw [←h.root];exact continuousAt_fst.prodMk h.chart_cOne.continuousAt
   filter_upwards [h.mem_curve, u.eventually l, u.eventually f₁, h.right_inv] with z b l i x
   rw [show (z.2, (g z).2) = g z from Prod.ext x.symm rfl]
   exact ⟨b, (by rw [i b] at l; exact l)⟩

 have eq : fiberDeriv (fun z => (g z).2) (p, a) = _ :=
   (hasFiberDeriv (h.chart_cOne.differentiableAt one_ne_zero)).snd.fderiv
 rw [eq]
 have m := h.derivative.self_of_nhds
 rw [h.root, fiberDeriv_x] at m
 exact (eq_div_iff d).mpr ((mul_comm _ _).trans (congrArg (fun x => x.2.1) m))

/-- Signed estimates with fixed nonzero signs d (opening), e (y increase). -/
structure FoldChart (σ : J→FramedCurve) (p : J) (w : Space) (m : J×Space→ℝ) (g : J×ℝ→Space)
    (d e : ℝ) :
    Prop extends
   CurveChart σ p w m g 0 where
  direction : ∀ᶠ z in 𝓝 (p, 0), (σ z.1).curve.direction (g z) = signOption z.2
  derivative_x : ∀ᶠ z in 𝓝 (p, 0), ∃ c, 0 < c ∧ d*(fiberDeriv g z 1).1 = c*z.2
  derivative_y : ∀ᶠ z in 𝓝 (p, 0), 0 < e*(fiberDeriv g z 1).2.1
  nonzero : d ≠ 0

lemma fold_chart (s : exists_localParametrization σ p w) (t : w ∈ (σ p).support)
    (h : vx ((σ p).conormal w) = 0)
 (y : vy ((σ p).conormal w) ≠ 0)
 (r : (σ p).simpleFold w) :
  ∃ m g d e, FoldChart σ p w m g d e := by
 obtain ⟨f, hf, a, b⟩ := s
 let m (v : J×Space) := vx (fiberDeriv f v)
 have h₁ : IsCOneAt m (p, w) := vx_contDiff (continuous_fiberDeriv (n := 1) (hf.self_of_nhds.of_le
    (by exact WithTop.coe_le_coe.2 le_top)))
 have n : IsCOneAt f (p, w) := hf.self_of_nhds.of_le (by simp)
 have h₀ : LocalCoordinate σ p w cy f :=
   ⟨t, n, contDiffAt_snd.snd.fst, a, b, (fiberDeriv_y ..).trans_ne y⟩

 have h₂ : LocalCoordinate σ p w m f := by
    refine ⟨t, n, h₁, a, b, chart_of_vy_ne_zero r (m := fun v => m (p, v)) ?_ ?_ h₀⟩
    · exact ((continuousAt_const.prodMk continuousAt_id).tendsto.eventually b).mono
         fun _ i l => congrArg vx (i l)
    exact (hasFiberDeriv (h₁.differentiableAt one_ne_zero)).differentiableAt
 have z : m (p, w) = 0 := (congrArg vx (b.self_of_nhds t)).trans h
 obtain ⟨g, o⟩ := h₂.exists_chart z
 let E (v) := fiberDeriv m v (tangent (fiberDeriv f v))
 let d := E (p, w)
 have hn:d ≠ 0:=by unfold d E;rw [b.self_of_nhds t];exact h₂.transverse
 have T:Tendsto (fun z=>(z.1,g z)) (𝓝 (p,0)) (𝓝 (p,w)):=by rw [←o.root];exact continuousAt_fst.prodMk o.chart_cOne.continuousAt
 refine ⟨_, _, _, (fiberDeriv g (p, 0) 1).2.1, o,
   ((T.eventually b).and (o.mem_curve.and o.right_inv)).mono (fun v i =>
      congrArg signOption ((congrArg vx (i.1 i.2.1)).symm.trans i.2.2)),
      ?_, ?_, hn⟩
 · have ce : ContinuousAt E (p, w) := by
     have hm : IsCOneAt f (p, w) := n
     have j : ContinuousAt (fiberDeriv f) (p, w) := (continuous_fiberDeriv (n := 0) hm).continuousAt

     apply ContinuousAt.clm_apply (continuous_fiberDeriv (n := 0) h₁).continuousAt
     unfold tangent vx vy vz det; fun_prop
   have dc : ∀ᶠ z in 𝓝 (p, w), 0 < d*E z :=
      (continuousAt_const.mul ce).tendsto.eventually
         (lt_mem_nhds (mul_self_pos.mpr hn))
   filter_upwards [T.eventually dc, T.eventually b, o.derivative, o.mem_curve, o.right_inv]
    with z x b s a i
   rw [←b a] at s
   have t : E (z.1, g z)*(fiberDeriv g z 1).1 = z.2 := (congrArg Prod.fst s).trans i
   have n := right_ne_zero_of_mul x.ne'
   refine ⟨d/E (z.1, g z), div_pos_iff.mpr (mul_pos_iff.mp x), ?_⟩
   rw [←t]; field_simp
 · have n : (fiberDeriv g (p, 0) 1).2.1 ≠ 0 := by
     have h := o.derivative.self_of_nhds
     rw [o.root] at h
     exact right_ne_zero_of_mul ((congrArg (fun x => x.2.1) h).trans_ne y)
   have k : ContinuousAt (fun z => (fiberDeriv g z 1).2.1) (p, 0) :=
       (((continuous_fiberDeriv (n := 0) o.chart_cOne).clm_apply contDiffAt_const).snd.fst).continuousAt
   exact (continuousAt_const.mul k).tendsto.eventually (lt_mem_nhds (mul_self_pos.mpr n))

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

open scoped ContDiff _root_.Topology Classical
open Set Filter
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
  {σ : J→FramedCurve} {p : J} {w : Space}

section
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [T2Space Z]
 {s : Set X} {f : X → Z} {a : Y} {b : Y→Z}

lemma inv_contAt {F : Y→X} {s : Set X}
  (k : IsCompact s) (c : ContinuousOn f s) (n : InjOn f s)
  (g : ContinuousAt b a) (d : ∀ᶠ y in 𝓝 a, F y ∈ s ∧ f (F y) = b y) :
  ContinuousAt F a := by
 let : CompactSpace s := isCompact_iff_compactSpace.mp k
 let G : Y→s := fun y => if h : F y ∈ s then ⟨F y, h⟩ else ⟨_, d.self_of_nhds.1⟩
 have e:F =ᶠ[𝓝 a] Subtype.val ∘ G:= d.mono fun _ h=> by simp [G,h.1]
 suffices ContinuousAt G a from (continuous_subtype_val.continuousAt.comp
       this).congr_of_eventuallyEq e
 have emb := c.domRestrict.isClosedEmbedding n.injective
 exact emb.isInducing.continuousAt_iff.mpr (g.congr_of_eventuallyEq ((e.and d).mono
    fun _ p => (congrArg f p.1.symm).trans p.2.2))

lemma exists_continuous_localLift
  (k : IsCompact s) (c : ContinuousOn f s) (n : InjOn f s)
  (g : ∀ᶠ y in 𝓝 a, ContinuousAt b y) (d : ∀ᶠ y in 𝓝 a, b y ∈ f '' s) :
  ∃ F : Y→X, ∀ᶠy in 𝓝 a, ContinuousAt F y ∧ F y ∈ s ∧ f (F y) = b y := by

 let F : Y→X := fun y => if h : b y ∈ f '' s then h.choose else d.self_of_nhds.choose
 have h : ∀ᶠ y in 𝓝 a, F y ∈ s ∧ f (F y) = b y := by
   filter_upwards [d] with y i
   unfold F;rw [dite_eq_left i]; exact i.choose_spec
 exact ⟨_, ((eventually_eventually_nhds.mpr h).and g).mono fun _ e =>
   ⟨inv_contAt k c n e.2 e.1, e.1.self_of_nhds⟩⟩

end

variable {K : Set J} {u d : ℝ} {f : J×ℝ→ℝ} {a : ℝ}

omit [NormedSpace ℝ J] [FiniteDimensional ℝ J] in
lemma exists_oneSided_inverse (k : K∈𝓝 p) (cp : IsCompact K)
  (c : J→ℝ) (t : ∀ᶠ j in 𝓝 p, ContinuousAt c j) (l : c p = a)
  (eq : ∀q ∈ K, f (q, 0) = d*c q)
  (h : ∀q ∈ K, f (q, 0) < f (q, u))
  (C : ∀x ∈ K×ˢuIcc 0 u, ContinuousAt f x)
  (N : ∀q ∈ K, InjOn (fun x => f (q, x)) (uIcc 0 u)) :
 ∃ b : J×ℝ→ℝ, ∀ᶠ z in 𝓝 (p, a), ContinuousAt b z ∧ b z ∈ uIcc 0 u ∧
    f (z.1, b z) = max (d*z.2) (d*c z.1) := by
 let s := K×ˢuIcc 0 u
 let F(z : J×ℝ) := (z.1, f z)
 let D(z : J×ℝ) := (z.1, max (d*z.2) (d*c z.1))
 have j : ∀ᶠ z in 𝓝 (p, a), ContinuousAt D z :=

    (continuousAt_fst.tendsto.eventually t).mono fun _ g =>
      continuousAt_fst.prodMk ((continuousAt_const.mul continuousAt_snd).max
         (continuousAt_const.mul (g.comp continuousAt_fst)))
 have r : ∀ᶠ z in 𝓝 (p, a), D z ∈ F '' s := by
    have y := mem_of_mem_nhds k
    have g : ContinuousAt (fun z => f (z.1, u)) (p, a) :=
       ContinuousAt.comp (f := fun z : J×ℝ => (z.1, u)) (C _ ⟨y, right_mem_uIcc⟩)
           (continuousAt_fst.prodMk continuousAt_const)
    filter_upwards [continuousAt_fst.tendsto.eventually k,
       j.self_of_nhds.snd.eventually_lt g (show (D (p, a)).2 < f (p, u) from by
         simp [D, ←l, ←eq p y, h p y])] with z i b
    have d : ContinuousOn (fun x => f (z.1, x)) (uIcc 0 u) := fun i' n =>
       (ContinuousAt.comp (g := f) (f := fun x => (z.1, x)) (C (z.1, i') ⟨i, n⟩)
        (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
    obtain ⟨w, m, e⟩ := intermediate_value_uIcc d (mem_uIcc.mpr (.inl
      ⟨(show f (z.1, 0) ≤ _ from eq _ i ▸ le_max_right _ _), b.le⟩))
    exact ⟨(z.1, w), ⟨i, m⟩, Prod.ext rfl e⟩

 have ni : InjOn F s := by
   rintro ⟨x, i⟩ b ⟨y, h⟩ q e
   obtain ⟨rfl : x = y, j⟩ := Prod.mk.inj e
   exact Prod.ext rfl (N x b.1 b.2 q.2 j)
 obtain ⟨G, g⟩ := exists_continuous_localLift (cp.prod isCompact_uIcc)
    (fun i p => (continuousAt_fst.prodMk (C i p)).continuousWithinAt)
    ni j r
 exact ⟨fun z => (G z).2, g.mono fun _ i => ⟨i.1.snd, i.2.1.2,
    ((congrArg (fun x => f (x, _)) (congrArg Prod.fst i.2.2)).symm.trans
       (congrArg Prod.snd i.2.2))⟩⟩

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

open scoped ContDiff _root_.Topology Classical
open Set Filter
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
  {σ : J→FramedCurve} {p : J} {w : Space}

structure FoldBranches (σ : J→FramedCurve) (p : J) (a : ℝ) (b : TransversePlane)
    (u v : J×ℝ→TransversePlane) (c : J→ℝ)
    (d : ℝ) (r : Bool) : Prop where
  corner : c p = a
  root : u (p, a) = b
  cont : ContinuousAt c p
  nonzero : d ≠ 0
  branches : ∀ᶠ z in 𝓝 (p, a),
    ContinuousAt u z ∧ ContinuousAt v z ∧
    (d*z.2 ≥ d*c z.1 → u z ∈ (σ z.1).fiber z.2 ∧ v z ∈ (σ z.1).fiber z.2) ∧
    (z.2 = c z.1 → u z = v z ∧ (σ z.1).curve.direction (z.2, u z) = none) ∧
    (d*z.2 > d*c z.1 →
       (u z).1 < (v z).1 ∧ (σ z.1).curve.direction (z.2, u z) = some r ∧
          (σ z.1).curve.direction (z.2, v z) = some (!r))
  covers : ∀ᶠ y in 𝓝 (p, a, b), y.2 ∈ (σ y.1).support →
    d*c y.1 ≤ d*y.2.1 ∧ (u (y.1, y.2.1) = y.2.2 ∨ v (y.1, y.2.1) = y.2.2)

open FramedCurve
variable {d e L U : ℝ} {g : J×ℝ→Space} {q : J}

omit [FiniteDimensional ℝ J] in
lemma fold_monotonicity
    (l : L < 0) (u : 0 < U)
    (i : ∀z ∈ Icc L U, IsCOneAt g (q, z))
    (h : ∀z ∈ Icc L U, ∃ c, 0 < c ∧ d*(fiberDeriv g (q, z) 1).1 = c*z)
    (k : ∀z ∈ Icc L U, 0 < e*(fiberDeriv g (q, z) 1).2.1) :
   StrictMonoOn (fun z => d*(g (q, z)).1) (Icc 0 U) ∧
   StrictAntiOn (fun z => d*(g (q, z)).1) (Icc L 0) ∧
   StrictMonoOn (fun z => e*(g (q, z)).2.1) (Icc L U) := by
 have f z m := hasFiberDeriv ((i z m).differentiableAt one_ne_zero)
 have a z m := ((f z m).fst.hasDerivAt.const_mul d)
 refine ⟨strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun z m => (a z ⟨l.le.trans m.1, m.2⟩).continuousAt.continuousWithinAt) ?_,
   strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun z m => (a z ⟨m.1, m.2.trans u.le⟩).continuousAt.continuousWithinAt) ?_, ?_⟩
 · intro z m; rw [interior_Icc] at m
   have j : z ∈ Icc L U := ⟨l.le.trans m.1.le, m.2.le⟩
   obtain ⟨r, x, b⟩ := h z j
   exact ((a z j).deriv.trans b) ▸ mul_pos x m.1

 · intro z m; rw [interior_Icc] at m
   have j : z ∈ Icc L U := ⟨m.1.le, m.2.le.trans u.le⟩
   obtain ⟨r, x, b⟩ := h z j
   exact ((a z j).deriv.trans b) ▸ mul_neg_of_pos_of_neg x m.2
 have b z m := (f z m).snd.fst.hasDerivAt.const_mul e
 exact strictMonoOn_of_deriv_pos (convex_Icc _ _)
     (fun z m => (b z m).continuousAt.continuousWithinAt)
     (fun z m => (b z (interior_subset m)).deriv ▸ k z (interior_subset m))

structure SignedFoldBranches (σ : J→FramedCurve) (p : J) (a : ℝ) (b : TransversePlane)
    (u v : J×ℝ→TransversePlane) (c : J→ℝ)
    (d e : ℝ) : Prop where
  corner : c p = a
  root : u (p, a) = b
  cont : ContinuousAt c p
  nonzero : d ≠ 0
  branches : ∀ᶠ z in 𝓝 (p, a),
    ContinuousAt u z ∧ ContinuousAt v z ∧
    (d*z.2 ≥ d*c z.1 → u z ∈ (σ z.1).fiber z.2 ∧ v z ∈ (σ z.1).fiber z.2) ∧
    (z.2 = c z.1 → u z = v z ∧ (σ z.1).curve.direction (z.2, u z) = none) ∧
    (d*z.2 > d*c z.1 →
       e*(u z).1 < e*(v z).1 ∧ (σ z.1).curve.direction (z.2, u z) = some false ∧
          (σ z.1).curve.direction (z.2, v z) = some true)
  covers : ∀ᶠ y in 𝓝 (p, a, b), y.2 ∈ (σ y.1).support →
    d*c y.1 ≤ d*y.2.1 ∧ (u (y.1, y.2.1) = y.2.2 ∨ v (y.1, y.2.1) = y.2.2)

variable {C : J×Space→ℝ} {a : ℝ} {b : TransversePlane}

set_option maxHeartbeats 800000 in
lemma FoldChart.branches (h : FoldChart σ p (a, b) C g d e) :
    ∃ c u v, SignedFoldBranches σ p a b u v c d e := by

 obtain ⟨Q, w, V, H, j⟩ := mem_nhds_prod_iff.mp
     ((h.chart_cOne.eventually (by decide)).and (h.mem_curve.and (h.direction.and (h.derivative_x.and h.derivative_y))))
 obtain ⟨K, k, m, y⟩ := exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr w)
 have i : K∈𝓝 p := mem_interior_iff_mem_nhds.mp m
 obtain ⟨L, U, n, nh, v⟩ := exists_Icc_mem_subset_of_mem_nhds H
 obtain ⟨l : L < 0, r : 0 < U⟩ :=
   (show (0 : ℝ) ∈ Ioo L U from (interior_Icc (a := L) (b := U)) ▸ mem_interior_iff_mem_nhds.mpr nh)
 have z q (t : q ∈ K) b (u : b ∈ Icc L U) := j (show (q, b) ∈ _ from ⟨interior_subset (y t), v u⟩)
 have bds q t := fold_monotonicity l r (fun u c => (z q t u c).1)
    (fun u c => (z q t u c).2.2.2.1) (fun u c => (z q t u c).2.2.2.2)
 let c q := (g (q, 0)).1
 have eq : c p = a := congrArg Prod.fst h.root
 let f x := d*(g x).1
 have cc : ∀ᶠq in 𝓝 p, ContinuousAt c q := (eventually_mem_set.mpr i).mono fun q t =>
     (ContinuousAt.comp (f := fun r => (r, 0)) (z q t _ n).1.continuousAt
         (continuousAt_id.prodMk continuousAt_const)).fst

 have B q t b u : ContinuousAt f (q, b) := continuousAt_const.mul (z q t b u).1.continuousAt.fst
 have XV : Icc 0 U ⊆ Icc L U := Icc_subset_Icc l.le le_rfl
 have YV : Icc L 0 ⊆ Icc L U := Icc_subset_Icc le_rfl r.le
 obtain ⟨v, R⟩ := exists_oneSided_inverse (u := U) (f := f) (d := d) i k c cc eq
     (fun _ _ => rfl) (fun q t => (bds q t).1 (left_mem_Icc.mpr r.le) (right_mem_Icc.mpr r.le) r)
     (fun _ q => B _ q.1 _ (XV (uIcc_of_lt r ▸ q.2)))
     (fun q t => by rw [uIcc_of_lt r]; exact (bds q t).1.injOn)
 obtain ⟨u, P⟩ := exists_oneSided_inverse (u := L) (f := f) (d := d) i k c cc eq
     (fun _ _ => rfl) (fun q t => (bds q t).2.1 (left_mem_Icc.mpr l.le) (right_mem_Icc.mpr l.le) l)
     (fun _ q => B _ q.1 _ (YV (uIcc_of_gt l ▸ q.2)))
     (fun q t => by rw [uIcc_of_gt l]; exact (bds q t).2.1.injOn)
 rw [uIcc_of_gt l] at P
 rw [uIcc_of_lt r] at R
 let one z := (g (z.1, u z)).2
 let two z := (g (z.1, v z)).2
 have h0 := h.nonzero
 unfold f at R P
 refine ⟨c, one, two, eq, ?_, cc.self_of_nhds, h0, ?_, ?_⟩

 · have x:(d*a)=d*(g (p,0)).1:=by rw [h.root]
   have t := P.self_of_nhds
   have y : u (p, a) = 0 := (bds p (interior_subset m)).2.1.injOn t.2.1
      (right_mem_Icc.mpr l.le) (t.2.2.trans (by rw [eq, max_self, x]))
   simp [one, y, h.root]
 · filter_upwards [P, R, continuousAt_fst.tendsto.eventually i] with s p q w
   obtain ⟨m, n, o⟩ := p; obtain ⟨t, h, i⟩ := q
   obtain ⟨l', j, k, _⟩ := z _ w _ (YV n)
   obtain ⟨r', b, c', _⟩ := z _ w _ (XV h)
   obtain ⟨x, y, z⟩ := bds _ w
   have d₁ : ContinuousAt one s := (ContinuousAt.comp (g := g) (x := s) l'.continuousAt
       (f := fun s : J×ℝ => (s.1, u s)) (continuousAt_fst.prodMk m)).snd
   have d₂ : ContinuousAt two s := (ContinuousAt.comp (g := g) (x := s) r'.continuousAt
       (f := fun s : J×ℝ => (s.1, v s)) (continuousAt_fst.prodMk t)).snd

   have pst (g₁ : d*c s.1 ≤ d*s.2) :
      (s.2, one s) = g (s.1, u s) ∧ (s.2, two s) = g (s.1, v s) :=
    ⟨Prod.ext (mul_left_cancel₀ h0 ((max_eq_left g₁).symm.trans o.symm)) rfl,
      Prod.ext (mul_left_cancel₀ h0 ((max_eq_left g₁).symm.trans i.symm)) rfl⟩
   refine ⟨d₁, d₂, fun a => ⟨show _ ∈ _ from (by change (s.2, one s) ∈ (σ s.1).support;rw [(pst a).1]; exact j),
      show _∈_ from (by change (s.2,two s)∈(σ s.1).support;rw [(pst a).2];exact b)⟩,?_,?_⟩
   · intro e
     have h' : max (d*s.2) (d*c s.1)=d*(g (s.1,0)).1:=by rw [e,max_self]
     have un : u s = 0 := y.injOn n (right_mem_Icc.mpr l.le) (o.trans h')
     have vn : v s = 0 := x.injOn h (left_mem_Icc.mpr r.le) (i.trans h')
     exact ⟨by unfold one two; rw [show u s = v s from un.trans vn.symm], (by rw [(pst (by rw [e])).1, k]; simp [signOption, un])⟩

   intro e
   have un : u s < 0 :=
     (y.lt_iff_gt (right_mem_Icc.mpr l.le) n).mp
       (by exact lt_of_lt_of_le e (le_max_left _ _ |>.trans_eq o.symm))
   have vn : 0 < v s :=
     (x.lt_iff_lt (left_mem_Icc.mpr r.le) h).mp
       (by exact lt_of_lt_of_le e (le_max_left _ _ |>.trans_eq i.symm))
   exact ⟨z (YV n) (XV h) (un.trans vn),
       by rw [(pst e.le).1,k];simp [signOption, not_lt_of_gt un,un.ne],
       by rw [(pst e.le).2,c'];simp [signOption,vn,vn.ne']⟩
 have eq : C (p, a, b) = 0 := h.root ▸ h.right_inv.self_of_nhds
 have cw : Tendsto C (𝓝 (p, a, b)) (𝓝 0) := eq ▸ h.coordinate_cOne.continuousAt
 have j:Tendsto (fun x=>(x.1,x.2.1)) (𝓝 (p,a,b)) (𝓝 (p,a)):=by exact continuousAt_fst.prodMk continuousAt_snd.fst
 filter_upwards [h.left_inv, j.eventually P, j.eventually R, cw.eventually nh,
      continuousAt_fst.tendsto.eventually i] with x n u' v' r k
 intro t
 have w := n t

 obtain ⟨h, i, _⟩ := bds _ k
 rcases le_total (C x) 0 with e|e
 · have t : C x ∈ Icc L 0 := ⟨r.1, e⟩
   have q : d*c x.1 ≤ d*x.2.1 := (i.antitoneOn t
      (right_mem_Icc.mpr l.le) e).trans_eq (congrArg (fun x => d*x.1) w)
   have eq : u (x.1, x.2.1) = C x := i.injOn u'.2.1 t ((u'.2.2.trans (max_eq_left q)).trans
       (congrArg (fun x => d*x.1) w.symm))
   exact ⟨q, .inl ((congrArg (fun y => (g (x.1, y)).2) eq).trans (congrArg Prod.snd w))⟩
 have t : C x ∈ Icc 0 U := ⟨e, r.2⟩
 have q : d*c x.1 ≤ d*x.2.1 := (h.monotoneOn (left_mem_Icc.mpr ((e.trans r.2)))
      t e).trans_eq (congrArg (fun x => d*x.1) w)
 have eq : v (x.1, x.2.1) = C x := h.injOn v'.2.1 t ((v'.2.2.trans (max_eq_left q)).trans
       (congrArg (fun x => d*x.1) w.symm))
 exact ⟨q, .inr ((congrArg (fun y => (g (x.1, y)).2) eq).trans (congrArg Prod.snd w))⟩

lemma exists_foldBranches (s : exists_localParametrization σ p (a, b)) (t : b ∈ (σ p).fiber a)
    (h : vx ((σ p).conormal (a, b)) = 0)
 (y : vy ((σ p).conormal (a, b)) ≠ 0)
 (i : (σ p).simpleFold (a, b)) :
 ∃ c u v d r, FoldBranches σ p a b u v c d r := by
 obtain ⟨_, g, d, e, h⟩ := fold_chart s t h y i
 obtain ⟨c, u, v, m⟩ := h.branches
 rcases lt_or_ge e 0 with l|l
 · have j := (m.branches.self_of_nhds).2.2.2.1 (Eq.symm m.corner)
   refine ⟨_, v, u, _, true, m.corner, j.1.symm.trans m.root, m.cont, m.nonzero, ?_, ?_⟩
   · filter_upwards [m.branches] with z n
     refine ⟨n.2.1, n.1, fun w => (n.2.2.1 w).symm, fun w => ?_, fun w => ?_⟩
     · obtain ⟨i, j⟩ := n.2.2.2.1 w; exact ⟨i.symm, i ▸ j⟩
     obtain ⟨a, b, c⟩ := n.2.2.2.2 w
     exact ⟨(mul_lt_mul_left_of_neg l).mp a, c, b⟩
   exact m.covers.mono fun _ s x => ⟨(s x).1, (s x).2.symm⟩

 refine ⟨_, _, _, _, false, m.corner, m.root, m.cont, m.nonzero, ?_, m.covers⟩
 filter_upwards [m.branches] with z n
 exact ⟨n.1, n.2.1, n.2.2.1, n.2.2.2.1, fun w =>
     ⟨lt_of_mul_lt_mul_left (n.2.2.2.2 w).1 l, (n.2.2.2.2 w).2⟩⟩

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

open scoped ContDiff _root_.Topology Classical
open Set Filter
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
  {σ : J→FramedCurve} {p : J} {w : Space}

omit [FiniteDimensional ℝ J] in
lemma fiberDeriv_eq_deriv {m : J×ℝ→ℝ} {q : J} {r : ℝ} (h : IsCOneAt m (q, r)) :
   deriv (fun x => m (q, x)) r = fiberDeriv m (q, r) 1 :=
   ((hasFiberDeriv (h.differentiableAt one_ne_zero)).hasDerivAt).deriv

/-- Simple zero of an increasing function. -/
lemma simple_zero {m : J×ℝ→ℝ} {a : ℝ}
   (h : IsCOneAt m (p, a))
   (k : m (p, a) = 0)
   (d : 0 < fiberDeriv m (p, a) 1) : ∃ c : J→ℝ, c p = a ∧ ContinuousAt c p ∧
    ∀ᶠ z in 𝓝 (p, a), (z.2 < c z.1 ↔ m z < 0) ∧ (z.2 = c z.1 ↔ m z = 0) := by
 have n q (e : fiberDeriv m (p, a) q = 0) : q = 0 := by
   refine (mul_eq_zero.mp ?_).resolve_right d.ne'
   rw [←smul_eq_mul, ←map_smul, smul_eq_mul, mul_one, e]
 obtain ⟨c, r, s, g, _⟩ := implicit_zero h k n
 have t := (((continuous_fiberDeriv (n := 0) h).clm_apply (contDiffAt_const (c := 1))).continuousAt)
 obtain ⟨U, x, V, y, l⟩ := mem_nhds_prod_iff.mp ((h.eventually (by decide)).and
         (t.tendsto.eventually (lt_mem_nhds d)))
 obtain ⟨l', r', b, w, u⟩ := exists_Icc_mem_subset_of_mem_nhds y

 have j : Tendsto (fun z : J×ℝ => c z.1) (𝓝 (p, a)) (𝓝 a) :=
    by
       convert! (s.continuousAt.comp continuousAt_fst (x := (p, a))).tendsto;exact r.symm
 refine ⟨_, r, s.continuousAt, ?_⟩
 filter_upwards [j.eventually w, continuousAt_snd.tendsto.eventually w,
     continuousAt_fst.tendsto.eventually x, continuousAt_fst.tendsto.eventually g]
    with z a b q n
 have y : StrictMonoOn (fun i => m (z.1, i)) (Icc l' r') := by
     refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
       (fun i h => ((hasFiberDeriv ((l (show (z.1, i) ∈ _ from ⟨q, u h⟩)).1.differentiableAt one_ne_zero)).continuousAt.continuousWithinAt))
       (fun x i => fiberDeriv_eq_deriv (l (show (z.1, x) ∈ _ from ⟨q, u (interior_subset i)⟩)).1 ▸ (l (show (z.1, x) ∈ _ from ⟨q, u (interior_subset i)⟩)).2)
 constructor
 · exact (y.lt_iff_lt b a).symm.trans (by rw [n])
 exact Iff.trans ⟨fun e => congrArg (fun x => m (z.1, x)) e, y.injOn b a⟩ (by rw [n])

/-- `TransverseSwitch` branches, in left-to-right order before the crossing. -/
structure TransverseSwitch (p : J) (a : ℝ) (u v : J×ℝ→TransversePlane) (c : J→ℝ) (e : Bool) :
    Prop where
 corner : c p = a
 cont : ContinuousAt c p
 order : ∀ᶠ z in 𝓝 (p, a),
    (z.2 < c z.1→ (u z).1 < (v z).1) ∧
    (z.2 = c z.1→ (u z).1 = (v z).1 ∧ u z ≠ v z ∧ decide ((u z).2 < (v z).2) = e) ∧
    (z.2 > c z.1→ (u z).1 > (v z).1)

lemma exists_crossing_branches {a : ℝ} {i j : TransversePlane} {u v : J×ℝ→TransversePlane}
    (h : RegularChart σ p a i u) (k : RegularChart σ p a j v)
  (t : i.1 = j.1) (y : i ≠ j) (d : (σ p).slope (a, i) > (σ p).slope (a, j)) :
 ∃ c e, TransverseSwitch p a u v c e := by
 have f : fiberDeriv (fun z => (u z).1 - (v z).1) (p, a) = _ :=
    (((hasFiberDeriv (h.chart_cOne.differentiableAt one_ne_zero)).fst).sub
     (hasFiberDeriv (k.chart_cOne.differentiableAt one_ne_zero)).fst).fderiv
 obtain ⟨c, l, m, n⟩ := simple_zero (h.chart_cOne.fst.sub k.chart_cOne.fst)
    (by rw [h.root, k.root, t, sub_self])
    (by rw [f];change 0 < (fiberDeriv u (p, a) 1).1 - (fiberDeriv v (p, a) 1).1;rw [h.derivative_y, k.derivative_y];linarith)
 refine ⟨c, decide (i.2 < j.2), l, m, ?_⟩

 have hh : ∀ᶠz in 𝓝 (p, a), u z ≠ v z ∧ decide ((u z).2 < (v z).2) = decide (i.2 < j.2) := by
    rcases lt_or_gt_of_ne (show i.2≠j.2 from fun e=>y (Prod.ext t e)) with b|b
    · exact (h.chart_cOne.continuousAt.snd.eventually_lt k.chart_cOne.continuousAt.snd
       (by rw [h.root,k.root];exact b)).mono fun z a=>
        ⟨fun s => a.ne (congrArg Prod.snd s), by simp [a, b]⟩
    exact (k.chart_cOne.continuousAt.snd.eventually_lt h.chart_cOne.continuousAt.snd
       (by rw [h.root,k.root];exact b)).mono fun z a=>
        ⟨fun s => a.ne (congrArg Prod.snd s.symm), by simp [not_lt_of_gt a, not_lt_of_gt b]⟩
 filter_upwards [hh, n] with z a b

 refine ⟨fun s => sub_neg.mp (b.1.mp s), fun s => ⟨sub_eq_zero.mp (b.2.mp s), a⟩, ?_⟩
 intro w
 have n := mt b.1.mpr w.not_gt
 have v := mt b.2.mpr w.ne'
 exact sub_pos.mp (lt_of_le_of_ne (le_of_not_gt n) (Ne.symm v))

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

open scoped ContDiff _root_.Topology Classical
open Set Filter

section
variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]

structure UpperCompactAt (f : Y→Set Z) (y : Y) : Prop where
 compact : IsCompact (f y)
 eventually_subset {U} (o : IsOpen U) (m : f y ⊆ U) : ∀ᶠ w in 𝓝 y, f w ⊆ U

lemma UpperCompactAt.through {f : Y→Set Z} {y : Y} (s : UpperCompactAt f y)
    {P : Y→Z→Prop} (h : ∀z ∈ f y, ∀ᶠ w in 𝓝 (y, z), w.2 ∈ f w.1 → P w.1 w.2) :
    ∀ᶠ q in 𝓝 y, ∀z ∈ f q, P q z := by
 let V: Set (Y×Z):={w | w.2∈f w.1 → P w.1 w.2}
 have k : {y} ×ˢ f y ⊆ interior V := by
    rintro ⟨x, z⟩ ⟨b, m⟩; rw [show x = y from b]
    exact mem_interior_iff_mem_nhds.mpr (h _ m)
 obtain ⟨A, B, a, b, k, m, e⟩ :=
   generalized_tube_lemma isCompact_singleton s.compact isOpen_interior k
 filter_upwards [a.mem_nhds (k (mem_singleton y)), s.eventually_subset b m] with q p v
 exact fun z r => (interior_subset (e (show (q, z) ∈ _ from ⟨p, v r⟩))) r

end

variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
  {σ : J→FramedCurve} {p : J} {w : Space}

open FramedCurve
variable {a : ℝ}

abbrev UpperCompactFiberAt (σ : J→FramedCurve) (p : J) (a : ℝ) :=
 UpperCompactAt (fun z => (σ z.1).fiber z.2) (p, a)

omit [NormedSpace ℝ J] [FiniteDimensional ℝ J] in
lemma UpperCompactFiberAt.throughOn
   (h : UpperCompactFiberAt σ p a) (P : J×ℝ→TransversePlane→Prop)
   (k : ∀z ∈ (σ p).fiber a,

       ∀ᶠ y in 𝓝 (p, a, z), y.2 ∈ (σ y.1).support → P (y.1, y.2.1) y.2.2) :
   ∀ᶠ y in 𝓝 (p, a), ∀x ∈ (σ y.1).fiber y.2, P y x := by
 apply UpperCompactAt.through h
 intro z e
 have t : Tendsto (fun y => (y.1.1, y.1.2, y.2)) (𝓝 ((p, a), z)) (𝓝 (p, a, z)) := by
     exact continuousAt_fst.fst.prodMk (continuousAt_fst.snd.prodMk continuousAt_snd)
 exact t.eventually (k z e)

structure GenericFiberAt (σ : J→FramedCurve) (p : J) (a : ℝ) : Prop where
 upperCompact : UpperCompactFiberAt σ p a
 generic : GenericAt (σ p) a
 locallyImplicit (z) (e : z ∈ (σ p).fiber a) : exists_localParametrization σ p (a, z)

lemma GenericFiberAt.isolated (h : GenericFiberAt σ p a) (z) (e : z ∈ (σ p).fiber a) :
   ∀ᶠ x in 𝓝 z, x ∈ (σ p).fiber a → x = z := by
 have t : Tendsto (fun x => (p, a, x)) (𝓝 z) (𝓝 (p, a, z)) := by
    exact continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id)
 by_cases d : vx ((σ p).conormal (a, z)) = 0
 · obtain ⟨_, u, v, k, r, f⟩ :=
     exists_foldBranches (h.locallyImplicit _ e) e d (h.generic.fold _ e d).1
      (h.generic.fold _ e d).2.1

   exact (t.eventually f.covers).mono fun x l i =>
      ((l i).2.elim id (fun e =>
         (f.branches.self_of_nhds.2.2.2.1 f.corner.symm).1.trans e)).symm.trans f.root
 obtain ⟨g, n⟩ := regular_chart (h.locallyImplicit _ e) e d
 exact (t.eventually n.unique).mono fun _ l i => (l i).symm.trans n.root

lemma isolates_finite {Y : Type} [TopologicalSpace Y] {s : Set Y} (k : IsCompact s)
   (h : ∀y ∈ s, ∀ᶠz in 𝓝 y, z ∈ s→z = y) : s.Finite := by
 refine k.finite (isDiscrete_iff_nhdsWithin.mpr fun z e => le_antisymm ?_ ?_)
 · rw [← principal_singleton]
   exact le_principal_iff.mpr (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨_, h z e,
         fun _ w => w.1 w.2⟩)
 exact pure_le_nhdsWithin e

lemma GenericFiberAt.finite_fiber (h : GenericFiberAt σ p a) : ((σ p).fiber a).Finite :=
  isolates_finite h.upperCompact.compact h.isolated

end

end OAI.Geometry.Skein.Projection
