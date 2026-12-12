module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.Continuation.ArchimedeanChart

/-!
Fast alignment on shuttles. Adapts *Arithmetic estimates* HodgeBounds.MaskedCompletion.
-/

@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Transit

open Tangent OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Grid
open Real Matrix Adapter
open scoped Alphabet

open LocalStep PeriodCalibration HodgeBounds ShearCalibration Arena OAI.NumberTheory.Transcendence.Schanuel Circuit Filter
open scoped _root_.Topology UpperHalfPlane

open Metric SurfaceMetric
variable {L : TensorBand} {O : VariationTuple} {E : IntermediateField ℚ ℂ}
  {m : PlaneChart O E} {V : TensorPresentation O L.n} {Φ : Set Move} {φ : Move}
variable {x y : O.Mark} {s w : ℂ} {z u : m.P.A →+* ℂ}

namespace DiscCover

lemma walkable (h : DiscCover Φ m x y) (v : valid Φ φ) : Walkable m φ :=
  fun a j => (h.route v a j).1

lemma left (h : DiscCover Φ m x y) (v : valid Φ φ) (a : At φ s 0 z) :
    Match m z x := by
  intro j
  obtain ⟨b,r⟩ := h.route v a j
  apply (O.B j).open.ext_ring
  · exact fun i => (b i).trans (((O.U j).loc (x j)).commutes i).symm
  exact fun i => (r i).trans (by rw [zero_mul,add_zero];rfl)

lemma right (h : DiscCover Φ m x y) (v : valid Φ φ) (a : At φ s 1 z) :
    Match m z y := by
  intro j
  obtain ⟨b,r⟩ := h.route v a j
  apply (O.B j).open.ext_ring
  · exact fun i => (b i).trans (((O.U j).loc (y j)).commutes i).symm
  exact fun i => (r i).trans (by rw [one_mul, add_sub_cancel];rfl)

lemma fast {c N} (R : FourierArray m V c) (h : DiscCover Φ m x y) (v : valid Φ φ)
    (step : O.Step x y) (co : ChartBranch m φ s N)
    (l : At φ s 0 z) (r : At φ s 1 u) :
    let left := R.frame (h.left v l)
    let right := R.frame (h.right v r)
    Quick (R.step left right) 1 ∧ Quick (R.step right left) 1 := by
  dsimp only
  obtain ⟨C,a,ha,rfl⟩ := co.launch l (h.left v l)
  let D := ball (0:ℂ) 16
  have d : (0:ℂ) ∈ D := mem_ball_self (by norm_num)
  have e : (1:ℂ) ∈ D := by norm_num [D]
  have : ContractibleSpace D := (convex_ball ..).contractibleSpace ⟨_,d⟩
  have : LocallyPathConnectedSpace D := isOpen_ball.locallyPathConnectedSpace
  let inc : ContinuousMap D (AnalyticChart m.P φ s) :=
    ⟨fun z => ⟨z,h.disk v s _ (by simpa only [D,mem_ball,dist_zero_right] using z.prop)⟩, by fun_prop⟩
  have cov : IsCoveringMap C.p := C.fleet.cover
  obtain ⟨f,fa,ff⟩ := (cov.existsUnique_continuousMap_lifts inc ⟨_,d⟩ a (Subtype.ext ha)).exists
  have val (z : D) : (C.p (f z)).val = z := congrArg Subtype.val (congrFun ff z)
  let b := f ⟨_,e⟩
  have hb : (C.p b).val = 1 := val _
  have loc : C.x b = y := by
    funext j
    obtain ⟨g,c,A,B,p⟩ := step j

    have eq : (fun z => C.x (f z) j) = D.domRestrict g := by
      refine (O.U j).mark_properties.1.eq_of_comp_eq
        ((continuous_apply j).comp (C.cont.comp f.continuous)) c.domRestrict ?_ ⟨_,d⟩ ?_
      · funext z
        apply (O.B j).open.homeo.injective
        apply Subtype.ext
        change (O.B j).z (C.x (f z) j) = (O.B j).z (g z)
        rw [p z z.prop]
        funext i
        change O.loc _ _ _ = _
        rw [← C.beat _ j, RingHom.comp_apply,
          (h.route v (C.through (f z)) j).2 i,val]
        rfl
      rw [fa]
      exact A.symm
    exact (congrFun eq ⟨_,e⟩).trans B
  subst y
  obtain rfl := l.eq (ha ▸ C.through a : At φ s 0 _)
  obtain rfl := r.eq (hb ▸ C.through b : At φ s 1 _)
  let g := Function.extend Subtype.val f (fun _ => a)
  have gf (z : D) : g z = f z := Subtype.val_injective.extend_apply ..
  have cg : ContinuousOn g D := continuousOn_iff_continuous_domRestrict.mpr
    (f.continuous.congr (fun z => (gf z).symm))
  have pg z (hz : z ∈ D) : (C.p (g z)).val = z :=
    (congrArg (fun t => (C.p t).val) (gf ⟨_,hz⟩)).trans (val _)
  have la : g 0 = a := (gf ⟨_,d⟩).trans fa
  have rb : g 1 = b := gf ⟨_,e⟩
  have sub : ball 1 8 ⊆ D := ball_subset_ball' (by norm_num)
  have sub' : ball 0 8 ⊆ D := ball_subset_ball (by norm_num)
  have dash := R.reliable.arch (C.marked R.toKit co)
  refine ⟨(dash a b).2 ?_,(dash b a).2 ?_⟩
  · rw [LocalStep.Dash,ha,hb]
    exact ⟨by simp,g,cg.mono sub, fun _ hx => pg _ (sub hx),la,rb⟩
  rw [LocalStep.Dash,hb,ha]
  exact ⟨by simp,g,cg.mono sub', fun _ hx => pg _ (sub' hx),rb,la⟩

lemma edges (h : DiscCover Φ m x y) (v : valid Φ φ) (s : ℂ)
    {k D : ℝ} (pos : 0 ≤ k) (cost : 1 ≤ D) :
    Edges (AnalyticChart m.P φ s) 0 1 D k ∧ Edges (AnalyticChart m.P φ s) 1 0 D k := by
  have small : exp (-D*k) ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) pos)
  have ball (a : ℂ) (ha : ‖a‖ ≤ 1) : ball a (exp (-D*k)) ⊆ (AnalyticChart m.P φ s : Set ℂ) :=
    fun z hz => h.disk v s _ (by
      rw [mem_ball] at hz
      have p := dist_triangle z a 0
      simp only [dist_zero_right] at p
      linarith)
  exact ⟨⟨by simp;linarith,by simpa,ball _ (by simp),ball _ (by simp),by simpa using small⟩,
         ⟨by simpa,by simp;linarith,ball _ (by simp),ball _ (by simp),by simpa using small⟩⟩
end DiscCover

end OAI.AlgebraicGeometry.ZilberPink.Transport.Transit
