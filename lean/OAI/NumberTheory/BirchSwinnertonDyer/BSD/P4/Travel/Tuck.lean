module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Travel.SliceCurve
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.GoodFil
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.FlowImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.ExpElementary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LieExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.OpenImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Joint
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Convex.Contractible

/-!
# Tucking logarithmic growth

On a cusp, split the map to a semiabelian variety into a continuous
map on a disk plus a cocharacter evaluated at the disk coordinate:

* After projection to the abelian variety, extend over the cusp in
  the algebraic probe curve. Lift this summand analytically by lifting
  its logarithm.
* The residual torus point on a punctured neighbourhood is meromorphic.
  We check this using points over the ring of functions meromorphic
  at zero (puncture membership in an open forced by a basic open and
  isolated zeroes).
* Peel off a cocharacter componentwise, leaving units. Only its log
  has growth.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Travel
open Common TruncPath CategoryTheory
open scoped Analytic
open Filter Topology

variable {G : GS ℂ} [G.IsSemiAV]

private lemma disk_log {x : ℂ → G.pt (.id ℂ)} {z : ℂ} {r : ℝ} (hr : 0 < r)
    (h : ContinuousOn x (Metric.ball z r)) :
    ∃ f : ℂ → G.Lie, ContinuousOn f (Metric.ball z r) ∧
      ∀ w ∈ Metric.ball z r, G.exp (f w) = x w := by
  classical
  let D := Metric.ball z r
  have hz : z ∈ D := Metric.mem_ball_self hr
  have := (convex_ball z r).contractibleSpace ⟨_,hz⟩
  have := (Metric.isOpen_ball (x:=z) (ε:=r)).locallyPathConnectedSpace
  obtain ⟨_,hw⟩ := G.surjective_exp_complex (x z)
  obtain ⟨f,-,hf⟩ := (cover.existsUnique_continuousMap_lifts
    ⟨_,h.domRestrict⟩ ⟨_,hz⟩ _ hw).exists
  refine ⟨fun w => if hw : w ∈ D then f ⟨w,hw⟩ else 0, ?_, ?_⟩
  · rw [_root_.continuousOn_iff_continuous_domRestrict, _root_.Set.domRestrict_dite]
    exact f.continuous
  · intro w hw
    dsimp only
    rw [_root_.dite_eq_left hw]
    exact congrFun hf ⟨_,hw⟩

-- As in [`FlowImpl`](../../Common/GS/FlowImpl.lean), with a frame at zero. A continuous logarithm
-- of an analytic plot is analytic.
private lemma analytic_log₀ {u : ℂ → G.Lie} {z : ℂ} (hz : u z = 0)
    (uc : ContinuousAt u z) (hx : G.AnalyticPtAt (fun w => G.exp (u w)) z) :
    AnalyticAt ℂ u z := by
  obtain ⟨c⟩ := (inferInstance : Nonempty (GS.Frame G))
  have h : AnalyticAt ℂ (c.e ∘ G.exp) 0 :=
    c.chart.analytic (by rw [map_zero]; exact c.src) (GS.Impl.analyticPtAt_exp G 0)
  obtain ⟨L,d⟩ := h.differentiableAt
  have e : L = ContinuousLinearMap.id ℂ _ := by
    ext w : 1
    exact ((d.restrictScalars ℝ).comp_hasDerivAt_of_eq _
      (GS.Impl.deriv_line w 0) (zero_smul ..).symm).unique (c.deriv (GS.Impl.isExp_exp G w))
  rw [e] at d
  obtain ⟨q,hq,he,ha⟩ := GS.Impl.ift h d
  have tc : AnalyticAt ℂ (q ∘ u) z := by
    rw [← he]
    exact c.chart.analytic (by rw [hz,map_zero]; exact c.src) hx
  rw [← hz] at hq ha
  exact (ha.comp (f := q ∘ u) tc).congr ((uc.eventually (q.open_source.mem_nhds hq)).mono
    fun _ hw => q.left_inv hw)

open AlgebraicGeometry

local notation "I" => RingHom.id ℂ
local notation "δ" => 𝓝[≠] (0 : ℂ)
local notation "D" => Metric.ball (0 : ℂ) (Real.exp 1)
local notation "D*" => (D \ {(0 : ℂ)})

lemma disk_analytic {x : ℂ → G.pt I} {z : ℂ} {r : ℝ} (hr : 0 < r)
    (h : ∀ w ∈ Metric.ball z r, G.AnalyticPtAt x w) :
    ∃ f : ℂ → G.Lie, ContinuousOn f (Metric.ball z r) ∧ AnalyticAt ℂ f z ∧
      ∀ w ∈ Metric.ball z r, G.exp (f w) = x w := by
  obtain ⟨u,uc,hu⟩ := disk_log hr (fun w hw => (h w hw).continuousAt.continuousWithinAt)
  have hz := Metric.mem_ball_self (x:=z) hr
  have ha : AnalyticAt ℂ (fun w => u w - u z) z := by
    apply analytic_log₀ (sub_self _)
      ((uc.continuousAt (Metric.isOpen_ball.mem_nhds hz)).sub continuousAt_const)
    refine ((h z hz).sub (GS.analyticPtAt_const (p:=G.exp (u z)))).congr ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
    rw [Pi.sub_apply,map_sub,hu w hw]
  exact ⟨u,uc,(ha.add (analyticAt_const (v:=u z))).congr
    (.of_forall fun _ => sub_add_cancel ..),hu⟩

private lemma abelian {C U : Sch ℂ} [C.IsCurve] (j : U ⟶ C)
    [IsOpenImmersion j.scheme.left] (f : U ⟶ G.space)
    (v : ℂ → C.pt I) (t : ℂ → U.pt I)
    (ht : ∀ᶠ z in δ, j.app I (t z) = v z) (hv : ∀ z ∈ D, C.AnalyticPtAt v z)
    {T : GS ℂ} {A : AV ℂ} {i : T ⟶ G} {p : G ⟶ A.toGS} (ex : GS.SmoothExact i p) :
    ∃ y : ℂ → G.pt I, G.AnalyticPtAt y 0 ∧
      ∀ᶠ z in δ, p.app I (f.app I (t z)) = p.app I (y z) := by
  have := C.integral_curve
  have := C.smooth_dim_curve
  have : Nonempty U.scheme.left := ⟨U.support (t 0)⟩
  have : IsProper A.toGS.space.scheme.hom :=
    inferInstanceAs (IsProper A.toGS.scheme.hom)
  obtain ⟨g,e⟩ := C.extend_open_proper_curve j (f ≫ p.space)
  obtain ⟨u,-,hu,he⟩ := disk_analytic (G := A.toGS) (Real.exp_pos 1) (fun z hz => (hv z hz).app g)
  obtain ⟨L,hL⟩ := LinearMap.exists_rightInverse_of_surjective _
    (LinearMap.range_eq_top.mpr ex.surjective_lie)
  refine ⟨_,(GS.Impl.analyticPtAt_exp G _).comp ((L.toContinuousLinearMap.analyticAt _).comp hu), ?_⟩
  filter_upwards [ht, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ (Real.exp_pos 1))] with z h hz
  change _ = p.app I (G.exp (L (u z)))
  have eq : p.lie (L (u z)) = u z := DFunLike.congr_fun hL _
  rw [p.app_exp, eq, he z hz, ← h]
  exact congrArg (fun q => Sch.NatHom.app q I (t z)) e.symm

-- Work over the ring of functions meromorphic at zero. Values outside
-- a punctured neighbourhood are arbitrary; we can change them all to
-- evaluations inside, so all tests hold on the nose.
private def M : Subalgebra ℂ (ℂ → ℂ) where
  carrier := {g | MeromorphicAt g 0}
  mul_mem' := MeromorphicAt.mul
  add_mem' := MeromorphicAt.add
  algebraMap_mem' _ := analyticAt_const.meromorphicAt

private def ev (z : ℂ) : M →+* ℂ :=
  (Pi.evalRingHom _ z).comp M.val.toRingHom

private def snip {m : ℂ → ℂ} (h : m =ᶠ[δ] id) : Sch.analyticRing ℂ (0:ℂ) →+* M :=
  (RingHom.pi (fun z => Sch.analyticEval _ (m z))).codRestrict M
    fun g => (AnalyticAt.meromorphicAt g.property).congr (h.symm.mono fun _ e => congrArg _ e)

private lemma invert (g : M) (h : ∀ z, ev z g ≠ 0) : IsUnit g :=
  isUnit_iff_exists_inv.mpr ⟨⟨_,MeromorphicAt.inv g.property⟩,
    Subtype.ext (funext fun z => mul_inv_cancel₀ (h z))⟩

private lemma modify {P : ℂ → Prop} (h : ∀ᶠ z in δ, P z) :
    ∃ m : ℂ → ℂ, m =ᶠ[δ] id ∧ ∀ z, P (m z) := by
  classical
  obtain ⟨z,hz⟩ := h.exists
  refine ⟨fun w => if P w then w else z, h.mono (fun _ h => _root_.ite_eq_left h),fun w => ?_⟩
  dsimp only
  split <;> assumption

omit [G.IsSemiAV] in
private lemma toric {C U : Sch ℂ} [C.IsCurve] (j : U ⟶ C)
    [IsOpenImmersion j.scheme.left] (f : U ⟶ G.space)
    (v : ℂ → C.pt I) (t : ℂ → U.pt I)
    (ht : ∀ᶠ z in δ, j.app I (t z) = v z) (hv : C.AnalyticPtAt v 0)
    {T : GS ℂ} {A : AV ℂ} {i : T ⟶ G} {p : G ⟶ A.toGS} (ex : GS.SmoothExact i p)
    (y : ℂ → G.pt I) (hy : G.AnalyticPtAt y 0)
    (e : ∀ᶠ z in δ, p.app I (f.app I (t z)) = p.app I (y z)) :
    ∃ a : T.pt (algebraMap ℂ M),
      ∀ᶠ z in δ, (show G.pt I from f.app I (t z)) - y z = i.app I (T.map (g := I) (ev z) rfl a) := by
  classical
  have := C.proper_curve
  have := LocallyOfFiniteType.isLocallyNoetherian C.scheme.hom
  have : CompactSpace C.scheme.left := QuasiCompact.compactSpace_of_compactSpace C.scheme.hom
  have : AlgebraicGeometry.IsNoetherian C.scheme.left := ⟨⟩
  have hc := TopologicalSpace.NoetherianSpace.isCompact j.scheme.left.opensRange.1
  obtain ⟨b,g,hb,hg,sub⟩ := (puncture_witness hv hc
    ((ht.frequently.mono (fun _ h => (j.range_app_local _).mp ⟨_,h⟩)).filter_mono
      nhdsWithin_le_nhds)).1
  obtain ⟨c,q⟩ := hy
  obtain ⟨m,hm,qm⟩ := modify (hg.and (((hb.and q).filter_mono nhdsWithin_le_nhds).and (ht.and e)))
  let r := algebraMap ℂ M

  have hl : C.map (g := r) (snip hm) rfl b ∈ Set.range (j.app r) := by
    rw [j.range_app_of_open, Sch.probe_map]
    rintro _ ⟨z,rfl⟩
    apply sub
    refine (PrimeSpectrum.mem_basicOpen _ _).mpr ?_
    exact fun hz => z.isPrime.ne_top
      (Ideal.eq_top_of_isUnit_mem _ hz (invert (snip hm g) (fun z => (qm z).1)))

  obtain ⟨d,hd⟩ := hl
  have dt (z) : U.map (g := I) (ev z) rfl d = t (m z) := by
    apply j.app_injective_of_mono I
    rw [j.naturality, hd, C.map_map, (qm z).2.2.1]
    exact (qm z).2.1.1

  let u : G.pt r := (show G.pt r from f.app r d) - G.map (g := r) (snip hm) rfl c
  have um (z) : G.map (g := I) (ev z) rfl u = (show G.pt I from f.app I (t (m z))) - y (m z) := by
    rw [map_sub, ← dt]
    congr 1
    · exact (f.naturality ..).symm
    rw [G.map_map]
    exact (qm z).2.1.2

  have hp : p.app r u = 0 := by
    apply A.toGS.maps_ext ev (b := fun _ => I) (fun _ => rfl) (fun _ _ h => Subtype.ext (funext h))
    intro z
    rw [map_zero, ← p.naturality, um, map_sub]
    exact sub_eq_zero.mpr (qm z).2.2.2

  obtain ⟨a,ha⟩ := (ex.exact r u).mp hp
  refine ⟨a, ?_⟩
  filter_upwards [hm] with z hz
  rw [i.naturality,ha,um,hz]
  rfl

local notation "gm" => GS.Gm ℂ

private def pin (z : ℂ) : (gm).pt I :=
  if h : z = 0 then 0 else Additive.ofMul (Units.mk0 z h)

private lemma pin_val {z} (hz : z ≠ 0) : (pin z).toMul.val = z := by
  rw [pin, _root_.dite_eq_right hz]; rfl

private lemma split_one (a : (gm).pt (algebraMap ℂ M)) :
    ∃ (k : gm ⟶ gm) (r : ℂ → (gm).pt I), (gm).AnalyticPtAt r 0 ∧
      ∀ᶠ z in δ, (gm).map (g := I) (ev z) rfl a = k.app I (pin z) + r z := by
  let f := a.toMul.val
  have nt : meromorphicOrderAt f.1 0 ≠ ⊤ := by
    intro h
    obtain ⟨z,hz⟩ := (meromorphicOrderAt_eq_top_iff.mp h).exists
    exact (a.toMul.isUnit.map (ev z)).ne_zero hz
  obtain ⟨n,hn⟩ := WithTop.ne_top_iff_exists.mp nt
  obtain ⟨g,hg,h0,eq⟩ := (meromorphicOrderAt_eq_int_iff f.property).mp hn.symm
  have ne := hg.continuousAt.eventually_ne h0
  refine ⟨n • 𝟙 _,fun z => pin (g z), GS.Gm.analyticPtAt_iff.mpr
    (hg.congr (ne.mono fun _ h => (pin_val h).symm)), ?_⟩
  filter_upwards [eq,self_mem_nhdsWithin,ne.filter_mono nhdsWithin_le_nhds] with z e hz h
  rw [GS.zsmul_app]
  apply Additive.toMul.injective
  apply Units.ext
  change f.1 z = ((show ℂˣ from (pin z).toMul) ^ n).val * (pin (g z)).toMul.val
  rw [e, sub_zero, Units.val_zpow_eq_zpow_val,pin_val hz,pin_val h]; rfl

private lemma peel {T : GS ℂ} [T.IsTorus] (a : T.pt (algebraMap ℂ M)) :
    ∃ (k : gm ⟶ T) (r : ℂ → T.pt I), T.AnalyticPtAt r 0 ∧
      ∀ᶠ z in δ, T.map (g := I) (ev z) rfl a = k.app I (pin z) + r z := by
  have s : T.Split := GS.IsTorus.geometric_split (G:=T) I
  obtain ⟨n,⟨e⟩⟩ := s
  let b := e.hom.app _ a
  choose k r hr h using fun j => split_one (b j)
  refine ⟨GS.piLift k ≫ e.inv, _, (GS.analyticPtAt_pi.mpr hr).app e.inv, ?_⟩
  filter_upwards [eventually_all.mpr h] with z hz
  rw [GS.comp_app, ← map_add]
  have : e.inv.app _ b = a := (GS.isoPt e _).symm_apply_apply _
  refine (congrArg _ this.symm).trans ?_
  rw [← e.inv.naturality]
  exact congrArg _ (funext hz)

private lemma tuck {C U : Sch ℂ} [C.IsCurve] (j : U ⟶ C)
    [IsOpenImmersion j.scheme.left] (f : U ⟶ G.space)
    (v : ℂ → C.pt I) (t : ℂ → U.pt I) (x : ℂ → G.pt I)
    (ht : ∀ z ∈ D*, j.app I (t z) = v z) (hv : ∀ z ∈ D, C.AnalyticPtAt v z)
    (hx : ∀ z, f.app I (t z) = x z) :
    ∃ (k : gm ⟶ G) (u : ℂ → G.pt I), ContinuousOn u D ∧
      ∀ z ∈ D*, k.app I (pin z) + u z = x z := by
  have b := Metric.mem_ball_self (x:=(0:ℂ)) (Real.exp_pos 1)
  have n : D* ∈ δ := inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds b))
    self_mem_nhdsWithin
  have ht' := (eventually_mem_set.mpr n).mono ht
  obtain ⟨T,A,i,p,hT,ex⟩ := GS.IsSemiAV.exists_extension (G := G)
  obtain ⟨y,hy,e⟩ := abelian j f v t ht' hv ex
  obtain ⟨a,ha⟩ := toric j f v t ht' (hv 0 b) ex y hy e
  obtain ⟨l,r,hr,pr⟩ := peel a
  let k := l ≫ i
  let u z := if z = 0 then i.app I (r 0) + y 0 else x z - k.app I (pin z)
  refine ⟨k,u,?_,fun z hz => by rw [show u z = _ from _root_.ite_eq_right (show z ≠ 0 from hz.2)]; abel⟩
  intro z hz
  apply ContinuousAt.continuousWithinAt
  apply GS.AnalyticPtAt.continuousAt
  rcases eq_or_ne z 0 with rfl|ne
  · refine ((hr.app i).add hy).congr ?_
    filter_upwards [eventually_nhdsWithin_iff.mp (ha.and pr)] with z h
    rcases eq_or_ne z 0 with rfl|hn
    · exact (_root_.ite_eq_left rfl).symm
    obtain ⟨h₁,h₂⟩ := h hn
    rw [h₂,map_add] at h₁
    have d : x z - y z = k.app I (pin z) + i.app I (r z) :=
      (congrArg (· - y z) (hx z).symm).trans h₁
    change i.app I (r z) + y z = _
    unfold u
    rw [_root_.ite_eq_right hn, sub_eq_iff_eq_add.mp d]
    abel
  · have mem : D* ∈ 𝓝 z := (Metric.isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨hz,ne⟩
    have atT : U.AnalyticPtAt t z := j.analytic_of_open ((hv z hz).congr
      ((eventually_mem_set.mpr mem).mono fun w hw => (ht w hw).symm))
    have atX : G.AnalyticPtAt x z := (atT.app f).congr (.of_forall hx)
    have atPin : (gm).AnalyticPtAt pin z :=
      GS.Gm.analyticPtAt_iff.mpr (analyticAt_id.congr ((eventually_ne_nhds ne).mono
        fun _ h => (pin_val h).symm))
    exact (atX.sub (atPin.app k)).congr ((eventually_ne_nhds ne).mono fun _ h => (_root_.ite_eq_right h).symm)

theorem cusp_log (x : ℂ → G.pt (.id ℂ)) (h : Cusp G.space (Real.exp 1) x) :
    ∃ f : ℂ → G.Lie, ContinuousOn f (halfPlane (Real.exp 1)) ∧
    (∀ w ∈ halfPlane (Real.exp 1), G.exp (f w) = x w) ∧
    Modest (fun w : {z : ℂ // z.re ≤ 0} => ‖w.1‖) (fun w => f w.1) := by
  classical
  obtain ⟨C,U,j,f,v,hC,op,hv,hit⟩ := h
  have : C.IsCurve := ⟨hC⟩
  obtain ⟨t₀,-⟩ := hit 0 (by simp [halfPlane])
  have : Nonempty (U.pt I) := ⟨t₀⟩
  have ht : ∀ z ∈ D*, ∃ t, j.app I t = v z := by
    rintro z ⟨hz,ne⟩
    have e := Complex.exp_log ne
    obtain ⟨t,h,-⟩ := hit (Complex.log z) (by simpa [halfPlane,e] using hz)
    rw [e] at h
    exact ⟨_,h⟩
  choose! t ht using ht
  obtain ⟨k,u,uc,hu⟩ := tuck j f v t _ ht hv (fun _ => rfl)
  obtain ⟨g,gc,hg⟩ := disk_log (Real.exp_pos 1) uc
  let b := (GS.Gm.dlog ℂ).symm 1
  have pb (w : ℂ) : (gm).exp (w • b) = pin (Complex.exp w) := by
    apply Additive.toMul.injective
    apply Units.ext
    rw [pin_val (Complex.exp_ne_zero w), GS.Gm.exp_complex,map_smul]
    simp [b]
  have ed : Set.MapsTo Complex.exp (halfPlane (Real.exp 1)) D :=
    fun w hw => by simpa [halfPlane] using hw
  refine ⟨fun w => w • k.lie b + g (Complex.exp w),
    (continuousOn_id.smul continuousOn_const).add (gc.comp Complex.continuous_exp.continuousOn ed), ?_, ?_⟩
  · intro w hw
    obtain ⟨s,h₁,h₂⟩ := hit w hw
    have em : Complex.exp w ∈ D* := ⟨ed hw, Complex.exp_ne_zero _⟩
    have eq := j.app_injective_of_mono I ((ht _ em).trans h₁.symm)
    rw [map_add, ← k.lie.map_smul, ← k.app_exp, pb, hg _ (ed hw), hu _ em, eq]
    exact h₂
  · apply Reg.add
    · exact Reg.smul Slow.self (Reg.const _)
    have sub : Metric.closedBall (0 : ℂ) 1 ⊆ D :=
      Metric.closedBall_subset_ball (by simp)
    refine Modest.compact (isCompact_closedBall _ _) (fun l =>
      l.continuous_of_finiteDimensional.comp_continuousOn (gc.mono sub)) (fun w => ?_)
    simpa [Complex.norm_exp] using w.2

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Travel
