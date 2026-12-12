module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Transport.Markings

/-!
# Lift charts
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence Analytic Groups Pink AG PurePeriod Matrix Set Filter _root_.Topology
open scoped Plot PointedDomain Matrix.Norms.Operator
open scoped Flank
open PeriodBounds.MarkedSystems

variable [DomainLaws] [PureDomainLaws] {s : System} {J : PointedDomain} {S B : Flank s}
  (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E]
  (sng : JacobiPresentation s J S B) (k : GeometricPeriods B)

namespace Scene
variable {E sng k} (r : Scene E sng k)
open scoped unitInterval

abbrev Star := r.D.star.U
abbrev inStar := r.D.star.loc.pt

abbrev foot (x : r.X.H.Mark) := r.σ.pt (r.X.H.loc x)
abbrev baseW (x) := (r.post x).w

lemma continuousW : Continuous r.baseW :=
  (continuous_pi (fun _ => Sol.continuous_apply _)).comp r.X.H.loc.continuous

lemma continuous_foot : Continuous r.foot := r.σ.pt.continuous.comp r.X.H.loc.continuous

def glass (y : r.D.R.Pt) : k.Sheets := (y ∘ r.D.w, y r.D.t)

lemma glass_foot (x) : r.glass (r.foot x) = (r.baseW x,0) :=
  Prod.ext (funext fun i => congrArg _ (r.σw i))
    ((congrArg _ r.σt).trans (map_zero (r.X.H.loc x)))

lemma glass_iso (y) : HolIsoAt r.glass y := by
  have u (p) : HolIsoAt (fun v : Option k.P.I → ℂ => (v ∘ some,v none)) p :=
    ⟨(RegAt.pi fun _ => regAt_id.apply _).prodMk (regAt_id.apply _),
     fun v => Transport.splice v.1 v.2,
     RegAt.pi (by rintro (_|_); exact regAt_snd; exact regAt_fst.apply _),
     .of_forall (fun _ => funext (by rintro (_|_) <;> rfl)),.of_forall fun _ => rfl⟩
  exact (u _).comp (r.D.core.chart.iso y)

/-- Log-chart on a convex high region. -/
structure LiftChart where
  T : Set k.Sheets
  convex : Convex ℝ T
  f : k.Sheets → B.dom
  g : k.Sheets → r.Star.Pt
  cf : ContinuousOn f T
  cg : ContinuousOn g T
  joins {y} : y ∈ T → B.π (f y) = r.L.big (r.proj.pt (g y))
  covers {y} : y ∈ T → r.glass (r.inStar (g y)) = skyDown y

structure LiftChart.Suits {r : Scene E sng k} (o : r.LiftChart) (x) : Prop where
  cap : ∃ c, (r.post x).Cap c o.f
  sky_mem : o.T ∈ sky (r.baseW x)
  lim : Tendsto (r.inStar ∘ o.g) (sky (r.baseW x)) (𝓝 (r.foot x))

/-- Compatibility of an arbitrary cap with interior deformation points. -/

lemma compat {x c f} (cap : (r.post x).Cap c f)
    {D : Type} {l : Filter D} {y : D → k.Sheets} (sy : Tendsto y l (sky (r.baseW x)))
    {v : D → r.Star.Pt} (sv : Tendsto (r.inStar ∘ v) l (𝓝 (r.foot x)))
    (e : ∀ᶠ i in l, r.glass (r.inStar (v i)) = skyDown (y i)) :
    ∀ᶠ i in l, B.π (f (y i)) = r.L.big (r.proj.pt (v i)) := by
  let w := r.L.canvas ∘ r.D.v.pt ∘ r.inStar ∘ v
  have t : Tendsto w l (𝓝 (r.post x).v) := by
    have a : (r.post x).v = r.L.canvas (r.D.v.pt (r.foot x)) := congrArg r.L.canvas
      (congrArg (fun h => h.pt (r.X.H.loc x)) r.σv.symm)
    rw [a]
    exact (r.L.oc.morph.continuous.comp r.D.v.pt.continuous).continuousAt.tendsto.comp sv
  have eq : k.C.p ∘ f ∘ y =ᶠ[l] w := by
    refine (cap.fly.lies.comp_tendsto sy).trans (cap.tent.eq (sky_clear.comp sy) t ?_)
    filter_upwards [e] with i hi j
    rw [← hi]
    refine (congrFun (r.L.z_eq _).symm _).trans ?_
    change (r.inStar (v i)) (r.D.v.ψ _) = _
    rw [r.D.eqn,map_mul,map_pow]; rfl
  filter_upwards [eq] with i hi
  apply k.C.openImm.imm.injective
  rw [r.L.big_eq]
  exact hi.trans (congrArg r.L.canvas (congrArg (fun h => h.pt (v i)) (r.D.loc_proj _).symm))

lemma awning (x) : ∃ o : r.LiftChart, ∀ᶠ a in 𝓝 x, o.Suits a := by
  obtain ⟨c,f,h⟩ := (r.post x).cap
  obtain ⟨F,hF,left,right⟩ := (r.glass_iso (r.foot x)).exists_inverse
  let g := Function.invFun r.inStar ∘ F ∘ skyDown
  rw [r.glass_foot] at hF right
  have eq : F ∘ skyDown =ᶠ[sky (r.baseW x)] r.inStar ∘ g := by
    filter_upwards [right.comp_tendsto sky_clear] with y e
    refine (Function.invFun_eq ?_).symm
    have : F (skyDown y) ∈ range r.inStar := by
      rw [r.D.star.range_pt]
      exact (congrArg Prod.snd e).trans_ne (e_ne _)
    exact this
  have cov : ∀ᶠ y in sky (r.baseW x), r.glass (r.inStar (g y)) = skyDown y :=
    (eq.symm.fun_comp r.glass).trans (right.comp_tendsto sky_clear)
  have lim : ∀ᶠ a in 𝓝 x, Tendsto (r.inStar ∘ g) (sky (r.baseW a)) (𝓝 (r.foot a)) := by
    filter_upwards [(r.continuousW.prodMk continuous_const).continuousAt.eventually hF.eventually,
      r.continuousW.continuousAt.eventually (sky_near eq),
      r.continuous_foot.continuousAt.eventually left] with a fa ea la
    have b : F (r.baseW a, 0) = r.foot a := by rw [← r.glass_foot]; exact la
    exact b ▸ ((fa.continuousAt.tendsto.comp sky_clear).congr' ea)

  have cg : ∀ᶠ y in sky (r.baseW x), ContinuousAt g y := by
    filter_upwards [sky_clear.eventually hF.eventually,sky_eventually eq] with y fy e
    have sy : ContinuousAt skyDown y :=
      continuousAt_fst.prodMk (analyticAt_e.continuousAt.comp continuousAt_snd)
    exact r.D.star.openImm.isOpenEmbedding.isEmbedding.continuousAt_iff.mpr
      ((fy.continuousAt.comp sy).congr e)
  obtain ⟨T,m,-,conv,sub⟩ := sky_convex ((((r.compat h tendsto_id lim.self_of_nhds cov).and
    cov).and h.fly.hol).and cg)
  refine ⟨⟨T,conv,f,g,
      fun _ y => (sub y).1.2.continuousAt.continuousWithinAt,
      fun _ y => (sub y).2.continuousWithinAt,
      fun y => (sub y).1.1.1, fun y => (sub y).1.1.2⟩,?_⟩
  filter_upwards [h.near (y := r.post) r.mast.continuous.continuousAt.tendsto
      r.continuousW.continuousAt.tendsto,
    r.continuousW.continuousAt.eventually (sky_near (eventually_mem_set.mpr m)),
    lim] with a ha ma la using ⟨⟨_,ha⟩, ma, la⟩

end Scene
end OAI.AlgebraicGeometry.ZilberPink.Jacobi
