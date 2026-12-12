module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Transport.Lifts
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Transport.DyadicLift

/-!
# Input a trace in the deformation chart
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence Analytic Groups Pink AG PurePeriod Matrix Set Filter _root_.Topology
open scoped Plot PointedDomain Matrix.Norms.Operator
open scoped Flank
open PeriodBounds.MarkedSystems

variable [DomainLaws] [PureDomainLaws] {s : Pink.System} {J : PointedDomain} {S B : Flank s}
  (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E]
  (sng : JacobiPresentation s J S B) (k : GeometricPeriods B)

namespace Scene
variable {E sng k} (r : Scene E sng k)
open scoped unitInterval

omit [DomainLaws] [PureDomainLaws] in
lemma toward_high {α : Type*} {l : Filter α} {z : α → ℂ}
    (h : Tendsto (e ∘ z) l (𝓝 0)) : Tendsto z l high := by
  apply tendsto_comap_iff.mpr
  refine tendsto_atTop.2 fun t => ?_
  filter_upwards [h.norm.eventually (gt_mem_nhds
    (by rw [norm_zero]; exact Real.exp_pos _ : ‖(0:ℂ)‖ < Real.exp (-(2*Real.pi*t))))] with i hi
  rw [Function.comp_apply,norm_e,Real.exp_lt_exp,neg_lt_neg_iff,
    mul_lt_mul_iff_right₀ (by positivity)] at hi
  exact hi.le

def threadOf (x) (v : I → r.Star.Pt) (z : I → ℂ) (b : I → B.dom)
    (cv : ContinuousOn v (Ioi 0))
    (cz : ContinuousOn z (Ioi 0)) (cb : ContinuousOn b (Ioi 0))
    (lim : Tendsto (r.inStar ∘ v) (𝓝[>] 0) (𝓝 (r.foot x)))
    (eq : ∀ ⦃i⦄, 0 < i → e (z i) = (r.inStar (v i)) r.D.t)
    (lies : ∀ ⦃i⦄, 0 < i → B.π (b i) = r.L.big (r.proj.pt (v i))) :
    r.Thread x where
  v := v
  y i := ((r.glass (r.inStar (v i))).1,z i)
  b := b
  cv := cv
  cb := cb
  lies h := lies h
  lim := lim

  cy :=
    ((continuous_iff_continuousAt.mpr (fun _ =>
      (r.glass_iso _).holAt.continuousAt)).comp_continuousOn
      (r.inStar.continuous.comp_continuousOn cv)).fst.prodMk cz
  coord h := Prod.ext rfl (eq h).symm
  skyLim := by
    have u := (r.glass_iso _).holAt.continuousAt.tendsto.comp lim
    rw [r.glass_foot,nhds_prod_eq] at u
    exact u.fst.prodMk (toward_high (u.snd.congr'
      (eventually_nhdsWithin_of_forall fun _ h => (eq h).symm)))

variable {r}

namespace Thread

variable {x : r.X.H.Mark} (a : r.Thread x)

def liftComparison : B.P := a.offset.choose

lemma gamma : a.liftComparison ∈ B.Γ := a.offset.choose_spec.fst

def righted := a.shift rfl a.gamma
lemma correct : a.righted.Tuned := a.offset.choose_spec.snd


lemma limit (W : I → GL B.P.n ℂ)
    (eq : ∀ i, 0 < i → (W i).val = k.P.e (a.b i)) :
    Tendsto (fun i => sng.E.f (-(a.y i).2) * a.liftComparison.val * W i)
      (𝓝[>] 0) (𝓝 (r.post x).play.P) := by
  refine Units.isOpenEmbedding_val.tendsto_nhds_iff.mpr (a.correct.limit.congr' ?_)
  refine eventually_nhdsWithin_of_forall fun i p => ?_
  have m : k.C.p (a.b i) ∈ k.P.U := by
    change k.C.u (B.π _) ∈ _
    rw [a.lies p, r.L.big_eq]
    exact r.L.mem _
  rw [Function.comp_apply,_root_.mul_assoc,Units.val_mul,Units.val_mul,eq i p,
    ← k.eqvt m a.gamma]
  rfl

end Thread
end Scene
end OAI.AlgebraicGeometry.ZilberPink.Jacobi
