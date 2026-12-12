module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Tangential.ContactLift

/-!
# Equivariance of contact lifts
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence Analytic Groups Pink AG PurePeriod Matrix Set Filter _root_.Topology
open scoped Plot PointedDomain Matrix.Norms.Operator
open scoped Flank

variable [DomainLaws] [PureDomainLaws] {s : System} {J : PointedDomain} {S B : Flank s} {sng : JacobiPresentation s J S B}
  {k : GeometricPeriods B}

namespace Spot
variable {d d' : Spot sng k}

lemma Cap.shift {c c' f f'} (h : d.Cap c f) (h' : d'.Cap c' f')
    (e₁ : d.v = d'.v) (e₂ : d.w = d'.w)
    {g} (hg : g ∈ B.Γ) {b : J.dom → J.dom} {s : ℂ → ℂ}
    (bs : Tendsto b (𝓝 d.x) (𝓝 d'.x)) (ss : Tendsto s high high)
    (cont : Continuous s) (es : ∀ z, e (s z) = e z)
    (eq : ∀ y ∈ sng.tube, sng.arc (b y.1, s y.2) = B.act g (sng.arc y)) :
    ∀ᶠ y in sky d.w, f' (y.1,s y.2) = B.act g (f y) := by
  let r (y : k.Sheets) := (y.1,s y.2)
  have rc : Continuous r := continuous_fst.prodMk (cont.comp continuous_snd)
  have rs : Tendsto r (sky d.w) (sky d'.w) := by
    rw [e₂]
    exact tendsto_fst.prodMk (ss.comp tendsto_snd)
  have e : k.C.p ∘ f =ᶠ[sky d.w] k.C.p ∘ (f' ∘ r) := by
    refine h.fly.lies.trans (EventuallyEq.trans ?_ (h'.fly.lies.symm.comp_tendsto rs))
    refine ((h.tent.unique (d := c') (by rw [e₁,e₂]; exact h'.tent)).comp_tendsto sky_clear).trans ?_
    simp [Function.comp_def,r,skyDown,es]
  obtain ⟨a,m,t⟩ := k.patch (fun _ => sky_connected)
    (h.fly.hol.mono fun _ g => g.continuousAt)
    ((rs.eventually h'.fly.hol).mono fun _ g => g.continuousAt.comp rc.continuousAt) e
  have bz : Tendsto (fun y => (b y.1,s y.2)) (sky d.x) (sky d'.x) :=
    (bs.comp tendsto_fst).prodMk (ss.comp tendsto_snd)
  obtain ⟨⟨x,z⟩,p,q,t₀,M⟩ := (h.fits.and ((bz.eventually h'.fits).and
    ((d.track.eventually t).and (eventually_mem_set.mpr (sng.through d.x))))).exists
  simp only [Function.comp_apply] at t₀ p q
  have aeq := eq _ M
  have ch : k.chart sng (b x,s z) = r (k.chart sng (x,z)) := by
    dsimp at aeq
    simp [r,GeometricPeriods.chart,es,aeq,GeometricPeriods.down hg]
  rw [ch] at q
  rw [p,q,aeq] at t₀
  have u : a = g := congrArg Subtype.val
    (B.venue.smul_inj (g := ⟨a,B.Gamma_moves _ m⟩) (h := ⟨g,B.Gamma_moves _ hg⟩) m hg t₀)
  exact u ▸ t.symm

lemma Cap.turn {c f} (h : d.Cap c f) :
    ∀ᶠ y in sky d.w, f (y.1,y.2+1) = B.act (sng.I (sng.n 1)) (f y) := by
  have ss : Tendsto (·+1) high high :=
    (tendsto_snd.comp (tendsto_sky_step.comp (sky_const (x:=d.x))))
  exact h.shift h rfl rfl sng.insert tendsto_id ss (by fun_prop) e_step fun _ m =>
    sng.turn m

lemma Cap.moves {c f c' f'} (h : d.Cap c f) (h' : d'.Cap c' f')
    (e₁ : d.v = d'.v) (e₂ : d.w = d'.w)
    {g} (hg : g ∈ sng.Γ) (gx : J.act g d.x = d'.x) :
    ∀ᶠ y in sky d.w, f' y = B.act (sng.I g) (f y) :=
  h.shift h' e₁ e₂ (sng.I_mem hg)
    (gx ▸ (DomainLaws.hol_act J g _).continuousAt.tendsto)
    tendsto_id continuous_id (fun _ => rfl) fun _ m =>
      sng.arc_move hg m

end Spot
end OAI.AlgebraicGeometry.ZilberPink.Jacobi
