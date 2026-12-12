module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.PureDomainLaws
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.PureDescent
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Pure.AutomorphicForms
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Dyadic.Contraction
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Dyadic.Saturation
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Dyadic.Adelic
import OAI.AlgebraicGeometry.ZilberPink.Pink.IntegralNeat
import OAI.NumberTheory.Transcendence.Groups.Affine.Euclidean

/-!
# Pure seats: dyadic systems
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.Pure

open OAI.NumberTheory.Transcendence Groups Pink PurePeriod Jacobi.Dyadic AG Set

variable (m : PointedDomain)

abbrev qdeck : m.rats →* m.P.pts ℚ :=
  (m.moves.subtype.comp m.rats.subtype).codRestrict _ fun x => x.property

abbrev dyadic : m.rats →* group m.P := (rat m.P).comp (qdeck m)

lemma dyadic_see (x) : emb m.P (dyadic m x) = x.val.val := emb_rat ..

lemma gamma_blue (x : m.P.pts ℚ) :
    x.val ∈ m.Gamma (blue m) ↔
      x.val ∈ m.moves ∧ x.val ∈ m.P.pts ℤ ∧ rat m.P x ∈ K m.P := by
  rw [gamma_blue_iff]
  have e : diag2 m x = (rat m.P x).val := (diag_eval _ dy x).trans (local_dy ..)
  rw [e];rfl

variable {m} [DomainLaws] [PureDomainLaws] (hp : m.Prime) (s : System) {L : m.Level} (hc : m.IntegralNeat L)

lemma gamma_dyadic (small : L.val ≤ (blue m).val) (g : (hp.venue s hc).Γ) :
    dyadic m (deck _ g) ∈ K m.P :=
  ((gamma_blue _ (qdeck m (deck _ g))).mp (PointedDomain.Gamma_mono small g.property)).2.2

lemma prime_crate (small : L.val ≤ (blue m).val) :
    DyadicCriterion (hp.venue s hc) (dyadic m) (K m.P) := by
  have := sigma m.P
  have := td m.P
  refine crate m.P.closed hp.centerless hp.red m.D.conn m.moves.subtype continuous_subtype_val
    rfl ?_ ?_ hp.lights.elliptic _ (adelic m.P hp.centerless) (dyadic_see m) (open_K _)
    (compact_K _) (gamma_dyadic hp s hc small)
  · intro g hg
    have h : (⟨g,hg⟩ : m.P) ∈ zClosure (Subtype.val '' connectedComponent (1 : m.moves)) := by
      rw [DomainLaws.zdense]; trivial
    refine zClosure_minimal ?_ (zClosed_zClosure.preimage regular_subtype_val) h
    rintro _ ⟨x,hx,rfl⟩
    exact subset_zClosure ⟨x,hx,rfl⟩
  · intro g hg
    have h : (⟨g,hg⟩ : m.P) ∈ zClosure (m.Gamma L : Set m.P) := by
      rw [hp.lights.mono]; trivial
    refine zClosure_minimal ?_ (zClosed_zClosure.preimage regular_subtype_val) h
    intro x hx
    exact subset_zClosure ⟨⟨_,m.Gamma_moves _ hx⟩,hx,rfl⟩

include hp in
lemma determinant (g : m.P) : g.val.det ^ 2 = 1 := by
  have z : ZClosed {g : m.P | g.val.det ^ 2 = 1} := Regular.zClosed_eq (by fun_prop) regular_const
  have h : g ∈ zClosure (m.Gamma (blue m) : Set m.P) := by rw [hp.lights.mono]; trivial
  refine zClosure_minimal ?_ z h
  intro x hx
  obtain ⟨y,e⟩ := (crisp_blue m hp.centerless).integral hx
  change x.val.det ^ 2 = 1
  change _ = x.val at e
  rw [← e,Matrix.GeneralLinearGroup.map_det, ← map_pow,Int.units_sq,map_one]

include hp in
lemma axle_move {u : ℂˣ →* m.P} (A : ParabolicTest u) {t : ℚˣ} (ht : 1 < t.val) :
    (A.point t).val ∈ m.moves := by
  let U := Set.Ioi (0 : ℝ)
  let f (x : U) : ℂˣ := Units.mk0 (x.val:ℂ) (by exact_mod_cast (show 0 < x.val from x.property).ne')
  have c : Continuous f := Units.continuous_iff.mpr ⟨by
    change Continuous (fun x : U => (x.val:ℂ))
    fun_prop,by
    simp_rw [Units.val_inv_eq_inv_val]
    exact (Complex.continuous_ofReal.comp continuous_subtype_val).inv₀ (fun x => (f x).ne_zero)⟩
  let a (x : U) : m.D.plus := ⟨u (f x), by
    rw [hp.lights.real, QGrp.mem_pts_iff]
    intro σ hσ
    rw [← A.test.gal]
    exact congrArg u (Units.ext (hσ _))⟩
  have ca : Continuous a := (A.test.regular.continuous_euclidean.comp c).subtype_mk _
  have : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioi
  have h1 : 1 ∈ range a := by
    refine ⟨⟨1,show (0:ℝ) < 1 from zero_lt_one⟩,Subtype.ext ?_⟩
    change u (f _) = 1
    exact Eq.trans (b := u 1) (congrArg u (Units.ext Complex.ofReal_one)) (map_one _)
  let r : U := ⟨t.val, show (0:ℝ) < _ by exact_mod_cast lt_trans zero_lt_one ht⟩
  have h := DomainLaws.moves_conn m (a r)
    ((isPreconnected_range ca).subset_connectedComponent h1 (mem_range_self _))
  have e : f r = ParabolicTest.mult ℂ t := Units.ext (Complex.ofReal_ratCast _)
  change u (f r) ∈ _ at h
  rw [e] at h
  exact h

abbrev stageBlue := hp.venue s (crisp_blue m hp.centerless)

lemma saturates (y : hp.stage.H) (hy : Away m.P (qdeck m y)) :
    Saturates (stageBlue hp s) (dyadic m) (K m.P) y := by
  intro g h
  let x := deck (stageBlue hp s) g
  refine (gamma_blue m (qdeck m (y * x * y⁻¹))).mpr
    ⟨(y * x * y⁻¹).val.property, Away.int ?_ h, h⟩
  have hx := ((gamma_blue _ (qdeck m x)).mp g.property).2.1
  rw [map_mul,map_mul,map_inv]
  exact hy.conj (away_int _ hx)

variable [QForm (stageBlue hp s).X]
variable (S : Shell (stageBlue hp s) (dyadic m) (K m.P))

/-- The image at any algebraic point isn't contained in the parabolic
for a nontrivial rational cocharacter. -/
theorem escaped (F : Forms (stageBlue hp s)) {x} (hx : QPt ((stageBlue hp s).p x))
    (l : Fieldlet) {u : ℂˣ →* m.P} (test : Purity.Test u) :
    ∃ σ : GalC, Fixes σ l.E ∧ ∃ p : S.Follows σ x x, ¬ Purity.Extends u (emb _ (S.β p)) := by
  obtain ⟨A⟩ := axle test
  obtain ⟨t,ht,r,a⟩ := A.exists_away
  let y : hp.stage.H := ⟨⟨_,axle_move hp A ht⟩,(A.point t).property⟩
  obtain ⟨U,hU,c⟩ := A.contracts r
  obtain ⟨q,hq,e⟩ := A.expands (determinant hp) ht
  exact S.escape (P := {d | Purity.Extends u (emb _ d)}) (saturates hp s y a)
    ⟨_,hU,fun g hg => c g hg.1 hg.2⟩ (flees _ F y q hq e) hx l

end OAI.AlgebraicGeometry.ZilberPink.Jacobi.Pure
