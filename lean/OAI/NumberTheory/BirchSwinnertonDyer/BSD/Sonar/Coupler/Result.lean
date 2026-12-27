module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Coupler.Coupler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Ops
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.NoMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Fresh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Wing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.Change.Change
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CubicShort
import OAI.NumberTheory.BirchSwinnertonDyer.IndepLight
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.CouplerChart
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Level
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Existence
import OAI.NumberTheory.BirchSwinnertonDyer.CountingImpl

/-! # Coupling -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Coupler

open CategoryTheory Common BSDSpec Abelian Taylor BSDSpec.Sonar.Coupler
open Common.Cubic Comparator.Elliptic BSDSpec.Elliptic
open Filter
open scoped Classical Topology

variable {K : Type} [Field K] [CharZero K]

private theorem charts : Charts K where
  exists_av E _ := ⟨_, (ec E).toAV.spec_isAV, chart_exists E⟩
  unique A B E s t a b _ := by
    obtain ⟨u, h, uniq⟩ := chart_unique (A := a.av) (B := b.av) s t
    refine ⟨GS.specIso u, h, fun v hv =>
      (GS.specIso.symm_apply_eq.mp (uniq (GS.specIso.symm v) hv))⟩
  lie _ a := a.lieBasis_iff
  dimension A a := by
    constructor
    · intro d
      let B : EC K := ⟨a.av, a.av.spec_dim.symm.trans d⟩
      obtain ⟨E, _, _, ⟨e⟩⟩ := B.exists_short
      exact ⟨E, inferInstance, (chart_iff B.toAV E).mpr ⟨e.symm⟩⟩
    · rintro ⟨E, _, h⟩
      obtain ⟨e⟩ := (chart_iff a.av E).mp h
      exact a.av.spec_dim.trans ((GS.dim_iso e.symm).trans (Cubic.dim E))

private lemma prime (p : Nat.Primes) : q (ratPlace p).toPrime = p.val :=
  (ratPlace p).q_eq.symm

variable (A : EC ℚ) (E : WeierstrassCurve ℚ) [E.IsElliptic]

private theorem analysis (r : ℕ) (c : ℂ) :
    A.spec.euler.HasLeading r c ↔
    (∀ z : ℂ, 1 < z.re → A.page.L z ≠ 0) ∧ r = A.page.r ∧ c = A.page.u 0 := by
  rw [A.page_L, A.page_r, A.page_u_zero]
  have matchesL (s : ℂ) (h : 3/2 < s.re) : A.entireL s = A.spec.euler.L s := by
    rw [A.entireL_eq_L h, A.spec_isAV.isEuler.L_eq A.toAV]
  have entire := A.entireL_differentiable
  constructor
  · rintro ⟨f, hf, hm, hz, hr, hc⟩
    have eq : Set.EqOn f A.entireL {z | 1 < z.re} := by
      refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
        (fun z h => hf z (.inl h)) (fun z _ => entire.analyticAt z)
        (convex_halfSpace_gt Complex.reCLM.isLinear 1).isPreconnected
        (z₀ := 2) (by norm_num) ?_
      filter_upwards [Complex.continuous_re.continuousAt.eventually
        (lt_mem_nhds (by norm_num : 3/2 < (2:ℂ).re))] with z h
      rw [hm z h, matchesL z h]
    have eu : f =ᶠ[𝓝 1] A.entireL := by
      have t : Tendsto Complex.ofReal (𝓝[>] 1) (𝓝[≠] 1) := by
        rw [tendsto_nhdsWithin_iff]
        constructor
        · simpa using (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with x hx
          exact fun h => (ne_of_gt hx) (by simpa using congrArg Complex.re h)
      refine ((hf _ (.inr rfl)).frequently_eq_iff_eventually_eq
        (entire.analyticAt 1)).mp (t.frequently (Eventually.frequently ?_))
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact eq hx
    rw [analyticOrderAt_congr eu, A.analyticOrderAt_one, Nat.cast_inj] at hr
    rw [eu.iteratedDeriv_eq, ← hr] at hc
    exact ⟨fun z h => (eq h) ▸ hz z h, hr.symm, hc.symm⟩
  · rintro ⟨h, rfl, rfl⟩
    exact ⟨_, fun z _ => entire.analyticAt z, matchesL, h, A.analyticOrderAt_one, rfl⟩


-- As in Comparator.Elliptic.Fresh; using Wing directly to do all extensions.
private lemma counts (e : grp E ≅ A.toGS) (m : Minimal E)
    (W : WeierstrassCurve ℤ) (w : W.baseChange ℚ = E)
    (p : Nat.Primes) (j : ℕ) (hj : 0 < j) (k : Type) [Field k]
    (hk : Nat.card k = p.val ^ j) :
    A.spec.count (ratPlace p).toPrime j = Nat.card (W.baseChange k).toAffine.Point := by
  let V := W.baseChange ℤ_[p]
  let i := algebraMap ℚ ℚ_[p]
  let Y := V.baseChange ℚ_[p]
  have g : Y = E.baseChange ℚ_[p] := by
    rw [← w]
    unfold Y V WeierstrassCurve.baseChange
    rw [W.map_map, W.map_map]
    congr 1
  have : Y.IsElliptic := by rw [g]; exact inferInstanceAs (E.map i).IsElliptic
  have : (V.map (algebraMap ℤ_[p] ℚ_[p])).IsElliptic := ‹Y.IsElliptic›

  let B := A.locAV (ratPlace p)
  let v : grp Y ≅ B.toGS :=
    Cubic.Change.iso 1 ((one_smul _ (E.map i)).trans g.symm)
      ≪≫ (GS.baseChange i).mapIso e
  let M : GroupModel ℤ_[p] (A.toGS.bc i) := B.localNeron
  have : M.scheme.FiniteType := inferInstanceAs B.localNeron.scheme.FiniteType
  let U := V.map (IsLocalRing.residue _)
  obtain ⟨e₀⟩ : Nonempty (sm U ≅ B.special.neutral) :=
    reduction_neutral (M := M) (W := V) (show Y.IsMinimal _ from g.symm ▸ m p) B.localNeron_spec v _

  -- map residue field to k
  have dz : ringChar k ∣ p.val := by
    rw [← CharP.cast_eq_zero_iff k]
    by_contra ne; apply pow_ne_zero j ne
    rw [← Nat.cast_pow, ← hk, ← nsmul_one, card_nsmul_eq_zero']
  let R := LocalRes (ratPlace p).Completion
  let f : R →+* k := (ZMod.castHom dz k).comp PadicInt.residueField.toRingHom
  let : Algebra (LocalRes (ratPlace p).Completion) k := f.toAlgebra
  have uw : U.map f = W.baseChange k := by
    unfold U V WeierstrassCurve.baseChange
    rw [W.map_map, W.map_map]
    congr 1
    exact Subsingleton.elim ..
  rw [A.toAV.spec_count (ratPlace p) hj k hk, ← uw]
  exact (Nat.card_congr ((toSm U f).trans (GS.isoPt e₀ f)).toEquiv).symm

private theorem together (s : A.spec.CubicChart E) : Together A.spec E := by
  obtain ⟨e⟩ := (chart_iff A.toAV E).mp ⟨s⟩
  have matchL (z : ℂ) (h : 3/2 < z.re) : E.LSeries z = A.L z :=
    (comparison E A.toAV e z h).2
  constructor
  · let u : A.spec.rational ≃+ (E.baseChange ℚ).toAffine.Point := by
      rw [show instDecidableEqRat = fun a b => Classical.propDecidable _ from Subsingleton.elim ..]
      exact s.equiv ℚ
    have h := u.toIntLinearEquiv.finrank_eq
    refine h.trans ?_
    unfold MW
    rw [show E.baseChange ℚ = E from by ext <;> simp]
  · intro z h
    rw [matchL z h, A.spec_isAV.isEuler.L_eq A.toAV]
  · intro c
    exact (chart_iff _ _).mpr ⟨Cubic.Change.iso c rfl ≪≫ e⟩
  · intro B F b _ h
    obtain ⟨f⟩ := (chart_iff b.av F).mp h
    have he := GS.Isogenous.of_iso e
    have hf := GS.Isogenous.of_iso f
    change A.spec.Isogenous b.av.spec ↔ _
    rw [Points.spec_isogenous_iff, nomap_iff, not_not]
    exact ⟨fun i => he.trans (i.trans hf.symm), fun i => he.symm.trans (i.trans hf)⟩
  · intro m W w p v qv
    obtain ⟨p', rfl⟩ := FPlace.equivPrime.surjective v
    have hp : p' = ratPlace p := Subtype.ext ((prime p').symm.trans qv)
    subst p'
    refine ⟨?_, counts A E e m W w p⟩
    rw [point_inflate E A.toAV e p W w m, A.spec_euler]
    exact ofCovariant_apply ..
  · refine ⟨A.page, ⟨inferInstance, A.conductor_pos,
      fun z => (A.page_H_entire z).differentiableAt, A.page_H_ne,
      A.page_reflection, ?_⟩, completion_page A, ?_, analysis A⟩
    · intro z h
      rw [A.page_L, matchL z h, A.entireL_eq_L h]
    · rw [A.page_L]
      exact A.entireL_differentiable

private theorem both (A : Abelian.Points ℚ) (E : WeierstrassCurve ℚ) (a : A.IsAV)
    (he : E.IsElliptic) (c : Nonempty (A.CubicChart E)) : Together A E := by
  have d := (charts.dimension A a).mpr ⟨E, he, c⟩
  let B : EC ℚ := ⟨a.av, a.av.spec_dim.symm.trans d⟩
  exact together B E c.some

private lemma primes : ∃ e : Nat.Primes ≃ FinitePrime ℚ, ∀ p, q (e p) = p.val := by
  refine ⟨(FPlace.equivPrime (K := ℚ)), fun p => ?_⟩
  change q (ratPlace p).toPrime = p.val
  exact prime p

public theorem result : Theorem := by
  constructor
  · intro K _ _
    exact charts
  · exact primes
  · exact both

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Coupler
