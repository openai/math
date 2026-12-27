module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior.Facts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Track.Factorization
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.ComparatorTwist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Projection
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TwistAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Missing
public import OAI.NumberTheory.BirchSwinnertonDyer.IndepLight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical

/-!
Feeding in the arithmetic.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory InnerProductSpace Filter Real Asymptotics Laplacian Function Metric Set
open scoped Topology ContDiff

noncomputable section

open BSD.P3.Potential
namespace BSD.P5.Behavior

open BSDSpec BSDSpec.Track Common
open BSDSpec.P5 (initial right centered)
open FiniteGrowth (open_initial Decay)
open Abelian
open scoped TensorProduct
namespace Arithmetic

variable {K : Type} [Field K] [NumberField K] {D : EulerProduct K} {d : ℕ} {z : ℂ}

def Further (f : ℂ → ℂ) : Prop := ∃ g, UnitOn g right ∧ EqOn f g initial

open CategoryTheory in
def Continues : Prop :=
  ∀ (A : AV ℚ) (e : ℂ ⊗[ℤ] End A.toGS), IsIdempotentElem e → Further (A.projEuler e).L

lemma hp (hz : z ∈ initial) : -1/2 + 1 < z.re := by
  change 1/2 < z.re at hz
  linarith

section
variable [Places K] {E : Euler (FPlace K)}

structure Source (E : Euler (FPlace K)) (d : ℕ) : Prop where
  good : E.Good (-1/2)
  degree : ∃ ℓ, ∀ v : FPlace K, ℓ ≠ v.p → (E v).natDegree ≤ d
  seed : Seed E.L
  further : Continues → Further E.L

lemma without (h : Source E d) (S : Finset (FPlace K)) : Source (E.without S) d := by
  classical
  refine ⟨h.good.without _,?_,?_,?_⟩
  · obtain ⟨ℓ,hd⟩ := h.degree
    refine ⟨ℓ,fun v hv => ?_⟩
    rw [Euler.without_apply]
    split
    · simp
    · exact hd v hv
  · obtain ⟨f,hf,hm⟩ := h.seed
    refine ⟨_,(Full.euler h.good S).add hf,?_⟩
    filter_upwards [hm, ae_restrict_mem open_initial.measurableSet] with z he hz
    rw [Pi.add_apply,he,h.good.L_without (hp hz) S,norm_mul,log_mul]
    · exact norm_ne_zero_iff.mpr (h.good.DS_ne_zero (by linarith [hp hz]) S)
    · exact norm_ne_zero_iff.mpr (h.good.L_ne_zero (hp hz))
  · intro c
    obtain ⟨g,⟨ha,hn⟩,hm⟩ := h.further c
    refine ⟨_,⟨AnalyticOnNhd.mul (fun z _ => E.analyticAt_DS S z) ha,fun z hz => ?_⟩, ?_⟩
    · exact mul_ne_zero (h.good.DS_ne_zero (lt_trans (by norm_num) (show 0 < _ from hz)) S)
        (hn z hz)
    · intro z hz
      rw [h.good.L_without (hp hz) S,hm hz]

lemma torus (hg : E.Good (-1)) (hs : Seed E.L) (hd : ∀ v, (E v).natDegree ≤ d) :
    Source E d := by
  have l {z : ℂ} (hz : z ∈ right) : -1 + 1 < z.re := by simpa [right] using hz
  exact ⟨hg.mono (by norm_num),⟨⟨2,Nat.prime_two⟩,fun v _ => hd v⟩,hs,fun _ =>
    ⟨_,⟨fun _ hz => hg.analyticAt_L (l hz),fun _ hz => hg.L_ne_zero (l hz)⟩,fun _ _ => rfl⟩⟩

open CategoryTheory

lemma of_projection (hg : E.Good (-1/2)) (hd : ∃ ℓ, ∀ v, ℓ ≠ v.p → (E v).natDegree ≤ d)
    (Y : AV ℚ) (b : ℂ ⊗[ℤ] End Y.toGS) (hb : IsIdempotentElem b)
    (he : EqOn E.L (Y.projEuler b).L initial) : Source E d := by
  refine ⟨hg,hd,?_,fun c => ?_⟩
  · obtain ⟨_,hf,hm⟩ := Seed.proj Y b hb
    refine ⟨_,hf,hm.trans (AEOn.of_eqOn open_initial fun z hz => ?_)⟩
    rw [he hz]
  · obtain ⟨_,ha,hm⟩ := c Y b hb
    exact ⟨_,ha,he.trans hm⟩

lemma restriction (A : AV K) (e : ℂ ⊗[ℤ] End A.toGS) (he : IsIdempotentElem e) :
    EqOn (A.projEuler e).L
      ((A.res ℚ).projEuler (A.resCoeff ℚ e)).L initial := by
  rw [A.projEuler_res ℚ he]
  exact fun z hz => ((A.eulerCompatible.proj_good he).L_induce ℚ (hp hz)).symm

lemma projection (A : AV K) (e : ℂ ⊗[ℤ] End A.toGS) (he : IsIdempotentElem e)
    (hd : ∃ ℓ, ∀ v, ℓ ≠ v.p → (A.projEuler e v).natDegree ≤ d) :
    Source (A.projEuler e) d := by
  have hg := A.eulerCompatible.proj_good he
  exact of_projection hg hd (A.res ℚ) (A.resCoeff ℚ e) (he.map _) (restriction A e he)

lemma av (A : AV K) : Source A.euler (2 * A.spec.dim) := by
  rw [A.spec_dim,← A.eulerCompatible.proj_one]
  apply projection _ _ .one
  rw [A.eulerCompatible.proj_one]
  exact ⟨⟨2,Nat.prime_two⟩,fun v _ => A.euler_degree v⟩

variable (A : AV K) (e : A.spec.Coeff) (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ]
  (G : H1 A.spec ℓ)

lemma projector (he : IsIdempotentElem e) {p} (hp : G.Pullback p) :
    Source (A.projEuler (coeffEquiv _ e))
      (Module.finrank ℂ (LinearMap.range (p e).dualMap)) := by
  have h := he.map (coeffEquiv _)
  refine projection _ _ h ⟨ℓ,fun v hv => ?_⟩
  obtain ⟨q,hq,_,_,⟨j⟩⟩ := G.exists_dual_range A e
  obtain rfl := hp.unique hq
  rw [A.eulerCompatible.proj_eq_frobPoly h v ℓ hv]
  exact (frobPoly_natDegree_le ..).trans j.toLinearEquiv.finrank_eq.ge

lemma twist {T : Type} [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
    (τ : Representation ℂ (GalAbs K) T) (ht : IsOpen (τ.ker : Set (GalAbs K)))
    (he : IsIdempotentElem e) {p} (hp : G.Pullback p) :
    Source (A.twistEuler (coeffEquiv _ e) τ)
      (Module.finrank ℂ (LinearMap.range (p e)) * Module.finrank ℂ T) := by
  have h := he.map (coeffEquiv _)
  obtain ⟨Y,b,hb,hm⟩ := A.exists_proj_twistEuler h ht
  refine of_projection (A.twistEuler_good h ht) ⟨ℓ,fun v hv => ?_⟩ Y b hb (fun _ => hm _)
  obtain ⟨q,hq,_,_,⟨j⟩⟩ := G.exists_range A e
  obtain rfl := hp.unique hq
  rw [A.twistEuler_eq_frobPoly h ht v ℓ hv]
  apply (frobPoly_natDegree_le ..).trans
  rw [Module.finrank_tensorProduct]
  exact Nat.mul_le_mul_right _ j.toLinearEquiv.finrank_eq.ge

end

open BSD.P6.Interpolation in
lemma select (h : Eligible D d) :
    ∃ (_ : Places K) (E : Euler (FPlace K)), D = ofCovariant E ∧ Source E d := by
  induction h with
  | @av K _ _ A D ha h =>
    let := Places.canonical K
    exact ⟨inferInstance,_,(isEuler_iff ha.av D).mp h,av ha.av⟩
  | @proj K _ _ A e D ha he h ℓ _ G p hp =>
    let := Places.canonical K
    exact ⟨inferInstance,_,(isProj_iff ha.av e he D).mp h,projector ha.av e ℓ G he hp⟩
  | @twist K F _ _ _ _ _ _ A e T _ _ _ τ D ha he h ℓ _ G p hp =>
    let := Places.canonical K
    exact ⟨inferInstance,_,(BSDSpec.P8.isArtin_iff ha.av e τ IsAlgClosed.lift he D).mp h,
      twist ha.av e ℓ G _ (openKer_pull_quotient τ _) he hp⟩
  | tate =>
    refine ⟨inferInstance,_,P4.Spec.tateEuler_eq,torus GS.eulerCompatible_Gm.good
      Seed.split (fun v => ?_)⟩
    simp [GS.euler_Gm]
  | circle =>
    refine ⟨inferInstance,_,P4.Spec.circleEuler_eq gaussian_reverse,
      torus gaussian_good Seed.circle (fun v => ?_)⟩
    unfold gaussian
    split <;> simp
  | truncate _ S ih =>
    obtain ⟨_,E,rfl,h⟩ := ih
    exact ⟨inferInstance,_,BSDSpec.P8.truncated_eq S E,without h _⟩

lemma center [Places K] (E : Euler (FPlace K)) : centered (ofCovariant E) = E.L := by
  ext z
  simp [centered,L_ofCovariant]

lemma decay [Places K] {E : Euler (FPlace K)} (h : E.Good (-1/2)) : Decay E.logL := by
  obtain ⟨d,hd⟩ := h.degree_bdd
  intro σ hs
  let B := Euler.bound (FPlace K) (σ+1/2) 0
  have hb : 0 ≤ B := Euler.bound_nonneg _ _
  refine ⟨(d*B+1) * 2^σ,by positivity,fun z hz => ?_⟩
  apply (h.norm_logL_le_exp hd (show 1 < σ+1/2 by linarith)
    (Y := log 2) (fun v => Or.inr (log_le_log (by norm_num) (Euler.two_le_q v)))
    (sub_nonneg.mpr hz) (by linarith)).trans
  rw [mul_assoc (d*B+1),← rpow_add (by norm_num : (0:ℝ) < 2),
    rpow_def_of_pos (by norm_num : (0:ℝ) < 2), show log 2 * (σ + -z.re) =
      -log 2 * (z.re - σ) by ring]
  gcongr
  exact le_add_of_nonneg_right zero_le_one

lemma in_space (h : Eligible D d) : logModulus (centered D) ∈ space :=
  Submodule.subset_span ⟨_,_,_,D,d,h,rfl⟩

lemma songs_le : space ≤ songs := by
  apply Submodule.span_le.mpr
  rintro _ ⟨K,_,_,D,d,h,rfl⟩
  obtain ⟨_,E,rfl,s⟩ := select h
  rw [center]
  obtain ⟨_,hs⟩ := sound_exists s.seed (fun _ hz => s.good.analyticAt_logL (hp hz))
    (decay s.good) (fun _ hz => s.good.exp_logL (hp hz))
  exact ⟨_,_,hs⟩

theorem factorization : Factorization where
  choices {K} _ _ A ha := by
    let := Places.canonical K
    refine ⟨ha.eulerOk,?_,projectionOk ha.av⟩
    intro ℓ _ G
    obtain ⟨p,hp,_⟩ := H1.via_dual ha.av G
    exact ⟨p,hp,fun _ h => h.unique hp⟩
  twist_exists {K F} _ _ _ _ _ _ A e _ _ _ _ τ ha he := by
    let := Places.canonical K
    let i : F →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
    refine ⟨⟨_,(BSDSpec.P8.restriction_iff _).mpr ⟨i,rfl⟩⟩,?_⟩
    exact (existsUnique_congr (BSDSpec.P8.isArtin_iff ha.av e τ i he)).mpr existsUnique_eq
  starts h := by
    refine ⟨?_,?_,in_space h⟩
    · obtain ⟨_,E,rfl,s⟩ := select h
      exact converges_ofCovariant E s.good
    · obtain ⟨_,E,rfl,s⟩ := select h
      rw [center]
      exact ⟨fun _ hz => s.good.analyticAt_L (hp hz),fun _ hz => s.good.L_ne_zero (hp hz)⟩
  positive {K} _ _ A D ha h := by
    let := Places.canonical K
    rw [(isEuler_iff ha.av D).mp h, center]
    have he := ha.av.eulerCompatible
    exact fun x hx => he.good.L_pos he.isReal (by linarith)
  reduce_proj {K} _ _ A e D ha he hd := by
    let := Places.canonical K
    let Y := ha.av.res ℚ
    let c := ha.av.resCoeff ℚ (coeffEquiv _ e)
    let b := (coeffEquiv Y.toGS).symm c
    have hb : IsIdempotentElem b := ((he.map _).map _).map _
    refine ⟨Y.spec,b,_,Y.spec_isAV,hb,(isProj_iff Y b hb _).mpr rfl,?_⟩
    rw [(isProj_iff ha.av e he D).mp hd, center, center]
    simp only [b,AlgEquiv.apply_symm_apply]
    exact restriction _ _ (he.map _)
  exists_profile _ h := by
    obtain ⟨_,_,hs⟩ := songs_le h
    exact ⟨_,_,hs.profile⟩
  identify := identify
  facts h := by
    obtain ⟨_,_,hs⟩ := songs_le h
    exact hs.facts

end Arithmetic
end BSD.P5.Behavior

end
end OAI.NumberTheory.BirchSwinnertonDyer
