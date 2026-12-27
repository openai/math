module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment.Moment
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TracePlusFrame
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment.Assemble
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment.Hymn
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment.Corner
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.PoleAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.EulerOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Sparse
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic

/-! # API results -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment.CoreImpl

open Abelian Sonar Sums Filter BSD BSD.Common
open scoped BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]

public theorem mean_finite {D : Type} [Group D] [Fintype D]
    (π : Galois K →* D) (hs : Function.Surjective π)
    (ho : IsOpen (π.ker : Set (Galois K))) (b : D → ℂ) :
    mean (fun g => b (π g)) = 𝔼 x, b x := by
  exact mean_pi π hs ho b

public theorem cost_lower (K : Type) [Field K] [NumberField K] {d m : ℕ} (hd : 0 < d) (hm : 0 < m) :
    16 ≤ cost K d m := by
  have : 0 < Module.finrank ℚ K := Module.finrank_pos
  calc
    _ = (1:ℝ)^2 * (2 * 1)^4 * 1 := by norm_num
    _ ≤ _ := by unfold cost; gcongr <;> exact_mod_cast (by omega)

public theorem law [Places K] (A B : Points K) (hA : A.IsAV) (hB : B.IsAV) :
    Law (standard K) A B := by
  exact avLaw hA.av hB.av

lemma frame_eq (F : Frame K) (c : FinitePrime K → ℂ) :
    aggregate q c = aggregate F.q (fun v => c (F.index v)) := by
  funext n
  unfold aggregate
  symm
  refine finsum_mem_eq_of_bijOn F.index ?_ (by intros; rfl)
  rw [show {v | F.q v = n} = F.index ⁻¹' {v | q v = n} from Set.ext fun x =>
    by simp [F.q_eq]]
  exact F.index.bijective.bijOn_preimage

lemma plain (A B : Points K) (hA : A.IsAV) (hB : B.IsAV)
    (d : ℕ) (hd : 0 < d) (ha : A.dim ≤ d) (hb : B.dim ≤ d) (r : Row) :
    Rate (aggregate q (term r A B)) 0 0 (target r A B) (cost K d 1) := by
  let := choices K
  have h := law A B hA hB
  obtain ⟨δ,hδ⟩ := h.dagger
  rw [← h.character_mean δ hδ, frame_eq (standard K)]
  let π : Galois K →* Unit := 1
  simpa only [one_mul,Fintype.card_unit] using
    h.rate δ hδ r d hd ha hb π (fun y => ⟨1,rfl⟩) (by simp [π]) (fun _ => 1)
      (fun _ _ => rfl) (fun v => term r A B ((standard K).index v)) (by simp)

public theorem mixed_rate (A B : Points K) (hA : A.IsAV) (hB : B.IsAV)
    (d : ℕ) (hd : 0 < d) (ha : A.dim ≤ d) (hb : B.dim ≤ d) :
    Rate (aggregate q (mixed A B)) 0 0 (A.homDim B) (cost K d 1) := by
  exact plain A B hA hB d hd ha hb .tensor

public theorem twice_rate (A : Points K) (hA : A.IsAV)
    (d : ℕ) (hd : 0 < d) (ha : A.dim ≤ d) :
    Rate (aggregate q (twice A)) 0 0 (-(A.tau : ℂ)) (cost K d 1) := by
  exact plain A A hA hA d hd ha ha .diff

public theorem corner_one (A B : Points K) (hA : A.IsAV) (hB : B.IsAV) :
    A.corner B 1 1 = A.homDim B := by
  exact corner_units hA.av.toGS hB.av.toGS

section
variable [Places K] {ι : Type} [Fintype ι] (A : AV K) (X : ι → AV K)
  (hi : A.spec.Isogenous (Points.pi fun i => (X i).spec))
include hi

lemma pi_tr (v : FPlace K) (j : ℕ) :
    A.euler.tr v j = ∑ i, (X i).euler.tr v j := by
  classical
  have h : A.Isogenous (GS.pi fun i => (X i).toGS) :=
    (Points.spec_isogenous_iff ..).mp hi
  rw [h.euler_eq, GS.euler_pi]
  have nz (i) : (X i).euler v ≠ 0 := by
    intro e
    apply (X i).euler_constant_ne v
    rw [e]; simp
  induction Finset.univ (α := ι) using Finset.induction_on with
  | empty => simp [Euler.one_tr]
  | @insert i s h ih =>
    rw [Finset.prod_insert h,Finset.sum_insert h,Euler.tr_mul (nz i),ih]
    rw [Finset.prod_apply]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => nz i

lemma pi_tones (v : FinitePrime K) (j : ℕ) :
    tones A.spec.euler v j = ∑ i, tones (X i).spec.euler v j := by
  obtain ⟨w,rfl⟩ := FPlace.equivPrime.surjective v
  change tones A.spec.euler w.toPrime j = ∑ i, tones (X i).spec.euler w.toPrime j
  simp_rw [AV.spec_tones]
  rw [pi_tr A X hi,Finset.mul_sum]
end

public theorem twice_rate_pi (A : Points K) (hA : A.IsAV)
    {ι : Type} [Fintype ι] (X : ι → Points K) (hX : ∀ i, (X i).IsAV)
    (hi : A.Isogenous (Points.pi X))
    (d : ℕ) (hd : 0 < d) (hx : ∀ i, (X i).dim ≤ d) :
    Rate (aggregate q (twice A)) 0 0 (-(A.tau : ℂ)) (cost K d 1) := by
  classical
  let := choices K
  have h (s : Finset ι) :
      Rate (aggregate q (fun v => ∑ i ∈ s, twice (X i) v)) 0 0 (∑ i ∈ s, -(↑(X i).tau : ℂ))
        (cost K d 1) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact Rate.zero_aggregate le_rfl le_rfl (by unfold cost; positivity) (.of_forall fun _ => rfl)
    | @insert i s h ih =>
      simp only [Finset.sum_insert h]
      exact (goodQ_q K).rate_add (twice_rate _ (hX i) d hd (hx i)) ih (.of_forall fun _ => rfl)
  have t : Rate (aggregate q (twice A)) 0 0 _ _ :=
    (h Finset.univ).congr_aggregate (.of_forall fun v => by
      have e : tones A.euler v 2 = ∑ i, tones (X i).euler v 2 :=
        pi_tones hA.av (fun i => (hX i).av) hi v 2
      rw [twice, e, Finset.sum_div]; rfl)
  rw [(twice_rate _ hA (A.dim+1) (by omega) (by omega)).eq t (by norm_num)]
  exact t

public theorem isogenous (A B : Points K) (hA : A.IsAV) (hB : B.IsAV)
    (h : ∀ᶠ v in cofinite, tones A.euler v 1 = tones B.euler v 1) :
    A.Isogenous B := by
  let d := A.dim + B.dim + 1
  have hd : 0 < d := by omega
  have ha : A.dim ≤ d := by omega
  have hb : B.dim ≤ d := by omega
  have r := mixed_rate _ _ hA hB d hd ha hb
  have aa : A.homDim A = A.homDim B := by
    have e := (mixed_rate _ _ hA hA d hd ha ha).eq
      (r.congr_aggregate (h.mono fun v e => by rw [mixed,mixed,e])) (by norm_num)
    exact_mod_cast e
  have bb : B.homDim B = A.homDim B := by
    have e := (mixed_rate _ _ hB hB d hd hb hb).eq
      (r.congr_aggregate (h.mono fun v e => by rw [mixed,mixed,e])) (by norm_num)
    exact_mod_cast e
  let := choices K
  apply (law A B hA hB).isogeny.mp
  rw [distSq,aa,bb,two_mul,sub_self]

lemma hom_rate [Places K]
    (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] (V W : Rho (Galois K))
    {E E'} (hv : IsPure (standard K) ℓ E 1 V) (hw : IsPure (standard K) ℓ E' 1 W)
    (nv : V.Semisimple) (nw : W.Semisimple) (f g : FinitePrime K → ℂ)
    (t : ∀ᶠ v : FPlace K in cofinite, f v.toPrime = (V.adj ℓ 1).char v.arithFrob)
    (u : ∀ᶠ v : FPlace K in cofinite, g v.toPrime = W.char v.arithFrob) :
    ∃ Z, Rate (aggregate q (fun v => f v * g v / q v)) 0 0 (V.homDim W) Z := by
  rw [frame_eq (standard K),nv.iso_ss.homDim_eq nw.iso_ss,← Pole.tate_adj (ℓ := ℓ) V W 1,
    show ((1 : ℕ) : ℝ) = ↑((1:ℕ)+1)/2 by norm_num]
  refine ⟨_, (hv.adj.tprod_sup hw).rate ?_⟩
  filter_upwards [t,u] with v a b
  rw [Rho.char_tprod,show (standard K).index v = v.toPrime from rfl,a,b,
    show q v.toPrime = v.q from v.q_eq.symm]
  norm_num
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr v.q_pos.ne')

lemma projected [Places K] (A B : AV K) (e : A.spec.Coeff) (f : B.spec.Coeff)
    (D E : EulerProduct K)
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hD : IsProj A.spec e D) (hE : IsProj B.spec f E) :
    ∃ Z, Rate (aggregate q (fun v => tones D v 1 * conj (tones E v 1) / q v)) 0 0
      (A.spec.corner B.spec e f) Z := by
  let ℓ : Nat.Primes := ⟨2,Nat.prime_two⟩
  let := padicComplex ℓ
  let V := A.projRep ℓ (coeffEquiv A.toGS e)
  let W := B.projRep ℓ (coeffEquiv B.toGS f)
  have nv : V.Semisimple := corner_semi A.toGS ℓ e
  have nw : W.Semisimple := corner_semi B.toGS ℓ f
  have m : V.homDim W = _ := corner_eq A.toGS B.toGS ℓ e f
  obtain ⟨⟨_, hv⟩,t⟩ := hymn A e D he hD ℓ
  obtain ⟨⟨_, hw⟩,u⟩ := hymn B f E hf hE ℓ
  rw [← m]
  exact hom_rate ℓ V W hv hw nv nw _ _ (t.mono fun _ a => a.1) (u.mono fun _ b => b.2.1)

public theorem projected_rate (A B : Points K) (e : A.Coeff) (f : B.Coeff) (D E : EulerProduct K)
    (hA : A.IsAV) (hB : B.IsAV) (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hD : IsProj A e D) (hE : IsProj B f E) :
    ∃ Z, Rate (aggregate q (fun v => tones D v 1 * conj (tones E v 1) / q v)) 0 0
      (A.corner B e f) Z := by
  let := choices K
  exact projected hA.av hB.av e f D E he hf hD hE

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment.CoreImpl
