module

public import OAI.Analysis.AsymptoticField.MotionOperators


open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section
namespace AsymptoticField
open MovingDomain AsymptoticField Set Filter Topology
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

/-! ## Spatial calculus -/
section
variable {Ω : Set AsymptoticVector3}
  {Y v : AsymptoticVector3 → AsymptoticVector3} {x : AsymptoticVector3}
variable {f g : AsymptoticVector3 → 𝓡} {K : AsymptoticVector3 → AsymptoticMatrix3}

namespace MovingDomain

/-- Physical single-direction partial. -/
def pdAt (Y : AsymptoticVector3 → AsymptoticVector3) (i : Fin 3)
    (f : AsymptoticVector3 → 𝓡) (x : AsymptoticVector3) :=
  gradAt Y f x i

lemma pdAt_eq (i) : pdAt Y i f x = dirDerivWithin univ
    ((jacobianWithin univ Y x)⁻¹ *ᵥ asymptoticUnitVec i) f x := by
  rw [← gradAt_dotProduct, asymptoticUnitVec, dotProduct_single, mul_one, pdAt]

lemma pdAt_congr (h : f =ᶠ[𝓝 x] g) (i) : pdAt Y i f x = pdAt Y i g x := by
  unfold pdAt
  rw [gradAt_congr .rfl h]

lemma pdAt_mul (hf : RegularAt f x) (hg : RegularAt g x) (i) :
    pdAt Y i (fun z => f z * g z) x = pdAt Y i f x * g x + f x * pdAt Y i g x := by
  simp only [pdAt_eq, hf.cdr.dirDerivWithin_mul hg.cdr]

lemma pdAt_neg (hf : RegularAt f x) (i) :
    pdAt Y i (fun z => -f z) x = -pdAt Y i f x := by
  simp only [pdAt_eq, hf.cdr.dirDerivWithin_neg]

lemma pdAt_const (a : 𝓡) (i) : pdAt Y i (fun _ => a) x = 0 := by
  rw [pdAt_eq, dirDerivWithin_const]

lemma pdAt_sum {ι : Type} [Fintype ι] {f : ι → AsymptoticVector3 → 𝓡}
    (hf : ∀ j, RegularAt (f j) x) (i) :
    pdAt Y i (fun z => ∑ j, f j z) x = ∑ j, pdAt Y i (f j) x := by
  simp only [pdAt_eq, dirDerivWithin_sum (fun j _ => (hf j).cdr)]

lemma jacAt_apply (hv : RegularAt v x) (i j) :
    jacAt Y v x i j = pdAt Y j (fun z => v z i) x := by
  rw [jacAt_row hv, pdAt]

lemma divAt_sum_partialDeriv (hv : RegularAt v x) :
    divAt Y v x = ∑ i, pdAt Y i (fun z => v z i) x := by
  simp only [divAt, Matrix.trace, Matrix.diag_apply, jacAt_apply hv]

lemma sdivAt_apply (hK : RegularAt K x) (i) :
    sdivAt Y K x i = ∑ j, pdAt Y j (fun z => K z i j) x :=
  divAt_sum_partialDeriv (hK.row i)

lemma sdivAt_smul (hf : RegularAt f x) (hK : RegularAt K x) :
    sdivAt Y (fun z => f z • K z) x = f x • sdivAt Y K x + K x *ᵥ gradAt Y f x := by
  funext i
  rw [sdivAt_apply (hf.smul hK), Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    sdivAt_apply hK, Finset.mul_sum, Matrix.mulVec, dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => (pdAt_mul hf (hK.entry i j) j).trans ?_
  rw [add_comm, mul_comm (pdAt _ _ _ _)]
  rfl

lemma sdivAt_product {A : AsymptoticVector3 → AsymptoticMatrix3} (ha : RegularAt A x)
    (hK : RegularAt K x) (i) :
    sdivAt Y (fun z => A z * K z) x i =
      (∑ j, ∑ k, pdAt Y j (fun z => A z i k) x * K x k j) +
      (A x *ᵥ sdivAt Y K x) i := by
  rw [sdivAt_apply (ha.matMul hK)]
  simp_rw [Matrix.mul_apply, pdAt_sum (fun k => (ha.entry i k).mul (hK.entry k _)),
    pdAt_mul (ha.entry i _) (hK.entry _ _), Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, Matrix.mulVec, dotProduct, sdivAt_apply hK]

end MovingDomain

namespace SpatialIntegral.IsChange

lemma reg_pdAt (h : IsChange Ω Y) (hf : RegularOn f Ω) (i) :
    RegularOn (pdAt Y i f) Ω :=
  (h.reg_gradAt hf).apply i

lemma pdAt_pdAt (h : IsChange Ω Y) (hx : x ∈ Ω) (hf : RegularOn f Ω) (i j) :
    pdAt Y i (pdAt Y j f) x = pdAt Y j (pdAt Y i f) x := by
  have hs := curlAt_eq_zero.mp (h.curl_gradAt hf hx)
  have hr := (h.reg_gradAt hf).regAt (h.nhds hx)
  have he := hs.apply i j
  rw [jacAt_apply hr, jacAt_apply hr] at he
  exact he

private lemma sum_skew (b : Fin 3 → Fin 3 → 𝓡) (hb : ∀ i j, b i j = -b j i) :
    ∑ i, ∑ j, b i j = 0 := by
  rw [← neg_eq_self]
  simp only [← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (hb i j).symm

private lemma skew_swap {A : AsymptoticMatrix3} (h : Aᵀ = -A) (i j) : A i j = -A j i :=
  congrArg (fun B => B j i) h

lemma div_sdivAt (h : IsChange Ω Y) (hx : x ∈ Ω) (hK : RegularOn K Ω)
    (hsk : ∀ z ∈ Ω, (K z)ᵀ = -K z) :
    divAt Y (sdivAt Y K) x = 0 := by
  have hn := h.nhds hx
  have hpd (i j k) := (h.reg_pdAt (hK.entry i j) k).regAt hn
  have hd (i) : pdAt Y i (fun z => sdivAt Y K z i) x =
      ∑ j, pdAt Y i (pdAt Y j (fun z => K z i j)) x := by
    rw [← pdAt_sum (fun j => hpd i j j)]
    apply pdAt_congr
    filter_upwards [hn] with z hz
    exact sdivAt_apply (hK.regAt (h.nhds hz)) i
  rw [divAt_sum_partialDeriv ((h.reg_sdivAt hK).regAt hn)]
  simp_rw [hd]
  apply sum_skew
  intro i j
  rw [h.pdAt_pdAt hx (hK.entry i j), ← pdAt_neg (hpd j i i)]
  apply pdAt_congr
  filter_upwards [hn] with z hz
  rw [← pdAt_neg ((hK.entry j i).regAt (h.nhds hz))]
  apply pdAt_congr
  filter_upwards [h.nhds hz] with w hw
  exact skew_swap (hsk w hw) i j

lemma pdAt_jacAt (h : IsChange Ω Y) (hx : x ∈ Ω) (hv : RegularOn v Ω) (i j k) :
    pdAt Y j (fun z => jacAt Y v z i k) x =
      pdAt Y k (fun z => jacAt Y v z i j) x := by
  have eq (k : Fin 3) : (fun z => jacAt Y v z i k) =ᶠ[𝓝 x] pdAt Y k (fun z => v z i) := by
    filter_upwards [h.nhds hx] with z hz
    exact jacAt_apply (hv.regAt (h.nhds hz)) i k
  rw [pdAt_congr (eq k), pdAt_congr (eq j)]
  exact h.pdAt_pdAt hx (hv.apply i) j k

lemma sdiv_jacTranspose (h : IsChange Ω Y) (hx : x ∈ Ω) (hv : RegularOn v Ω)
    (hd : ∀ z ∈ Ω, (jacAt Y v z).trace = 0) :
    sdivAt Y (fun z => (jacAt Y v z)ᵀ) x = 0 := by
  have hr := (h.reg_jacAt hv).regAt (h.nhds hx)
  ext i
  rw [sdivAt_apply hr.transpose]
  simp_rw [Matrix.transpose_apply, h.pdAt_jacAt hx hv _ _ i]
  rw [← pdAt_sum (fun j => hr.entry j j)]
  rw [pdAt_congr (g := fun _ => 0) _, pdAt_const]
  · rfl
  · filter_upwards [h.nhds hx] with z hz
    exact hd z hz

lemma sdivAt_jacMul (h : IsChange Ω Y) (hx : x ∈ Ω) (hv : RegularOn v Ω)
    (hK : RegularAt K x) (hsk : (K x)ᵀ = -K x) :
    sdivAt Y (fun z => jacAt Y v z * K z) x =
      jacAt Y v x *ᵥ sdivAt Y K x := by
  have hr := (h.reg_jacAt hv).regAt (h.nhds hx)
  ext i
  rw [sdivAt_product hr hK, add_eq_right]
  apply sum_skew
  intro j k
  rw [h.pdAt_jacAt hx hv, skew_swap hsk k j, mul_neg]

lemma sdivAt_mulJac (h : IsChange Ω Y) (hx : x ∈ Ω) (hv : RegularOn v Ω)
    (hd : ∀ z ∈ Ω, (jacAt Y v z).trace = 0)
    (hK : RegularAt K x) (i) :
    sdivAt Y (fun z => K z * (jacAt Y v z)ᵀ) x i =
      (jacAt Y (fun z => K z i) x * jacAt Y v x).trace := by
  have hr := (h.reg_jacAt hv).regAt (h.nhds hx)
  rw [sdivAt_product hK hr.transpose, h.sdiv_jacTranspose hx hv hd, Matrix.mulVec_zero,
    Pi.zero_apply, add_zero, Finset.sum_comm, Matrix.trace]
  have hki : RegularAt (fun z => K z i) x := hK.row i
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, jacAt_apply hki]

end SpatialIntegral.IsChange
end

/-! ## Recoil -/
namespace MovingDomain
variable {S : Set (𝓡 × AsymptoticVector3)} {Y : 𝓡 × AsymptoticVector3 → AsymptoticVector3}
  {K : 𝓡 × AsymptoticVector3 → AsymptoticMatrix3} {x : 𝓡 × AsymptoticVector3}

lemma sdivY_smul_clock {f : 𝓡 × AsymptoticVector3 → 𝓡}
    {k : 𝓡 → AsymptoticMatrix3} (hf : RegularAt f x) :
    sdivY Y (fun p => f p • k p.1) x = k x.1 *ᵥ gradY Y f x := by
  change sdivAt _ (fun z => freeze f x.1 z • k x.1) x.2 = _
  rw [sdivAt_smul hf.freeze (.const _), sdivAt_const, smul_zero, zero_add]
  rfl

lemma Travel.div_sdivY (h : Travel S Y) (hx : x ∈ S) (hK : RegularOn K S)
    (hsk : ∀ z ∈ S, (K z)ᵀ = -K z) :
    divY Y (sdivY Y K) x = 0 := by
  change freeze (divY Y (sdivY Y K)) x.1 x.2 = _
  rw [freeze_divY, freeze_sdivY]
  exact (h.slice x.1).div_sdivAt hx (hK.freeze _) (fun _ hz => hsk _ hz)

lemma Travel.reg_recoilStress (h : Travel S Y) (hK : RegularOn K S) :
    RegularOn (recoilStress Y K) S :=
  ((hK.timeDot h.isOpen).add (h.reg_strainY.matMul hK)).sub (hK.matMul h.reg_strainY.transpose)

lemma Travel.dot_sdivY (h : Travel S Y) (hx : x ∈ S) (hK : RegularOn K S) (i) :
    dot (sdivY Y K) x i =
      sdivY Y (dot K) x i - (jacY Y (fun z => K z i) x * strainY Y x).trace := by
  have hn := h.nhds hx
  have hr : RegularAt (fun z => K z i) x := (hK.regAt hn).row i
  have he : dot (fun z => K z i) =ᶠ[𝓝 x] (fun z => dot K z i) := by
    filter_upwards [hn] with z hz
    exact (hK.regAt (h.nhds hz)).cdr.dirDerivWithin_row i _
  rw [dot, ← ((h.reg_sdivY hK).regAt hn).cdr.dirDerivWithin_apply]
  change dot (divY Y (fun z => K z i)) x = _
  rw [h.dot_divY hr hx, divY_congr EventuallyEq.rfl he]
  rfl

/-- Stress representation of the recoil on a divergence, exploiting
skew symmetry of K and divergence-free motion. -/
lemma Travel.recoil_sdivY (h : Travel S Y) (hx : x ∈ S) (hK : RegularOn K S)
    (hsk : (K x)ᵀ = -K x)
    (hd : ∀ z ∈ fibre S x.1, (strainY Y (x.1, z)).trace = 0) :
    recoil Y (sdivY Y K) x = sdivY Y (recoilStress Y K) x := by
  have hn := h.nhds hx
  have h0 := (hK.timeDot h.isOpen).regAt hn
  have hk := hK.regAt hn
  have ha := h.reg_strainY.regAt hn
  have hc := h.slice x.1
  have hv := h.reg_dot.freeze x.1
  -- Unwrap the frozen operators explicitly (definitional comparison can be slow).
  have ef : freeze (strainY Y) x.1 = jacAt (freeze Y x.1) (freeze (dot Y) x.1) :=
    freeze_jacY _
  have e (z) : strainY Y (x.1, z) = _ := congrFun ef z
  have ex : strainY Y x = _ := e x.2
  have es (A : 𝓡 × AsymptoticVector3 → AsymptoticMatrix3) :
    sdivY Y A x = sdivAt (freeze Y x.1) (freeze A x.1) x.2 :=
    congrFun (freeze_sdivY x.1) x.2
  have h1 : sdivY Y (fun z => strainY Y z * K z) x =
      strainY Y x *ᵥ sdivY Y K x := by
    rw [es, es, ex]
    change sdivAt _ (fun z => strainY Y (x.1, z) * _) _ = _
    simp_rw [e]
    exact hc.sdivAt_jacMul (x := x.2) hx hv hk.freeze hsk
  have h2 (i) : sdivY Y (fun z => K z * (strainY Y z)ᵀ) x i =
      (jacY Y (fun z => K z i) x * strainY Y x).trace := by
    have ej : jacY Y (fun z => K z i) x = _ := congrFun (freeze_jacY x.1) x.2
    rw [es, ex, ej]
    change sdivAt _ (fun z => _ * (strainY Y (x.1, z))ᵀ) _ i = _
    simp_rw [e]
    simp_rw [e] at hd
    exact hc.sdivAt_mulJac (x := x.2) hx hv hd hk.freeze i
  unfold recoilStress recoil
  rw [sdivY_sub (h0.add (ha.matMul hk)) (hk.matMul ha.transpose),
    sdivY_add h0 (ha.matMul hk), h1]
  ext i
  rw [Pi.sub_apply, Pi.add_apply, Pi.add_apply, h.dot_sdivY hx hK, h2]
  abel

lemma Move.recoil_sdivY (h : Move S Y) (hx : x ∈ S) (hK : RegularOn K S)
    (hsk : (K x)ᵀ = -K x) :
    recoil Y (sdivY Y K) x = sdivY Y (recoilStress Y K) x :=
  h.toTravel.recoil_sdivY hx hK hsk (fun _ hz => h.trace_strainY hz)

end MovingDomain
end AsymptoticField

end

end OAI.Analysis
