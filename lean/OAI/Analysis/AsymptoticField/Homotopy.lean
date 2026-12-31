module

public import OAI.Analysis.AsymptoticField.VectorIdentities
public import OAI.Analysis.AsymptoticField.CIWidth
import OAI.Analysis.AsymptoticField.Param
import OAI.Analysis.AsymptoticField.Material
import OAI.Analysis.AsymptoticField.Piola

/-! # Radial primitives for divergence-free and curl-free fields

Vector-calculus Poincaré lemmas in Col, with applications in
CW compact localization (Paper II) and transported cell
identities in endpoint testing (Paper IV). -/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public section
noncomputable section

open Set Metric Function

namespace AsymptoticField

open scoped FastCol Matrix

variable [Scale]

theorem RegularAt.ccurl_smul {f : AsymptoticVector3 → 𝓡}
    {g : AsymptoticVector3 → AsymptoticVector3} {x}
    (hf : RegularAt f x) (hg : RegularAt g x) :
    AsymptoticField.ccurl univ (fun y => f y • g y) x =
      AsymptoticField.cgrad univ f x ⨯₃ g x + f x • AsymptoticField.ccurl univ g x := by
  ext i
  simp only [ccurl_apply, hf.cdr.dirDerivWithin_smul hg.cdr, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    cross_product_apply, AsymptoticField.cgrad, mul_sub]
  abel

namespace DeRham

structure Star (U : Set AsymptoticVector3) : Prop where
  isOpen : IsOpen U
  shrink {x} {t : 𝓡} (hx : x ∈ U) (ht : t ∈ uIcc 0 1) : t • x ∈ U

/-- Radial vector potential. -/
def primitive (v : AsymptoticVector3 → AsymptoticVector3) (x : AsymptoticVector3) :=
  intervalIntegral 0 1 (fun t => v (t • x) ⨯₃ (t • x))

variable {U : Set AsymptoticVector3} (hU : Star U)
  {v w : AsymptoticVector3 → AsymptoticVector3} {x : AsymptoticVector3}

private abbrev path := uIcc (0 : 𝓡) 1

private lemma radial_dirDerivWithin {t : 𝓡} (hv : RegularAt v (t • x)) (y : AsymptoticVector3) :
    HasRegularDerivAlongAt x y (fun z => v (t • z)) (t • dirDerivWithin univ y v (t • x)) :=
  (((HasRegularDerivAlongAt.const t).smul HasRegularDerivAlongAt.id).after _ hv).of_eq
    (by rw [zero_smul, zero_add, dirDerivWithin, dirDerivWithin, map_smul])

private lemma radial_time {t : 𝓡} (hv : RegularAt v (t • x)) :
    HasRegularDerivAlongAt t 1 (fun s => v (s • x)) (dirDerivWithin univ x v (t • x)) :=
  ((HasRegularDerivAlongAt.id.smul (HasRegularDerivAlongAt.const x)).after _ hv).of_eq
    (by rw [one_smul, smul_zero, add_zero])

private lemma radial_ftc {E : Type} {E₀ : ℕ → Type} [Model E E₀]
    [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]
    {F f : 𝓡 → E} (hf : NearlyInternalOn F path)
      (hd : ∀ t ∈ path, HasRegularDerivAlongAt t 1 F (f t)) :
    intervalIntegral 0 1 f = F 1 - F 0 :=
  intervalIntegral_eq_sub hf fun t ht => (hd t ht).hasDerivAt.hasDerivWithinAt

private def radial (w : AsymptoticVector3 → AsymptoticVector3) (x : AsymptoticVector3) :=
  intervalIntegral 0 1 (fun t => w (t • x))

include hU

private lemma radial_reg (h : RegularOn v U) :
    RegularOn (fun p : AsymptoticVector3 × 𝓡 => v (p.2 • p.1)) (U ×ˢ path) :=
  h.comp (RegularOn.id.snd.smul RegularOn.id.fst) fun _ hp => hU.shrink hp.1 hp.2

lemma Star.primitive_ci (h : RegularOn v U) (hx : x ∈ U) :
    HasCI 0 1 (fun t => v (t • x) ⨯₃ (t • x)) (primitive v x) :=
  ((radial_reg hU (h.cross RegularOn.id)).ni.holdLeft hx).hasCI

lemma Star.reg_primitive (h : RegularOn v U) :
    RegularOn (primitive v) U :=
  RegularOn.intervalIntegral_const_open (radial_reg hU (h.cross RegularOn.id)) hU.isOpen

lemma Star.primitive_add (hv : RegularOn v U) (hw : RegularOn w U) (hx : x ∈ U) :
    primitive (v + w) x = primitive v x + primitive w x :=
  (hU.primitive_ci (hv.add hw) hx).equal
    ((hU.primitive_ci hv hx).add (hU.primitive_ci hw hx)) (fun _ _ => by simp)

lemma Star.primitive_smul (hv : RegularOn v U) (hx : x ∈ U) (c : 𝓡) :
    primitive (c • v) x = c • primitive v x :=
  (hU.primitive_ci ((RegularOn.const c).smul hv) hx).equal
    ((hU.primitive_ci hv hx).smul c) (fun t _ => by simp [smul_comm t c])

/-! ## Curl of the primitive

The curl of the radial integral of w(y) = v(y) × y is computed
by differentiating under the integral. That gives t ∙ curl w (tx),
the t-derivative of t² ∙ v(tx) since v is solenoidal.
-/

private lemma radial_ci (h : RegularOn w U) (hx : x ∈ U) (d) :
    HasCI 0 1 (fun t => t • dirDerivWithin univ d w (t • x))
      (dirDerivWithin univ d (radial w) x) := by
  refine ⟨NearlyInternalOn.id.smul ((radial_reg hU (h.cds_univ hU.isOpen [d])).ni.holdLeft hx), ?_⟩
  have e := RegularOn.cds_intervalIntegral_const_open (f := fun y t => w (t • y))
    (radial_reg hU h) hU.isOpen hx [d]
  symm
  refine e.trans (intervalIntegral_congr fun t ht => ?_)
  exact (radial_dirDerivWithin (h.regAt (hU.isOpen.mem_nhds (hU.shrink hx ht))) d).eqn

private lemma radial_curl (h : RegularOn w U) (hx : x ∈ U) :
    ccurl univ (radial w) x = intervalIntegral 0 1 (fun t => t • ccurl univ w (t • x)) := by
  have term (i) :
      HasCI 0 1 (fun t => t •
        (asymptoticUnitVec i ⨯₃ dirDerivWithin univ (asymptoticUnitVec i) w (t • x)))
        (asymptoticUnitVec i ⨯₃ dirDerivWithin univ (asymptoticUnitVec i) (radial w) x) :=
    ((radial_ci hU h hx (asymptoticUnitVec i)).map
      (crossBiLinear (asymptoticUnitVec i))).congr fun _ _ => map_smul ..
  simp only [Material.curl_eq_sum, Finset.smul_sum]
  exact (HasCI.total term).eq.symm

omit hU in
lemma curl_Euler (h : RegularAt v x) (hx : cdiv univ v x = 0) :
    ccurl univ (fun y => v y ⨯₃ y) x = dirDerivWithin univ x v x + v x + v x := by
  have hu : UniqueDiffWithinAt 𝓡 univ x := uniqueDiffOn_univ _ trivial
  have hi : cdiv univ (fun y => y) x = 3 := by
    simp [cdiv, asymptoticUnitVec, dirDerivWithin_id hu]
  rw [Material.curl_cross h RegularAt.id, hx, hi,
    dirDerivWithin_id hu, show (3 : 𝓡) = 1 + 1 + 1 by norm_num]
  simp only [zero_smul, add_smul, one_smul]
  abel

lemma Star.curl_primitive (h : RegularOn v U) (s : ∀ x ∈ U, cdiv univ v x = 0) (hx : x ∈ U) :
    ccurl univ (primitive v) x = v x := by
  refine (radial_curl hU (h.cross RegularOn.id) hx).trans ?_
  have ni := NearlyInternalOn.id.smul (NearlyInternalOn.id.smul ((radial_reg hU h).ni.holdLeft hx))
  refine (radial_ftc ni fun t ht => ?_).trans ?_
  · have hb := hU.shrink hx ht
    have r := h.regAt (hU.isOpen.mem_nhds hb)
    rw [curl_Euler r (s _ hb)]
    exact (HasRegularDerivAlongAt.id.smul (HasRegularDerivAlongAt.id.smul (radial_time r))).of_eq (by
      simp only [dirDerivWithin, map_smul, smul_add, one_smul]; abel)
  · simp

/-! ## Curl-free is gradient

Use the corresponding scalar radial homotopy.
-/

omit hU in
private lemma swap (hx : ccurl univ v x = 0) (d z : AsymptoticVector3) :
    dirDerivWithin univ d v x ⬝ᵥ z = dirDerivWithin univ z v x ⬝ᵥ d := by
  have p := dot_cross_axial (jacobianWithin univ v x) d z
  rw [← ccurl_eq_axial, hx, dotProduct_zero, jacobianWithin_mulVec, jacobianWithin_mulVec] at p
  rw [dotProduct_comm _ z, dotProduct_comm _ d]
  exact sub_eq_zero.mp p.symm

lemma Star.scalar (h : RegularOn v U) (hc : ∀ z ∈ U, ccurl univ v z = 0) :
    ∃ f : AsymptoticVector3 → 𝓡, RegularOn f U ∧ ∀ x ∈
      U, ∀ d, dirDerivWithin univ d f x = v x ⬝ᵥ d := by
  let F x (t : 𝓡) := v (t • x) ⬝ᵥ x
  have r : RegularOn (fun p => F p.1 p.2) (U ×ˢ path) :=
    (radial_reg hU h).dot RegularOn.id.fst
  refine ⟨_, (r.intervalIntegral_const_open (f := F) hU.isOpen), fun x hx d => ?_⟩
  refine (r.cds_intervalIntegral_const_open (f := F) hU.isOpen hx [d]).trans ?_
  have ni := (NearlyInternalOn.id.smul ((radial_reg hU h).ni.holdLeft hx)).dot
    (NearlyInternalOn.const d)
  refine (radial_ftc ni fun t ht => ?_).trans ?_
  · have hb := hU.shrink hx ht
    have a := h.regAt (hU.isOpen.mem_nhds hb)
    refine ((HasRegularDerivAlongAt.id.smul (radial_time a)).dot
      (HasRegularDerivAlongAt.const d)).of_eq ?_
    refine Eq.trans ?_ ((radial_dirDerivWithin a d).dot HasRegularDerivAlongAt.id).eqn.symm
    simp [swap (hc _ hb) d x, add_comm]
  · simp

end DeRham

end AsymptoticField

end

end

end OAI.Analysis
