module

public import OAI.Analysis.AsymptoticField.Vector
public import OAI.Analysis.AsymptoticField.Taylor

/-!
# Elementary vector calculus over `𝓡`

Each constant-coefficient differential operator (`cgrad`, `cdiv`, `ccurl`, `clap`)
gets a parallel API here: locality, additivity, regularity at points and on sets,
commutation with iterated derivatives. This last rule plus commutation of mixed
partials with each other gives the vector calculus identities at the end.

* Use `RegularAt` and `univ` in the local calculus.
* For regularity on a set `S`, use `RegularOn`: e.g., `RegularOn.cdiv` uses derivatives
  within `S`, `RegularOn.cdiv_univ` uses unrestricted derivatives (on open `S`).
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section

namespace AsymptoticField

open Set Filter
open scoped Topology FastCol

variable [Scale] {d : ℕ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E]

/-! ## Basic identities -/

theorem cgrad_smul_post (f : AsymptoticVector d → E) (a : 𝓡) (x : AsymptoticVector d) :
    cgrad univ (fun y => a • f y) x = a • cgrad univ f x :=
  funext fun _ => dirDerivWithin_smul_post ..

theorem clap_smul_post (f : AsymptoticVector d → E) (a : 𝓡) (x : AsymptoticVector d) :
    clap univ (fun y => a • f y) x = a • clap univ f x := by
  unfold clap
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← dirDerivWithin_smul_post, funext
    (fun z => dirDerivWithin_smul_post f a z (asymptoticUnitVec i))]

theorem cdiv_smul_post (f : AsymptoticVector d → Fin d → E) (a : 𝓡) (x : AsymptoticVector d) :
    cdiv univ (fun y => a • f y) x = a • cdiv univ f x := by
  simp only [cdiv, dirDerivWithin_smul_post, Pi.smul_apply, Finset.smul_sum]

theorem ccurl_smul_post (f : AsymptoticVector3 → Fin 3 → E) (a : 𝓡) (x : AsymptoticVector3) :
    ccurl univ (fun y => a • f y) x = a • ccurl univ f x := by
  funext i
  simp only [ccurl_apply, dirDerivWithin_smul_post, Pi.smul_apply, smul_sub]

theorem cdiv_on_affine (f : AsymptoticVector d → Fin d → E)
    (p : AsymptoticVector d) (b : 𝓡) (x : AsymptoticVector d) :
    cdiv univ (fun y => f (p + b • y)) x = b • cdiv univ f (p + b • x) := by
  simp only [cdiv, dirDerivWithin_on_affine, Pi.smul_apply, Finset.smul_sum]

theorem ccurl_on_affine (f : AsymptoticVector3 → Fin 3 → E)
    (p : AsymptoticVector3) (b : 𝓡) (x : AsymptoticVector3) :
    ccurl univ (fun y => f (p + b • y)) x = b • ccurl univ f (p + b • x) := by
  funext i
  simp only [ccurl_apply, dirDerivWithin_on_affine, Pi.smul_apply, smul_sub]

theorem RegularAt.cdiv_smul {x : AsymptoticVector d}
    {p : AsymptoticVector d → 𝓡} {b : AsymptoticVector d → AsymptoticVector d}
    (hp : RegularAt p x) (hb : RegularAt b x) :
    cdiv univ (fun x => p x • b x) x = AsymptoticField.dirDerivWithin univ
      (b x) p x + p x * cdiv univ b x := by
  simp only [cdiv, hp.cdr.dirDerivWithin_smul hb.cdr, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, Finset.mul_sum]
  rw [← cgrad_dotProduct]
  rfl

theorem clap_eq_sum_cds (S : Set (AsymptoticVector d)) (f : AsymptoticVector d → E) (x) :
    clap S f x = ∑ i, cds S [asymptoticUnitVec i, asymptoticUnitVec i] f x := rfl

/-! ## Gradient -/

section

variable {S : Set (AsymptoticVector d)} {x : AsymptoticVector d} {f g : AsymptoticVector d → E}

theorem cgrad_congr (h : f =ᶠ[𝓝 x] g) : cgrad univ f x = cgrad univ g x :=
  funext fun i => cds_congr_nhds h [asymptoticUnitVec i]

theorem cgrad_of_mem_nhds (h : S ∈ 𝓝 x) : cgrad S f x = cgrad univ f x :=
  funext fun i => cds_of_mem_nhds h [asymptoticUnitVec i]

@[simp] theorem cgrad_const (S : Set (AsymptoticVector d)) (c : E) (x) :
    cgrad S (fun _ => c) x = 0 :=
  funext fun _ => dirDerivWithin_const ..

variable {E₀ : ℕ → Type} [Model E E₀]

theorem RegularAt.cgrad_add (hf : RegularAt f x) (hg : RegularAt g x) :
    cgrad univ (fun x => f x + g x) x = cgrad univ f x + cgrad univ g x :=
  funext fun i => hf.cdr.dirDerivWithin_add hg.cdr (asymptoticUnitVec i)

theorem RegularAt.cgrad_sub (hf : RegularAt f x) (hg : RegularAt g x) :
    cgrad univ (fun x => f x - g x) x = cgrad univ f x - cgrad univ g x :=
  funext fun i => hf.cdr.dirDerivWithin_sub hg.cdr (asymptoticUnitVec i)

theorem RegularAt.cgrad (hf : RegularAt f x) : RegularAt (cgrad univ f) x :=
  RegularAt.pi fun _ => hf.cd _

theorem RegularOn.cgrad (hf : RegularOn f S) (hu : UniqueDiffOn 𝓡 S) : RegularOn (cgrad S f) S :=
  RegularOn.pi fun _ => hf.cd hu _

theorem RegularOn.cgrad_univ (hf : RegularOn f S) (hs : IsOpen S) :
    RegularOn (AsymptoticField.cgrad univ f) S :=
  (hf.cgrad hs.uniqueDiffOn).congr fun _ hx => (cgrad_of_mem_nhds (hs.mem_nhds hx)).symm

variable [ModelVectorSpace E E₀]

theorem RegularAt.cds_cgrad (hf : RegularAt f x) (vs : List (AsymptoticVector d)) :
    AsymptoticField.cds univ vs (AsymptoticField.cgrad univ f) x =
      AsymptoticField.cgrad univ (AsymptoticField.cds univ vs f) x := by
  funext i
  rw [← hf.cgrad.cdr.cds_apply]
  exact hf.cds_dirDerivWithin vs _

theorem RegularAt.dirDerivWithin_cgrad (hf : RegularAt f x) (v : AsymptoticVector d) :
    AsymptoticField.dirDerivWithin univ v (AsymptoticField.cgrad univ f) x =
      AsymptoticField.cgrad univ (AsymptoticField.dirDerivWithin univ v f) x :=
  hf.cds_cgrad [v]

end

/-! ## Divergence -/

section

variable {S : Set (AsymptoticVector d)} {x : AsymptoticVector d}
  {f g : AsymptoticVector d → Fin d → E}

theorem cdiv_congr (h : f =ᶠ[𝓝 x] g) : cdiv univ f x = cdiv univ g x := by
  simp only [cdiv, ← cds_singleton, cds_congr_nhds h]

theorem cdiv_of_mem_nhds (h : S ∈ 𝓝 x) : cdiv S f x = cdiv univ f x := by
  simp only [cdiv, ← cds_singleton, cds_of_mem_nhds h]

@[simp] theorem cdiv_const (S : Set (AsymptoticVector d)) (c : Fin d → E) (x) :
    cdiv S (fun _ => c) x = 0 := by
  simp [cdiv, dirDerivWithin_const]

variable {E₀ : ℕ → Type} [Model E E₀]

theorem RegularAt.cdiv_add (hf : RegularAt f x) (hg : RegularAt g x) :
    cdiv univ (fun x => f x + g x) x = cdiv univ f x + cdiv univ g x := by
  simp only [cdiv, hf.cdr.dirDerivWithin_add hg.cdr, Pi.add_apply, Finset.sum_add_distrib]

theorem RegularAt.cdiv_sub (hf : RegularAt f x) (hg : RegularAt g x) :
    cdiv univ (fun x => f x - g x) x = cdiv univ f x - cdiv univ g x := by
  simp only [cdiv, hf.cdr.dirDerivWithin_sub hg.cdr, Pi.sub_apply, Finset.sum_sub_distrib]

variable [ModelVectorSpace E E₀]

theorem RegularAt.cdiv (hf : RegularAt f x) : RegularAt (cdiv univ f) x :=
  RegularAt.sum fun _ _ => (hf.cd _).apply _

theorem RegularOn.cdiv (hf : RegularOn f S) (hu : UniqueDiffOn 𝓡 S) : RegularOn (cdiv S f) S :=
  RegularOn.sum fun _ _ => (hf.cd hu _).apply _

theorem RegularOn.cdiv_univ (hf : RegularOn f S)
    (hs : IsOpen S) : RegularOn (AsymptoticField.cdiv univ f) S :=
  (hf.cdiv hs.uniqueDiffOn).congr fun _ hx => (cdiv_of_mem_nhds (hs.mem_nhds hx)).symm

theorem RegularAt.cds_cdiv (hf : RegularAt f x) (vs : List (AsymptoticVector d)) :
    AsymptoticField.cds univ vs (AsymptoticField.cdiv univ f) x =
      AsymptoticField.cdiv univ (AsymptoticField.cds univ vs f) x := by
  unfold AsymptoticField.cdiv
  rw [cds_sum (fun i _ => ((hf.cd (asymptoticUnitVec i)).apply i).cdr)]
  simp only [(hf.cd _).cdr.cds_apply, hf.cds_dirDerivWithin]

theorem RegularAt.dirDerivWithin_cdiv (hf : RegularAt f x) (v : AsymptoticVector d) :
    AsymptoticField.dirDerivWithin univ v (AsymptoticField.cdiv univ f) x =
      AsymptoticField.cdiv univ (AsymptoticField.dirDerivWithin univ v f) x :=
  hf.cds_cdiv [v]

end

/-! ## Curl -/

section

variable {S : Set AsymptoticVector3} {x : AsymptoticVector3} {f g : AsymptoticVector3 → Fin 3 → E}

theorem ccurl_congr (h : f =ᶠ[𝓝 x] g) : ccurl univ f x = ccurl univ g x := by
  funext i
  simp only [ccurl_apply, ← cds_singleton, cds_congr_nhds h]

theorem ccurl_of_mem_nhds (h : S ∈ 𝓝 x) : ccurl S f x = ccurl univ f x := by
  funext i
  simp only [ccurl_apply, ← cds_singleton, cds_of_mem_nhds h]

@[simp] theorem ccurl_const (S : Set AsymptoticVector3) (c : Fin 3 → E) (x) :
    ccurl S (fun _ => c) x = 0 := by
  funext i
  simp [ccurl_apply, dirDerivWithin_const]

variable {E₀ : ℕ → Type} [Model E E₀]

theorem RegularAt.ccurl_add (hf : RegularAt f x) (hg : RegularAt g x) :
    ccurl univ (fun x => f x + g x) x = ccurl univ f x + ccurl univ g x := by
  funext i
  simp only [ccurl_apply, hf.cdr.dirDerivWithin_add hg.cdr, Pi.add_apply]
  exact add_sub_add_comm ..

theorem RegularAt.ccurl_sub (hf : RegularAt f x) (hg : RegularAt g x) :
    ccurl univ (fun x => f x - g x) x = ccurl univ f x - ccurl univ g x := by
  funext i
  simp only [ccurl_apply, hf.cdr.dirDerivWithin_sub hg.cdr, Pi.sub_apply]
  exact sub_sub_sub_comm ..

variable [ModelVectorSpace E E₀]

theorem RegularAt.ccurl (hf : RegularAt f x) : RegularAt (ccurl univ f) x := by
  refine RegularAt.pi fun i => ?_
  simp only [ccurl_apply]
  exact ((hf.cd _).apply _).sub ((hf.cd _).apply _)

theorem RegularOn.ccurl (hf : RegularOn f S) (hu : UniqueDiffOn 𝓡 S) : RegularOn (ccurl S f) S := by
  refine RegularOn.pi fun i => ?_
  simp only [ccurl_apply]
  exact ((hf.cd hu _).apply _).sub ((hf.cd hu _).apply _)

theorem RegularOn.ccurl_univ (hf : RegularOn f S) (hs : IsOpen S) :
    RegularOn (AsymptoticField.ccurl univ f) S :=
  (hf.ccurl hs.uniqueDiffOn).congr fun _ hx => (ccurl_of_mem_nhds (hs.mem_nhds hx)).symm

theorem RegularAt.cds_ccurl (hf : RegularAt f x) (vs : List AsymptoticVector3) :
    AsymptoticField.cds univ vs (AsymptoticField.ccurl univ f) x =
      AsymptoticField.ccurl univ (AsymptoticField.cds univ vs f) x := by
  funext i
  rw [← hf.ccurl.cdr.cds_apply]
  simp only [ccurl_apply]
  rw [((hf.cd _).apply _).cdr.cds_sub ((hf.cd _).apply _).cdr]
  simp only [(hf.cd _).cdr.cds_apply, hf.cds_dirDerivWithin]

theorem RegularAt.dirDerivWithin_ccurl (hf : RegularAt f x) (v : AsymptoticVector3) :
    AsymptoticField.dirDerivWithin univ v (AsymptoticField.ccurl univ f) x =
      AsymptoticField.ccurl univ (AsymptoticField.dirDerivWithin univ v f) x :=
  hf.cds_ccurl [v]

end

/-! ## Laplacian -/

section

variable {S : Set (AsymptoticVector d)} {x : AsymptoticVector d} {f g : AsymptoticVector d → E}

theorem clap_congr (h : f =ᶠ[𝓝 x] g) : clap univ f x = clap univ g x := by
  simp only [clap_eq_sum_cds, cds_congr_nhds h]

theorem clap_of_mem_nhds (h : S ∈ 𝓝 x) : clap S f x = clap univ f x := by
  simp only [clap_eq_sum_cds, cds_of_mem_nhds h]

@[simp] theorem clap_const (S : Set (AsymptoticVector d)) (c : E) (x) :
    clap S (fun _ => c) x = 0 := by
  simp [clap_eq_sum_cds, cds_const]

variable {E₀ : ℕ → Type} [Model E E₀]

theorem RegularAt.clap_add (hf : RegularAt f x) (hg : RegularAt g x) :
    clap univ (fun x => f x + g x) x = clap univ f x + clap univ g x := by
  simp only [clap_eq_sum_cds, hf.cdr.cds_add hg.cdr, Finset.sum_add_distrib]

theorem RegularAt.clap_sub (hf : RegularAt f x) (hg : RegularAt g x) :
    clap univ (fun x => f x - g x) x = clap univ f x - clap univ g x := by
  simp only [clap_eq_sum_cds, hf.cdr.cds_sub hg.cdr, Finset.sum_sub_distrib]

theorem RegularAt.clap_clm {f : AsymptoticVector d → E} {x} {Y : Type} [NormedAddCommGroup Y]
    [NormedSpace 𝓡 Y] (hf : RegularAt f x) (L : E →L[𝓡] Y) :
    AsymptoticField.clap univ (fun y => L (f y)) x = L (AsymptoticField.clap univ f x) := by
  simp only [clap_eq_sum_cds, hf.cdr.cds_clm, map_sum]

variable [ModelVectorSpace E E₀]

theorem RegularAt.clap (hf : RegularAt f x) : RegularAt (clap univ f) x :=
  RegularAt.sum fun _ _ => (hf.cd _).cd _

theorem RegularOn.clap (hf : RegularOn f S) (hu : UniqueDiffOn 𝓡 S) : RegularOn (clap S f) S :=
  RegularOn.sum fun _ _ => (hf.cd hu _).cd hu _

theorem RegularOn.clap_univ (hf : RegularOn f S)
    (hs : IsOpen S) : RegularOn (AsymptoticField.clap univ f) S :=
  (hf.clap hs.uniqueDiffOn).congr fun _ hx => (clap_of_mem_nhds (hs.mem_nhds hx)).symm

theorem RegularAt.cds_clap (hf : RegularAt f x) (vs : List (AsymptoticVector d)) :
    AsymptoticField.cds univ vs (AsymptoticField.clap univ f) x =
      AsymptoticField.clap univ (AsymptoticField.cds univ vs f) x := by
  conv_lhs => arg 3; ext; rw [clap_eq_sum_cds]
  rw [clap_eq_sum_cds, cds_sum (fun i _ => (hf.cds [asymptoticUnitVec i, asymptoticUnitVec i]).cdr)]
  exact Finset.sum_congr rfl fun _ _ => hf.cds_comm _ _

theorem RegularAt.dirDerivWithin_clap (hf : RegularAt f x) (v : AsymptoticVector d) :
    AsymptoticField.dirDerivWithin univ v (AsymptoticField.clap univ f) x =
      AsymptoticField.clap univ (AsymptoticField.dirDerivWithin univ v f) x :=
  hf.cds_clap [v]

omit [ModelVectorSpace E E₀] in
theorem RegularAt.clap_apply {ι : Type} [Fintype ι] {f : AsymptoticVector d → ι → E} {x}
    (hf : RegularAt f x) (i) :
    AsymptoticField.clap univ (fun y => f y i) x = AsymptoticField.clap univ f x i :=
  hf.clap_clm (ContinuousLinearMap.proj i)

end

/-! ## Classical differential identities -/

namespace RegularAt

variable {E₀ : ℕ → Type} [Model E E₀] [ModelVectorSpace E E₀]

theorem cdiv_cgrad {f : AsymptoticVector d → E} {x} (hf : RegularAt f x) :
    AsymptoticField.cdiv univ (AsymptoticField.cgrad univ f) x = AsymptoticField.clap univ f x := by
  unfold AsymptoticField.cdiv
  simp only [hf.dirDerivWithin_cgrad]
  rfl

theorem ccurl_cgrad {f : AsymptoticVector3 → E} {x} (hf : RegularAt f x) :
    AsymptoticField.ccurl univ (AsymptoticField.cgrad univ f) x = 0 := by
  funext i
  rw [ccurl_apply, hf.dirDerivWithin_cgrad, hf.dirDerivWithin_cgrad]
  exact sub_eq_zero.mpr (hf.dirDerivWithin_comm _ _)

variable {f : AsymptoticVector3 → Fin 3 → E} {x : AsymptoticVector3}

theorem cdiv_ccurl (hf : RegularAt f x) :
    AsymptoticField.cdiv univ (AsymptoticField.ccurl univ f) x = 0 := by
  unfold AsymptoticField.cdiv
  simp only [hf.dirDerivWithin_ccurl, Fin.sum_univ_three]
  simp only [ccurl_apply, Fin.reduceAdd]
  rw [hf.dirDerivWithin_comm (asymptoticUnitVec 0)
    (asymptoticUnitVec 1), hf.dirDerivWithin_comm (asymptoticUnitVec 0)
    (asymptoticUnitVec 2), hf.dirDerivWithin_comm (asymptoticUnitVec 1) (asymptoticUnitVec 2)]
  abel

omit [Scale] in
private theorem sum_cycle {A : Type} [AddCommMonoid A] (i : Fin 3) (g : Fin 3 → A) :
    ∑ j, g j = g i + g (i + 1) + g (i + 2) := by
  calc
    ∑ j, g j = ∑ j, g (i + j) := (Equiv.sum_comp (Equiv.addLeft i) g).symm
    _ = _ := by rw [Fin.sum_univ_three, add_zero]

theorem ccurl_ccurl (hf : RegularAt f x) :
    AsymptoticField.ccurl univ (AsymptoticField.ccurl univ f) x =
      AsymptoticField.cgrad univ (AsymptoticField.cdiv univ f) x - AsymptoticField.clap univ f x := by
  funext i
  rw [ccurl_apply, hf.dirDerivWithin_ccurl,
    hf.dirDerivWithin_ccurl, ccurl_apply, ccurl_apply, Pi.sub_apply]
  conv_rhs =>
    unfold AsymptoticField.cgrad
    rw [hf.dirDerivWithin_cdiv, AsymptoticField.cdiv, AsymptoticField.clap, sum_cycle i, sum_cycle i]
  simp only [add_assoc (a := i), Fin.reduceAdd, add_zero, Pi.add_apply]
  rw [hf.dirDerivWithin_comm (asymptoticUnitVec i) (asymptoticUnitVec (i + 1)),
    hf.dirDerivWithin_comm (asymptoticUnitVec i) (asymptoticUnitVec (i + 2))]
  abel

/-- A field with zero divergence and curl is harmonic here. -/
theorem clap_vacuum
    (hf : RegularAt f x)
    (h : ∀ᶠ y in 𝓝 x, AsymptoticField.cdiv univ f y = 0 ∧ AsymptoticField.ccurl univ f y = 0) :
    AsymptoticField.clap univ f x = 0 := by
  have hd : AsymptoticField.cdiv univ f =ᶠ[𝓝 x] fun _ => 0 := h.mono fun _ => And.left
  have hc : AsymptoticField.ccurl univ f =ᶠ[𝓝 x] fun _ => 0 := h.mono fun _ => And.right
  have eq := hf.ccurl_ccurl
  rw [ccurl_congr hc, ccurl_const, cgrad_congr hd, cgrad_const] at eq
  exact (sub_eq_zero.mp eq.symm).symm

end RegularAt

end AsymptoticField

end

end OAI.Analysis
