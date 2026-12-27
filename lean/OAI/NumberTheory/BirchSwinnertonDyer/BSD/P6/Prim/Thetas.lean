module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Labels

/-!
# The theta units

An `x`-difference `bevel T`, using T nonzero u-torsion, gives a unit
by taking a ratio of translates. Combining these gives the normalized
theta unit (prior to any division in the group ring by a smoothing factor).

`dtheta`: logarithmic derivative with respect to `dx/(2y)`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Common _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star
lemma Mild.ne [Plate] {u : Gauss ℤ} (h : Mild u) : u ≠ 0 :=
  gNorm_eq_zero.not.mp (by intro e; rw [Mild,e] at h; revert h; decide)

variable [Palette]

/-- Nonzero points killed by u (for u nonzero). -/
def feathers (u : Gauss ℤ) : Finset (refE.pts Qa) := by
  classical
  exact if h : u ≠ 0 then (finite_cm h 0).toFinset.erase 0 else ∅

variable {u : Gauss ℤ} {K L : Type}
  [Field K] [Algebra ℚ K] [Field L] [Algebra ℚ L]

lemma mem_feathers (hu : u ≠ 0) (T : refE.pts Qa) :
    T ∈ feathers u ↔ T ≠ 0 ∧ cm u T = 0 := by
  classical
  simp [feathers,hu]

def bevel (T P : refE.pts K) : K := x P - x T

def dbevel (T P : refE.pts K) : K := 2 * y P / bevel T P

def wing (T P : refE.pts K) : K :=
  bevel T (P + 2 • T) / bevel T (P + T)

def dwing (T P : refE.pts K) : K :=
  dbevel T (P + 2 • T) - dbevel T (P + T)

/-- Product of ratios over the nonzero points in the kernel. -/
def theta (u : Gauss ℤ) (j : Qa →ₐ[ℚ] K) (P : refE.pts K) : K :=
  ∏ T ∈ feathers u, wing (refE.mapPts j T) P

def dtheta (u : Gauss ℤ) (j : Qa →ₐ[ℚ] K) (P : refE.pts K) : K :=
  ∑ T ∈ feathers u, dwing (refE.mapPts j T) P

abbrev thetaQ (u : Gauss ℤ) := theta u (.id ℚ Qa)
abbrev dthetaQ (u : Gauss ℤ) := dtheta u (.id ℚ Qa)

/-- Good for `bevel`, given nonzero T. -/
def Clear (T P : refE.pts K) : Prop := P ≠ 0 ∧ P + T ≠ 0 ∧ P - T ≠ 0

lemma Clear.ne {T P : refE.pts K} (h : Clear T P) (n : T ≠ 0) :
    bevel T P ≠ 0 :=
  sub_ne_zero.mpr fun e => ((x_eq_iff h.1 n).mp e).elim
    (sub_ne_zero.mp h.2.2)
    (fun hp => h.2.1 (by rw [hp,neg_add_cancel]))

/-- Easy sufficient condition for using `theta`. -/
abbrev Safe (u : Gauss ℤ) (P : refE.pts K) := gNorm u • P ≠ 0

section
variable {j : Qa →ₐ[ℚ] K} {P T : refE.pts K}

lemma Safe.cm_ne (h : Safe u P) (j : Qa →ₐ[ℚ] K) : cmEt j u P ≠ 0 := by
  intro e
  have k := cmEt_pair j (star u) P
  rw [gNorm_star,star_star,e,map_zero] at k
  exact h k.symm

lemma clear_of_cm (h : cmEt j u P ≠ 0) (t : cmEt j u T = 0) : Clear T P := by
  refine ⟨fun e => h (by rw [e,map_zero]),?_,?_⟩
  · intro e
    exact h (by rw [← map_zero (cmEt j u),← e,map_add,t,add_zero])
  · exact sub_ne_zero.mpr fun e => h (by rw [e,t])

lemma clear_add (h : cmEt j u P ≠ 0) (t : cmEt j u T = 0) : Clear T (P + T) :=
  clear_of_cm (by rwa [map_add,t,add_zero]) t

lemma clear_two (h : cmEt j u P ≠ 0) (t : cmEt j u T = 0) : Clear T (P + 2 • T) :=
  clear_of_cm (by rwa [map_add,map_nsmul,t,smul_zero,add_zero]) t

lemma wing_ne (h : cmEt j u P ≠ 0) (t : cmEt j u T = 0) (n : T ≠ 0) :
    wing T P ≠ 0 :=
  div_ne_zero ((clear_two h t).ne n) ((clear_add h t).ne n)

lemma feather (hu : u ≠ 0) (j : Qa →ₐ[ℚ] K) {s : refE.pts Qa} (hs : s ∈ feathers u) :
    refE.mapPts j s ≠ 0 ∧ cmEt j u (refE.mapPts j s) = 0 := by
  obtain ⟨n,t⟩ := (mem_feathers hu s).mp hs
  exact ⟨(map_eq_zero_iff _ (refE.mapPts_injective j)).not.mpr n,
    by rw [cmEt_mapPts,t,map_zero]⟩

lemma theta_ne (h : cmEt j u P ≠ 0) : theta u j P ≠ 0 := by
  have hu : u ≠ 0 := by rintro rfl; simp at h
  refine Finset.prod_ne_zero_iff.mpr fun s hs => ?_
  obtain ⟨n,t⟩ := feather hu j hs
  exact wing_ne h t n

lemma Safe.theta_ne (h : Safe u P) (j : Qa →ₐ[ℚ] K) :
    theta u j P ≠ 0 := _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.theta_ne (h.cm_ne j)

lemma safe_mapPts (P : refE.pts K) (f : K →ₐ[ℚ] L) :
    Safe u (refE.mapPts f P) ↔ Safe u P := by
  unfold Safe
  rw [← map_nsmul,Ne,map_eq_zero_iff _ (refE.mapPts_injective f)]

end

section
variable (f : K →ₐ[ℚ] L) (T P : refE.pts K)

lemma map_bevel :
    f (bevel T P) = bevel (refE.mapPts f T) (refE.mapPts f P) := by simp [bevel]

lemma map_dbevel :
    f (dbevel T P) = dbevel (refE.mapPts f T) (refE.mapPts f P) := by simp [dbevel,map_bevel,map_ofNat]

lemma map_wing :
    f (wing T P) = wing (refE.mapPts f T) (refE.mapPts f P) := by
  simp only [wing,map_div₀,map_bevel,map_add,map_nsmul]

lemma map_dwing :
    f (dwing T P) = dwing (refE.mapPts f T) (refE.mapPts f P) := by
  simp only [dwing,map_sub,map_dbevel,map_add,map_nsmul]

end

lemma feathers_skew (u : Gauss ℤ) (g : GalAbs ℚ) :
    feathers (skew g u) = (feathers u).map (MulAction.toPerm g).toEmbedding := by
  by_cases hu : u = 0
  · classical
    simp [hu,feathers]
  ext s
  obtain ⟨t,rfl⟩ := (MulAction.toPerm (β := refE.pts Qa) g).surjective s
  rw [mem_feathers (by simpa),Finset.mem_map_equiv,Equiv.symm_apply_apply,mem_feathers hu]
  change (g • t ≠ 0 ∧ cm (skew g u) (g • t) = 0) ↔ _
  have e (T : refE.pts Qa) : g • T = 0 ↔ T = 0 :=
    map_eq_zero_iff _ (refE.mapPts_injective g.toAlgHom)
  simp [← gal_cm,e]

section
variable (j : Qa →ₐ[ℚ] K) (f : K →ₐ[ℚ] L) (i : Qa →ₐ[ℚ] L) (g : GalAbs ℚ)
  (h : ∀ c, f (j c) = i (g c)) (u : Gauss ℤ) (P : refE.pts K)

include h

private lemma across (T : refE.pts Qa) :
    refE.mapPts f (refE.mapPts j T) =
      refE.mapPts i ((MulAction.toPerm g).toEmbedding T) := by
  rw [GS.mapPts_mapPts, show f.comp j = i.comp g.toAlgHom from AlgHom.ext h,
    ← GS.mapPts_mapPts]
  rfl

lemma theta_gal :
    f (theta u j P) = theta (skew g u) i (refE.mapPts f P) := by
  rw [theta,theta,map_prod,feathers_skew,Finset.prod_map]
  exact Finset.prod_congr rfl fun _ _ => by rw [map_wing,across j f i g h]

lemma dtheta_gal :
    f (dtheta u j P) = dtheta (skew g u) i (refE.mapPts f P) := by
  rw [dtheta,dtheta,map_sum,feathers_skew,Finset.sum_map]
  exact Finset.sum_congr rfl fun _ _ => by rw [map_dwing,across j f i g h]

end

section
variable (u : Gauss ℤ) (g : GalAbs ℚ) (j : Qa →ₐ[ℚ] K) (P : refE.pts Qa)

lemma gal_thetaQ : g (thetaQ u P) = thetaQ (skew g u) (g • P) :=
  theta_gal (.id ..) g.toAlgHom (.id ..) g (fun _ => rfl) u P

lemma map_thetaQ : j (thetaQ u P) = theta u j (refE.mapPts j P) := by
  simpa [thetaQ] using theta_gal (.id ..) j j 1 (fun _ => rfl) u P

lemma gal_dthetaQ : g (dthetaQ u P) = dthetaQ (skew g u) (g • P) :=
  dtheta_gal (.id ..) g.toAlgHom (.id ..) g (fun _ => rfl) u P

lemma map_dthetaQ : j (dthetaQ u P) = dtheta u j (refE.mapPts j P) := by
  simpa [dthetaQ] using dtheta_gal (.id ..) j j 1 (fun _ => rfl) u P

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim
