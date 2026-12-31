module

public import OAI.NumberTheory.Langlands.FRep.Unramified
public import OAI.NumberTheory.Langlands.AbsGal.DegreeSurjective
public import OAI.NumberTheory.Langlands.FRep.GeoInductionDefs
public import OAI.NumberTheory.Langlands.RamificationIndices
public import OAI.NumberTheory.Langlands.FrobAPI
import OAI.NumberTheory.Langlands.FRep.GeoInductionBasic
import OAI.NumberTheory.Langlands.FRep.InductionLoc
import OAI.NumberTheory.Langlands.ClosureHom.Correspondence
import OAI.NumberTheory.Langlands.FinPlace.Indices
import OAI.NumberTheory.Langlands.LocalFieldFundamentalIdentity
import OAI.NumberTheory.Langlands.FRep.SimpleBase
import OAI.NumberTheory.Langlands.RingHom.Continuous
import OAI.NumberTheory.Langlands.DegreeMap
import OAI.NumberTheory.Langlands.FRep.Kernel
import OAI.NumberTheory.Langlands.InductionCycleFormula
import OAI.NumberTheory.Langlands.InertiaIndex
import OAI.NumberTheory.Langlands.FinPlace.AlmostUnram

/-! Local unramified characters under induction. -/

public section

namespace OAI.NumberTheory.Langlands.FRep

open Analysis.Langlands Langlands

open Langlands.AbsGal Multiplicative

variable {K L : Type}
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
  {k : Type} [Field k]

section

variable (X : FRep k (AbsGal L)) {f : AbsGal L →* AbsGal K} [f.range.FiniteIndex]

private lemma char_ind_frob_pow (hi : Function.Injective f)
    (hu : inertia K ≤ f.range) (hX : X.Unramified)
    {d : ℕ} (hd : d = f.range.index)
    (hf : ∀ a, degree K (f a) = degree L a ^ d)
    (g : AbsGal K) (h : AbsGal L)
    (hg : degree K g = ofAdd 1 ∨ degree K g = ofAdd (-1))
    (hh : degree L h = degree K g)
    (n : ℕ) :
    (X.ind f).char (g ^ n) =
      if d ∣ n then d * X.char (h ^ (n / d)) else 0 := by
  have he : g ^ d * (f h)⁻¹ ∈ inertia K := by
    rw [mem_inertia, map_mul, map_inv, hf, hh, map_pow, mul_inv_cancel]
  obtain ⟨a, ha⟩ := hu he
  have he' : f (a * h) = g ^ d := by rw [map_mul, ha, inv_mul_cancel_right]
  have dp : d ≠ 0 := by rw [hd]; exact Subgroup.FiniteIndex.index_ne_zero
  have : NeZero d := ⟨dp⟩
  have hb (m : ℕ) (hm : g ^ m ∈ f.range) : d ∣ m := by
    obtain ⟨b,hb⟩ := hm
    have e : degree L b ^ d = degree K g ^ m := by rw [← hf, hb, map_pow]
    rw [← ZMod.natCast_eq_zero_iff]
    rcases hg with hg|hg <;> rw [hg] at e
    · simpa [nsmul_eq_mul] using congrArg (fun x => ZHat.toZMod d x.toAdd) e.symm
    · simpa [nsmul_eq_mul] using congrArg (fun x => ZHat.toZMod d x.toAdd) e.symm
  have ha' : a ∈ inertia L := by
    rw [mem_inertia]
    apply pow_left_injective dp
    dsimp only
    rw [← hf, ha, (mem_inertia _ _).mp he, one_pow]
  rw [X.char_ind_transitive hi hd he' hb]
  split
  · rw [char, char, map_pow, map_pow X.ρ, map_mul, hX _ ha', one_mul]
  · rfl

end

open Filter

section Local

variable (X : FRep k (AbsGal L)) {f : ClosureHom K L}
    [f.galMap.toMonoidHom.range.FiniteIndex] (hf : Continuous f.base)
include hf

theorem unramified_galInd_iff :
    (X.galInd f).Unramified ↔ (X.dim = 0 ∨ ramIndex K L = 1) ∧ X.Unramified := by
  change inertia K ≤ (X.ind f.galMap.toMonoidHom).ρ.ker ↔ _
  have hc : (inertia K).comap f.galMap.toMonoidHom = inertia L :=
    Subgroup.ext (f.galMap_mem_inertia hf)
  rw [le_ker_ind_iff X (f.injective_galMap (f.base.finite_of_continuous_local hf)),
    hc, f.inertia_le_range hf]
  rfl

theorem char_galInd_local_frob_pow
    (hu : (X.galInd f).Unramified)
    (g : AbsGal K) (h : AbsGal L)
    (hg : degree K g = ofAdd 1 ∨ degree K g = ofAdd (-1))
    (hh : degree L h = degree K g) (n : ℕ) :
    (X.galInd f).char (g ^ n) =
      if resDegree K L ∣ n then
        resDegree K L * X.char (h ^ (n / resDegree K L))
      else 0 := by
  have fin := f.base.finite_of_continuous_local hf
  obtain ⟨hd|he,hX⟩ := (X.unramified_galInd_iff hf).mp hu
  · have hx : X.Iso 0 := (iso_zero_iff ..).mpr hd
    have hy : (X.galInd f).Iso 0 := (iso_zero_iff ..).mpr (by
      rw [dim_galInd X f fin, hd, mul_zero])
    simp [hx.char,hy.char]
  · refine X.char_ind_frob_pow (f.injective_galMap fin) ((f.inertia_le_range hf).mpr he)
      hX ?_ (degree_galMap f hf) g h hg hh n
    rw [f.index_range fin]
    let := normedAlgebraOfIsometry f.base (f.base.isometry_of_continuous_local hf)
    change _ = Module.finrank K L
    rw [← ramIndex_mul_resDegree, he, one_mul]

end Local

section Unram


private lemma unram_image {X Y : FRep k (AbsGal K)} (hx : X.Unramified)
    (f : X.Hom Y) (hf : Function.Surjective f) : Y.Unramified := by
  intro g hg
  refine LinearMap.ext fun y => ?_
  obtain ⟨x,rfl⟩ := hf y
  rw [← f.isIntertwining, hx _ hg]
  rfl

private lemma unram_iso {X Y : FRep k (AbsGal K)} (h : X.Iso Y) :
    X.Unramified ↔ Y.Unramified := by
  obtain ⟨e⟩ := h
  exact ⟨fun hx => unram_image hx e.toIntertwiningMap e.surjective,
    fun hy => unram_image hy e.symm.toIntertwiningMap e.symm.surjective⟩

private lemma unram_pi {ι : Type} [Finite ι] (X : ι → FRep k (AbsGal K)) :
    (pi X).Unramified ↔ ∀ i, (X i).Unramified := by
  refine ⟨fun h i => unram_image h _ (proj_surjective X i), ?_⟩
  intro h g hg
  refine LinearMap.ext fun x => funext fun i => ?_
  change (X i).ρ g _ = x i
  rw [h i g hg]
  rfl

end Unram

section Global

variable {F M : Type} [Field F] [Field M] [NumberField F] [NumberField M]
    (X : FRep k (AbsGal M)) (f : ClosureHom F M)

private lemma unram_iff (v : FinPlace F) :
    (X.galInd f).UnramifiedAt v ↔
    ((X.dim = 0 ∨ v.UnramOf f.base) ∧
      ∀ w : FinPlace M, w.restrict f.base = v → X.UnramifiedAt w) := by
  rw [UnramifiedAt, unram_iso (X.loc_galInd f v), unram_pi]
  have he (w : FinPlace M) (hw : w.restrict f.base = v) :
      ((X.loc w).galInd (FinPlace.mapBar f.base hw)).Unramified ↔
        (X.dim = 0 ∨ w.ramIdxOf f.base = 1) ∧ X.UnramifiedAt w := by
    rw [unramified_galInd_iff _ (FinPlace.mapBar_isometry _ hw).continuous]
    let := f.base.toAlgebra
    rw [FinPlace.ramIndex_comp (K := F) hw]
    rfl
  constructor
  · intro h
    have ha (w : FinPlace M) (hw : w.restrict f.base = v) :=
      (he w hw).mp (h ⟨w,(FinPlace.mem_over ..).mpr hw⟩)
    refine ⟨?_, fun w hw => (ha w hw).2⟩
    exact or_iff_not_imp_left.mpr (fun hx w hw => (ha w hw).1.resolve_left hx)
  · rintro ⟨hu,h⟩ ⟨w,hw⟩
    have hr := (FinPlace.mem_over ..).mp hw
    exact (he w hr).mpr ⟨hu.imp_right (fun u => u w hr), h w hr⟩

private lemma finitely_iff :
    (X.galInd f).FinitelyRamified ↔ X.FinitelyRamified := by
  let r (w : FinPlace M) := w.restrict f.base
  constructor
  · intro h
    have ht : Tendsto r cofinite cofinite := by
      intro s hs
      change (r ⁻¹' sᶜ).Finite
      exact (show sᶜ.Finite from hs).preimage' (fun v _ => FinPlace.finite_fiber _ v)
    exact (ht.eventually h).mono fun w hw => ((unram_iff X f _).mp hw).2 w rfl
  · intro h
    have hf : {w | ¬ X.UnramifiedAt w}.Finite := h
    filter_upwards [FinPlace.almost_every_unram f.base, (hf.image r).compl_mem_cofinite] with v hv hv'
    exact (unram_iff X f v).mpr ⟨.inr hv, fun w hw => by
      by_contra hn
      exact hv' ⟨w,hn,hw⟩⟩

private lemma char_local {v : FinPlace F} (hv : (X.galInd f).UnramifiedAt v)
    (g : AbsGal v.Comp) (h : ∀ w : FinPlace M, AbsGal w.Comp)
    (hg : degree _ g = ofAdd 1 ∨ degree _ g = ofAdd (-1))
    (hh : ∀ w, degree _ (h w) = degree _ g) (n : ℕ) :
    (X.galInd f).char ((v.loc.galMap g)^n) =
      ∑ w ∈ v.over f.base, if w.inertiaDegOf f.base ∣ n then
        w.inertiaDegOf f.base * X.char ((w.loc.galMap (h w)) ^ (n / w.inertiaDegOf f.base))
      else 0 := by
  rw [← map_pow, ← Finset.sum_attach]
  change ((X.galInd f).loc v).char _ = _
  rw [(X.loc_galInd f v).char, char_pi, Finset.sum_apply]
  rw [UnramifiedAt, unram_iso (X.loc_galInd f v), unram_pi] at hv
  refine Finset.sum_congr rfl fun w _ => ?_
  have hw := (FinPlace.mem_over ..).mp w.2
  have he : resDegree v.Comp w.1.Comp = w.1.inertiaDegOf f.base :=
    letI := f.base.toAlgebra
    FinPlace.resDegree_comp hw
  rw [char_galInd_local_frob_pow _ (FinPlace.mapBar_isometry _ hw).continuous
    (hv w) g (h w.1) hg (hh w.1), he, ← map_pow]
  rfl

end Global

theorem indFrobAPI : IndFrobAPI where
  unramifiedAt_galInd_iff := unram_iff
  finitelyRamified_galInd_iff := finitely_iff
  char_galInd_aFrob_pow X _ _ hv n :=
    char_local X _ hv (aFrob _) (fun _ => aFrob _) (by simp) (by simp) n
  char_galInd_gFrob_pow X _ _ hv n :=
    char_local X _ hv (gFrob _) (fun _ => gFrob _) (by simp) (by simp) n

end OAI.NumberTheory.Langlands.FRep
