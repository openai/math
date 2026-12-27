module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Bounded
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Lie.Norm

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Formal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Congruence.Congruence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalLattice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Multiplicative
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalValuation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SchematicImage
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.MapTopology
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalOpenUnits
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Analytic.TopGroup
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Jet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Splitter.Splitter
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LieBC
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GalDescent
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.Analysis.Normed.Algebra.Ultra
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# p-adic logarithm via a smooth model after a finite extension
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Impl

open scoped Analytic
open CategoryTheory Filter Function Topology

variable {p : Nat.Primes} {m n : ℕ}

section Model

variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F]
  {G : GS F} (M : GroupModel (LocalInt F) G)

private lemma points_embedding [M.scheme.IsSmooth] [M.scheme.Separated] [IsIso M.generic] :
    IsOpenEmbedding M.points := by
  have h := M.scheme.isOpenEmbedding_map (g:=algebraMap (LocalInt F) F)
    (f:=.id _) (algebraMap (LocalInt F) F) rfl (isOpenEmbedding_localInt F)
  exact (GS.isoPtHomeo (asIso M.generic) (.id F)).isOpenEmbedding.comp h

private def tube (p : Nat.Primes) (n : ℕ) : AddSubgroup (G.pts F) :=
  ((M.scheme.reducePow p n).ker.map M.points)

variable (hp : ‖(p.val : F)‖ < 1) [CharZero F] [M.scheme.IsSmooth]

include hp in
private lemma basis_tube [M.scheme.Separated] [IsIso M.generic] :
    (𝓝 (0 : G.pts F)).HasBasis (fun _ => True) (fun n => (tube M p n : Set (G.pts F))) := by
  have hr : 0 < ‖(p.val : F)‖ := norm_pos_iff.mpr (by exact_mod_cast p.property.ne_zero)
  let t := (p.val : LocalInt F)
  have hb : (𝓝 (0 : LocalInt F)).HasBasis (fun _ => True)
      (fun n => (RingHom.ker (Congruence.mk t n) : Set (LocalInt F))) := by
    refine (Metric.nhds_basis_closedBall_pow hr hp).congr (fun _ => Iff.rfl) (fun n _ => ?_)
    change _ = (RingHom.ker (Ideal.Quotient.mk (Ideal.span {t^n})) : Set (LocalInt F))
    rw [Ideal.mk_ker, principal_localInt_eq_closedBall]
    simp [t]
  rw [← map_zero M.points, ← (points_embedding M).map_nhds_eq]
  exact (M.scheme.hasBasis_congruence (f:=.id _) _ (fun n => rfl) hb
    (fun n _ => Congruence.mk_surjective t n)).map M.points

include hp in
private lemma isOpen_tube [M.scheme.Separated] [IsIso M.generic] (n : ℕ) :
    IsOpen (tube M p n : Set (G.pts F)) :=
  (tube M p n).isOpen_of_mem_nhds ((basis_tube M hp).mem_of_mem (i:=n) trivial)

omit [M.scheme.IsSmooth] [CharZero F] in
private lemma tube_anti : Antitone (tube M p) := by
  rintro a b h _ ⟨x,hx,rfl⟩
  exact ⟨x,Congruence.red_zero_mono (t:=(p.val : LocalInt F)) h hx,rfl⟩

variable [CompleteSpace F]

private def beta (hp : ‖(p.val : F)‖ < 1) (hn : 2 ≤ n) :
    M.scheme.Lie →+ G.pts F :=
  have := FormalBase.localInt p hp
  M.points.comp (M.scheme.formalExp p hn)

private lemma range_beta (hn : 2 ≤ n) : (beta M hp hn).range = tube M p n := by
  have := FormalBase.localInt p hp
  rw [beta, AddMonoidHom.range_comp, GS.formalExp_range, tube]

private lemma beta_injective [M.scheme.Separated] [IsIso M.generic] (hn : 2 ≤ n) :
    Injective (beta M hp hn) :=
  have := FormalBase.localInt p hp
  (points_embedding M).injective.comp (M.scheme.formalExp_injective p hn)

include hp in
private lemma exists_no_torsion [M.scheme.Separated] [IsIso M.generic] :
    ∃ H : AddSubgroup (G.pts F), IsOpen (H : Set (G.pts F)) ∧ Module.IsTorsionFree ℤ H := by
  refine ⟨(beta M hp le_rfl).range, by rw [range_beta]; exact isOpen_tube M hp _, ?_⟩
  constructor
  rintro r hr ⟨_,x,rfl⟩ ⟨_,y,rfl⟩ h
  replace h := congrArg Subtype.val h
  change r • beta M hp le_rfl x = r • beta M hp le_rfl y at h
  rw [← map_zsmul, ← map_zsmul, (beta_injective M hp le_rfl).eq_iff] at h
  replace h := congrArg M.lie h
  rw [map_zsmul, map_zsmul, ← Int.cast_smul_eq_zsmul F, ← Int.cast_smul_eq_zsmul F] at h
  have hne : (r : F) ≠ 0 := by exact_mod_cast hr.ne_zero
  cases M.lie_injective ((smul_right_injective _ hne) h)
  rfl

end Model

variable {F : Type} [NontriviallyNormedField F] [LocalFld F]

private lemma lt_iff (p : Nat.Primes) :
    ‖(p.val : F)‖ < 1 ↔ ringChar (LocalRes F) ∣ p.val := by
  rw [← CharP.cast_eq_zero_iff (LocalRes F), ← map_natCast (IsLocalRing.residue (LocalInt F)),
    LocalInt.residue_eq_zero]
  simp

private lemma exists_prime (F : Type) [NontriviallyNormedField F] [LocalFld F] :
    ∃! p : Nat.Primes, ‖(p.val : F)‖ < 1 := by
  have : NeZero (ringChar (LocalRes F)) := ⟨CharP.ringChar_ne_zero_of_finite _⟩
  have h := (CharP.char_is_prime_of_pos (LocalRes F) (ringChar (LocalRes F))).out
  exact ⟨⟨_,h⟩,(lt_iff _).mpr dvd_rfl,fun q hq =>
    Subtype.ext ((Nat.prime_dvd_prime_iff_eq h q.prop).mp ((lt_iff _).mp hq)).symm⟩

private lemma exists_model (G : GS F) [h : G.IsSplitSemiAV] :
    ∃ M : GroupModel (LocalInt F) G, M.scheme.IsSmooth ∧ M.scheme.Separated ∧ IsIso M.generic := by
  obtain ⟨D,A,i,p,hs,h⟩ := h.exists_split_extension
  obtain ⟨M,sm,_,sep,iso,_⟩ := exists_model_split A h hs.split
  exact ⟨M,sm,sep,iso⟩

private lemma no_small_split {L : Type} [NontriviallyNormedField L] [IsUltrametricDist L]
    [CompleteSpace L] (G : GS F) [G.IsSplitSemiAV]
    (f : F →+* L) (hf : Isometry f) :
    ∃ H : AddSubgroup ((G.bc f).pts L), IsOpen (H : Set ((G.bc f).pts L)) ∧ Module.IsTorsionFree ℤ H := by
  have hi (x) : ‖f x‖ = ‖x‖ := by simpa using hf.dist_eq x 0
  have : CharZero L := ⟨fun m n h => Nat.cast_injective (R:=F)
    (hf.injective (by simpa using h))⟩
  obtain ⟨M,_,_,_⟩ := exists_model G
  obtain ⟨p,hp⟩ := (exists_prime F).exists
  have := M.bc_generic_isIso (LocalInt.map f hi) f rfl
  have : (M.bc (LocalInt.map f hi) f rfl).scheme.IsSmooth :=
    inferInstanceAs (M.scheme.bc (LocalInt.map f hi)).IsSmooth
  have : (M.bc (LocalInt.map f hi) f rfl).scheme.Separated :=
    inferInstanceAs (M.scheme.bc (LocalInt.map f hi)).Separated
  exact exists_no_torsion (M.bc (LocalInt.map f hi) f rfl)
    (p:=p) (by rw [← map_natCast f, hi]; exact hp)

section

variable {G : GS F} [G.IsSemiAV]

section Bounded

variable (M : GroupModel (LocalInt F) G)
    [M.scheme.IsSmooth] [M.scheme.Separated] [IsIso M.generic]
    (hp : ‖(p.val : F)‖ < 1)

include hp

private lemma exists_mult (n : ℕ) : ∃ k : ℕ, k ≠ 0 ∧
    ∀ x : G.bounded, k • x.val ∈ tube M p n := by
  let U := (tube M p n).comap G.bounded.subtype
  have ho : IsOpen (U : Set G.bounded) := (isOpen_tube M hp n).preimage continuous_subtype_val
  have := U.quotient_finite_of_isOpen ho
  refine ⟨Nat.card (G.bounded ⧸ U), Nat.card_pos.ne', fun x => ?_⟩
  change (_ : ℕ) • x ∈ U
  rw [← QuotientAddGroup.eq_zero_iff]
  exact card_nsmul_eq_zero' (x := (x : G.bounded ⧸ U))

omit hp in
public theorem exists_nsmul_in_formal (p : Nat.Primes) (hp : ‖(p.val : F)‖ < 1)
    (n : ℕ) (x : G.bounded) :
    ∃ (k : ℕ) (_ : k ≠ 0) (y : M.scheme.pts (LocalInt F)),
      M.scheme.reducePow p n y = 0 ∧ M.points y = k • x.val := by
  obtain ⟨k,hk,h⟩ := exists_mult M hp n
  obtain ⟨y,hy,e⟩ := h x
  exact ⟨k,hk,y,hy,e⟩

end Bounded

/-! ### Existence of jets -/

omit [G.IsSemiAV] in
private lemma exists_jet_split [G.IsSplitSemiAV] (hp : ‖(p.val : F)‖ < 1) :
    ∃ m : ℕ, 0 < m ∧ ∀ x : G.bounded, ∃ v, G.HasJet p (m • x.val) v := by
  obtain ⟨M,_,_,_⟩ := exists_model G
  obtain ⟨m,hm,k⟩ := exists_mult M hp 2
  rw [← range_beta M hp le_rfl] at k
  refine ⟨m,Nat.pos_of_ne_zero hm,fun x => ?_⟩
  obtain ⟨z,hz⟩ := k x
  have := FormalBase.localInt p hp
  rw [← hz]
  exact ⟨_, GS.hasJet_formal M p hp le_rfl z _ (M.scheme.isFormalLog_formalExp p le_rfl z)⟩

private lemma exists_jet (hp : ‖(p.val : F)‖ < 1) :
    ∃ m : ℕ, 0 < m ∧ ∀ x : G.bounded, ∃ v, G.HasJet p (m • x.val) v := by
  obtain ⟨E,_,_,_,_,_,_⟩ := Splitter.exists_extension G
  let f := algebraMap F E
  have hf := algebraMap_isometry F E
  have hp' : ‖(p.val : E)‖ < 1 := by rwa [← map_natCast f,norm_algebraMap']
  obtain ⟨m,hm,h⟩ := exists_jet_split (G:=G.bc f) hp'
  refine ⟨m,hm,fun x => ?_⟩
  obtain ⟨w,hw⟩ := h (G.boundedBaseChange f hf.continuous x)
  exact GS.hasJet_descend f hf.isClosedEmbedding (w:=w) (by rw [map_nsmul]; exact hw)

variable (G) in
public lemma isJetLog : G.IsJetLog G.padicLog := by
  obtain ⟨p,hp⟩ := (exists_prime F).exists
  obtain ⟨m,hm,h⟩ := exists_jet (G:=G) hp
  choose z hz using h
  let v : G.bounded →+ G.Lie :=
    { toFun := z
      map_zero' := (hz 0).unique (by simpa using (GS.HasJet.zero (G:=G) (p:=p)))
      map_add' := fun x y => (hz (x+y)).unique (by simpa [smul_add] using (hz x).add (hz y)) }
  refine Classical.epsilon_spec (p:=G.IsJetLog) ⟨(m:F)⁻¹ • v, fun q hq => ?_⟩
  obtain rfl := (exists_prime F).unique hp hq
  refine ⟨m,hm,fun x => ?_⟩
  rw [AddMonoidHom.smul_apply, ← Nat.cast_smul_eq_nsmul F (M:=G.Lie),
    smul_inv_smul₀ (by exact_mod_cast hm.ne')]
  exact hz x

omit [G.IsSemiAV] in
private lemma cancel {u v : G.Lie} (hm : 0 < m) (h : m • u = m • v) : u = v := by
  rw [← Nat.cast_smul_eq_nsmul F, ← Nat.cast_smul_eq_nsmul F] at h
  exact smul_right_injective _ (show (m:F) ≠ 0 by exact_mod_cast hm.ne') h

private lemma log_eq (hp : ‖(p.val : F)‖ < 1) (x : G.bounded)
    {v : G.Lie} (hx : G.HasJet p x.val v) : G.padicLog x = v := by
  obtain ⟨m,hm,h⟩ := isJetLog G p hp
  exact cancel hm ((h x).unique (hx.nsmul m))

variable (G) in
public theorem isPadicLog : G.IsPadicLog G.padicLog := by
  intro M _ _ p hp n hn x _ v h
  have k := GS.hasJet_formal M p hp hn v x h
  obtain ⟨m,hm⟩ := (k.tendsto.eventually
    (eventually_mem_set.mpr (G.isOpen_bounded.mem_nhds (zero_mem _)))).exists
  exact ⟨G.mem_bounded_of_nsmul_mem _ (pow_ne_zero m p.prop.ne_zero) _ hm, log_eq hp _ k⟩

public theorem padicLog_bounded {H : GS F} [H.IsSemiAV] (u : G ⟶ H) (x : G.bounded) :
    H.padicLog (u.bounded x) = u.lie (G.padicLog x) := by
  obtain ⟨p,hp⟩ := (exists_prime F).exists
  obtain ⟨m,hm,h⟩ := isJetLog G p hp
  apply cancel hm
  rw [← map_nsmul, ← map_nsmul, ← map_nsmul]
  exact log_eq hp _ ((h x).app u)

variable (G)

public theorem padicLog_boundedBaseChange {L : Type} [NontriviallyNormedField L] [LocalFld L]
    (f : F →+* L) (hf : Continuous f) (x : G.bounded) :
    (G.bc f).padicLog (G.boundedBaseChange f hf x) = G.lieBaseChange f (G.padicLog x) := by
  obtain ⟨p,hp⟩ := (exists_prime F).exists
  have hp' : ‖(p.val : L)‖ < 1 := by
    have a := ((hf.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hp)).norm
    suffices Tendsto (fun n => ‖(p.val : L)‖^n) atTop (𝓝 0) by
      simpa using tendsto_pow_atTop_nhds_zero_iff.mp this
    simpa [Function.comp, norm_pow] using a
  obtain ⟨m,hm,h⟩ := isJetLog G p hp
  apply cancel hm
  rw [← map_nsmul, ← map_nsmul, ← map_nsmul]
  exact log_eq hp' _ ((h x).baseChange f hf)

omit [LocalFld F] in
private lemma map_log {E L : Type}
    [NontriviallyNormedField E] [LocalFld E]
    [NontriviallyNormedField L] [LocalFld L]
    {f : F →+* E} {g : F →+* L} (i : E →+* L) (h : i.comp f = g) (hi : Continuous i)
    (x : (G.bc f).bounded) :
    ∃ y : (G.bc g).bounded, y.val = G.map i h x.val ∧
      (G.bc g).padicLog y = G.lieMap i h ((G.bc f).padicLog x) := by
  subst g
  exact ⟨_,rfl,padicLog_boundedBaseChange (G.bc f) i hi x⟩

variable {G}

private lemma log_beta (M : GroupModel (LocalInt F) G) [M.scheme.IsSmooth] [M.scheme.Separated]
    (hp : ‖(p.val : F)‖ < 1) (hn : 2 ≤ n) (z) (x : G.bounded)
    (h : x.val = beta M hp hn z) :
    G.padicLog x = p.val ^ n • M.lie z := by
  have := FormalBase.localInt p hp
  obtain ⟨a,e⟩ := isPadicLog G M inferInstance inferInstance p hp n hn _
    (M.scheme.reducePow_formalExp p hn z) z (M.scheme.isFormalLog_formalExp p hn z)
  have hx : x = ⟨_,a⟩ := Subtype.ext h
  rwa [hx]

end

/-! ### Split case: kernel and local homeomorphism -/

section

variable (G : GS F) [G.IsSplitSemiAV]

private lemma finite_ker_split : Finite G.padicLog.ker := by
  obtain ⟨M,_,_,_⟩ := exists_model G
  obtain ⟨p,hp⟩ := (exists_prime F).exists
  let U := (tube M p 2).comap G.bounded.subtype
  have := U.quotient_finite_of_isOpen ((isOpen_tube M hp 2).preimage continuous_subtype_val)
  let f := (QuotientAddGroup.mk' U).comp G.padicLog.ker.subtype
  refine Finite.of_injective f ((injective_iff_map_eq_zero f).mpr (fun x hx => ?_))
  have hx' : x.val.val ∈ tube M p 2 := show x.val ∈ U from (QuotientAddGroup.eq_zero_iff _).mp hx
  rw [← range_beta M hp le_rfl] at hx'
  obtain ⟨z,hz⟩ := hx'
  have e := (log_beta M hp le_rfl z x.val hz.symm).symm.trans x.prop
  rw [← Nat.cast_smul_eq_nsmul F, smul_eq_zero] at e
  obtain rfl := M.lie_injective ((e.resolve_left (by simp [p.prop.ne_zero])).trans (map_zero _).symm)
  exact Subtype.ext (Subtype.ext (hz.symm.trans (map_zero _)))

private lemma map_nhds : Filter.map G.padicLog (𝓝 0) = 𝓝 0 := by
  obtain ⟨M,_,_,_⟩ := exists_model G
  obtain ⟨p,hp⟩ := (exists_prime F).exists
  have hr : 0 < ‖(p.val : F)‖ := norm_pos_iff.mpr (by exact_mod_cast p.prop.ne_zero)
  have : Module.Free (LocalInt F) M.scheme.Lie := Module.free_of_flat_of_isLocalRing
  let b := Module.finBasis (LocalInt F) M.scheme.Lie
  let e := (M.isBaseChange_lie.basis b).equivFun.toContinuousLinearEquiv
  have coord z i : e (M.lie z) i = (b.equivFun z i : F) :=
    M.isBaseChange_lie.basis_repr_comp_apply b z i
  let B n : Set G.bounded := Subtype.val ⁻¹' (tube M p n : Set (G.pts F))
  have basis : (𝓝 0).HasBasis (fun _ => True) B := by
    rw [nhds_subtype]
    exact (basis_tube M hp).comap Subtype.val
  have ball (n : ℕ) (hn : 2 ≤ n) :
      (e ∘ G.padicLog) '' B n = Metric.closedBall 0 (‖(p.val : F)‖ ^ n) := by
    have eval z x (h : x.val = beta M hp hn z) i :
        (e ∘ G.padicLog) x i = (p.val : F)^n * (b.equivFun z i : F) := by
      rw [Function.comp_apply, log_beta M hp hn z x h, ← Nat.cast_smul_eq_nsmul F,
        Nat.cast_pow, map_smul, Pi.smul_apply, coord, smul_eq_mul]
    ext w
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (pow_nonneg hr.le _)]
    constructor
    · rintro ⟨x,hx,rfl⟩ i
      change x.val ∈ tube M p n at hx
      rw [← range_beta M hp hn] at hx
      obtain ⟨z,hz⟩ := hx
      rw [eval z x hz.symm, norm_mul, norm_pow]
      exact mul_le_of_le_one_right (pow_nonneg hr.le _) (b.equivFun z i).prop
    · intro hw
      obtain ⟨z,hz⟩ := b.equivFun.surjective (fun i => ⟨w i / (p.val : F)^n, by
        change ‖_‖ ≤ 1
        rw [norm_div, norm_pow]
        exact div_le_one_of_le₀ (hw i) (pow_nonneg hr.le _)⟩)

      have := FormalBase.localInt p hp
      obtain ⟨hz',-⟩ := isPadicLog G M inferInstance inferInstance p hp n hn _
        (M.scheme.reducePow_formalExp p hn z) z (M.scheme.isFormalLog_formalExp p hn z)
      let x : G.bounded := ⟨_,hz'⟩
      refine ⟨x,?_,funext fun i => ?_⟩
      · change x.val ∈ tube M p n
        rw [← range_beta M hp hn]
        exact ⟨z,rfl⟩
      · rw [eval z x rfl, hz]
        exact mul_div_cancel₀ _ (pow_ne_zero _ (norm_pos_iff.mp hr))
  apply Filter.map_injective e.injective
  rw [e.map_nhds_eq, map_zero, map_map]
  refine (basis.map _).ext (Metric.nhds_basis_closedBall_pow hr hp) (fun n _ => ?_) (fun n _ => ?_)
  · refine ⟨max 2 n,trivial,?_⟩
    rw [← ball _ (le_max_left ..)]
    exact Set.image_mono (fun _ h => tube_anti M (le_max_right ..) h)
  · refine ⟨max 2 n,trivial,?_⟩
    rw [ball _ (le_max_left ..)]
    exact Metric.closedBall_subset_closedBall
      (pow_le_pow_of_le_one hr.le hp.le (le_max_right ..))

end

/-! ### Kernel and local homeomorphism over base -/

section

variable (G : GS F) [G.IsSemiAV]

private lemma embedding (E : Type)
    [NontriviallyNormedField E] [LocalFld E] [NormedAlgebra F E] :
    IsClosedEmbedding (G.lieExtend E) :=
  LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr (G.lieExtend_injective E))

public theorem continuous_padicLog : Continuous G.padicLog := by
  obtain ⟨E,_,_,_,_,_,_⟩ := Splitter.exists_extension G
  let f := algebraMap F E
  have hf : Continuous f := (algebraMap_isometry F E).continuous
  apply (embedding G E).isInducing.continuous_iff.mpr
  have h : (G.bc f).padicLog ∘ G.boundedBaseChange f hf = G.lieExtend E ∘ G.padicLog :=
    funext (padicLog_boundedBaseChange G f hf)
  rw [← h]
  apply Continuous.comp
  · apply continuous_of_continuousAt_zero
    rw [ContinuousAt,map_zero]
    exact (map_nhds _).le
  · exact ((G.continuous_map (g:=.id _) f rfl hf).comp continuous_subtype_val).subtype_mk _

public theorem finite_ker_padicLog : Finite G.padicLog.ker := by
  obtain ⟨E,_,_,_,_,_,_⟩ := Splitter.exists_extension G
  let f := algebraMap F E
  have hf : Continuous f := (algebraMap_isometry F E).continuous
  have := finite_ker_split (G.bc f)
  refine Finite.of_injective
    (fun x => (⟨G.boundedBaseChange f hf x.val, ?_⟩ : (G.bc f).padicLog.ker))
    (fun x y h => Subtype.ext (Subtype.ext (G.extend_injective F E
      (congrArg (fun t => t.val.val) h))))
  have h : G.padicLog x.val = 0 := x.prop
  rw [AddMonoidHom.mem_ker,padicLog_boundedBaseChange,h,map_zero]

private lemma multiple_fixed {E : Type} [NontriviallyNormedField E] [LocalFld E]
    [NormedAlgebra F E] [FiniteDimensional F E]
    (z : G.Lie) (x : (G.bc (algebraMap F E)).bounded)
    (hx : (G.bc (algebraMap F E)).padicLog x = G.lieExtend E z)
    (σ : Gal(E/F)) :
    let m := Nat.card (G.bc (algebraMap F E)).padicLog.ker
    σ • (m • x.val : G.pts E) = m • x.val := by
  let f := algebraMap F E
  intro m
  obtain ⟨y,hy,k⟩ := map_log G _ σ.toAlgHom.comp_algebraMap
    σ.toLinearMap.continuous_of_finiteDimensional x
  rw [hx] at k
  have he : y - x ∈ (G.bc f).padicLog.ker := by
    rw [AddMonoidHom.mem_ker,map_sub,k,hx,sub_eq_zero]
    exact G.lieMap_lieBaseChange _ σ.toAlgHom.comp_algebraMap z
  have hm : m • (y-x) = 0 := congrArg Subtype.val
    (card_nsmul_eq_zero' (x := (⟨_, he⟩ : (G.bc f).padicLog.ker)))
  rw [smul_sub,sub_eq_zero] at hm
  rw [smul_comm]
  change y.val = σ • (x.val : G.pts E) at hy
  rw [← hy]
  exact congrArg Subtype.val hm

private lemma open_range : IsOpen (G.padicLog.range : Set G.Lie) := by
  obtain ⟨E,_,_,_,_,_,_⟩ := Splitter.exists_extension G
  let f := algebraMap F E
  have hf : Continuous f := (algebraMap_isometry F E).continuous
  let H := G.bc f
  have := finite_ker_split H
  let m := Nat.card H.padicLog.ker
  have hm : (m:F) ≠ 0 := by exact_mod_cast (show m ≠ 0 from Nat.card_pos.ne')
  have ht : Tendsto (fun z => G.lieExtend E ((m:F)⁻¹ • z)) (𝓝 0) (𝓝 0) := by
    simpa [Function.comp_def] using ((embedding G E).continuous.comp (continuous_const_smul (m:F)⁻¹)).tendsto 0
  have hu : Set.range H.padicLog ∈ 𝓝 0 := by
    rw [← map_nhds H]
    simp
  apply G.padicLog.range.isOpen_of_mem_nhds
  filter_upwards [ht.eventually (eventually_mem_set.mpr hu)] with z hz
  obtain ⟨x,hx⟩ := hz
  obtain ⟨y,hy⟩ := G.gal_descend _ (multiple_fixed G _ x hx)
  have h : y ∈ G.bounded := by
    apply (G.mem_bounded_baseChange f hf y).mp
    change G.extend F E y ∈ _
    rw [hy]
    exact (m • x).prop
  have he : G.boundedBaseChange f hf ⟨y,h⟩ = m • x := Subtype.ext hy
  refine ⟨⟨y,h⟩, G.lieBaseChange_injective f f.injective ?_⟩
  rw [← padicLog_boundedBaseChange G f hf, he, map_nsmul,hx,← map_nsmul,
    ← Nat.cast_smul_eq_nsmul F, smul_inv_smul₀ hm]
  rfl

public theorem isOpenMap_padicLog : IsOpenMap G.padicLog := by
  have : CompactSpace G.padicLog.range :=
    isCompact_iff_compactSpace.mp (isCompact_range (continuous_padicLog G))
  exact (open_range G).isOpenMap_subtype_val.comp
    (G.padicLog.rangeRestrict.isOpenMap_of_sigmaCompact G.padicLog.rangeRestrict_surjective
      ((continuous_padicLog G).subtype_mk _))

end

open UniformSpace

/-! ### No small torsion for points over a complete extension

Enlarge so we can use a split model, then pull back the open subgroup.
-/

public theorem no_small_torsion {L : Type} [NontriviallyNormedField L] [IsUltrametricDist L]
    [CompleteSpace L] (G : GS F) [G.IsSemiAV]
    (f : F →+* L) (hf : Isometry f) :
    ∃ H : AddSubgroup ((G.bc f).pts L), IsOpen (H : Set ((G.bc f).pts L)) ∧ Module.IsTorsionFree ℤ H := by
  let Ω := AlgebraicClosure L
  let := spectralNorm.nontriviallyNormedField L Ω
  let := spectralNorm.normedAlgebra L Ω
  let i := algebraMap L Ω
  have hi : Isometry i := algebraMap_isometry L Ω
  let := (i.comp f).toAlgebra
  have h : Isometry (algebraMap F Ω) := hi.comp hf
  let : NormedAlgebra F Ω :=
    { norm_smul_le := fun a x => by
        have e : ‖algebraMap F Ω a‖ = ‖a‖ := by simpa using h.dist_eq a 0
        rw [Algebra.smul_def,norm_mul,e] }
  have : IsUltrametricDist Ω := .of_normedAlgebra F
  let A := algebraicClosure F Ω
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed L
  have : IsAlgClosure F A := algebraicClosure.isAlgClosure F Ω
  obtain ⟨E,_,_,hs⟩ := @Splitter.potential_split F _ _ A _ _ this G _
  let K := Completion Ω
  let j := algebraMap Ω K
  have hj : Isometry j := algebraMap_isometry Ω K
  have : IsUltrametricDist K := .of_normedAlgebra (L:=K) Ω
  let : NontriviallyNormedField K :=
    { non_trivial := by
        obtain ⟨x,hx⟩ := NormedField.exists_one_lt_norm Ω
        have e : ‖j x‖ = ‖x‖ := norm_algebraMap' K x
        exact ⟨j x,e.symm ▸ hx⟩ }
  let k := j.comp (A.val.toRingHom.comp E.val.toRingHom)
  have hk : Isometry k := hj.comp (isometry_subtype_coe.comp isometry_subtype_coe)
  have : (G.bc (algebraMap F E)).IsSplitSemiAV := hs
  obtain ⟨H,ho,ht⟩ := no_small_split (G.bc (algebraMap F E)) k hk
  let u := G.map (g:=(j.comp i).comp f) (f:=f) (j.comp i) rfl
  refine ⟨H.comap u,ho.preimage (G.continuous_map _ _ (hj.comp hi).continuous),?_⟩
  refine Function.Injective.moduleIsTorsionFree (fun x => (⟨u x.val,x.prop⟩ : H))
    (fun _ _ h => Subtype.ext (G.map_injective _ _ (congrArg Subtype.val h)))
    (fun r x => Subtype.ext (map_zsmul u r x.val))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Impl
