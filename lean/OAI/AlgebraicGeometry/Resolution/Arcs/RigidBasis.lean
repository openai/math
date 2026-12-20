module

public import OAI.AlgebraicGeometry.Resolution.Arcs.CartierFrame
public import OAI.AlgebraicGeometry.Resolution.Arcs.DefectField
public import OAI.AlgebraicGeometry.Resolution.Arcs.MarkedEmbedding
public import OAI.Analysis.Nonarchimedean.Unramified.Extension
import OAI.AlgebraicGeometry.Resolution.Arcs.EmbeddingBound
import OAI.AlgebraicGeometry.Resolution.Arcs.FixedField
import OAI.AlgebraicGeometry.Resolution.Arcs.FrameRatioCriterion
import OAI.AlgebraicGeometry.Resolution.Arcs.FrameRatios
import OAI.AlgebraicGeometry.Resolution.Arcs.TraceBounds
import OAI.AlgebraicGeometry.Resolution.Arcs.WoundReduction
import OAI.Analysis.Nonarchimedean.Saturation.PBasis
import OAI.Analysis.Nonarchimedean.Unramified.Trace

/-!
# Descent to a rigid admissible basis

Suppose the marked embeddings are separated on a distinguished element.
Interpolation bounds the order of groups compatible with a Cartier frame
covering the corresponding center. All compatible embeddings can therefore
be realized on a common extension.

We descend to the fixed field and construct a frame for which only the
inclusion is compatible. Its ratios admit a uniform gap from one for all
other marked embeddings. The gap persists for pairs of embeddings over
smaller fixed fields, ruling out a strictly descending chain.
`MarkedEmbedding.exists_rigid_basis` gives an admissible basis over a field
where the inclusion is the only marked embedding.
-/

namespace OAI.AlgebraicGeometry.Resolution.Arcs

open OAI.RingTheory.Frobenius OAI.RingTheory OAI.LinearAlgebra
open OAI.Analysis.Nonarchimedean Unramified

universe u

/-!
## Separation of pairs of embeddings

Assume every nontrivial marked embedding moves a frame by a ratio of norm
larger than Δ. Over a subfield that reflects closeness, the same bound
holds for each pair of distinct embeddings agreeing on the subfield.
-/

namespace MarkedEmbedding

variable {Z W : Type*} [NormedField Z] [IsUltrametricDist Z] [IsAlgClosed Z]
  [NormedField W] {C D : Subfield Z} [h : Fact (C ≤ D)]
  [FiniteDimensional C D] [CompleteSpace D] {n : ℕ} {Δ : ℝ} {g : Unitriangular n D}

/-- Nonidentity conjugates over `C` with frame ratio of norm at most `Δ`. -/
private def boundedConjugates (C : Subfield Z) [Fact (C ≤ D)] (g : Unitriangular n D) (Δ : ℝ) :
    Set (D →ₐ[C] Z) :=
  {u | u.toRingHom ≠ D.subtype ∧
    ‖Unitriangular.map u.toRingHom g / Unitriangular.map D.subtype g‖ ≤ Δ}

omit [IsUltrametricDist Z] [IsAlgClosed Z] [CompleteSpace D] in
private theorem ratio_exchange {M : Subfield W} (a b : D →+* M)
    (r : M →+* Z) (hi : Isometry r)
    {f k : D →+* W} (ha : ∀ x, (a x : W) = k x) (hb : ∀ x, (b x : W) = f x)
    (he : ∀ x, r (a x) = x) :
    ‖Unitriangular.map (r.comp b) g / Unitriangular.map D.subtype g‖ =
      ‖Unitriangular.map f g / Unitriangular.map k g‖ := by
  rw [← show r.comp a = D.subtype from RingHom.ext he,
      ← show M.subtype.comp a = k from RingHom.ext ha,
      ← show M.subtype.comp b = f from RingHom.ext hb]
  exact (norm_map_ratio r hi (Unitriangular.map b g) (Unitriangular.map a g)).trans
    (norm_map_ratio M.subtype isometry_subtype_coe _ _).symm

/-- Transport a failure of pair rigidity to one bad embedding. -/
private theorem boundedConjugates_nonempty {f k : D →+* W} (hk : Isometry k) (hn : f ≠ k)
    (he : ∀ x : C, f (algebraMap C D x) = k (algebraMap C D x))
    (hb : ‖Unitriangular.map f g / Unitriangular.map k g‖ ≤ Δ) :
    ∃ u ∈ boundedConjugates C g Δ, ∀ x, ‖u x - x‖ = ‖f x - k x‖ := by
  obtain ⟨M, a, b, r, hi, ha, hb', hr⟩ :=
    transport_pair C k f D.subtype hk isometry_subtype_coe (fun x => (he x).symm)
  let u : D →ₐ[C] Z := ⟨r.comp b, fun x =>
    (congrArg r (Subtype.ext ((hb' _).trans ((he x).trans (ha _).symm)))).trans (hr _)⟩
  have e (x) : ‖u x - x‖ = ‖f x - k x‖ := by
    change ‖r (b x) - D.subtype x‖ = _
    rw [← hr, ← dist_eq_norm_sub, hi.dist_eq, Subtype.dist_eq, hb', ha, dist_eq_norm_sub]
  refine ⟨u, ⟨fun hu => hn (RingHom.ext fun x => sub_eq_zero.mp (norm_eq_zero.mp ?_)), ?_⟩, e⟩
  · rw [← e, show u x = x from DFunLike.congr_fun hu x, sub_self, norm_zero]
  · exact (ratio_exchange a b r hi ha hb' hr).trans_le hb

/--
Over a close quotient, a gap for marked embeddings implies the same gap for *all*
embedding pairs.
-/
public theorem ReflectsCloseness.eq_of_ratio_le [Algebra.IsSeparable C D] [AllRadii C]
    {Y : Set Z} (hq : ReflectsCloseness h.out) (hY : Y ⊆ C)
    (hr : ∀ σ : D →+* Z, MarkedEmbedding Y σ →
      ‖Unitriangular.map σ g / Unitriangular.map D.subtype g‖ ≤ Δ → σ = D.subtype)
    {f k : D →+*₁ W} (he : ∀ x : C, f (algebraMap C D x) = k (algebraMap C D x))
    (hb : ‖Unitriangular.map f.toRingHom g / Unitriangular.map k.toRingHom g‖ ≤ Δ) : f = k := by
  by_contra hn
  have ne : (boundedConjugates C g Δ).Nonempty :=
    (boundedConjugates_nonempty k.isometry (fun e => hn (ContractiveHom.ext (fun x =>
      DFunLike.congr_fun e x))) he hb).imp
      (fun _ => And.left)
  -- Minimize distance pointwise.
  obtain ⟨σ, ⟨hs, hg⟩, hmin⟩ :=
    (boundedConjugates C g Δ).toFinite.exists_minimalFor (fun u (x : D) => ‖u x - (x : Z)‖) _ ne
  have hqσ := hq.of_fixed σ.commutes
  apply hs
  refine hr _ ⟨hqσ, fun x hx => σ.commutes ⟨x, hY hx⟩, ?_⟩ hg
  have hl : InLevel D C.subtype := InLevel.of_mem (fun x => h.out x.prop)
  refine hl.extend σ.commutes ?_
  -- A conjugate satisfies the same bounds.
  rintro u hu ⟨M, _, t, r, hi, ht, he⟩ hn
  have hb' : ‖Unitriangular.map u g / Unitriangular.map σ.toRingHom g‖ ≤ Δ := by
    refine Unitriangular.norm_div_le_trans ?_ ((Unitriangular.norm_div_symm ..).trans_le hg)
    rw [← show r.toRingHom.comp t = u from RingHom.ext he]
    exact (ratio_exchange (algebraMap D M) t _ hi (fun _ => rfl) ht r.commutes).trans_le hg
  have bound (x) : ‖u x - σ.toRingHom x‖ ≤ ‖σ.toRingHom x - (x : Z)‖ := by
    refine Ultrametric.trans ?_ (norm_sub_rev ..).le
    rw [← he, ← ht, ← dist_eq_norm_sub]
    change dist _ (algebraMap D Z x) ≤ _
    rw [← r.commutes, hi.dist_eq, dist_eq_norm_sub]
    exact le_rfl
  -- Transporting the pair gives equality by minimality.
  obtain ⟨v, hv, ev⟩ := boundedConjugates_nonempty hqσ.isometry hn
    (fun x : C => (hu x).trans (σ.commutes x).symm) hb'
  have rev := hmin hv (fun x => (ev x).trans_le (bound x))
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.mp hv.1
  have hx' : 0 < ‖v x - (x : Z)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  obtain ⟨c, hc⟩ := AllRadii.exists_norm_eq (R := C) _ (inv_pos.mpr hx')
  let y := algebraMap C D c * x
  have hy : ‖v y - (y : Z)‖ = 1 := by
    rw [map_mul, v.commutes]
    change ‖(c : Z) * v x - (c : Z) * (x : Z)‖ = 1
    rw [← mul_sub, norm_mul, show ‖(c : Z)‖ = _ from hc, inv_mul_cancel₀ hx'.ne']
  exact ⟨y, y, (ev y).symm.trans hy, (rev y).trans_eq hy⟩

end MarkedEmbedding

/-!
## Cartier frames over fixed fields

A quotient by the marked embeddings compatible with a given frame admits
a frame with no nonidentity compatible marked embedding. The proof lifts
compatible embeddings by transferring bounds through the trace. It uses
a distinguished coordinate whose conjugates are at pairwise distance one.
-/

namespace CartierFrame

open MarkedEmbedding OAI.Analysis.Nonarchimedean.NormedSpace

variable {p n : ℕ} {Z : Type u} [NormedField Z] [IsUltrametricDist Z]
  {s : DefectField p n Z} {ι : Type} {X : ι → Z} {C D : Subfield Z}
  (P : CartierFrame s X D)

/-- The original frame vectors in the ambient algebraically closed field. -/
private abbrev ambientVectors := (s.completedField D).subtype ∘ P.original

private theorem orthonormal_ambientVectors : OrthonormalFamily D
    ((Unitriangular.map D.subtype P.basisChange).actVec P.ambientVectors) := by
  change OrthonormalFamily D ((Unitriangular.map (s.completedField D).subtype (Unitriangular.map
    (s.inclusion D) P.basisChange)).actVec
    ((s.completedField D).subtype ∘ P.original))
  rw [Unitriangular.actVec_map, ← P.frame]
  exact P.orthonormal.map (IsScalarTower.toAlgHom D (s.completedField D) Z) (fun _ => rfl)

private theorem spans {x : Z} (hx : P.Covers x) :
    x ∈ Submodule.span (s.coordinateRing X) (Set.range P.ambientVectors) := by
  obtain ⟨c, hc, rfl⟩ := hx
  change (s.completedField D).subtype (∑ i, _) ∈ _
  rw [map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  exact Submodule.smul_mem _ (⟨_, hc i⟩ : s.coordinateRing X)
    (Submodule.subset_span (Set.mem_range_self i))

/-- Compatibility bounds the displacement on an element near one covered by
the Cartier frame. -/
public theorem norm_sub_le_one_of_compatible [Finite ι] (hD : s.CoordinateBasis X D)
    {x : Z} (hx : P.Covers x)
    {a : D} (ha : ‖x - a‖ ≤ 1) (σ : D →+* Z) (hσ : MarkedEmbedding (s.coordinateRing X) σ)
    (hr : ‖Unitriangular.map σ P.basisChange / Unitriangular.map D.subtype P.basisChange‖ ≤ 1) :
    ‖σ a - a‖ ≤ 1 := by
  refine Ultrametric.trans ?_ ha
  rw [norm_sub_rev]
  have hp := PreservesUnitBall.of_frame P.orthonormal_ambientVectors hσ.close.isometry hr
  exact hp.norm_sub_center_le_one
    hD.coordinateRing_le hσ.fixed
    (Set.pair_subset (P.spans P.one_cover) (P.spans hx)) ha

/-- Compatibility and marked embedding conditions *without* landing in an unramified level. -/
private structure CompatibleEmbedding (σ : D →+* Z) : Prop where
  close : IsClose σ
  fixed : ∀ x : D, (x : Z) ∈ s.coordinateRing X → σ x = x
  bound : ‖Unitriangular.map σ P.basisChange / Unitriangular.map D.subtype P.basisChange‖ ≤ 1

private theorem CompatibleEmbedding.post {M : Subfield Z} [Fact (D ≤ M)] (σ : D →+* M)
    (h : P.CompatibleEmbedding (M.subtype.comp σ)) (f : M →+* Z) (hi : Isometry f)
    (hf : ∀ x, f (algebraMap D M x) = (x : Z)) : P.CompatibleEmbedding (f.comp σ) := by
  have hn (x : D) : ‖(f.comp σ) x - x‖ = ‖(M.subtype.comp σ) x - x‖ := by
    conv_lhs =>
      rw [RingHom.comp_apply, ← hf, ← map_sub, hi.norm_map_of_map_zero (map_zero f)]
    rfl
  constructor
  · obtain ⟨c, hc, e⟩ := h.close
    exact ⟨c, hc, fun x => (hn x).trans_le (e x)⟩
  · intro x hx
    rw [← sub_eq_zero, ← norm_eq_zero, hn, h.fixed x hx, sub_self, norm_zero]
  have bound := h.bound
  rw [show D.subtype = M.subtype.comp (algebraMap D M) from rfl,
    Unitriangular.map_comp, Unitriangular.map_comp, ← map_div] at bound
  rw [← show f.comp (algebraMap D M) = D.subtype from RingHom.ext hf,
    Unitriangular.map_comp, Unitriangular.map_comp, ← map_div]
  let m := Unitriangular.map σ P.basisChange / Unitriangular.map (algebraMap D M) P.basisChange
  have eq (g : M →+* Z) (hg : Isometry g) : ‖Unitriangular.map g m‖ = ‖m‖ :=
    Unitriangular.norm_map (ContractiveHom.ofIsometry g hg) hg m
  exact ((eq f hi).trans (eq _ isometry_subtype_coe).symm).trans_le bound

/-- To prove compatibility for a lift landing at unramified level, it
suffices to prove the ball test for all lifts compatible over the base. This uses
conjugates by the Galois group of that level. -/
private theorem bound_of_transfer [CompleteSpace D] [h : Fact (C ≤ D)]
    (Q : CartierFrame s X C)
    (htrans : ∀ τ : D →+* Z, Q.CompatibleEmbedding (τ.comp (algebraMap C D)) →
      PreservesUnitBall τ P.ambientVectors)
    (τ : D →+* Z) (hg : Q.CompatibleEmbedding (τ.comp (algebraMap C D)))
    (hl : InLevel D τ) :
    ‖Unitriangular.map τ P.basisChange / Unitriangular.map D.subtype P.basisChange‖ ≤ 1 := by
  obtain ⟨M, hm, hM, hin⟩ := hl
  have := hM.finite
  have := hM.galois
  have : Fact (C ≤ M) := ⟨h.out.trans hm.out⟩
  let t := τ.codRestrict M hin
  refine PreservesUnitBall.frame_of_conjugates P.orthonormal_ambientVectors hM.isometry
    hM.exists_sum_one t ?_
  intro γ
  refine htrans _ (CompatibleEmbedding.post Q (t.comp (algebraMap C D)) hg
    (M.subtype.comp γ.toAlgHom.toRingHom)
    (isometry_subtype_coe.comp (hM.isometry γ)) ?_)
  intro x
  exact congrArg Subtype.val (γ.commutes (algebraMap C D x))

private theorem pair_gap [IsAlgClosed Z] [CompleteSpace D]
    [Fact (C ≤ D)] [FiniteDimensional C D]
    (a : D)
    (hgap : ∀ τ : D →+* Z, (∀ x : C, τ (algebraMap C D x) = x) →
      τ ≠ D.subtype → ‖τ a - a‖ = 1)
    (e f : D →+* Z) (hi : Isometry f)
    (heq : e.comp (algebraMap C D) = f.comp (algebraMap C D))
    (hne : e ≠ f) : ‖e a - f a‖ = 1 := by
  have h := DFunLike.congr_fun heq.symm
  obtain ⟨M, f', e', r, hr, hf, he, heq⟩ :=
    transport_pair C f e D.subtype hi isometry_subtype_coe h
  rw [← he, ← hf, ← dist_eq_norm_sub, ← Subtype.dist_eq, ← hr.dist_eq, heq,
    dist_eq_norm_sub]
  refine hgap (r.comp e') ?_ ?_
  · intro x
    have he' : e' (algebraMap C D x) = f' (algebraMap C D x) :=
      Subtype.ext (by rw [he, hf]; exact (h x).symm)
    rw [RingHom.comp_apply, he', heq]
    rfl
  · intro he'
    refine hne (RingHom.ext fun x => ?_)
    rw [← he, ← hf]
    exact congrArg Subtype.val (r.injective ((DFunLike.congr_fun he' x).trans (heq x).symm))

private theorem lift {C D Z : Type*} [Field C] [Field D] [Field Z]
    [Algebra C D] [FiniteDimensional C D] [IsAlgClosed Z] (σ : C →+* Z) :
    ∃ τ : D →+* Z, τ.comp (algebraMap C D) = σ := by
  let := σ.toAlgebra
  let φ : D →ₐ[C] Z := IsAlgClosed.lift
  exact ⟨φ.toRingHom, RingHom.ext φ.commutes⟩

/-- If embeddings over `C` are precisely the compatible marked embeddings for `P`, and all
nonidentity such marked embeddings displace `a` by norm one, the smaller field `C` admits
a Cartier frame with no nonidentity compatible marked embedding. -/
public theorem exists_with_trivial_compatible_embeddings
    [Fact p.Prime] [CharP Z p] [IsAlgClosed Z] [CompleteSpace Z]
    [Finite ι] [h : Fact (C ≤ D)] [FiniteDimensional C D]
    [Algebra.IsSeparable C D] [CompleteSpace D]
    (hC : s.CompleteCoordinateBasis X C) (hq : ReflectsCloseness h.out)
    (hquot : ∀ τ : D →+* Z, (∀ x : C, τ (algebraMap C D x) = x) ↔
      MarkedEmbedding (s.coordinateRing X) τ ∧
        ‖Unitriangular.map τ P.basisChange / Unitriangular.map D.subtype P.basisChange‖ ≤ 1)
    {x : Z} (hx : x ∈ s.allCoordinateRing) {a : D} (ha : ‖x - a‖ ≤ 1)
    (hgap : ∀ τ : D →+* Z, MarkedEmbedding (s.coordinateRing X) τ → ‖Unitriangular.map τ
      P.basisChange / Unitriangular.map D.subtype P.basisChange‖ ≤ 1 →
      τ ≠ D.subtype → ‖τ a - a‖ = 1) :
    ∃ Q : CartierFrame s X C, ∀ σ : C →+* Z, MarkedEmbedding (s.coordinateRing X) σ →
      ‖Unitriangular.map σ Q.basisChange / Unitriangular.map C.subtype Q.basisChange‖ ≤ 1 →
        σ = C.subtype := by
  obtain ⟨Q, hQ⟩ := CartierFrame.exists_cover_of_finite hC (PreservesUnitBall.momentSet P.ambientVectors x
      (Module.finrank C D))
    (PreservesUnitBall.momentSet_finite ..) (PreservesUnitBall.momentSet_subset P.original_mem hx)
  have sep {σ : C →+* Z} (hσ : Q.CompatibleEmbedding σ)
      (e f : D →+* Z) (he : e.comp (algebraMap C D) = σ)
      (hf : f.comp (algebraMap C D) = σ) (hne : e ≠ f) : ‖e a - f a‖ = 1 := by
    refine pair_gap a ?_ e f (hq f (hf.symm ▸ hσ.close)).isometry (he.trans hf.symm) hne
    intro τ hτ
    obtain ⟨hd, hb⟩ := (hquot τ).mp hτ
    exact hgap τ hd hb
  -- Trace transfer.
  have transfer (τ : D →+* Z) (hg : Q.CompatibleEmbedding (τ.comp (algebraMap C D))) :
      ‖x - τ a‖ ≤ 1 ∧ PreservesUnitBall τ P.ambientVectors := by
    refine (PreservesUnitBall.of_frame Q.orthonormal_ambientVectors hg.close.isometry
      hg.bound).lift ?_ (sep hg)
      hC.coordinateRing_le hg.fixed (fun _ hx => Q.spans (hQ _ hx)) τ rfl
    intro e he
    obtain ⟨hd, hb⟩ := (hquot e).mp (DFunLike.congr_fun he)
    refine ⟨?_, PreservesUnitBall.of_frame P.orthonormal_ambientVectors hd.close.isometry hb⟩
    by_cases hn : e = D.subtype
    · exact hn.symm ▸ ha
    exact Ultrametric.trans ha ((norm_sub_rev ..).trans (hgap e hd hb hn)).le
  -- Lift a compatible marked embedding from downstairs. It fixes C, so we are done.
  refine ⟨Q, ?_⟩
  intro σ hd hb
  obtain ⟨τ, rfl⟩ := lift (D := D) σ
  have hg : Q.CompatibleEmbedding (τ.comp (algebraMap C D)) := ⟨hd.close, hd.fixed, hb⟩
  have hl : InLevel D τ := by
    refine (hd.level.mono h.out).extend (fun _ => rfl) ?_
    intro u hu _ hne
    exact ⟨a, a, sep hg u τ (RingHom.ext hu) rfl hne,
      Ultrametric.trans ((norm_sub_rev ..).trans_le (transfer τ hg).1) ha⟩
  refine RingHom.ext ((hquot τ).mpr ⟨⟨hq τ hd.close, ?_, hl⟩,
    P.bound_of_transfer Q (fun u hu => (transfer u hu).2) τ hg hl⟩)
  intro z hz
  exact hd.fixed ⟨_, hC.coordinateRing_le hz⟩ hz

end CartierFrame

/-! ## Excluding an infinite chain of fixed fields -/

namespace MarkedEmbedding

open Reduction Filter

variable {p n : ℕ} [Fact p.Prime] {Z : Type u}
  [NormedField Z] [IsUltrametricDist Z] [CharP Z p] [CompleteSpace Z] [IsAlgClosed Z]
  {s : DefectField p n Z} {ι : Type} [Finite ι] {X : ι → Z} {D : Subfield Z}

/-- Quotient by all compatible marked embeddings at once, producing a smaller Cartier frame
with no nontrivial compatible marked embedding. -/
private theorem exists_frame_with_trivial_compatible_embeddings
    (h : s.AdmissibleBasis X D) (a : D) (u : Z) (hu : u ∈ s.allCoordinateRing) (hn : ‖u - a‖ ≤ 1)
    (hs : ∀ σ : D →+* Z, MarkedEmbedding (s.coordinateRing X) σ → σ ≠ D.subtype →
      1 ≤ ‖σ a - (a : Z)‖) :
    ∃ (C : Subfield Z) (Q : CartierFrame s X C), s.AdmissibleBasis X C ∧
      ∀ σ : C →+* Z, MarkedEmbedding (s.coordinateRing X) σ →
        ‖Unitriangular.map σ Q.basisChange / Unitriangular.map C.subtype Q.basisChange‖ ≤ 1 →
          σ = C.subtype := by
  obtain ⟨P, hP⟩ :=
    CartierFrame.exists_cover_of_finite h.toCompleteCoordinateBasis {u} (Set.finite_singleton _)
      (Set.singleton_subset_iff.mpr hu)
  have := h.sphericallyComplete
  let S := {σ : D →+* Z | MarkedEmbedding (s.coordinateRing X) σ ∧
    ‖Unitriangular.map σ P.basisChange / Unitriangular.map D.subtype P.basisChange‖ ≤ 1}
  have gap (σ) (hσ : σ ∈ S) (hne : σ ≠ D.subtype) : ‖σ a - (a : Z)‖ = 1 :=
    le_antisymm (P.norm_sub_le_one_of_compatible h.toCoordinateBasis (hP u rfl) hn σ hσ.1 hσ.2)
      (hs σ hσ.1 hne)
  have finite : S.Finite := by
    by_contra hi
    let N := Decimation.degreeBound p P.action (ResidueRing D) P.action.degree
    obtain ⟨T, sub, card⟩ := Set.Infinite.exists_subset_card_eq hi (N + 1)
    obtain ⟨M, _, H, lev, _, gal, markedEmbedding, bd, inclusion⟩ :=
      h.exists_realizing_group P.basisChange T.finite_toSet (fun _ e => sub e)
    have bd' : Nat.card H ≤ N :=
      card_le_degreeBound h.toCompleteCoordinateBasis P M lev H gal markedEmbedding (fun f hf =>
        (norm_restrict_ratio f P.basisChange).symm.trans_le (bd f hf)) a
        (fun f hf ne => gap _ ⟨automorphisms.restrict (markedEmbedding hf) lev, bd f hf⟩
          (fun e => ne (automorphisms.eq_one (markedEmbedding hf) lev e)))
    have : T.card ≤ Nat.card H := by
      rw [show Nat.card H = _ from Nat.card_coe_set_eq (H : Set (M ≃+* M))]
      simpa using (Set.ncard_le_ncard inclusion).trans Set.ncard_image_le
    omega
  obtain ⟨M, _, H, lev, _, gal, markedEmbedding, bd, inclusion⟩ :=
    h.exists_realizing_group P.basisChange finite (fun _ e => e)
  obtain ⟨C, _, _, _, q, hC, emb⟩ := h.exists_fixed_field lev gal markedEmbedding
  have hquot (σ : D →+* Z) : (∀ x : C, σ (algebraMap C D x) = (x : Z)) ↔ σ ∈ S := by
    rw [emb]
    refine ⟨?_, fun e => inclusion e⟩
    rintro ⟨f, hf, rfl⟩
    exact ⟨automorphisms.restrict (markedEmbedding hf) lev, bd f hf⟩
  obtain ⟨Q, hQ⟩ :=
    P.exists_with_trivial_compatible_embeddings hC.toCompleteCoordinateBasis q hquot hu hn
      (fun τ d b => gap τ ⟨d, b⟩)
  exact ⟨C, Q, hC, hQ⟩

omit [CompleteSpace Z] [IsAlgClosed Z] in
/-- No compatibility implies a gap for all marked embeddings, by isolation. -/
private theorem exists_uniform_gap (h : s.AdmissibleBasis X D) (P : CartierFrame s X D)
    (hg : P.action.WoundReduction P.data)
    (hno : ∀ σ : D →+* Z, MarkedEmbedding (s.coordinateRing X) σ →
      ‖Unitriangular.map σ P.basisChange / Unitriangular.map D.subtype P.basisChange‖ ≤ 1 →
        σ = D.subtype) :
    ∃ Δ : ℝ, 1 < Δ ∧ ∀ σ : D →+* Z, MarkedEmbedding (s.coordinateRing X) σ →
      ‖Unitriangular.map σ P.basisChange / Unitriangular.map D.subtype P.basisChange‖ ≤ Δ →
        σ = D.subtype := by
  have := h.sphericallyComplete
  have := h.infinite
  obtain ⟨z, hz⟩ := h.exists_orthonormalPBasis
  obtain ⟨Δ, hΔ, iso⟩ := hg.exists_norm_gap hz
  refine ⟨Δ, hΔ, fun σ markedEmbedding bd => hno σ markedEmbedding ?_⟩
  obtain ⟨M, _, lev, hM⟩ := markedEmbedding.level
  let t := σ.codRestrict M hM
  have e : t ∘ P.originalData = algebraMap D M ∘ P.originalData :=
    funext fun i => Subtype.ext (markedEmbedding.fixed _ (P.originalData_mem i))
  have r : ‖Unitriangular.map σ P.basisChange / Unitriangular.map D.subtype P.basisChange‖ =
      ‖Unitriangular.map t P.basisChange / Unitriangular.map (algebraMap D M) P.basisChange‖ :=
    norm_map_ratio M.subtype isometry_subtype_coe (Unitriangular.map t P.basisChange)
      (Unitriangular.map (algebraMap D M) P.basisChange)
  rw [r] at bd ⊢
  apply iso (ContractiveHom.algebraMap D M) (lev.pMonomialBound hz.bound) _ bd
  change ‖P.action.act _ (algebraMap D M ∘ P.action.act P.basisChange P.originalData)‖ ≤ 1
  rw [P.action.map_act, P.action.div_act_act, ← e, ← P.action.map_act]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    (fun i => (markedEmbedding.close.norm _).trans_le
      ((norm_le_pi_norm P.data i).trans P.norm_data))

/-- Use the gap to rule out an infinite chain. -/
private theorem trivial_embeddings
    (h : s.AdmissibleBasis X D) (P : CartierFrame s X D)
    (hno : ∀ σ : D →+* Z, MarkedEmbedding (s.coordinateRing X) σ →
      ‖Unitriangular.map σ P.basisChange / Unitriangular.map D.subtype P.basisChange‖ ≤ 1 →
        σ = D.subtype) :
    ∃ C, s.AdmissibleBasis X C ∧ IsRigid (s.coordinateRing X) C := by
  have := h.sphericallyComplete
  have := h.radii
  have := h.infinite
  obtain ⟨z, hz⟩ := h.exists_orthonormalPBasis
  have good := P.woundReduction h.toCompleteCoordinateBasis
  obtain ⟨Δ, hΔ, rig⟩ := exists_uniform_gap h P good hno
  by_contra! hn
  obtain ⟨C, strict, cand, quot⟩ := h.exists_descending_chain hn
  choose le fin sep close using quot
  have cs (i) := (cand i).sphericallyComplete
  have cr (i) := (cand i).radii
  let H := ⨅ i, C i
  have le' (i) : Fact (H ≤ C i) := ⟨iInf_le C i⟩
  have base : s.CoordinateBasis X H := .iInf (fun i => (cand i).toCoordinateBasis) strict.antitone
  have allow (i) := (cand i).diagonalStable
  have : SphericallyComplete H := (Saturation.DiagonalStable.iInf allow).sphericallyComplete
  obtain ⟨b, hb⟩ := base.exists_orthonormalPBasis
  refine not_strictAnti_of_frame_gap C hz hb.pBasis.spanning ?_
    (fun i => base.coordinateRing_le (P.originalData_mem i)) good hΔ
    (fun i _ _ _ _ _ e bd => (close i).eq_of_ratio_le (cand i).coordinateRing_le rig e bd.le) strict
  intro a ha
  filter_upwards [Saturation.DiagonalStable.iInf_pMonomialBound allow strict.antitone hb ha]
    with i hi
  have nz j := (map_ne_zero (algebraMap H (C i))).mpr (hb.pBasis.ne_zero j)
  refine ⟨(hi.independent nz).isPBasis ?_, hi⟩
  rw [(cand i).pBasis.pRank_eq, Nat.card_fin]

/-- Suppose a center approximated by a coordinate polynomial separates the
nonidentity marked embeddings from the inclusion. Then the same coordinates
give an admissible basis over a field with no nonidentity marked embeddings. -/
public theorem exists_rigid_basis (h : s.AdmissibleBasis X D) (a : D)
    (u : Z) (hu : u ∈ s.allCoordinateRing) (hn : ‖u - a‖ ≤ 1)
    (hs : ∀ σ : D →+* Z, MarkedEmbedding (s.coordinateRing X) σ → σ ≠ D.subtype →
      1 ≤ ‖σ a - (a : Z)‖) :
    ∃ C, s.AdmissibleBasis X C ∧ IsRigid (s.coordinateRing X) C := by
  obtain ⟨_, P, h', hno⟩ := exists_frame_with_trivial_compatible_embeddings h a u hu hn hs
  exact trivial_embeddings h' P hno

end MarkedEmbedding

end OAI.AlgebraicGeometry.Resolution.Arcs
