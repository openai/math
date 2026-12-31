module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Carillon.ScalarEnamel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads

/-!
# Mirror chiralities in the zoom field

By transfer, the reflection exchanges the two chiralities
and preserves the system. Combine with the scalarized wire
to solve the half-cylinder chiral equations up to a delay difference.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Ultra ZoomCalc Set Matrix WCart
open scoped ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

namespace TT

open Echo.Carillon

/-! ## A local transfer calculation -/

section
variable {R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]

private lemma op_cm [FiniteDimensional ℝ R] {A : ESU → R →L[ℝ] R}
    (hf : ∀ v, Cm ESU ∞ (fun x => A x v)) : Cm ESU ∞ A := by
  let b := Module.finBasis ℝ R
  let get : (R →L[ℝ] R) →ₗ[ℝ] Fin (Module.finrank ℝ R) → R :=
    { toFun := fun L i => L (b i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective get := by
    intro f g h
    have e : f.toLinearMap = g.toLinearMap := b.ext (fun i => congrFun h i)
    exact ContinuousLinearMap.ext (fun v => LinearMap.congr_fun e v)
  obtain ⟨put,h⟩ := get.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  have e : put.toContinuousLinearMap ∘ (get ∘ A) = A := funext fun x =>
    LinearMap.congr_fun h (A x)
  have hc : Cm ESU ∞ (get ∘ A) := cm_pi.mpr fun i => hf _
  rw [← e]
  exact hc.postcomp put.toContinuousLinearMap.contDiff

private def transform (P : ESU → ESU) (A : S3 → R →L[ℝ] R)
    (g : ESU → R) (x : ESU) :=
  A x.2 (g (P x))

private lemma tame_transform [Zoom]
    {P : ESU → ESU} {A : S3 → R →L[ℝ] R}
    (hp : Cd ESU ESU ∞ P)
    (hs : ∀ s x, P (ESU.shift s x) = ESU.shift s (P x))
    (ha : Cm ESU ∞ (fun x => A x.2))
    {p : KESU → KESU} (hm : ModelsOn p P univ)
    {g : Hy (ESU → R)} {u w}
    (hw : MapsTo p u w)
    (ht : TameE g w) :
    TameE (transform P A g) u := by
  intro x hx y hy k
  obtain ⟨hc,hb⟩ := ht (hw hx) (hm trivial hy) k
  have h1 : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hp := hp.of_le h1
  have ha := ha.of_le h1
  have he := hc.mono fun h => h.comp y (hp y)
  refine ⟨he.mono (fun h => (ha y).clm_apply h), ?_⟩
  obtain ⟨C,_,hC⟩ := ESU.isCylFrame.frNorm_bound_stationary isCompact_univ
    (fun x _ => ha (0,x)) (fun _ _ => rfl)
  obtain ⟨D,_,hD⟩ := ESU.isCylFrame.exists_frNorm_comp ESU.isCylFrame R isCompact_univ
    (fun x _ => hp (0,x)) hs
  have hf₁ : Moderate (eNorm k (fun x => A x.2) y) := (Moderate.const C).of_bound
    (.of_le (.of_forall frNorm_nonneg) (.of_forall (hC y trivial)))
  have hf₂ : Moderate (eNorm k (fun x => g (P x)) y) := ((Moderate.const D).mul hb).of_bound
    (.of_le (.of_forall frNorm_nonneg) (hc.mono fun h => hD y trivial g h))
  exact (((Moderate.const (2^k)).mul hf₁).mul hf₂).of_bound
    (.of_le (.of_forall frNorm_nonneg) (he.mono fun h =>
      ESU.isDFrame.frNorm_clm_apply (ha y) h))

private lemma transform_jet [Zoom] [KBridgeTheory] {M : Type} [AddCommGroup M] [Module K M]
    [Prices M] [Arcs M] [Cart M] [Reps M R] [RepsCart M R]
    {P : ESU → ESU} (A : S3 → R →L[ℝ] R)
    (hp : Cd ESU ESU ∞ P)
    (hs : ∀ s x, P (ESU.shift s x) = ESU.shift s (P x))
    (ha : ∀ v, Cm ESU ∞ (fun x => A x.2 v))
    {p : KESU → KESU} (tp : TightZ p) (hm : ModelsOn p P univ)
    {a : KS3 → M → M}
    (hr : ∀ q (y : Hy S3), Reads q y → ∀ v (u : Hy R), Reads v u → Reads (a q v) (A y u))
    {f : KESU → M} {x} (hf : SmoothZ f {p x}) {y : Hy ESU} (hy : Reads x y) :
    ∃ g : Hy (ESU → R), (∀ [UIdx], Cm ESU ∞ g) ∧
      Reads (f (p x)) (g (P y)) ∧
      Reads (kJet f (p x)) (jet g (P y)) ∧
      Reads (kJet (fun z => a z.2 (f (p z))) x) (jet (transform P A g) y) := by
  have : FiniteDimensional ℝ R := RepsCart.finiteDimensional (A := M)
  obtain ⟨r,r0,hf⟩ := hf.exists_regularZ_ge 0
  obtain ⟨g,hf,ht,hc⟩ := eBridge.exists_model hf
  have hpx : kBall r (p x) ⊆ kThick r {p x} := kBall_subset_kThick rfl
  have hw : MapsTo p (kBall r x) (kThick r {p x}) :=
    fun _ h => hpx (tp.mapsTo r0 x trivial h)
  have htm := tame_transform hp hs (op_cm ha) hm hw ht
  have hmm : ModelsOn (fun z => a z.2 (f (p z))) (transform P A g) (kBall r x) :=
    fun _ h _ hz => hr _ _ hz.snd _ _ (hf (hw h) (hm trivial hz))
  exact ⟨g,hc,hf (hpx mem_kBall) (hm trivial hy),
    fun μ => ht.reads hf hpx (hm trivial hy) [μ],
    fun μ => htm.reads hmm subset_rfl hy [μ]⟩

end

variable [Zoom]

lemma reads_flipO {p} {q : Hy S3} (h : Reads p q) :
    Reads (kFlipO p) (flipO q) := by
  exact fun i j => (h.ks3_inv.rotate_entry i j).neg.ofK

section
variable {O C : M3 KC} {O' C' : Hy (M3 ℂ)}

lemma read_t (h : Reads O O') : Reads Oᵀ O'ᵀ :=
  fun i j => h j i

lemma read_C (h : Reads O O') (g : Reads C C') :
    Reads (pullC O C) (pullC O' C') :=
  ((read_t h).mul g).mul h

lemma read_O (h : Reads O O') (i) :
    Reads (pullO O i) (pullO O' i) := by
  have hx : Reads (xGen i : M3 KC) (xGen i) := by
    intro i j
    simp only [xGen, of_apply]
    split_ifs
    · exact .one
    · exact Reads.one.neg
    · exact .zero
  exact (h.det.sub .one).smul (h.mul hx)

lemma read_B (h : Reads O O') {b} {b' : Hy (RHS ℂ)} (g : Reads b b') :
    Reads (pullB O b) (pullB O' b') :=
  (read_C h g.fst).pair ((read_t h).mulVec g.snd)

lemma read_dC (h : Reads O O') (g : Reads C C') {d} {d' : Hy (Fin 4 → M3 ℂ)}
    (l : Reads d d') :
    Reads (pullDC O C d) (pullDC O' C' d') := by
  intro μ
  cases μ using Fin.cases with
  | zero => exact read_C h (l.apply 0)
  | succ i =>
    have hs : Reads (∑ j, O j i • d j.succ) (∑ j, O' j i • d' j.succ) :=
      .sum fun j _ => (h.entry j i).smul (l.apply _)
    simp only [pullDC, Fin.cases_succ]
    exact ((((read_t (read_O h i)).mul g).mul h).add (read_C h hs)).add
      (((read_t h).mul g).mul (read_O h i))

lemma read_dV (h : Reads O O') {v} {v' : Hy (V3 ℂ)}
    (g : Reads v v') {d} {d' : Hy (Fin 4 → V3 ℂ)} (l : Reads d d') :
    Reads (pullDV O v d) (pullDV O' v' d') := by
  intro μ
  cases μ using Fin.cases with
  | zero => exact (read_t h).mulVec (l.apply 0)
  | succ i =>
    have hs : Reads (∑ j, O j i • d j.succ) (∑ j, O' j i • d' j.succ) :=
      .sum fun j _ => (h.entry j i).smul (l.apply _)
    simp only [pullDV, Fin.cases_succ]
    exact ((read_t (read_O h i)).mulVec g).add ((read_t h).mulVec hs)

lemma read_dB (h : Reads O O') {b} {b' : Hy (RHS ℂ)}
    (g : Reads b b') {d} {d' : Hy (Fin 4 → RHS ℂ)} (l : Reads d d') :
    Reads (pullDB O b d) (pullDB O' b' d') := by
  have hv : Reads (fun i => (d i).2) (fun i => (d' i).2) := fun i => (l.apply i).snd
  have hc : Reads (fun i => (d i).1) (fun i => (d' i).1) := fun i => (l.apply i).fst
  exact fun i => ((read_dC h g.fst hc).apply i).pair ((read_dV h g.snd hv).apply i)

end

section
variable [KmanTheory] [KBridgeTheory]

lemma kJet_opp {M R : Type} [AddCommGroup M] [Module K M] [Prices M] [Arcs M] [Cart M]
    [NormedAddCommGroup R] [NormedSpace ℝ R] [Reps M R] [RepsCart M R]
    {f : KESU → M} {x} (hf : SmoothZ f {KESU.opposite x}) :
    kJet (f ∘ KESU.opposite) x = kJet f (KESU.opposite x) := by
  obtain ⟨g,_,_,hg,h⟩ := transform_jet (fun _ => .id ℝ R) ESU.cd_opposite
    (fun _ _ => rfl) (fun _ => cm_const)
    tightZ_kesu_opposite (fun _ _ _ h => h.kesu_opposite)
    (a := fun _ => id) (fun _ _ _ _ _ h => h) hf (.rep x)
  exact h.eq hg (.of_forall (jet_opposite g (rep x)))

lemma kJet_flip {f x} (hf : SmoothZ f {KESU.mirror x}) :
    kJet (kFlip f) x = pullDC (kFlipO x.2) (f (KESU.mirror x)) (kJet f (KESU.mirror x)) := by
  have hx := Reads.rep x
  obtain ⟨g,hc,hv,hg,h⟩ := transform_jet
    (fun q => Echo.Carillon.restrict (pullCL (flipO q))) ESU.cd_mirror
    (fun _ _ => rfl)
    (fun v x => (hasJet (f := fun _ => v) cmAt_const).flip.smooth)
    tightZ_kesu_mirror (fun _ _ _ h => h.kesu_mirror)
    (a := fun p => pullC (kFlipO p))
    (fun _ _ h _ _ => read_C (reads_flipO h)) hf hx
  exact h.eq (read_dC (reads_flipO hx.snd) hv hg)
    (.of_forall fun [_] => (hasJet (hc (ESU.mirror (rep x)))).flip.eq)

lemma kJet_flipB {f x} (hf : SmoothZ f {KESU.mirror x}) :
    kJet (kFlipB f) x = pullDB (kFlipO x.2) (f (KESU.mirror x)) (kJet f (KESU.mirror x)) := by
  have hx := Reads.rep x
  obtain ⟨g,hc,hv,hg,h⟩ := transform_jet
    (fun q => Echo.Carillon.restrict (pullBL (flipO q))) ESU.cd_mirror
    (fun _ _ => rfl)
    (fun v x => (hasJet (f := fun _ => v) cmAt_const).flipB.smooth)
    tightZ_kesu_mirror (fun _ _ _ h => h.kesu_mirror)
    (a := fun p => pullB (kFlipO p))
    (fun _ _ h _ _ => read_B (reads_flipO h)) hf hx
  exact h.eq (read_dB (reads_flipO hx.snd) hv hg)
    (.of_forall fun [_] => (hasJet (hc (ESU.mirror (rep x)))).flipB.eq)

end

lemma kFlip_eq (f x) : kFlip f x = pullC (kFlipO x.2) (f (KESU.mirror x)) := rfl

section

variable [KmanTheory] {r : ℝ} {s : Set KESU}

lemma regular_kFlipO (hr : 0 ≤ r) :
    RegularZ r (fun x : KESU => kFlipO x.2) s := by
  have h := (tightZ_ks3_rotate.comp tightZ_ks3_inv (mapsTo_univ ..)).regularZ hr
  exact (RegularZ.matrix (g := kFlipO) (fun i j => ((h.entry i j).neg).ofK)).pre_snd
    (mapsTo_univ ..)

lemma regular_kFlip (hr : 0 ≤ r) {f} (hf : RegularZ r f s) :
    RegularZ r (kFlip f) (KESU.mirror ⁻¹' s) := by
  have h := regular_kFlipO (s := KESU.mirror ⁻¹' s) hr
  have ht : RegularZ r (fun x : KESU => (kFlipO x.2)ᵀ) (KESU.mirror ⁻¹' s) :=
    .matrix fun i j => h.entry j i
  exact (ht.mul (hf.pre (tightZ_kesu_mirror.mono (subset_univ _)) hr
    (mapsTo_preimage ..))).mul h

lemma smooth_kFlip {f} (hf : SmoothZ f s) :
    SmoothZ (kFlip f) (KESU.mirror ⁻¹' s) :=
  let ⟨_,hr,hf⟩ := hf.exists_regularZ_ge 0
  (regular_kFlip hr hf).smoothZ

end

lemma kMirror_invol (x) : KESU.mirror (KESU.mirror x) = x :=
  let h := Reads.rep x
  h.kesu_mirror.kesu_mirror.eq h (.of_forall (ESU.mirror_mirror _))

lemma kOpp_invol (x) : KESU.opposite (KESU.opposite x) = x :=
  let h := Reads.rep x
  h.kesu_opposite.kesu_opposite.eq h (.of_forall (ESU.opposite_opposite _))

lemma kZ_mirror (x) : KESU.z (KESU.mirror x) = -KESU.z x :=
  let h := Reads.rep x
  h.kesu_mirror.snd.ks3_z.eq h.snd.ks3_z.neg (.of_forall (ESU.z_mirror _))

lemma kMirror_wall {x} (h : KESU.z x = 0) : KESU.mirror x = x := by
  obtain ⟨_,hx,he⟩ := wall_rep h
  exact hx.kesu_mirror.eq hx (he.mono (fun h => ESU.mirror_eq_self_iff.mpr h))

lemma kO_cancel (x) :
    kFlipO (KESU.mirror x).2 * kFlipO x.2 = 1 :=
  let h := Reads.rep x
  ((reads_flipO h.kesu_mirror.snd).mul (reads_flipO h.snd)).eq .one
    (.of_forall (reflect_cancel _))

lemma kO_orth (q) : (kFlipO q)ᵀ * kFlipO q = 1 :=
  let h := reads_flipO (.rep q)
  ((read_t h).mul h).eq .one (.of_forall (flipO_orth _))

lemma kO_det (q) : (kFlipO q).det = -1 :=
  (reads_flipO (.rep q)).det.eq Reads.one.neg (.of_forall (flipO_det _))

lemma kFlip_flip (f) : kFlip (kFlip f) = f := by
  funext x
  rw [kFlip_eq,kFlip_eq,kMirror_invol,pullC_cancel (kO_cancel x)]

lemma kO_equator (u) :
    kFlipO (KS3.equator u) = refM (KC.ofK ∘ u.val) := by
  have hu := Reads.rep u
  have hm : Reads (vecMulVec (KC.ofK ∘ u.val) (KC.ofK ∘ u.val))
      (vecMulVec (Complex.ofReal ∘ (rep u).val) (Complex.ofReal ∘ (rep u).val)) :=
    fun i j => (hu.ksph_val.apply i).ofK.mul (hu.ksph_val.apply j).ofK
  exact (reads_flipO hu.equator).eq (Reads.one.sub ((Reads.ofNat 2).smul hm))
    (.of_forall (flipO_equator _))

variable [KmanTheory] [KBridgeTheory] [DiracTheory]

lemma kD_flip {f x} (hf : SmoothZ f {KESU.mirror x})
    (hs : Stf (f (KESU.mirror x))) (χ) :
    kD χ (kFlip f) x = kFlipB (kD (-χ) f) x := by
  rw [kD,kJet_flip hf,kFlip_eq,dirac_pull (kO_orth _) hs,kO_det,mul_neg_one]
  rfl

lemma kQ_flip {b x} (hb : SmoothZ b {KESU.mirror x})
    (hs : Stf (b (KESU.mirror x)).1) (χ) :
    kQ χ (kFlipB b) x = (kFlipO x.2)ᵀ *ᵥ kQ (-χ) b (KESU.mirror x) := by
  rw [kQ,kJet_flipB hb,kFlipB,compat_pull (kO_orth _) hs,kO_det,mul_neg_one]
  rfl

end TT

namespace Echo.Carillon

open ChimeK TT

variable [Zoom]

lemma normal_embed (p) : normal (kEmbed p) = KC.ofK ∘ p.2.val :=
  congrArg (KC.ofK ∘ ·) (imQ_packQ ..)

lemma kRef_wall {x} (h : KESU.z x = 0) : kFlipO x.2 = refM (normal x) := by
  obtain ⟨p,rfl⟩ := kEmbed_surj h
  rw [normal_embed]
  exact kO_equator p.2

lemma kDiff_flip (b : Input) (x) :
    pullB (kFlipO x.2) (difference (reflect b) (KESU.opposite (KESU.mirror x))) =
      difference b x := by
  have e r : KESU.opposite (KESU.shift r (KESU.opposite (KESU.mirror x))) =
      KESU.shift r (KESU.mirror x) :=
    congrArg (KESU.shift r) (kOpp_invol (KESU.mirror x))
  have e' r : KESU.mirror (KESU.shift r (KESU.mirror x)) = KESU.shift r x :=
    congrArg (KESU.shift r) (kMirror_invol x)
  simp only [difference, ChimeK.reflect, Function.comp_apply, kFlipB, e, kOpp_invol,
    e', kMirror_invol]
  let L := pullBL (kFlipO x.2)
  have eL b : L (pullB (kFlipO (KESU.mirror x).2) b) = b :=
    pullB_cancel (kO_cancel x) b
  change L ((2*K.pi)⁻¹ • (pullB _ _ - pullB (kFlipO (KESU.mirror x).2) _)) = _
  rw [LinearMap.map_smul_of_tower, map_sub, eL, eL]

variable [KmanTheory] [KBridgeTheory] [DiracTheory]
variable {bp bm : Input}

lemma kCommon (h : Source bp bm) (hm : SmoothZ (reflect bm) KESU.half) :
    KCompatible (kDuo bp (reflect bm)) := by
  have hx' {x} (hx : x ∈ KESU.half) : KESU.mirror (KESU.opposite x) ∈ KESU.half := by
    change 0 ≤ KESU.z _
    rw [kZ_mirror,kZ_opp,neg_neg]
    exact hx
  refine ⟨fun i x hx => ?_, fun i x hx => ?_, fun p => ?_⟩
  · cases i
    · exact (h.plus x hx).1
    · exact pullC_stf (kO_orth _) (h.minus _ (hx' hx)).1
  · cases i
    · exact (h.plus x hx).2
    · obtain ⟨hs,hq⟩ := h.minus _ (hx' hx)
      have hf := kQ_flip (x := KESU.opposite x)
        (h.smoothMinus.mono (singleton_subset_iff.mpr (hx' hx))) hs KC.I
      have e : kFlipB bm = reflect bm ∘ KESU.opposite :=
        funext fun y => congrArg (kFlipB bm) (kOpp_invol y).symm
      have h1 := hm.mono (singleton_subset_iff.mpr hx)
      have h2 : SmoothZ (reflect bm) {KESU.opposite (KESU.opposite x)} := by
        rwa [kOpp_invol]
      rw [hq,mulVec_zero,e,kQ,kJet_opp h2, Function.comp_apply,kOpp_invol] at hf
      exact hf
  · let x := kEmbed p
    have hx := kZ_embed p
    refine Eq.trans (congrArg _ ?_) (compat_flux_jump (h.seam x hx))
    have e : reflect bm (KESU.opposite x) = pullB (refM (normal x)) (bm x) := by
      rw [ChimeK.reflect, Function.comp_apply, kOpp_invol,kFlipB,kRef_wall hx,kMirror_wall hx]
    refine Prod.ext rfl (funext fun μ => ?_)
    change vecT 0 p.2.val μ • (bp x - reflect bm (KESU.opposite x)) =
      vecT 0 (normal x) μ • _
    rw [e, normal_embed]
    cases μ using Fin.cases
    · simp
    · rw [vecT_succ, vecT_succ]
      exact (algebraMap_smul KC _ _).symm

variable [RenderIntegrationTheory] [KS3.SineTheory] [GenericTheory] [Gate] [HalfTheory] [ArcTheory]

lemma kSolve (h : Source bp bm) {vp vm} (hw : SoundVec bp (reflect bm) vp vm) :
    Solution bp bm (plus vp) (minus vm) := by
  have hc : KConcert .long (kDuo bp (reflect bm)) (kDuo vp vm) :=
    KConcert.of_soundVec hw
  have hg := kCommon h (hc.src true)
  have hp : SmoothZ (plus vp) KESU.half :=
    kSmooth_linear (kRead_smooth (hc.recv false)) (backL KC.I)
  have hm : SmoothZ (plus vm) KESU.half :=
    kSmooth_linear (kRead_smooth (hc.recv true)) (backL KC.I)
  have hs := hm.pre (tightZ_kesu_opposite.mono (subset_univ _)) (mapsTo_preimage ..)
  have hx' {x} (hx : x ∈ KESU.half) : KESU.opposite (KESU.mirror x) ∈ KESU.half := by
    change 0 ≤ KESU.z _
    rw [kZ_opp,kZ_mirror,neg_neg]
    exact hx
  refine ⟨hp, (smooth_kFlip hs).mono (fun _ hx => hx' hx), hc.solve hg false,
    fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨ht,hq⟩ :
        Stf (plus vm (KESU.opposite (KESU.mirror x))) ∧
        TT.kD KC.I (plus vm) _ = difference (reflect bm) _ :=
      hc.solve hg true _ (hx' hx)
    refine ⟨pullC_stf (kO_orth _) ht, ?_⟩
    have he : SmoothZ (plus vm ∘ KESU.opposite) {KESU.mirror x} :=
      hs.mono (singleton_subset_iff.mpr (hx' hx))
    have ho := kJet_opp (x := KESU.mirror x) (hm.mono (singleton_subset_iff.mpr (hx' hx)))
    rw [minus,kD_flip he ht,neg_neg,kFlipB,TT.kD,ho,Function.comp_apply,← TT.kD,hq,kDiff_flip]
  · have he := kMirror_wall hx
    have he' := kO_cancel x
    rw [he] at he'
    rw [WCart.Match, ← kRef_wall hx,minus,kFlip_eq,he,
      Function.comp_apply,pullC_cancel he']
    exact congrArg (backL KC.I) (hc.seam x hx)

omit [Zoom] in
lemma providesScalar : ScalarTheory where
  exists_sound := exists_sound
  equation := equation_sound
  lifts := lifts_sound
  chiral h g := kSolve h g

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Echo.Carillon.providesScalar

end Echo.Carillon

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
