module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.ParaPhysical
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PhysicalMap

/-!
# Basics on distributional vanishing and inward operators

This file provides

* elementary lemmas on the spaces `Distr`, `Rapid`, `Gone`, `Vanish`, etc.;
* operator wrappers, including estimates of the averaged smoother and
  weak continuity consequences;
* an additional contract on extension with sup-norm estimates.

See `Para.Defs`, `Para.API`, `Para.Physical`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ComplexConjugate

variable {n : ℕ} {I J : Type} {O U : Set (V n)} {s r : ℝ}

/-! ## Spaces of distributions and tests -/

section
variable {u v : Arr (Λ n)} {x y : FSeq n I}

theorem Fits.distr (hu : Fits (sob s) u) : Distr u := ⟨_, hu⟩
theorem Fits.vdistr (hx : Fits (vsob s) x) : VDistr x := ⟨_, hx⟩

namespace Distr

theorem zero : Distr (0 : Arr (Λ n)) := ⟨0, .zero⟩

theorem add (hu : Distr u) (hv : Distr v) : Distr (u+v) := by
  obtain ⟨s, hu⟩ := hu
  obtain ⟨t, hv⟩ := hv
  exact ⟨min s t, (hu.smono (min_le_left ..)).add (hv.smono (min_le_right ..))⟩

theorem neg (hu : Distr u) : Distr (-u) :=
  hu.imp fun _ h => h.neg

theorem sub (hu : Distr u) (hv : Distr v) : Distr (u-v) :=
  sub_eq_add_neg u v ▸ hu.add hv.neg

theorem smul (hu : Distr u) (c : ℂ) : Distr (c • u) :=
  hu.imp fun _ h => h.smul c

theorem rsmul (hu : Distr u) (c : ℝ) : Distr (c • u) :=
  hu.imp fun _ h => h.rsmul c

theorem sum {ι : Type*} {t : Finset ι} {f : ι → Arr (Λ n)}
    (h : ∀ i ∈ t, Distr (f i)) : Distr (∑ i ∈ t, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

theorem flip (hu : Distr u) : Distr (flipConj u) :=
  hu.imp fun _ h => h.self.flip.fits

theorem diff (hu : Distr u) (i : Fin n) : Distr (diffOp i u) := by
  obtain ⟨s, hu⟩ := hu
  exact ⟨s-1, (bd_diffOp_sob _ _).maps.ap (by rwa [sub_add_cancel])⟩

end Distr

theorem FinSupp.rapid (hu : FinSupp u) : Rapid u := fun _ => hu.fits _

namespace Rapid

theorem distr (hu : Rapid u) : Distr u := (hu 0).distr

theorem zero : Rapid (0 : Arr (Λ n)) := fun _ => .zero

theorem add (hu : Rapid u) (hv : Rapid v) : Rapid (u+v) :=
  fun s => (hu s).add (hv s)

theorem neg (hu : Rapid u) : Rapid (-u) :=
  fun s => (hu s).neg

theorem sub (hu : Rapid u) (hv : Rapid v) : Rapid (u-v) :=
  fun s => (hu s).sub (hv s)

theorem smul (hu : Rapid u) (c : ℂ) : Rapid (c • u) :=
  fun s => (hu s).smul c

theorem rsmul (hu : Rapid u) (c : ℝ) : Rapid (c • u) :=
  fun s => (hu s).rsmul c

theorem sum {ι : Type*} {t : Finset ι} {f : ι → Arr (Λ n)}
    (h : ∀ i ∈ t, Rapid (f i)) : Rapid (∑ i ∈ t, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

theorem flip (hu : Rapid u) : Rapid (flipConj u) :=
  fun s => (hu s).self.flip.fits

theorem diff (hu : Rapid u) (i : Fin n) : Rapid (diffOp i u) :=
  fun _ => (bd_diffOp_sob _ _).maps.ap (hu _)

end Rapid

namespace VDistr

theorem zero : VDistr (0 : FSeq n I) := ⟨0, .zero⟩

theorem add (hx : VDistr x) (hy : VDistr y) : VDistr (x+y) := by
  obtain ⟨s, hx⟩ := hx
  obtain ⟨t, hy⟩ := hy
  exact ⟨min s t, (hx.vmono (min_le_left ..)).add (hy.vmono (min_le_right ..))⟩

theorem neg (hx : VDistr x) : VDistr (-x) :=
  hx.imp fun _ h => h.neg

theorem sub (hx : VDistr x) (hy : VDistr y) : VDistr (x-y) :=
  sub_eq_add_neg x y ▸ hx.add hy.neg

theorem smul (hx : VDistr x) (c : ℂ) : VDistr (c • x) :=
  hx.imp fun _ h => h.smul c

theorem rsmul (hx : VDistr x) (c : ℝ) : VDistr (c • x) :=
  hx.imp fun _ h => h.rsmul c

theorem sum {ι : Type*} {t : Finset ι} {f : ι → FSeq n I}
    (h : ∀ i ∈ t, VDistr (f i)) : VDistr (∑ i ∈ t, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

theorem flip (hx : VDistr x) : VDistr (vflipConj x) :=
  hx.imp fun _ h => h.self.vflip.fits

theorem diff (hx : VDistr x) (i : Fin n) : VDistr (vdiffOp i x) := by
  obtain ⟨s, hx⟩ := hx
  exact ⟨s-1, (bd_vdiffOp_sob _ _).maps.ap (by rwa [sub_add_cancel])⟩

end VDistr

theorem FinSupp.vrapid (hx : FinSupp x) : VRapid x := fun _ => hx.fits _

namespace VRapid

theorem vdistr (hx : VRapid x) : VDistr x := (hx 0).vdistr

theorem zero : VRapid (0 : FSeq n I) := fun _ => .zero

theorem add (hx : VRapid x) (hy : VRapid y) : VRapid (x+y) :=
  fun s => (hx s).add (hy s)

theorem neg (hx : VRapid x) : VRapid (-x) :=
  fun s => (hx s).neg

theorem sub (hx : VRapid x) (hy : VRapid y) : VRapid (x-y) :=
  fun s => (hx s).sub (hy s)

theorem smul (hx : VRapid x) (c : ℂ) : VRapid (c • x) :=
  fun s => (hx s).smul c

theorem rsmul (hx : VRapid x) (c : ℝ) : VRapid (c • x) :=
  fun s => (hx s).rsmul c

theorem sum {ι : Type*} {t : Finset ι} {f : ι → FSeq n I}
    (h : ∀ i ∈ t, VRapid (f i)) : VRapid (∑ i ∈ t, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

theorem flip (hx : VRapid x) : VRapid (vflipConj x) :=
  fun s => (hx s).self.vflip.fits

theorem diff (hx : VRapid x) (i : Fin n) : VRapid (vdiffOp i x) :=
  fun _ => (bd_vdiffOp_sob _ _).maps.ap (hx _)

end VRapid

theorem Distr.inj (hu : Distr u) (i : I) : VDistr (inj i u) :=
  hu.imp fun _ h => h.inj i

theorem Rapid.inj (hu : Rapid u) (i : I) : VRapid (inj i u) :=
  fun s => (hu s).inj i

theorem VDistr.pr (hx : VDistr x) (i) : Distr (pr i x) :=
  hx.imp fun _ h => h.pr i

theorem VRapid.pr (hx : VRapid x) (i) : Rapid (pr i x) :=
  fun s => (hx s).pr i

theorem vdistr_iff [Finite I] : VDistr x ↔ ∀ i, Distr (pr i x) := by
  refine ⟨VDistr.pr, fun h => ?_⟩
  choose t ht using h
  obtain ⟨s, hs⟩ := Finite.exists_ge t
  exact ⟨s, fits_fiber_iff.mpr fun i => (ht i).smono (hs i)⟩

theorem vrapid_iff [Finite I] : VRapid x ↔ ∀ i, Rapid (pr i x) :=
  ⟨VRapid.pr, fun h s => fits_fiber_iff.mpr fun i => h i s⟩

theorem Rapid.inv (hu : Rapid u) (s : ℝ) : Fits (sob s)⁻¹ u :=
  sob_neg s ▸ hu (-s)

theorem Rapid.summable (hu : Rapid u) : Summable u :=
  (hu ((n:ℝ)/2 + 1)).summable_sob (lt_add_one _)

/-! ## Vanishing -/

namespace Gone

theorem mono (hu : Gone O u) (h : U ⊆ O) : Gone U u :=
  ⟨hu.distr, fun hv ht => hu.test hv (ht.trans h)⟩

theorem zero : Gone O 0 :=
  ⟨.zero, fun _ _ => pair_zero_right _⟩

theorem add (hu : Gone O u) (hv : Gone O v) : Gone O (u+v) :=
  ⟨hu.distr.add hv.distr, fun h ht => by rw [pair_add_right, hu.test h ht, hv.test h ht, add_zero]⟩

theorem neg (hu : Gone O u) : Gone O (-u) :=
  ⟨hu.distr.neg, fun h ht => by rw [pair_neg_right, hu.test h ht, neg_zero]⟩

theorem sub (hu : Gone O u) (hv : Gone O v) : Gone O (u-v) :=
  sub_eq_add_neg u v ▸ hu.add hv.neg

theorem smul (hu : Gone O u) (c : ℂ) : Gone O (c • u) :=
  ⟨hu.distr.smul c, fun h ht => by rw [pair_smul_right, hu.test h ht, mul_zero]⟩

theorem rsmul (hu : Gone O u) (c : ℝ) : Gone O (c • u) :=
  ⟨hu.distr.rsmul c, fun h ht => by rw [pair_rsmul_right, hu.test h ht, mul_zero]⟩

theorem sum {ι : Type*} {t : Finset ι} {f : ι → Arr (Λ n)}
    (h : ∀ i ∈ t, Gone O (f i)) : Gone O (∑ i ∈ t, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

theorem flip (hu : Gone O u) : Gone O (flipConj u) := by
  refine ⟨hu.distr.flip, ?_⟩
  intro v hv ht
  obtain ⟨s, h⟩ := hu.distr
  have ht' : tsupport (synth (flipConj v)) ⊆ O := by
    rw [synth_flipConj]
    exact (tsupport_comp_subset (map_zero conj) _).trans ht
  rw [← flipConj_flipConj v, (hv.flip.inv s).pair_flipConj h, hu.test hv.flip ht', map_zero]

theorem eq_zero (hu : Gone univ u) : u = 0 := by
  funext k
  rw [← pair_unit_left u k]
  exact hu.test (FinSupp.unit k).rapid (subset_univ _)

theorem of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → Arr (Λ n)}
    (hf : Tendsto f l (𝓝 u)) (hb : ∀ᶠ a in l, Ball (sob s) (f a) r)
    (hg : ∀ᶠ a in l, Gone O (f a)) :
    Gone O u :=
  ⟨(Ball.of_tendsto hf hb).fits.distr, fun hv ht =>
    tendsto_nhds_unique_of_eventuallyEq ((hv.inv s).tendsto_pair hf hb)
      tendsto_const_nhds (hg.mono fun _ h => h.test hv ht)⟩

end Gone

theorem gone_univ : Gone univ u ↔ u = 0 :=
  ⟨Gone.eq_zero, by rintro rfl; exact .zero⟩

namespace Vanish

theorem mono (hx : Vanish O x) (h : U ⊆ O) : Vanish U x :=
  fun i => (hx i).mono h

theorem zero : Vanish O (0 : FSeq n I) :=
  fun _ => Gone.zero

theorem add (hx : Vanish O x) (hy : Vanish O y) : Vanish O (x+y) :=
  fun i => (hx i).add (hy i)

theorem neg (hx : Vanish O x) : Vanish O (-x) :=
  fun i => (hx i).neg

theorem sub (hx : Vanish O x) (hy : Vanish O y) : Vanish O (x-y) :=
  fun i => (hx i).sub (hy i)

theorem smul (hx : Vanish O x) (c : ℂ) : Vanish O (c • x) :=
  fun i => (hx i).smul c

theorem rsmul (hx : Vanish O x) (c : ℝ) : Vanish O (c • x) :=
  fun i => (hx i).rsmul c

theorem sum {ι : Type*} {t : Finset ι} {f : ι → FSeq n I}
    (h : ∀ i ∈ t, Vanish O (f i)) : Vanish O (∑ i ∈ t, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

theorem flip (hx : Vanish O x) : Vanish O (vflipConj x) :=
  fun i => (hx i).flip

theorem vdistr [Finite I] (hx : Vanish O x) : VDistr x :=
  vdistr_iff.mpr fun i => (hx i).distr

theorem eq_zero (hx : Vanish univ x) : x = 0 :=
  funext fun p => congrFun (hx p.2).eq_zero p.1

theorem of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → FSeq n I}
    (hf : Tendsto f l (𝓝 x)) (hb : ∀ᶠ a in l, Ball (vsob s) (f a) r)
    (hv : ∀ᶠ a in l, Vanish O (f a)) :
    Vanish O x := by
  intro i
  have ht : Tendsto (fun a => pr i (f a)) l (𝓝 (pr i x)) :=
    tendsto_pi_nhds.mpr fun k => tendsto_pi_nhds.mp hf (k, i)
  exact Gone.of_tendsto ht (hb.mono fun _ h => h.pr i) (hv.mono fun _ h => h i)

theorem bpr {z : FSeq n (J × I)} (h : Vanish O z) (j : J) :
    Vanish O (bpr j z) :=
  fun i => h (j, i)

theorem binj (h : Vanish O x) (j : J) : Vanish O (binj j x) := by
  rintro ⟨l, i⟩
  change Gone O (pr i (Micro.bpr l (Micro.binj j x)))
  rw [bpr_binj, map_smul]
  exact (h i).smul _

end Vanish

theorem vanish_univ : Vanish univ x ↔ x = 0 :=
  ⟨Vanish.eq_zero, by rintro rfl; exact .zero⟩

theorem vanish_iff_bpr {z : FSeq n (J × I)} :
    Vanish O z ↔ ∀ j, Vanish O (bpr j z) :=
  ⟨Vanish.bpr, fun h p => h p.1 p.2⟩

theorem Gone.inj (hu : Gone O u) (i : I) : Vanish O (inj i u) := by
  intro j
  rw [pr_inj]
  exact hu.smul _

end

/-! ## Elementary geometry -/

theorem TorOpen.empty : TorOpen (∅ : Set (V n)) :=
  ⟨isOpen_empty, by simp⟩

theorem TorOpen.univ : TorOpen (univ : Set (V n)) :=
  ⟨isOpen_univ, by simp⟩

theorem TorOpen.inter (h : TorOpen O) (g : TorOpen U) : TorOpen (O ∩ U) :=
  ⟨h.isOpen.inter g.isOpen, fun x k => and_congr (h.shift x k) (g.shift x k)⟩

theorem TorOpen.union (h : TorOpen O) (g : TorOpen U) : TorOpen (O ∪ U) :=
  ⟨h.isOpen.union g.isOpen, fun x k => or_congr (h.shift x k) (g.shift x k)⟩

theorem TorOpen.exterior (h : TorOpen O) : TorOpen (closure O)ᶜ :=
  ⟨isClosed_closure.isOpen_compl, fun x k => not_congr (h.shift_closure x k)⟩

theorem TorOpen.per_indicator (h : TorOpen O) {E : Type*} [Zero E]
    {f : V n → E} (hf : TPer f) : TPer (O.indicator f) := by
  classical
  intro x k
  simp [indicator, h.shift, hf x k]

namespace Stencil

theorem inward_empty (st : Stencil n) : st.Inward ∅ :=
  ⟨.empty, by simp⟩

theorem inward_univ (st : Stencil n) : st.Inward univ :=
  ⟨.univ, by simp⟩

variable {st : Stencil n}

theorem Samples.inward_inter (h : st.Inward O) (g : st.Inward U) : st.Inward (O ∩ U) :=
  ⟨h.torOpen.inter g.torOpen, fun i _ hx hb _ hy =>
    ⟨h.sub i (closure_mono inter_subset_left hx) hb hy,
     g.sub i (closure_mono inter_subset_right hx) hb hy⟩⟩

theorem Samples.inward_union (h : st.Inward O) (g : st.Inward U) : st.Inward (O ∪ U) := by
  refine ⟨h.torOpen.union g.torOpen, fun i _ hx hb _ hy => ?_⟩
  rw [closure_union] at hx
  exact Or.imp (fun hx => h.sub i hx hb hy) (fun hx => g.sub i hx hb hy) hx

end Stencil

/-! ## Series and componentwise action -/

theorem hseries_apply {K : Type} (a : K → Op I J) (x : Arr I) (j : J) :
    hseries a x j = hsum (fun k => a k x j) := rfl

theorem hseries_zero {K : Type} : hseries (0 : K → Op I J) = 0 :=
  LinearMap.ext fun _ => funext fun _ => map_zero hsum

theorem component_bd' (K : Type) {w : Wt I} {v : Wt J} {a : Op I J} {c : ℝ}
    (ha : Bd w v a c) :
    Bd w.fiber v.fiber (componentOp (K := K) a) c := by
  refine ⟨ha.nonneg, fun {x r} hx => Ball.of_pr_norms
    (fun j => ha.ap ((hx.pr j).fits.self)) ?_⟩
  simpa [abs_of_nonneg ha.nonneg, Pi.smul_def, Complex.real_smul] using hx.pr_norms.rsmul c

theorem entry_componentOp {K : Type} (a : Op I J) (j i : K) :
    entry (componentOp a) j i = unit i j • a := by
  apply LinearMap.ext
  intro x
  change pr j (componentOp a (inj i x)) = _
  rw [pr_componentOp, pr_inj, map_smul]
  rfl

theorem bpr_componentOp {K L : Type} (a : Op I J) (x : Arr (I × K × L)) (i : K) :
    bpr i (componentOp a x) = componentOp a (bpr i x) := rfl

/-! ## Extension at empty set -/

theorem Stencil.sextend_empty (st : Stencil n) : st.sextend ∅ = 0 := by
  have hh : (fun p : Patch n => p.extension ∅) = 0 := by
    funext p
    have ht : p.extTerm ∅ = 0 := by
      funext k
      have hz : projOp (p.mask ∅) = 0 := by
        refine LinearMap.ext fun x => ?_
        classical
        funext i
        simp [Patch.mask, projOp_apply]
      simp [Patch.extTerm, hz]
    rw [Patch.extension, ht, hseries_zero, Pi.zero_apply]
  rw [Stencil.sextend, hh, map_zero]

theorem Stencil.extend_empty (st : Stencil n) : st.extend (I := I) ∅ = 0 := by
  rw [Stencil.extend, st.sextend_empty, map_zero]

theorem Distr.gone_empty [ParaAPI] {u : Arr (Λ n)} (hu : Distr u) : Gone ∅ u := by
  obtain ⟨st, _⟩ := Stencil.exists_narrow n one_pos
  have h := st.inward_empty.gone_sub_sextend hu
  simpa only [st.sextend_empty, LinearMap.zero_apply, sub_zero] using h

theorem VDistr.vanish_empty [ParaAPI] {x : FSeq n I} (hx : VDistr x) : Vanish ∅ x :=
  fun i => (hx.pr i).gone_empty

/-! ## Averaged smoother -/

theorem dyad_zero : dyad 0 = 1 := pow_zero _
theorem dyad_add (k l : ℕ) : dyad (k+l) = dyad k * dyad l := pow_add ..
theorem dyad_mono : Monotone dyad := fun _ _ h => pow_le_pow_right₀ (by norm_num) h

namespace Stencil
open Finset

section
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def mean (l : ℕ) (f : ℕ → E) : E := (l : ℝ)⁻¹ • ∑ i ∈ range l, f i

theorem const_sub_mean {l : ℕ} (hl : 0 < l) (x : E) (f : ℕ → E) :
    x - mean l f = mean l (fun i => x - f i) := by
  simp only [mean, sum_sub_distrib, sum_const, card_range, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ,
    inv_smul_smul₀ (by positivity : (l : ℝ) ≠ 0)]

theorem mean_ball {p : Gauge E} (hp : p.Valid) {l : ℕ} {f : ℕ → E} (hl : 0 < l)
    (hf : ∀ i < l, p (f i) r) : p (mean l f) r := by
  have h := hp.smul (l : ℝ)⁻¹ (hp.sum (t := range l) (fun i hi => hf i (mem_range.mp hi)))
  rw [abs_of_pos (by positivity), sum_const, card_range, nsmul_eq_mul,
    inv_mul_cancel_left₀ (by positivity : (l : ℝ) ≠ 0)] at h
  exact h

end

variable (st : Stencil n) {t : ℝ}

theorem sAvgSmooth_eq_mean (k l : ℕ) :
    st.sAvgSmooth k l = mean l (fun i => st.ssmooth (k+i)) := by
  simp only [mean, sAvgSmooth, ← Complex.coe_smul (l : ℝ)⁻¹, Complex.ofReal_inv,
    Complex.ofReal_natCast]

theorem avgSmooth_eq_mean (k l : ℕ) :
    st.avgSmooth (I := I) k l = mean l (fun i => st.smooth (k+i)) := by
  simp only [mean, avgSmooth_eq, ← Complex.coe_smul (l : ℝ)⁻¹, Complex.ofReal_inv,
    Complex.ofReal_natCast]

variable [ParaAPI]

theorem bd_sAvgSmooth (h : s ≤ t) :
    ∃ C : ℝ, 0 < C ∧ ∀ k {l}, 0 < l →
      Bd (sob s) (sob t) (st.sAvgSmooth k l) (C * dyad (k+l) ^ (t-s)) := by
  obtain ⟨C, hC, hb⟩ := st.bd_ssmooth h
  refine ⟨C, hC, ?_⟩
  intro k l hl
  rw [sAvgSmooth_eq_mean]
  exact mean_ball (opGauge_valid ..) hl fun i hi => (hb _).mono <|
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (dyad_pos _).le
      (dyad_mono (Nat.add_le_add_left hi.le _)) (sub_nonneg.mpr h)) hC.le

theorem bd_sub_sAvgSmooth (h : t ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ k {l}, 0 < l →
      Bd (sob s) (sob t) (LinearMap.id - st.sAvgSmooth k l) (C * dyad k ^ (t-s)) := by
  obtain ⟨C, hC, hb⟩ := st.bd_sub_ssmooth h
  refine ⟨C, hC, ?_⟩
  intro k l hl
  rw [sAvgSmooth_eq_mean, const_sub_mean hl]
  exact mean_ball (opGauge_valid ..) hl fun i _ => (hb _).mono <|
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (dyad_pos _)
      (dyad_mono (Nat.le_add_right ..)) (sub_nonpos.mpr h)) hC.le

theorem bd_avgSmooth (h : s ≤ t) :
    ∃ C : ℝ, 0 < C ∧ ∀ (I : Type) k {l}, 0 < l →
      Bd (vsob s) (vsob t) (st.avgSmooth (I := I) k l) (C * dyad (k+l) ^ (t-s)) := by
  obtain ⟨C, hC, hb⟩ := st.bd_sAvgSmooth h
  exact ⟨C, hC, fun I k _ hl => (hb k hl).component I⟩

theorem bd_sub_avgSmooth (h : t ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (I : Type) k {l}, 0 < l →
      Bd (vsob s) (vsob t) (LinearMap.id - st.avgSmooth (I := I) k l)
        (C * dyad k ^ (t-s)) := by
  obtain ⟨C, hC, hb⟩ := st.bd_sub_sAvgSmooth h
  exact ⟨C, hC, fun I k _ hl => (hb k hl).component I⟩

theorem flip_sAvgSmooth (k l : ℕ) (u : Arr (Λ n)) :
    flipConj (st.sAvgSmooth k l u) = st.sAvgSmooth k l (flipConj u) := by
  simp only [sAvgSmooth_eq_mean, mean, LinearMap.smul_apply, LinearMap.sum_apply,
    map_smul, map_sum, st.flip_ssmooth]

theorem flip_avgSmooth (k l : ℕ) (u : FSeq n I) :
    vflipConj (st.avgSmooth k l u) = st.avgSmooth k l (vflipConj u) := by
  simp only [avgSmooth_eq_mean, mean, LinearMap.smul_apply, LinearMap.sum_apply,
    map_smul, map_sum, st.flip_smooth]

theorem rapid_avgSmooth (k l : ℕ) {u : FSeq n I} (hu : VDistr u) :
    VRapid (st.avgSmooth k l u) := by
  simp only [avgSmooth_eq, LinearMap.smul_apply, LinearMap.sum_apply]
  exact (VRapid.sum fun _ _ => st.rapid_smooth _ hu).smul _

variable {st}

theorem Samples.gone_sAvgSmooth (h : st.Samples O U) (k l : ℕ) {u : Arr (Λ n)}
    (hu : Gone O u) : Gone U (st.sAvgSmooth k l u) := by
  simp only [sAvgSmooth_eq_mean, mean, LinearMap.smul_apply, LinearMap.sum_apply]
  exact (Gone.sum fun _ _ => h.gone_ssmooth _ hu).rsmul _

theorem Samples.vanish_avgSmooth (h : st.Samples O U) (k l : ℕ) {u : FSeq n I}
    (hu : Vanish O u) : Vanish U (st.avgSmooth k l u) :=
  fun i => h.gone_sAvgSmooth k l (hu i)

end Stencil

namespace Stencil

open Finset
open scoped FastInstances FastInstances.Normed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (st : Stencil n)

theorem avgSmoothPhys_eq_mean (k l : ℕ) :
    st.avgSmoothPhys (E := E) k l = mean l (fun i => st.smoothPhys (k+i)) := by
  simp only [avgSmoothPhys, sAvgSmooth_eq_mean, mean, map_smul, map_sum]
  rfl

theorem avgSmoothPhys_apply (k l : ℕ) (f : V n → E) :
    st.avgSmoothPhys k l f = mean l (fun i => st.smoothPhys (k+i) f) := by
  rw [avgSmoothPhys_eq_mean, mean, LinearMap.smul_apply, LinearMap.sum_apply]
  rfl

theorem extendPhys_empty : st.extendPhys (E := E) ∅ = 0 := by
  rw [extendPhys, sextend_empty, map_zero]

variable [ParaPhysAPI] {t : ℝ}

theorem bd_avgSmoothPhys (hl : n + 2 ≤ t) (h : s ≤ t) :
    ∃ C : ℝ, 0 < C ∧ ∀ k {l}, 0 < l →
      ∀ {f : V n → E} {A}, TorBall (sob s) f A →
      TorBall (sob t) (st.avgSmoothPhys k l f) (C * dyad (k+l) ^ (t-s) * A) := by
  obtain ⟨C, hC, hb⟩ := st.bd_smoothPhys (E := E) hl h
  refine ⟨C, hC, ?_⟩
  intro k l hl f A hf
  rw [avgSmoothPhys_apply]
  exact mean_ball (torGauge_valid _) hl fun i hi => (hb _ hf).mono <|
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (dyad_pos _).le
      (dyad_mono (Nat.add_le_add_left hi.le _)) (sub_nonneg.mpr h)) hC.le) hf.nonneg

theorem bd_sub_avgSmoothPhys (hl : n + 2 ≤ s) (h : t ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ k {l}, 0 < l →
      ∀ {f : V n → E} {A}, TorBall (sob s) f A →
      TorBall (sob t) (f - st.avgSmoothPhys k l f) (C * dyad k ^ (t-s) * A) := by
  obtain ⟨C, hC, hb⟩ := st.bd_sub_smoothPhys (E := E) hl h
  refine ⟨C, hC, ?_⟩
  intro k l hl f A hf
  rw [avgSmoothPhys_apply, const_sub_mean hl]
  exact mean_ball (torGauge_valid _) hl fun i _ => (hb _ hf).mono <|
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
      (dyad_pos _) (dyad_mono (Nat.le_add_right ..)) (sub_nonpos.mpr h)) hC.le) hf.nonneg

variable {st}

theorem Samples.support_avgSmoothPhys (h : st.Samples O U) (k l : ℕ) {f : V n → E}
    (hp : TPer f) (hc : Continuous f) (hz : EqOn f 0 O) :
    tsupport (st.avgSmoothPhys k l f) ⊆ Uᶜ := by
  rw [avgSmoothPhys_apply, mean]
  refine (tsupport_smul_subset_right (fun _ => (l : ℝ)⁻¹) _).trans ?_
  exact Finset.sum_induction _ (fun g => tsupport g ⊆ Uᶜ)
    (fun _ _ h₁ h₂ => (tsupport_add ..).trans (union_subset h₁ h₂))
    (by simp) (fun _ _ => h.support_smoothPhys _ hp hc hz)

end Stencil

namespace Stencil
open MeasureTheory
variable [ParaAPI]

theorem tendsto_extend (st : Stencil n) {A : Type} {l : Filter A} [l.IsCountablyGenerated]
    {Ω : A → Set (V n)} (hO : IsOpen O) (hΩ : ∀ᶠ a in l, IsOpen (Ω a))
    (hlim : ∀ᵐ x ∂tvol, ∀ᶠ a in l, x ∈ Ω a ↔ x ∈ O)
    {f : A → FSeq n I} {u : FSeq n I}
    (hb : ∀ᶠ a in l, Ball (vsob s) (f a) r) (hf : Tendsto f l (𝓝 u)) :
    Tendsto (fun a => st.extend (Ω a) (f a)) l (𝓝 (st.extend O u)) := by
  refine tendsto_pi_nhds.mpr fun ⟨k, i⟩ => ?_
  have h : Tendsto (fun a => pr i (f a)) l (𝓝 (pr i u)) :=
    tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mp hf (j, i)
  exact tendsto_pi_nhds.mp (st.tendsto_sextend hO hΩ hlim (hb.mono fun _ h => h.pr i) h) k

end Stencil

open MeasureTheory
open scoped FastInstances FastInstances.Normed

/-- Further physical-space estimates: weak continuity and canonical bounds.
For the extension operator we include logarithmic endpoint estimates,
stated as estimates with a free parameter N (number of dyadic scales to
estimate at lower regularity before using higher regularity). -/
class ParaExtraAPI : Prop where
  tendsto_extendPhys {n : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (st : Stencil n) {A : Type} {l : Filter A} [l.IsCountablyGenerated]
    {Ω : A → Set (V n)} {O : Set (V n)} (hO : IsOpen O) (hΩ : ∀ᶠ a in l, IsOpen (Ω a))
    (hlim : ∀ᵐ x ∂tvol, ∀ᶠ a in l, x ∈ Ω a ↔ x ∈ O)
    {s : ℝ} (hs : n + 2 ≤ s) {f : A → V n → E} {u : V n → E} {r}
    (hb : ∀ᶠ a in l, TorBall (sob s) (f a) r) (hf : Tendsto f l (𝓝 u)) :
    Tendsto (fun a => st.extendPhys (Ω a) (f a)) l (𝓝 (st.extendPhys O u))

  tendsto_phys {n : ℕ} {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (c : ParaCfg n) {I : Type} {l : Filter I}
    {r s : ℝ} (hr : n + 3 < r) (hs : n + 2 < s)
    {a : I → V n → E →L[ℝ] F} {f : I → V n → E} {a₀ f₀} {A B}
    (ba : ∀ᶠ i in l, TorBall (sob r) (a i) A) (bf : ∀ᶠ i in l, TorBall (sob s) (f i) B)
    (ha : Tendsto a l (𝓝 a₀)) (hf : Tendsto f l (𝓝 f₀)) :
    Tendsto (fun i => c.phys (a i) (f i)) l (𝓝 (c.phys a₀ f₀))

  tor_canon_local {n : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (st : Stencil n) :
    ∃ C : ℝ, 0 < C ∧ ∀ {O}, st.Inward O →
      ∀ {g : V n → E}, (torGauge (sob (n+2))).mem g → st.extendPhys O g = g →
      ∀ {A : ℝ}, 0 ≤ A → (∀ x ∈ O, ‖g x‖ ≤ A) → TorBall (sob 0) g (C * A)

  tame_zero {n : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (st : Stencil n) :
    ∃ C : ℝ, 0 < C ∧ ∀ {O}, st.Inward O →
      ∀ {g : V n → E}, (torGauge (sob (n+2))).mem g → st.extendPhys O g = g →
      ContDiffOn ℝ 1 g O →
      ∀ {A B : ℝ}, 0 ≤ A → 0 ≤ B →
      (∀ x ∈ O, ‖g x‖ ≤ A) →
      (∀ x ∈ O, ‖fderiv ℝ g x‖ ≤ B) →
      ∀ x (N : ℕ), ‖g x‖ ≤ C * ((N+1)*A + (dyad N)⁻¹ * B)

  tame_one {n : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (st : Stencil n) :
    ∃ C : ℝ, 0 < C ∧ ∀ {O}, st.Inward O →
      ∀ {g : V n → E}, (torGauge (sob (n+2))).mem g → st.extendPhys O g = g →
      ContDiffOn ℝ 2 g O →
      ∀ {A B : ℝ}, 0 ≤ A → 0 ≤ B →
      (∀ x ∈ O, ‖g x‖ ≤ A) →
      (∀ x ∈ O, ‖fderiv ℝ g x‖ ≤ A) →
      (∀ x ∈ O, ‖iteratedFDeriv ℝ 2 g x‖ ≤ B) →
      ∀ x, ‖g x‖ ≤ C * A ∧
        ∀ N : ℕ, ‖fderiv ℝ g x‖ ≤ C * ((N+1)*A + (dyad N)⁻¹ * B)

namespace Stencil
export ParaExtraAPI (tendsto_extendPhys tor_canon_local tame_zero tame_one)
end Stencil

namespace ParaCfg
export ParaExtraAPI (tendsto_phys)
end ParaCfg

/-! ## Projection identities -/

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem Physical.lift_vproject
    {T : Op (Λ n) (Λ n)} (hT : ∀ g, flipConj (T g) = T (flipConj g))
    (L : E →L[ℝ] I → ℂ) (f : V n → E) :
    L ∘ lift T f = vsynth (componentOp T (vanalyze (L ∘ f))) :=
  funext fun x => funext fun i =>
    congrFun (lift_project hT ((ContinuousLinearMap.proj i).comp L) f) x

namespace Stencil

variable [ParaAPI] (st : Stencil n)

theorem smoothPhys_natural (k : ℕ) (L : E →L[ℝ] F) (f : V n → E) :
    L ∘ st.smoothPhys k f = st.smoothPhys k (L ∘ f) :=
  Physical.lift_natural (st.flip_ssmooth k) L f

theorem smoothPhys_project (k : ℕ) (L : E →L[ℝ] ℂ) (f : V n → E) :
    L ∘ st.smoothPhys k f = synth (st.ssmooth k (analyze (L ∘ f))) :=
  Physical.lift_project (st.flip_ssmooth k) L f

theorem smoothPhys_vproject (k : ℕ) (L : E →L[ℝ] I → ℂ) (f : V n → E) :
    L ∘ st.smoothPhys k f = vsynth (st.smooth k (vanalyze (L ∘ f))) :=
  Physical.lift_vproject (st.flip_ssmooth k) L f

theorem avgSmoothPhys_natural (k l : ℕ) (L : E →L[ℝ] F) (f : V n → E) :
    L ∘ st.avgSmoothPhys k l f = st.avgSmoothPhys k l (L ∘ f) :=
  Physical.lift_natural (st.flip_sAvgSmooth k l) L f

theorem avgSmoothPhys_project (k l : ℕ) (L : E →L[ℝ] ℂ) (f : V n → E) :
    L ∘ st.avgSmoothPhys k l f = synth (st.sAvgSmooth k l (analyze (L ∘ f))) :=
  Physical.lift_project (st.flip_sAvgSmooth k l) L f

theorem avgSmoothPhys_vproject (k l : ℕ) (L : E →L[ℝ] I → ℂ) (f : V n → E) :
    L ∘ st.avgSmoothPhys k l f = vsynth (st.avgSmooth k l (vanalyze (L ∘ f))) :=
  Physical.lift_vproject (st.flip_sAvgSmooth k l) L f

theorem extendPhys_natural (O : Set (V n)) (L : E →L[ℝ] F) (f : V n → E) :
    L ∘ st.extendPhys O f = st.extendPhys O (L ∘ f) :=
  Physical.lift_natural (st.flip_sextend O) L f

theorem extendPhys_project (O : Set (V n)) (L : E →L[ℝ] ℂ) (f : V n → E) :
    L ∘ st.extendPhys O f = synth (st.sextend O (analyze (L ∘ f))) :=
  Physical.lift_project (st.flip_sextend O) L f

theorem extendPhys_vproject (O : Set (V n)) (L : E →L[ℝ] I → ℂ) (f : V n → E) :
    L ∘ st.extendPhys O f = vsynth (st.extend O (vanalyze (L ∘ f))) :=
  Physical.lift_vproject (st.flip_sextend O) L f

end Stencil

namespace ParaCfg

open scoped Matrix

variable [ParaAPI] (c : ParaCfg n)

theorem star_sphys (a f : V n → ℂ) :
    star (c.sphys a f) = c.sphys (star a) (star f) := by
  change star (synth (c.pconv (analyze a) (analyze f))) = _
  rw [← synth_flipConj, c.flip_pconv, flipConj_analyze, flipConj_analyze]
  rfl

theorem phys_project_sum (a : V n → E →L[ℝ] F)
    (L : F →L[ℝ] ℂ) [Fintype I] (p : I → E →L[ℝ] ℂ) (m : I → V n → ℂ)
    (h : ∀ x e, L (a x e) = ∑ i, m i x * p i e) (f : V n → E) :
    L ∘ c.phys a f = synth (∑ i, c.spmul (m i) (analyze (p i ∘ f))) := by
  rw [map_sum]
  exact Physical.contract_project_sum c.star_sphys a f L.toLinearMap
    (fun i => (p i).toLinearMap) m h

/-- Matrix intertwining (also for infinitely many output rows). -/
theorem phys_vproject [Fintype I]
    (a : V n → E →L[ℝ] F) (M : V n → Matrix J I ℂ)
    (p : E →L[ℝ] I → ℂ) (q : F →L[ℝ] J → ℂ)
    (h : ∀ x e, q (a x e) = M x *ᵥ p e) (f : V n → E) :
    q ∘ c.phys a f = vsynth (c.pmul M (vanalyze (p ∘ f))) := by
  funext x j
  change _ = synth (pr j _) x
  rw [pmul_eq, pr_block]
  exact congrFun (c.phys_project_sum a ((ContinuousLinearMap.proj j).comp q)
    (fun i => (ContinuousLinearMap.proj i).comp p) (fun i x => M x j i)
    (fun x e => congrFun (h x e) j) f) x

end ParaCfg

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
