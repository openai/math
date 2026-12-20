module
public import OAI.NumberTheory.BSD.RADCOM.C04.Raster.MaskFlag
import OAI.NumberTheory.BSD.RADCOM.C04.First.Cut
import OAI.NumberTheory.BSD.RADCOM.C04.First.FeeBasic

/-!
# Digit and cost readout preliminaries

Strict levels of the listed normalized digit flags recover all
prime cuts; finite joins thus give the cuts of digit indices.
Also zero costs of top and bottom and hence exact cost transfer
through projection.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Raster

open Filter Topology OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness First FA

lemma lim_join {ι κ : Type*} {l : Filter ι} {L : ι → Type*} {M : Type*}
    [∀ i, RankLat (L i)] [RankLat M] (c : RankCone l L M) [Finite κ]
    (f : ∀ i, κ → L i) :
    c.lim (fun i => ⨆ j, f i j) = ⨆ j, c.lim (fun i => f i j) := by
  let := Fintype.ofFinite κ
  simpa only [Finset.sup_univ_eq_iSup] using c.lim_finset_sup Finset.univ (fun j i => f i j)

namespace Study
variable (s : Study)

private def bar (p : Nat.Primes) : s.Mesh :=
  fun _ n => (s.T n).digit (s.source n).dim p s.p.W

private lemma bar_ok {p} (hp : s.E.PGood p) : s.MeshOK (s.bar p) where
  gen := .of_forall fun _ => .digit p hp
  cap := by
    refine ⟨0, 1, .of_forall fun i => ⟨?_, ?_⟩⟩
    · apply le_iff_cut.mpr
      intro t
      rw [cut_anchor, meshAt, bar, cut_digit _ _ s.Wpos.le]
      split
      · exact le_rfl
      · exact bot_le
    · apply le_iff_cut.mpr
      intro t
      rw [cut_anchor, meshAt, bar, cut_digit _ _ s.Wpos.le]
      by_cases ht : t ≤ 1
      · rw [ite_eq_left ht]
        split
        · exact le_rfl
        · exact le_top
      · simp [ht, show ¬ t ≤ 0 from fun h => ht (h.trans zero_le_one)]

private lemma MeshOK.continuous_len {s : Study} {m : s.Mesh} (hm : s.MeshOK m)
    (hc : Continuous (fun t => len (s.X.cone.lim (fun i => cut (s.meshAt m i) t))))
    (t) :
    strictCut (s.read m) t = s.X.cone.lim (fun i => cut (s.meshAt m i) t) := by
  apply eq_of_len
  · exact (hm.strict_le t).trans (s.X.cone.monotone (fun _ => strictCut_le_cut _ t))
  · apply le_of_tendsto (hc.continuousWithinAt (s := Set.Ioi t))
    filter_upwards [self_mem_nhdsWithin] with u hu
    obtain ⟨v, hv, hvu⟩ := exists_between (show t < u from hu)
    exact len_mono ((s.X.cone.monotone (fun _ => cut_le_strictCut _ hvu)).trans
      (hm.le_strict hv))

private lemma bar_cont (p) :
    Continuous (fun t => len (s.X.cone.lim (fun i => cut (s.meshAt (s.bar p) i) t))) := by
  have hc : Continuous (fun t : ℝ => min 1 (max (1 - t) 0)) := by fun_prop
  apply hc.congr
  intro t
  apply tendsto_nhds_unique _ (s.X.cone.tendsto_len' _)
  apply tendsto_const_nhds.congr
  intro i
  rw [meshAt, bar, len_cut_digit _ _ s.Wpos.le]
  change _ = (s.source _).rho * _ * _
  rw [s.source_rho, inv_mul_cancel₀ s.Wpos.ne', one_mul]

lemma pcut_tagged {p} (hp : s.E.PGood p) {d : ℝ} (hd : 0 ≤ d) :
    Tagged s.Z (s.X.cone.lim (fun i =>
      (s.tape i).pcut (s.sourceAt i).dim p d s.p.W)) := by
  let t := 1 - d / s.p.W
  have hm := s.bar_ok hp
  have h : Tagged s.Z (strictCut (s.read (s.bar p)) t) := .level hm.listed t
  rw [hm.continuous_len (s.bar_cont p)] at h
  refine (s.X.cone.congr ?_) ▸ h
  refine .of_forall fun i => ?_
  rw [meshAt, bar, cut_digit _ _ s.Wpos.le]
  split
  · next ht => exact (pcut_top _ _ _ ((one_le_div s.Wpos).mp (sub_nonpos.mp ht))).symm
  · rw [ite_eq_left (sub_le_self _ (div_nonneg hd s.Wpos.le)), sub_sub_cancel,
      div_mul_cancel₀ _ s.Wpos.ne']

private lemma join_support (T : First) [T.Valid] {w : ℝ}
    (hw : 0 ≤ w) (u : Tape.Dim T.M) (d : DI) :
    T.dcut u d w = ⨆ p : d.support, T.pcut u p (d p) w := by
  refine le_antisymm ?_ (iSup_le (fun p => le_iSup_of_le p.val le_rfl))
  refine iSup_le fun p => ?_
  by_cases hp : p ∈ d.support
  · exact le_iSup_of_le (⟨p, hp⟩ : d.support) le_rfl
  rw [Finsupp.notMem_support_iff.mp hp, T.pcut_zero _ _ hw]
  exact bot_le

variable {d e : DI}

lemma dcut_tagged (hd : DI.Legal s.E.PGood d) :
    Tagged s.Z (s.X.dcut d) := by
  simp_rw [World.dcut, join_support _ s.Wpos.le, lim_join]
  exact Tagged.iSup (fun p =>
    s.pcut_tagged (hd.valid (Finsupp.mem_support_iff.mp p.prop)) (hd.nonneg _))

lemma dcut_zero : s.X.dcut 0 = ⊥ := by
  simp_rw [World.dcut, First.dcut_zero _ _ s.Wpos.le, RankCone.lim_bot]

lemma dcut_mono (hd : 0 ≤ d) (h : d ≤ e) :
    s.X.dcut d ≤ s.X.dcut e :=
  s.X.cone.monotone (fun _ => First.dcut_mono _ _ _ hd h)

lemma dcut_sup (hd : 0 ≤ d) (he : 0 ≤ e) :
    s.X.dcut (d ⊔ e) = s.X.dcut d ⊔ s.X.dcut e := by
  simp_rw [World.dcut, First.dcut_sup _ hd he s.Wpos.le, RankCone.lim_sup]

lemma dcut_len (hd : 0 ≤ d) :
    len (s.X.dcut d) = (s.p.W : ℝ)⁻¹ * min (DI.wt d) s.p.W := by
  apply tendsto_nhds_unique (s.X.cone.tendsto_len' _)
  apply tendsto_const_nhds.congr
  intro i
  rw [len_dcut _ _ hd s.Wpos.le]
  exact congrArg (· * _) (s.source_rho _).symm

lemma cost_top [AngleAPI.{1,0}] : s.X.cost ⊤ = 0 := by
  rw [← s.X.cone.lim_top, s.X.cost_lim]
  exact fee_top _

end Study

namespace Hatch
variable {s : Study} {x : TI} (h : Hatch s x)

lemma dcut_zero : h.Y.dcut 0 = ⊥ := by
  simp_rw [World.dcut, First.dcut_zero _ _ h.live.pos.le, RankCone.lim_bot]

lemma dcut_single (p : Nat.Primes) (t : ℝ) :
    h.Y.dcut (Finsupp.single p t) = h.Y.cone.lim (fun i =>
      (s.tape i).pcut (h.page i).dim p t (s.p.w x)) := by
  simp_rw [World.dcut, First.dcut_single _ _ _ _ h.live.pos.le]

lemma dcut_le_ker [ProjectionAPI] :
    s.X.dcut x.2 ≤ h.p.ker := by
  have hd := h.digit 0 le_rfl
  rwa [add_zero, h.dcut_zero, Pull.map_eq_bot_iff] at hd

variable [AngleAPI.{1,0}]

lemma cost_bot : h.Y.cost ⊥ = 0 := by
  rw [← h.Y.cone.lim_bot, h.Y.cost_lim]
  exact fee_bot _

lemma cost_ker : s.X.cost h.p.ker = 0 :=
  h.p.cost_ker s.cost_top h.cost_bot

lemma cost_comap [ProjectionAPI] (y : h.Y.L) :
    s.X.cost (h.p.comap y) = h.Y.cost y :=
  h.p.cost_comap h.epi s.cost_top h.cost_bot y

end Hatch
end OAI.NumberTheory.BSD.RADCOM.C04.Raster
