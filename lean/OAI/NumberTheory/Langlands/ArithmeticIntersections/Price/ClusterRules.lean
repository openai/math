module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.ClusterTools
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ApertureFormula
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.ApertureLen
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.IsSlots.SlotLattice
import OAI.NumberTheory.Langlands.RankMonoHom

/-!
# Cluster rules

* Aperture implies split specialization across orbits.
* Use the block depth criterion to cross clusters.
* Cross a union of whole inertia clusters by splitting.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

variable {R : Arith} {F : GField} {A : Palette R F} {X : R.Bundle}
  {r w : ℝ} {P : Profile F.G → X.Cut} {v : FinPlace F} [(A.spec v).Good]

theorem Aperture.orbitSplit (h : Aperture A X r w P v) (s : IsSlots X r w P) (a b : ℝ) :
    OrbitSplit v w (fun f ↦ A.sp v a b X (P f)) := by
  intro f g hw hs
  let U := (A.spec v).spMono a b X
  have hz : (f ⊓ g).mass = 0 := by simp [hs.inf_zero]
  have he : U (P f) ⊓ U (P g) = ⊥ := by
    rcases le_total b a with hx|hx
    · exact bot_unique (inf_le_left.trans ((A.sp_le_of_ge v hx X _ ⊥).trans U.map_bot.le))
    have k := h.upper_len (f := 0) hz (by rwa [zero_add]) hx
    rw [Profile.mass_zero, mul_zero, mul_zero, zero_add, zero_add, zero_add,
      hs.overlap_zero, mul_zero] at k
    symm
    apply eq_of_le_of_rk_ge bot_le
    rw [Arith.rk_sb_bot]
    simpa using! (div_le_iff₀ (A.place v).weight_pos).mp k
  refine ⟨disjoint_iff.mpr he, ?_⟩
  change U (P f) ⊔ U (P g) = U (P (f + g))
  rw [s.slot_add hz]
  exact ((U.map_sup_iff_map_inf ..).mpr (by
    rw [he, (s.slot_disjoint hz hw).eq_bot, U.map_bot])).symm

variable {a b L : ℝ} {j : ℤ} {B C : Box L} {s t : Set F.G}
open scoped Classical

private lemma val (B : Box L) (s : Set F.G) (z) :
    B.colored s z =
      if z.1.toAdd ∈ Set.Ioc B.band.lo B.band.hi ∧ z.2 ∈ s then B.age else 0 := by
  simp [Box.colored, Box.bar, Profile.coe_bar, Set.indicator, B.pos.le]

private lemma color_mono (h : B ≤ C) (hst : s ⊆ t) : B.colored s ≤ C.colored t := by
  intro z
  rw [val]
  split
  next hz =>
    rw [val, ite_eq_left ⟨Set.Ioc_subset_Ioc h.1.1 h.1.2 hz.1, hst hz.2⟩]
    exact h.2
  exact Profile.nonneg _ _

namespace IsSlots
variable [Arith.EvalRank] (h : IsSlots X r w P)
  (hb : BlocksMatch r (logPrime v.p) (coeff v) (Fits w) (crossLen A X P v))
include h hb

lemma cluster (hc : ClusterCross v j B C s t (b - a)) (hL : B.band.len ≤ logPrime v.p)
    (hB : (B.colored s).mass ≤ w) (hC : (C.colored t).mass ≤ w) :
    A.sp v a b X (P (B.colored s)) ≤ A.sp v a b X (P (C.colored t)) := by
  have mono : Monotone (fun f ↦ A.sp v a b X (P f)) :=
    ((A.spec v).sp_mono ..).comp h.mono
  rcases le_total b a with hab|hab
  · exact A.sp_le_of_ge v hab X _ _
  rcases s.eq_empty_or_nonempty with rfl|hs
  · refine mono (fun z ↦ ?_)
    rw [val, ite_eq_right fun hz ↦ hz.2]
    exact Profile.nonneg _ _
  have hp : 0 < (s.ncard : ℝ) := by exact_mod_cast hs.ncard_pos
  rcases t.eq_empty_or_nonempty with rfl|ht
  · have he := (mul_pos B.pos hp).trans_le hc.thinner
    simp at he

  -- If all pairs are identical the claim is monotonicity.
  let T : Set (F.G × F.G) := {z | z.1 ∈ s ∧ z.2 ∈ t ∧ (j ≠ 0 ∨ z.1 ≠ z.2)}
  by_cases hn : ¬T.Nonempty
  · have only {x y} (hx : x ∈ s) (hy : y ∈ t) : j = 0 ∧ x = y :=
      not_or.mp (fun h ↦ hn ⟨(x, y), hx, hy, h⟩) |>.imp not_not.mp not_not.mp
    obtain ⟨x, hx⟩ := hs
    obtain ⟨y, hy⟩ := ht
    have he : s = t := Set.Subset.antisymm
      (fun _ hz ↦ (only hz hy).2.symm ▸ hy) (fun _ hz ↦ (only hx hz).2 ▸ hx)
    subst t
    exact mono (color_mono ⟨by simpa [(only hx hy).1] using hc.band,
      (le_of_mul_le_mul_right hc.thinner hp)⟩ Set.Subset.rfl)

  -- Apply block criterion at a minimizing pair.
  obtain ⟨z, hz, hmin⟩ := T.exists_min_image (fun z ↦ coeff v j z.1 z.2)
    T.toFinite (not_not.mp hn)
  let k := coeff v j z.1 z.2
  let B' : Box L := { C with band := B.band.shift (j * logPrime v.p) }
  have he := color_mono (show B' ≤ C from ⟨hc.band, le_rfl⟩) (subset_refl t)
  refine le_trans ?_ (mono he)
  apply (h.sp_le_cellar A v _ _ _ _).mpr
  apply Cellar.le_of_m _ (sub_nonneg.mpr hab)
  rw [h.cellar_m]
  have pools_eq (s : Set F.G) : pools ⊥ s.toFinset = s := by
    ext; simp [pools, pool_bot]
  have mt := hb ⊥ B.band.lo B.band.len s.toFinset t.toFinset j B.age C.age k
    B.band.len_pos hL
    (by simp [PoolReps, pool_bot, hs])
    (by simp [PoolReps, pool_bot, ht])
    (by
      simp only [pool_bot, poolCoeff_bot, Set.mem_toFinset, Set.mem_singleton_iff]
      exact fun x hx y hy hne ↦ hmin (x, y) ⟨hx, hy, hne⟩)
    B.pos.le C.pos.le (by simpa only [← Set.ncard_eq_toFinset_card'] using hc.thinner)
  rw [pools_eq, pools_eq, FBand.len, add_sub_cancel,
    show B.band.lo + j * logPrime v.p + (B.band.hi - B.band.lo) =
      B.band.hi + j * logPrime v.p from by ring] at mt
  rw [← Set.ncard_eq_toFinset_card', ← Set.ncard_eq_toFinset_card'] at mt
  specialize mt 0 .zero
  rw [zero_add, zero_add] at mt
  exact mt hB ((Profile.mass_le_mass he).trans hC) _ (sub_nonneg.mpr hab)
    (hc.depth _ hz.1 _ hz.2.1 hz.2.2)

end IsSlots

/-- A whole cluster gets the full duration. -/
lemma clusterCross_full (hc : Cross v.p j B C a b)
    (ht : t.ncard = v.ramIdx ℚ)
    (hm : ∀ x ∈ t, ∀ y ∈ t, x⁻¹ * y ∈ v.inertia ℚ) :
    ClusterCross v (-j) C B t ((· * v.arFrob ℚ ^ j) ⁻¹' t) (b - a) := by
  have he : ((· * v.arFrob ℚ ^ j) ⁻¹' t).ncard = t.ncard :=
    congrArg ENat.toNat (Set.encard_preimage_of_bijective (Equiv.mulRight _).bijective t)
  refine .mk_clusters hc.band ?_ ?_ ?_
  · rw [he]; gcongr; exact hc.age.le
  · intro g hg x hx
    simpa using (matched_frob v j g).trans
      ((matched_zero ..).mpr (hm _ hg _ hx))
  rw [he, ht]
  apply hc.bound.trans
  apply le_of_eq
  have hp : 0 < (v.ramIdx ℚ : ℝ) := by exact_mod_cast v.ramIdx_pos ℚ
  rw [crossDepth, hc.band, FBand.lower, FBand.lower, FBand.shift_lo, Real.exp_add]
  nth_rw 1 [← mul_one (Real.exp B.band.lo)]
  rw [← mul_min_of_nonneg _ _ (Real.exp_pos _).le]
  field_simp

private lemma color_mass (B : Box L) (s : Set F.G) : (B.colored s).mass ≤ B.mass := by
  have h : B.colored s ≤ B.profile := color_mono le_rfl (Set.subset_univ _)
  simpa [Box.mass_profile] using Profile.mass_le_mass h

namespace Aperture
variable [Arith.EvalRank] (h : Aperture A X r w P v) (hs : IsSlots X r w P)
  (hb : BlocksMatch r (logPrime v.p) (coeff v) (Fits w) (crossLen A X P v))
include h hs hb

/-- Crossing with any collection of whole inertia clusters. -/
lemma cross (hc : Cross v.p j B C a b) (hL : C.band.len ≤ logPrime v.p)
    (hw : B.mass ≤ w)
    (ht : ∀ x ∈ t, ∀ y, x⁻¹ * y ∈ v.inertia ℚ → y ∈ t) :
    A.sp v a b X (P (C.colored t)) ≤
      A.sp v a b X (P (B.colored ((· * v.arFrob ℚ ^ j) ⁻¹' t))) := by
  have hC : C.mass ≤ w := by
    refine le_trans ?_ hw
    rw [Box.mass, Box.mass, hc.band, FBand.shift_len]
    exact mul_le_mul_of_nonneg_right hc.age.le B.band.len_pos.le
  let q : F.G → F.G ⧸ v.inertia ℚ := QuotientGroup.mk
  let c i := q ⁻¹' {i}
  let u := (q '' t).toFinset
  have sub (i) (hi : i ∈ u) : c i ⊆ t := by
    obtain ⟨x, hx, rfl⟩ := Set.mem_toFinset.mp hi
    exact fun y hy ↦ ht x hx y (QuotientGroup.eq.mp (Eq.symm hy))
  have e : ⋃ i ∈ u, c i = t := Set.Subset.antisymm
    (Set.iUnion₂_subset sub)
    (fun x hx ↦ Set.mem_iUnion₂.mpr ⟨q x, Set.mem_toFinset.mpr ⟨x, hx, rfl⟩, rfl⟩)
  have step := ((h.orbitSplit hs a b).colors u c C hL
    (fun i _ k _ hne _ hx _ hy he ↦
      hne ((Eq.symm hx).trans ((QuotientGroup.eq.mpr he).trans hy)))
    ((color_mass ..).trans hC)).2
  rw [e] at step
  rw [← step]
  refine Finset.sup_le (fun i hi ↦ ?_)
  have card : (c i).ncard = v.ramIdx ℚ := by
    rw [← Nat.card_coe_set_eq]
    refine (Nat.card_congr (QuotientGroup.preimageMkEquivSubgroupProdSet _ {i})).trans ?_
    rw [Nat.card_prod, v.card_inertia ℚ]
    simp
  have cc := clusterCross_full hc card (fun _ hx _ hy ↦
    QuotientGroup.eq.mp (Eq.trans hx (Eq.symm hy)))
  exact (hs.cluster hb cc hL ((color_mass ..).trans hC)
    ((color_mass ..).trans hw)).trans
      ((A.spec v).sp_mono _ _ _ (hs.mono
        (color_mono le_rfl (Set.preimage_mono (sub i hi)))))

theorem clusterLaw : ClusterLaw A X w P v where
  split f g hw ha := h.orbitSplit hs _ _ hw ha
  spans {a b L} B s hsat hl hw := by
    have e : B.colored s + B.colored sᶜ = B.colored Set.univ := by
      ext x
      by_cases hx : x.2 ∈ s <;> simp [Profile.add_apply, val, hx]
    change _ = A.sp v a b X (P (B.colored Set.univ))
    rw [← e]
    refine (h.orbitSplit hs a b (by rw [e]; exact (color_mass ..).trans hw) ?_).2
    intro x y ho
    rw [val, val]
    split_ifs with hx hy <;> try simp
    have close : |y.1.toAdd - x.1.toAdd| < logPrime v.p := by
      obtain ⟨_, _⟩ := hx.1
      obtain ⟨_, _⟩ := hy.1
      unfold FBand.len at hl
      rw [abs_lt]
      constructor <;> linarith
    have he := hsat _ hx.2 _ (ho.close close).2
    rw [mul_inv_cancel_left] at he
    exact (hy.2 he).elim
  period {a b L t x y d} hd hp he hw := by
    have fit : w = d * (y - x) := hw.trans (by rw [he])
    rw [((h.orbitSplit hs a b).partition hd hp he.le fit.ge).2]
    rw [hs.slot_top, Palette.sp, (A.spec v).sp_top]
    rw [Profile.mass_slab, max_eq_left hd.le, max_eq_left (sub_nonneg.mpr hp.le),
      mul_comm, ← fit]
  cross hc hl hw := h.cross hs hb hc hl hw (t := Set.univ) (fun _ _ _ _ => trivial)
  cross_unram hu {_ _ _ _ _ _} hc hl hw s := h.cross hs hb hc hl hw (by
    rw [← v.card_inertia ℚ, Subgroup.card_eq_one] at hu
    intro x hx y he
    rw [hu, Subgroup.mem_bot, inv_mul_eq_one] at he
    exact he ▸ hx)
  cluster hc hl hB hC := hs.cluster hb hc hl hB hC

end Aperture

theorem apertureTheory_of_evalRank [Arith.EvalRank] : ApertureTheory where
  full := IsSlots.aperture_of_apex
  cluster h hs ha hb := (h.aperture_of_apex hs ha).clusterLaw h hb
  thin {_ _ _ _ _ _ _ _} h hs {_ _ _} _ hM ha {_ _ _} hab hw := h.aperture_thin hs hM ha hab hw

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
