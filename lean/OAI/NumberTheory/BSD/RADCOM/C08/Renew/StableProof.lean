module
public import OAI.NumberTheory.BSD.RADCOM.C08.Renew.StableTask
public import OAI.NumberTheory.BSD.RADCOM.C07.D.Local
public import OAI.NumberTheory.BSD.RADCOM.C07.E.Kernel
import OAI.NumberTheory.BSD.RADCOM.C08.Renew.StableHigh
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Split
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Ops.Tensor
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Tensor
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Wt

/-!
# Rank comparison for stable cuts

Apply high-gap comparison at duration corresponding to the low end
of the band, and low-box rate bound at the high end. Taking a limit
gives a bound with factor exp(-band length) at each box.
Finish by band subdivision.
-/
namespace OAI.NumberTheory.BSD.RADCOM.Renew.StableProof
noncomputable section
open Sheet OAI.NumberTheory.HeckeWeil.AR Coh

variable {W : Coh} [W.Here] {S : GoodSet} {G : QGroup}
  {p : Nat.Primes} {d h : ℝ} {B A : Box}
  {C : W.C.Ob} {F : PhaseRF W S G} {Y : Z G → W.G.Cut} {U : Box → ℝ → W.G.Cut}


open Filter Topology PhaseRF Arr

/-- High box for testing. Height tends to zero; duration × mass tends
to infinity; the incoming radix width used for testing is ε⁻¹+1. -/
private theorem choose_high (S : GoodSet) (hh : 0 < B.h)
    {ε δ : ℝ} (hε : 0 < ε) (he : ε < 1) (hδ : 0 < δ) :
    ∃ (p : Nat.Primes) (d : ℝ) (A : Box), p ∈ S ∧ 0 ≤ d ∧ Box.Cross p d B A ∧ A.h ≤ δ ∧
      d ≤ A.lowDepth p (ε⁻¹+1) ∧ ε * (d * A.mass) = (1-ε) * B.nuLo * B.mass := by
  obtain ⟨p, hp, kl⟩ := (S.eventually_mem.and
    ((tendsto_const_nhds (x := ε⁻¹)).div_atTop tendsto_logPrime |>.eventually
      (ge_mem_nhds (show 0 < min (ε*B.h) δ by positivity)))).exists
  obtain ⟨kl, kl'⟩ := le_min_iff.mp kl
  have lp := logPrime_pos p
  let d := logPrime p * B.nuLo * ((1-ε) * B.h)
  obtain ⟨n, hn⟩ : ∃ n : ℤ, d ≤ B.nuLo * Real.exp (n * logPrime p) ∧
      B.nuLo ≤ B.nuLo * Real.exp (n * logPrime p) := by
    have t := ((Real.tendsto_exp_atTop.comp
      (tendsto_intCast_atTop_atTop.atTop_mul_const' lp)).const_mul_atTop' B.nuLo_pos)
    exact (t.eventually ((eventually_ge_atTop d).and (eventually_ge_atTop B.nuLo))).exists
  let A : Box := ⟨B.band.translate (n * logPrime p), ε⁻¹ / logPrime p, by positivity⟩
  rw [← Band.nuLo_translate] at hn
  have kl : A.h ≤ ε * B.h := kl
  have pos := sub_pos.mpr he
  refine ⟨p, d, A, hp, by unfold d; positivity, Box.Aligned.cross ⟨⟨-n, ?_⟩, ?_, ?_⟩, kl', ?_, ?_⟩
  · simp [A, Band.translate_translate]
  · exact kl.trans (mul_le_of_le_one_left hh.le he.le)
  · unfold d
    rw [min_eq_right (show B.nuLo ≤ A.nuLo from hn.2)]
    exact mul_le_mul_of_nonneg_left (by linear_combination kl) (by positivity)
  · rw [Box.lowDepth, show A.h * logPrime p = ε⁻¹ from div_mul_cancel₀ _ lp.ne',
      add_sub_cancel_left, max_eq_left zero_le_one, one_mul]
    exact hn.1
  · simp only [d, A, Box.mass, Band.ell_translate]
    field_simp

private theorem lim_step {s c r k : ℝ}
    (h : ∀ ε ∈ Set.Ioo (0:ℝ) 1, (1-ε)*s*(c-ε) ≤ r*(1+ε) + ε*k) : s*c ≤ r := by
  have t : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa using le_of_tendsto_of_tendsto
    (((tendsto_const_nhds (x := 1) |>.sub t).mul_const s).mul (t.const_sub c))
    (((t.const_add 1).const_mul r).add (t.mul_const k))
    (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun ε => h ε)

variable {x : ℝ → W.G.Cut}

local notation "jc" => W.r C - h
local notation "cyl" => Ob.full (W.η.ob C)

section
variable [EvalTheory] [KernelTheory] [LocalTheory] {R : Rotation (W.evalBase S) G}

private theorem estimate (hr : F.Ready R) (hc : CutSystem F C h Y U)
    (hx : F.Stable B x) (w) (hh : 0 < B.h) {a} (ha : B.ell ≤ a) :
    len (U B w ⊔ x w * cyl) ≤
      W.r (F.fam.S B w) * (W.r C - Real.exp (-a) * jc) + jc * len (x w) := by
  have k : B.nuLo * W.r (F.fam.S B w) * jc ≤
      B.nuHi * (W.r (F.fam.S B w) * W.r C - len (U B w ⊔ x w * cyl) + jc * len (x w)) := by
    apply lim_step (k := W.cutLoss (F.fam.S B w * C).id (U B w) (x w * cyl))
    rintro ε ⟨hε, he⟩
    obtain ⟨δ,pos,gap⟩ := highGap hr hc hx w hε
    obtain ⟨p,d,A,hp,hd,cross,thin,high,mass⟩ := choose_high S hh hε he pos
    have t := StableProof.compare hr.rf hc hx hp hd cross (by positivity) high
      (gap hp hd cross thin)
    have m : ε * (d * W.r (F.fam.S A w)) = (1-ε) * (B.nuLo * W.r (F.fam.S B w)) := by
      rw [hr.rf.rank_S, hr.rf.rank_S]
      linear_combination F.fam.ρ * mass
    rw [← m, show 1 + ε = ε * (ε⁻¹ + 1) by rw [mul_add, mul_inv_cancel₀ hε.ne', mul_one]]
    linear_combination ε * t
  have l : B.nuHi * Real.exp (-a) ≤ B.nuLo := by
    rw [B.nuLo_eq]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ha)) (by positivity)
  apply le_of_mul_le_mul_left _ B.nuHi_pos
  have nn := W.r_nonneg (F.fam.S B w)
  have cn := nonneg hc
  linear_combination k + (W.r (F.fam.S B w) * jc) * l

end

section Split
variable (hf : F.Valid) (hc : CutSystem F C h Y U) (hx : F.Stable B x)
include hf hx

private theorem stable_resCut (A : Box) : F.Stable A (F.fam.resCut B A x) where
  toStable := hf.rf.stable_resCut Set.Subset.rfl S.exists_pair hx.toStable A
  mask w _ hm := by
    unfold Table.resCut
    rw [← map_comp, hf.proj_res B A w hm, map_comp]
    exact map_mono _ (hx.mask w hm)

variable {ι : Type} [Fintype ι] {boxes : ι → Box} (w : ℝ)

/-- On x we also have the reverse splitting inequality thanks to masks. -/
private theorem split_back (hs : B.Split boxes) :
    ∑ i, len (F.fam.resCut B (boxes i) x w) ≤ len (x w) := by
  classical
  let m := fun i => (boxes i).strip (G := G)
  have hm (i) : MeasurableSet (m i) := (boxes i).measurableSet_strip
  let f i := (F.proj B w (m i)).map (x w)
  have le (i) : len (F.fam.resCut B (boxes i) x w) ≤ len (f i) := by
    have k := Arr.len_map_le (W.η.arr (F.fam.res B (boxes i) w)) (f i)
    have := hf.rf
    unfold f m at k
    rwₒ [← map_comp, ← hf.proj_res _ _ _ (hm i), hf.proj_strip, id_comp] at k
    exact k
  have mask := hf.masks B w
  have val (s : Finset ι) : ∑ i ∈ s, len (f i) = len (s.sup f) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sup_empty, Cut.len_bot]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, ih, Finset.sup_insert, Cut.len_sup]
      apply (mask.proj (hm i)).disjoint.mono (map_le_im ..)
      rw [← mask.im_compl (hm i)]
      exact Finset.sup_le fun j hj => (map_le_im ..).trans <|
        mask.im_mono (hm j) (hm i).compl
          (hs.part.disj (show i ≠ j from by rintro rfl; contradiction)).disjoint_strip.symm.subset_compl_right
  refine (Finset.sum_le_sum fun i _ => le i).trans ?_
  rw [val]
  exact len_mono (Finset.sup_le fun i _ => hx.mask w (hm i))

include hc
private theorem split (hs : B.Split boxes) :
    len (U B w ⊔ x w * cyl) ≤
      ∑ i, len (U (boxes i) w ⊔ F.fam.resCut B (boxes i) x w * cyl) := by
  let s u := U B u ⊔ x u * cyl
  have u := (hc.stable B).reg w
  have v := (hx.reg w).mul hc.coeff.bundle.reg_full
  refine ((hf.rf.right hc.coeff).len_split (x := s) hs (u.sup v)).trans ?_
  apply Finset.sum_le_sum
  intro i _
  have := (hx.reg w).le
  have := hf.rf
  unfold Table.resCut s
  rwₒ [Arr.map_sup, hc.res (hs.le i), Table.res_right, W.η.arr_mulT, W.η.arr_idT, map_mul_id]

end Split

private theorem stable [EvalTheory] [KernelTheory] [LocalTheory] {R : Rotation (W.evalBase S) G}
    (hr : F.Ready R) (hc : CutSystem F C h Y U)
    (hx : F.Stable B x) (w) :
    len (x w) * h ≤ len (U B w ⊓ x w * cyl) := by
  rcases B.h_nonneg.eq_or_lt with e|pos
  · have le : len (x w) ≤ W.r (F.fam.S B w) := len_mono (hx.reg w).le
    rw [hr.rf.rank_S, Box.mass, ← e, zero_mul, mul_zero] at le
    rw [le.antisymm (Cut.len_nonneg _), zero_mul]
    exact Cut.len_nonneg _
  have k : len (U B w ⊔ x w * cyl) ≤ W.r (F.fam.S B w)*h + jc*len (x w) := by
    have t : Tendsto (fun a : ℝ => W.r C - Real.exp (-a) * jc) (𝓝[>] 0) (𝓝 h) := by
      have i : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa using (i.neg.rexp.mul_const jc).const_sub (W.r C)
    apply ge_of_tendsto ((t.const_mul _).add_const _)
    filter_upwards [self_mem_nhdsWithin] with a ha
    obtain ⟨ι,inst,g,part,mesh⟩ := B.band.exists_subdivision_fine (δ := a) ha
    let A i := B.withBand (g i)
    have s : B.Split A := Box.split_withBand part
    apply (split hr.toValid hc hx w s).trans
    apply le_trans (Finset.sum_le_sum fun i _ =>
      estimate hr hc (stable_resCut hr.toValid hx (A i)) w pos (mesh i))
    simp_rw [hr.rf.rank_S]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, s.sum_mass, ← Finset.mul_sum]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (split_back hr.toValid hx w s) (nonneg hc))
  rw [eq_sub_of_add_eq (len_val ..), hc.len_U, Cut.len_mul (hx.reg w).le le_rfl, show len cyl = W.r C from rfl]
  linear_combination k

public theorem stableRankTheory [KernelTheory] [LocalTheory] : StableRankTheory where
  le hr _ _ _ _ hc := stable hr hc

end
end OAI.NumberTheory.BSD.RADCOM.Renew.StableProof
