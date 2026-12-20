module
public import OAI.NumberTheory.BSD.RADCOM.C14.Ridge.Branch
import OAI.NumberTheory.BSD.RADCOM.Cat.Direct.Tensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Cross
import OAI.NumberTheory.BSD.RADCOM.C14.NFlag.Geometry

/-!
# Extension of ridge by offer

Using the branch facts, we thicken a ridge on adjoining an
external register; a bounded invariant offer is folded into its
scores. Specialization by roof lemma and crossing compatibility.
Crown lemma implies the score facts.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Ridge.Wind
open Sheet Coh OAI.NumberTheory.HeckeWeil.AR Drum Filter
open scoped BigOperators

variable {W : Coh} [W.Here] {D : Drum W}
variable {R : Type*} [Fintype R] {rel : Setoid R} {Z : Ridge W R}
variable (z : Z.Good D rel) (h : D.Good) {A : W.C.Ob}
  {x : R → W.G.Back.NFlag} (u : Offer rel A x) {M : ℝ}
  (cap : ∀ r, (x r).InCap (-M) M)

def thicken (Z : Ridge W R) (D : Drum W) (A : W.C.Ob) (x : R → W.G.Back.NFlag) (M : ℝ) :
    Ridge W R where
  M := Z.M + M
  tier r := Z.branch r (x r)
  frac r := distn D Z A (x r) r

include u

theorem cap_exists : ∃ M, 0 ≤ M ∧ ∀ r, (x r).InCap (-M) M := by
  choose a b hb using fun r => (u.test r).simple.inCap
  obtain ⟨M,le⟩ := Finite.exists_le (fun r => max (-(a r)) (b r))
  refine ⟨max 0 M, le_max_left .., fun r => ?_⟩
  have := max_le_iff.mp ((le r).trans (le_max_right 0 M))
  exact (hb r).mono (neg_le.mp this.1) this.2

include z

include cap in
theorem thick_sector (r) :
    (thicken Z D A x M).sector r = rect (Z.sector r) (W.H A).full :=
  b_floor z (u.test r) (cap r) r le_rfl

variable [BackAPI] [BackLocal]

include h cap

theorem thick_here {p : Nat.Primes} {d B w} (hd : 0 ≤ d)
    (dir : Direct ((W.place p).bred d (D.S B w))
      (fun r => D.bar p d B w (Z.sector r B w))) :
    Direct ((W.place p).bred d ((D.extend A).S B w))
      (fun r => (D.extend A).bar p d B w ((thicken Z D A x M).sector r B w)) := by
  let X := (W.place p).bar d A (W.H A).full
  have y : W.BHost A (W.H A).full := ⟨u.register.bundle,le_rfl⟩
  have e (r) : (D.extend A).bar p d B w ((thicken Z D A x M).sector r B w) =
      D.bar p d B w (Z.sector r B w) ⊛ X := by
    rw [thick_sector z u cap, rect_apply]
    exact bar_extend hd _ (reg z r _ B w).toBHost y
  simp_rw [e]
  refine dir.transport (· ⊛ X) (Cut.bot_rmul _) ?_
    (fun _ _ hu hv => (W.extended p).sup_rmul_bar hd (h.bundle_S ..) hu hv y)
    (fun _ _ hu hv => Cut.inf_rmul hu hv ((W.place p).bar_le ..))
  rw [show X = _ from (W.place p).bar_full hd u.register.bundle, S_extend,
    Ob.full_rmul_full, (W.place p).bred_mul hd]

variable [DrumAPI]

omit cap in
theorem branch_cross :
    ∀ᶠ p in cofinite, ∀ ⦃d B C⦄, D.Down p d B C → ∀ w r s,
      ((D.extend A).cross p d B C w).map
        ((D.extend A).bar p d B w (Z.branch r (x r) s B w)) ≤
      (orbit rel r).sup
        (fun r' => (D.extend A).bar p d C w (Z.branch r' (x r') s C w)) := by
  filter_upwards [z.crossing] with p cr d B C down w r s
  unfold Drum.bar
  rw [S_extend, (roof z (u.test r) ..).bar (W.extended p) down.nonneg, Arr.map_finset_sup]
  refine Finset.sup_le fun t _ => ?_
  have y := ((u.test r).free (s-t)).toBHost
  apply (h.cross_product down u.register (reg z ..).toBHost y).trans
  apply (Cut.rmul_mono (cr down w r t) le_rfl).trans
  refine le_trans (Finset.map_sup_below _ (· ⊛ _) (Cut.bot_rmul _)
    (fun _ _ hu hv => (W.extended p).sup_rmul_bar down.nonneg (h.bundle_S C w) hu hv y)
    (Finset.sup_le fun _ _ => (W.place p).bar_le ..)).le ?_
  refine Finset.sup_mono_fun fun r' hr' => ?_
  have rr : rel.r r r' := by classical exact (Finset.mem_filter.mp hr').2
  rw [← (W.extended p).bar_mul down.nonneg (reg z r' t C w).toBHost y,
    u.invariant rr]
  exact (W.extended p).bar_mono down.nonneg
    (b_host z h (u.test r') u.register r' s C w) (z.le_branch t)

theorem thick_good (nn : 0 ≤ M) :
    (thicken Z D A x M).Good (D.extend A) rel where
  nonneg := add_nonneg z.nonneg nn
  anti r := (b_ladder z (u.test r) (cap r) r).anti
  floor r _ le := (b_floor z (u.test r) (cap r) r le).trans (thick_sector z u cap r).symm
  ceil r _ lt := b_ceil z (cap r) r lt
  mesh r := (b_ladder z (u.test r) (cap r) r).mesh _
  frac r := by
    have e := (b_stitched z h (u.test r) u.register r (-(Z.M+M))).frac (h.extend u.register)
    rw [b_floor z (u.test r) (cap r) r le_rfl, sector,
      ((z.stitched r _).cylinder h u.register).frac (h.extend u.register), z.frac] at e
    exact e.symm
  stitched r s := b_stitched z h (u.test r) u.register r s
  tight r s := b_tight z h (u.test r) r s
  low r s := (b_leeward z h (u.test r) u.register r s).low
  direct B w := by
    simp_rw [thick_sector z u cap, rect_apply, S_extend, W.H_mul]
    exact (z.direct B w).tensorRight _
  here := z.here.mono fun p hp mem d hd B w => thick_here z h u cap hd (hp mem d hd B w)
  crossing := (branch_cross z h u).mono fun _ cr _ _ _ down => cr down.of_extend

omit u cap

theorem scores : Z.Scores D rel where
  crown := crown_song z h
  score offer := by
    obtain ⟨M, nn, cap⟩ := cap_exists offer
    exact crown_song (thick_good z h offer cap nn) (h.extend offer.register)
  mean {A x} offer := by
    obtain ⟨M, nn, cap⟩ := cap_exists offer
    rw [crown_mean z]
    apply (crown_mean (thick_good z h offer cap nn)).trans
    have e : (𝔼 r, (x r).mean) = ∑ r, 1 / Fintype.card R * (x r).mean := by
      rw [Finset.expect_eq_sum_div_card, Finset.card_univ, ← Finset.mul_sum,
        one_div_mul_eq_div]
    rw [e, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => pay_branch z h (offer.test r) offer.register r

omit z h

theorem ridgePack : RidgePack where
  scores h z := scores z h

end OAI.NumberTheory.BSD.RADCOM.C14.Ridge.Wind
