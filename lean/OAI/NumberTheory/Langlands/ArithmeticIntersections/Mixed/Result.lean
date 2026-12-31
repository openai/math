module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.StairAPI
public import OAI.ArithmeticGeometry.Langlands.BranchAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.StairPlan.Assemble
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Request.Shape
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.WordLength
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.WordRefine
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Cover
import OAI.NumberTheory.Langlands.Digit.OrdinaryModel
import OAI.ArithmeticGeometry.Langlands.WordMap

/-!
# Digit staircases: width, lengths and conclusion
-/


noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open ArithmeticGeometry.Langlands


open Digit OrdFrame First Filter
namespace StairPlan.Good

variable [BoxBranchAPI]
variable {p : Nat.Primes} {F K : GField} (le : F ≤ K)
variable {b : StairPlan F p} (g : b.Good)
include g

open AinfOrder

/-- Twisting a motion preserves letterhood and transports its contact with p. -/
theorem twist_motion (u : ℝ) {y} (hy : Thick b.δ y) :
    BoxLetter p (b.moving u y) ∧
      (p.val : AinfOrder p F) ∈ boxSlice p (b.moving u y) ((p:ℚ)^b.rib u*b.δ) := by
  obtain ⟨e,hl⟩ := g.atLoc
  let j := 0 - b.rib u
  have eq : b.moving u y = motion p (sheet p (σ b.ι b.r.g) j) b.r.π (boxPhi p (b.rib u) y) := by
    rw [moving,twist,Request.letter,motion,Request.sheet,map_add,map_mul,map_sub,map_one,
      (BoxBranchAPI.branch ..).phi_idem,map_sub,phi_left,phi_right]
    rfl
  rw [eq]
  have h := map_dvd (boxPhi p (b.rib u)) hy
  rw [boxPhi_boxBracket] at h
  have hp : 0 < (p:ℚ)^b.rib u * b.δ :=
    mul_pos (zpow_pos (by exact_mod_cast p.prop.pos) _) g.thick

  have m := (BoxBranchAPI.sheet hl j).motionInfo hp h
  refine ⟨m.letter, boxSlice_mono _ (dvd_refl _) ?_ (m.p_mem h)⟩
  exact le_mul_of_one_le_left hp.le (by exact_mod_cast Uniform.pos hl)

omit g in
variable (b) in
theorem equation_boxWord (n u i) :
    ∃ N, ∀ x, BoxLetter p x → BoxWord p (b.equation le n u x i) N := by
  let := (GField.incl le).toAlgebra
  exact ⟨_, fun _ hx ↦ ((wordV_boxWord ..).mul (hx.word.pow _)).orderMap _⟩

theorem equation_chain (n u) {x} (hx : BoxLetter p x) :
    Stairs.Chain p (b.equation le n u x) :=
  ⟨fun hij ↦ g.eqn_anti le _ _ _ hij,
    fun i ↦ ((equation_boxWord le b n u i).choose_spec _ hx).cancel_scale⟩

/-! Uniform width. -/

/-- A single lower bound for widths ensuring precision, for any profile ≤ X,
nonnegative score level, and bounded duration. -/
theorem static (X : Profile F.G) (T : ℝ) :
    ∃ C : ℝ, ∀ {o : OrdFrame} (W : Width o), W.Pure p → C < W.w →
      ∀ {Y : Profile F.G}, Y ≤ X → ∀ {s}, 0 ≤ s → ∀ t ∈ Set.Icc 0 T,
        Precise W (slotIdeal b.ι Y (b.vertical s) t) := by
  obtain ⟨c⟩ : Nonempty (Cover p X) := inferInstance
  refine ⟨b.taper.indexAt 0 + c.charge + T / Real.exp c.x,
    fun {o} W pure large {Y} le {s} hs t ht ↦ ?_⟩
  have hs' : b.taper.indexAt s ≤ b.taper.indexAt 0 :=
    (div_le_div_iff_of_pos_right (logP_pos p)).mp (g.idx_anti hs)
  apply (c.smaller le).preciseV b.ι (o.trend_ticks p (le_max_right ..)) pure ht.1
  apply ht.2.trans_lt
  change T < (W.w - b.taper.indexAt s - c.charge) * Real.exp c.x
  rw [← div_lt_iff₀ (Real.exp_pos _)]
  linarith

local notation "H₁" => (b.S+1)*b.H

theorem broad :
    ∃ C : ℝ, ∀ {K : GField} (le : F ≤ K) {o : OrdFrame} (W : Width o),
      W.Pure p → C < W.w → b.Broad le W := by
  choose C hC using fun k h ↦ g.static (b.piece k h 0) (H₁)
  obtain ⟨A,hA⟩ := (Set.finite_range (fun z : b.ks × F.G ↦ C z.1.val z.2)).bddAbove
  refine ⟨A, ?_⟩
  intro K le o W hw large τ ext k hk h s hs t ht
  have bd : C k h ≤ A := hA ⟨(⟨k,hk⟩,h),rfl⟩
  apply Precise.refine le ext
  exact hC k h W hw (bd.trans_lt large)
    (add_le_add (g.base_anti hs.1) (g.fit.choose_spec.leg_antitone k h hs.1))
    hs.1 t ht

omit [BoxBranchAPI] in
theorem c_le (n u i) : b.c n u i ≤ ⌈n.factorial*b.r.a⌉₊ := by
  rw [c,g.mult_eq]
  split
  · exact Nat.sub_le ..
  · exact Nat.zero_le _

/-- A single lower bound for widths ensuring precision for the moving factor.
Here `k` is the exponent available *after* accounting for the static factor. -/
theorem moving_factor {T : ℝ} (hT : 0 ≤ T) :
    ∃ D : ℝ, ∀ {o : OrdFrame} (k : ℕ → ℕ) (w : ℝ),
      o.Trend p (fun n ↦ k n) w → D < w →
      ∀ᶠ n in o.U.f, ∀ y, Thick b.δ y → ∀ u i,
        (p.val : AinfOrder p F) ^ k n ∈
          boxSlice p (b.moving u y ^ b.c n u i) (roundDepth p n.factorial T u) := by
  refine ⟨b.r.a * logP p + T / (Real.exp b.r.x * b.δ), fun {o} k w hk large ↦ ?_⟩
  have hd : 0 < (b.δ:ℝ) := by exact_mod_cast g.thick
  rw [← lt_sub_iff_add_lt', div_lt_iff₀ (by positivity)] at large
  have cost := o.trend_ceil p g.fit.choose_spec.base_pos.le
  filter_upwards [((hk.sub cost).right _).depth_lt large,
    cost.lt hk (sub_pos.mp (pos_of_mul_pos_left (hT.trans_lt large) (by positivity)))]
    with n hn hnk y hy u i
  apply power_hit _ _ _ _ _ (g.twist_motion u hy).2
  · apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    apply le_of_mul_le_mul_left _ (Real.exp_pos u)
    rw [mul_left_comm (Real.exp u) (_ - _), ← mul_assoc (Real.exp u)]
    refine (hn u).le.trans (mul_le_mul ?_ ?_ (by positivity) ?_)
    · exact sub_le_sub_left (Nat.cast_le.mpr (g.c_le ..)) _
    · exact mul_le_mul_of_nonneg_right
        (hits_pow (mem_hits.mpr ((b.rib_iff _ u).mp rfl))).1.le hd.le
    · exact sub_nonneg.mpr ((Nat.cast_le.mpr (g.c_le ..)).trans hnk.le)
  · exact mul_nonneg (zpow_nonneg (by positivity) _) g.thick.le

omit g [BoxBranchAPI] in
private theorem mem_mul {T : Type} [CommRing T] {x y a b z : T}
    (h : a ∈ boxPair x z) (h' : b ∈ boxPair y z) : a*b ∈ boxPair (x*y) z := by
  obtain ⟨r,s,rfl⟩ := mem_boxPair.mp h
  rw [add_mul,mul_assoc]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (boxPair_mul_mem x h'))
    (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (boxPair_right _ _)))

/-- A single lower bound for widths ensuring uniform precision for the staircase. -/
theorem enabled :
    ∃ C : ℝ, ∀ {K : GField} (le : F ≤ K) {o : OrdFrame} (W : Width o),
      W.Pure p → C < W.w → ∀ᶠ n in o.U.f, b.Enabled le W n := by
  let T := b.S * b.H + 1
  have hT : 0 ≤ T := add_nonneg (mul_nonneg (by positivity) g.high.le) zero_le_one
  obtain ⟨A,ha⟩ := g.static (b.base 0) T
  obtain ⟨D,hd⟩ := g.moving_factor hT
  obtain ⟨B,hB⟩ := exists_gt (max 0 A)
  refine ⟨B + max D 0, ?_⟩
  intro K le o W hw large
  obtain ⟨k,e,hk⟩ := hw.exists_trend
  obtain ⟨l,e',hl⟩ := (ppow_pure p B (o := o)).exists_trend
  have ww := ppow_w p (o := o) ((le_max_left ..).trans hB.le)
  rw [ww] at hl
  have stat := ha _ (ppow_pure p B (o := o))
    ((le_max_right ..).trans_lt (ww.symm ▸ hB)) le_rfl le_rfl _ ⟨hT,le_rfl⟩
  rw [← lt_sub_iff_add_lt'] at large
  have hle : ∀ᶠ n in o.U.f, l n ≤ k n :=
    (hl.lt hk (sub_pos.mp ((le_max_right ..).trans_lt large))).mono fun _ h ↦
      Nat.cast_le.mp h.le
  filter_upwards [stat, hd _ _ (hk.nat_sub hl hle) ((le_max_left ..).trans_lt large), hle,
    o.digitScale.tends.eventually (eventually_roundDepth p (lt_add_one _) (lt_add_one T))]
    with n hs hm hlk hr y hy t ht u hu
  refine Stairs.mem_ker.mpr fun i hi ↦ ?_
  have hstat := hs u hu
  rw [e',Nat.cast_pow,slotIdeal] at hstat
  let d := b.depth t n u (i+1)
  have hrd : d ≤ roundDepth p n.factorial T u := by
    apply (Rat.cast_le (K := ℝ)).mp
    apply le_of_mul_le_mul_right _ (logP_pos p)
    refine (g.depth_le ht.1 n u _ hi).trans (le_trans ?_ (hr u).1)
    gcongr
    exact ht.2
  have h : ((W.L n:ℕ) : AinfOrder p F) ∈ boxSlice p
      (b.fixedPart n u i * b.moving u y ^ b.c n u i) d := by
    rw [e,Nat.cast_pow,← Nat.add_sub_of_le hlk,pow_add]
    apply mem_mul
    · exact boxSlice_mono _ (mul_dvd_mul
        (pow_dvd_pow _ (min_le_left ..))
        (word_dvd _ (rollN_mono p _ _ (g.base_anti (g.score_nonneg ..))))) hrd hstat
    · exact boxSlice_mono _ (dvd_refl _) hrd (hm y hy u i)
  have hm := Ideal.mem_map_of_mem (bc p le) h
  rw [map_natCast,boxSlice,boxPair,Ideal.map_span,Set.image_insert_eq,Set.image_singleton,
    boxScale,AlgHom.commutes] at hm
  exact hm

theorem result :
    ∃ C : ℝ, ∀ {K : GField} (le : F ≤ K) {o : OrdFrame} (m : Axes o) (W : Width o),
      W.Pure p → C ≤ W.w → Nonempty (b.Stair le m W) := by
  obtain ⟨A,hA⟩ := g.broad
  obtain ⟨B,hB⟩ := g.enabled
  refine ⟨max A B + 1, ?_⟩
  intro K le o m W hw large
  have h : max A B < W.w := (lt_add_one _).trans_le large
  apply Ready.stair
  exact {
    good := g
    pure := hw
    broad := hA le W hw ((le_max_left ..).trans_lt h)
    chain hy n u := g.equation_chain le n u (g.twist_motion u hy).1
    chain_actual k h n u := g.equation_chain le n u (seed_letter ..)
    same hy hy' n u i q hq := by
      obtain ⟨N,e⟩ := equation_boxWord le b n u i
      simp only [Stairs.len_eq,boxSlice,eqn,
        ((e _ (g.twist_motion u hy).1).intersection hq).length_en,
        ((e _ (g.twist_motion u hy').1).intersection hq).length_en]
      exact ⟨trivial, ENNReal.ofReal_ne_top⟩
    evt := hB le W hw ((le_max_right ..).trans_lt h)
    refineBox τ ext _ _ _ _ := funext fun n ↦ funext fun u ↦ slotIdeal_refine le ext _ _ _ n u
    rad := stepOn_roundRadius p
  }

end StairPlan.Good

public theorem stairAPI [BoxBranchAPI] : StairAPI where
  stair {_ p _} _ g := StairPlan.Good.result (p := ⟨p,Fact.out⟩) g

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
