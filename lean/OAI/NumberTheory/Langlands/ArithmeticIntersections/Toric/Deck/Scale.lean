module

public import OAI.ArithmeticGeometry.Langlands.BranchAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.WidthAPI
public import OAI.NumberTheory.Langlands.DiscriminantBound
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck.Bid
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck.Face

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck.Gauge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Cyclo
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Survey.Measure
import OAI.NumberTheory.Langlands.RamPrimes
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Estimates in survey indices

Proposed orchard supports all needed search labels at zero site
height, with root discriminant low enough for the spiking budget.
-/

noncomputable section

open OAI.ArithmeticGeometry.Langlands

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck
open Axis First _root_.NumberField
open scoped Ac


open Real Price Filter Search _root_.Topology

variable {g n : ℕ}

def orderK (g n : ℕ) := Search.B n * (4 + 100 * (g+1) * 2)
def orchard (E : GField) (g n : ℕ) := E ⊔ DyadRoot.cyclo (orderK g n)

lemma orderK_eq (g n : ℕ) :
    2 ^ orderK g n = N n ^ (4 + 100 * (g+1) * 2) := by
  rw [orderK,pow_mul,N_eq]

open Survey

section
variable {p : Cfg g n} (s : Size p)
include s

lemma entropy_le (i : Fin g) {a : ℝ} (ha : 0 < a) :
    entropy a (a * p.v i.succ) ≤ 5*a / Z n := by
  have z : 0 < Z n := Zp
  have e := s.v_bounds i
  have vp : 0 < p.v i.succ := (by positivity : 0 < 1/Z n^4).trans_le e.1
  have h := log_le_log (by positivity : 0 < a/(a*p.v i.succ))
    (show a/(a*p.v i.succ) ≤ Z n^4 from by
      field_simp
      simpa [mul_comm] using (div_le_iff₀ (by positivity)).mp e.1)
  rw [log_pow] at h
  calc entropy a (a * p.v i.succ)
      ≤ a * p.v i.succ * (5*Z n) :=
        mul_le_mul_of_nonneg_left (by linarith [log_le_sub_one_of_pos z]) (by positivity)
    _ ≤ a * (1/Z n^3) * (5*Z n) := by gcongr; exact e.2
    _ ≤ _ := by field_simp; exact Z1

omit s in
lemma rd_le {F : GField} (rd : log (rootDiscr F) ≤ Z n ^ 2) (p : Cfg g n) :
    max (rate F p.δ) 0 ≤ 201 * Z n ^ 2 := by
  refine max_le ?_ (by positivity)
  have b := log_le_sub_one_of_pos (div_pos (by norm_num : (0:ℝ) < 2) p.δ_pos)
  have z := Zp (n := n)
  have lt := p.s_pos 0
  have c : 2 / p.δ ≤ 2 * Z n ^ 2 := by
    change 2 / (p.s 0 / Z n ^ 2) ≤ _
    field_simp
    exact Size.one ..
  unfold rate
  linarith [sq_nonneg (Z n)]

end

def constant (W : Width g) (E : GField) (a : Vec g) :=
  (∑ i, 5*a i) + W.w * E.d * 201


variable {E F : GField} {W : Width g} {a : Vec g}

lemma gauge_of {p : Cfg g n} {V : Ax g → ℝ}
    (ha : Pos a) (hw : 0 < W.w)
    (rd : log (rootDiscr F) ≤ Z n ^ 2)
    (s : Size p) (t : Bench.Tiny p (W.w * E.d))
    (slack : constant W E a + 2*W.w < W.w * (tolerance n * Z n))
    (small : ∀ i, W.w * E.d ≤ a i * Z n)
    (pivot : ∀ i : Fin g, 1 ≤ a i * V i.succ * Z n)
    (mask : ∀ i, 2 ≤ a i * Z n) :
    Gauge W E F a p V := by
  have z : 0 < Z n := Zp
  refine ⟨ha,hw,t,?_,fun i => ?_, fun i => (div_le_iff₀ z).mpr (pivot i), fun i => ?_⟩
  · have fee :
        amount W E F a p ≤ W.w + constant W E a / Z n := by
      rw [constant,add_div,← add_assoc, Finset.sum_div]
      refine add_le_add (add_le_add le_rfl (Finset.sum_le_sum fun i _ => entropy_le s i (ha i))) ?_
      calc
        _ ≤ W.w * E.d * (1/Z n^5) * (201*Z n^2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left s.age_le t.wpos.le) (rd_le rd p)
            (le_max_right ..) (mul_nonneg t.wpos.le (by positivity))
        _ ≤ _ := by
          rw [mul_div_assoc (W.w * E.d), mul_assoc]
          apply mul_le_mul_of_nonneg_left _ t.wpos.le
          field_simp
          exact one_le_pow₀ Z1
    rw [← lt_inv_mul_iff₀ (exp_pos _), ← exp_neg]
    refine fee.trans_lt (lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right
      (add_one_le_exp _) (mul_nonneg hw.le (by linarith [t.t]))))
    have err : 2*p.δ*Z n * (W.w*(1+tolerance n)) ≤ 1*(W.w*2) :=
      mul_le_mul ((le_div_iff₀ z).mp t.delta)
        (mul_le_mul_of_nonneg_left (by linarith [t.tsmall]) hw.le)
        (mul_nonneg hw.le (by linarith [t.t])) zero_le_one
    rw [← lt_sub_iff_add_lt',div_lt_iff₀ z]
    linarith only [slack,err]
  · calc W.w * E.d * p.y0
        ≤ (a i * Z n) * (1/Z n^5) :=
          mul_le_mul (small i) s.age_le (p.y0_pos t.cpos).le (t.wpos.le.trans (small i))
      _ = a i * (1/Z n^4) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (s.v_bounds i).1 (ha i).le
  · rw [div_le_iff₀ z,mul_right_comm]
    exact (by norm_num : (1:ℝ) ≤ 2 * (1/2)).trans (mul_le_mul (mask i)
      (by linarith [t.meter i.succ,t.tsmall]) (by norm_num)
      (mul_nonneg (ha i).le z.le))


variable [PNT.DiscBound]

lemma rd_eventually (E : GField) (g : ℕ) :
    ∀ᶠ n in atTop, log (rootDiscr (orchard E g n)) ≤ Z n ^ 2 := by
  have hu : UnramifiedOutside E (finite_ramPrimes E).toFinset := by
    intro v hv w eq
    rw [Set.Finite.mem_toFinset,notMem_ramPrimes] at hv
    apply hv
    rw [← eq,w.p_restrict]
  obtain ⟨C,h⟩ := DyadRoot.rootDiscr_sup_cyclo_le_of_unram E hu
  let d := 4 + 100 * (g+1) * 2
  filter_upwards [Z_large.eventually (eventually_ge_atTop C),
    Z_large.eventually (eventually_ge_atTop (d+1:ℝ))] with n hc hd
  apply (h _).trans
  rw [show (2:ℝ) ^ orderK g n = Z n ^ d from by exact_mod_cast orderK_eq g n, log_pow]
  have z : 0 < Z n := Zp
  calc
    _ ≤ d * Z n + Z n := add_le_add (mul_le_mul_of_nonneg_left
         (by linarith [log_le_sub_one_of_pos z]) (by positivity)) hc
    _ = (d+1:ℝ) * Z n := by ring
    _ ≤ _ := by rw [sq]; gcongr

lemma gauge_eventually (E : GField) (ha : Pos a) (hw : 0 < W.w)
    {V : Ax g → ℝ} (hv : ∀ i, 0 < V i) :
    ∀ᶠ x in (fuel g).W.f, Gauge W E (orchard E g x.2) a ((fuel g).cfg x) V := by
  have aux : ∀ᶠ n in atTop, ∀ i, W.w * E.d ≤ a i * Z n ∧
      1 ≤ a i * V i.succ * Z n ∧ 2 ≤ a i * Z n := by
    rw [eventually_all]
    intro i
    have tend := Z_large.const_mul_atTop (ha i)
    exact (tend.eventually (eventually_ge_atTop _)).and
      (((Z_large.const_mul_atTop (mul_pos (ha i) (hv i.succ))).eventually (eventually_ge_atTop _)).and
        (tend.eventually (eventually_ge_atTop _)))
  filter_upwards [sizes g, tiny g (mul_pos hw (show 0 < (E.d:ℝ) from by exact_mod_cast E.d_pos)),
    (indices g).eventually (rd_eventually E g), (indices g).eventually aux, (indices g).eventually
      ((tolerance_large.const_mul_atTop hw).eventually
        (eventually_gt_atTop (constant W E a + 2*W.w)))] with x s t rd clip slack
  exact gauge_of ha hw rd s t slack (fun i => (clip i).1) (fun i => (clip i).2.1)
    (fun i => (clip i).2.2)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck
open Axis First Filter Search

variable {g n : ℕ}

abbrev Seeds (g n : ℕ) := DyadRoot.grid (orderK g n)

def seeds (i : Fin g) : Search.Lab g n i.succ ≃ Seeds g n := by
  apply Classical.choice
  have h := DyadRoot.card_grid (orderK g n)
  rw [orderK_eq] at h
  have := N_pos n
  have : Finite (Seeds g n) := Nat.finite_of_card_ne_zero (by rw [Seeds,h]; positivity)
  let := Fintype.ofFinite (Seeds g n)
  rw [← Fintype.card_eq,← Nat.card_eq_fintype_card (α := Seeds g n)]
  rw [Seeds,h]
  simp [Search.Lab,Θ,Search.copies,Search.T_eq]
  ring

variable {τ : PlaceTower} {E : GField}

def fruit (E) (z : Seeds g n) : Point (orchard E g n) :=
  ⟨(Site.ofDyad z).apple,
    (Apple.over_site.mpr (Site.over_ofDyad.mpr (DyadRoot.over_cyclo z.prop))).mono le_sup_right⟩

lemma fruit_inj : Function.Injective (fruit (g := g) (n := n) E) :=
  fun _ _ h => Subtype.ext (Site.ofDyad_injective (Site.apple_injective (congrArg Subtype.val h)))

def rotate {F : GField} (d : F.G) (p : Point F) : Point F :=
  ⟨twist d p, (actual_over (g := 1) (P := fun _ => p) (fun _ => p.2) d 0)⟩


lemma fruit_rotate (d : (orchard E g n).G) (z : Seeds g n) :
    rotate d (fruit E z) ∈ Set.range (fruit E) := by
  let σ := ((orchard E g n).surjective_proj d).choose
  refine ⟨⟨_,(DyadRoot.galois_mem_grid σ).mpr z.prop⟩,Subtype.ext ?_⟩
  change _ = Apple.galois σ (Site.ofDyad z).apple
  rw [Apple.galois_site]
  rfl

lemma inc : E ≤ orchard E g n := le_sup_left

def bench (M : Press g τ) (W : Width g) (a : Vec g) (n : ℕ) (c : E.G) :
    Bench g n (Point (orchard E g n)) (Cut M W a (orchard E g n)) where
  P := yard M W a inc c
  site i := fruit E ∘ seeds i
  opp _ := ⟨.origin, Apple.over_origin⟩

def survey (M : Press g τ) (W : Width g) (a : Vec g) (E : GField)
    [Issued M] : Survey M E (axes a) W g :=
  fun n => ⟨_,inc, ((power M).amp inc).some,_,bench M W a n⟩

variable {M : Press g τ} {W : Width g} {a : Vec g} {c : E.G}

lemma marked {p} :
    (bench M W a n c).Marked p ↔ ∀ i, p i ∈ Set.range (fruit E) := by
  simp only [Bench.Marked,bench,Set.range_comp,Equiv.range_eq_univ, Set.image_univ]

variable [Issued M] [BoxBranchAPI] [ScoutTheory]

lemma yard_pitch {F : GField} {e : E ≤ F}
    (r : Port τ F) (hr : Clear r) (ha : Pos a) (hw : 0 < W.w)
    {B : Pave.Block} (good : B.Good (W.w * E.d))
    (p : Fin g → Point F) {v : Vec g} (hv : 0 ≤ v)
    {ε} (hε : 0 < ε)
    (rot : c * GField.res e r.frob = 1) :
    M.Match r.n r.v (B.h * Real.exp B.x * r.log) ε
      ((yard M W a e c).simplex B p v)
      ((yard M W a e 1).simplex {B with x := B.x + r.log} (rotate r.frob⁻¹ ∘ p) v) := by
  obtain ⟨I,h,rfl⟩ := to_blk good.ℓ_pos good.short
  obtain ⟨hh,fi⟩ := blk_good.mp good
  have lp : 0 < r.log := Digit.logP_pos _
  have pos := mul_pos (Real.exp_pos I.lo) lp
  rw [show ({blk I h with x := _} : Pave.Block) = blk (I.shift r.log) h from by simp [blk],
    mul_assoc]
  refine Machine.Match.mono ?_ (mul_pos hh pos).le hε.le
  refine Signal.matches' ?_ hr ha hw hv pos hh fi rot.symm
  refine .pitch 1 (by simp) (by simp) ?_ ?_
  · rw [show markOf _ = actual r.frob⁻¹ (markOf p) from rfl,
      ← actual_mul (markOver p), mul_inv_cancel]
    exact funext fun i => twist_one (markOver p i)
  · simp [blk,min_eq_left (le_add_of_nonneg_right lp.le)]

lemma plot_valid (ha : Pos a) (hw : 0 < W.w) : (survey M W a E n).Valid where
  bench c := {
    toValid := yard_valid ha hw
    inj i := fruit_inj.comp (seeds i).injective
    spare i := by
      rintro ⟨z,h⟩
      have ne : Site.ofDyad (seeds i z) = Site.origin :=
        Site.apple_injective (congrArg Subtype.val h)
      cases ne }
  rect c d _ := ((survey M W a E n).album.refine_slot (Pave.Block.profile_step c)).symm
  priced c d good p r hr := ⟨_,yard_price ha hw good (show Fin g → Point _ from p) hr
    (depth_self ha) (fun _ => .inl rfl)⟩
  pitch := by
    obtain ⟨k,f⟩ := τ.cofinal (orchard E g n)
    refine ⟨k, inc.trans f, fun c B good p v hv ε hε => ?_⟩
    change Fin g → Point (orchard E g n) at p
    filter_upwards [eventually_clear f] with z hr rot
    let r : Port τ (orchard E g n) := ⟨k,f,z⟩
    have turn : c * GField.res inc r.frob = 1 := by
      rw [frob_eq r hr, GField.res_res]
      exact rot
    refine ⟨_,fun _ hp => ?_, yard_pitch r hr ha hw good p hv hε turn⟩
    refine marked.mpr fun i => ?_
    obtain ⟨z',hz⟩ := marked.mp hp i
    rw [Function.comp_apply,← hz]
    exact fruit_rotate _ _

theorem survey_valid [PNT.DiscBound] (ha : Pos a) (hw : 0 < W.w) :
    (survey M W a E).Valid where
  plot := Eventually.of_forall fun _ => plot_valid ha hw
  budget := by
    filter_upwards [gauge_eventually E ha hw (fun _ => (zero_lt_one' ℝ))] with x G X t h k
    refine G.budget (D := bench M W a x.2 (1 : E.G)) rfl t ?_ k
    intro i
    obtain ⟨z,hz⟩ := marked.mp h i
    rw [← hz]
    exact (Apple.height_site _).trans (Site.height_ofDyad _)
  extra V r hv hr := by
    filter_upwards [gauge_eventually E ha hw hv] with x G
    exact G.fuel (D := bench M W a x.2 (1 : E.G)) rfl hv hr

omit [ScoutTheory] in
theorem survey_tested (ha : Pos a) (hw : 0 < W.w)
    {B : Pave.Block} (good : B.Good (W.w * E.d))
    (p : Fin g → Point E) {v : Vec g} (hv : 0 ≤ v) :
    (survey M W a E).Tested ((homeYard M W a c).simplex B p v) :=
  ⟨c, B, v, good, hv, Eventually.of_forall fun n =>
    ⟨_,up_home (survey M W a E n).album ha hw good p hv⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck
open Axis First

public theorem bid_theory [PNT.DiscBound] [BoxBranchAPI] [ScoutTheory] : BidAPI where
  bid {g τ M W a B} _ _ offer full paid k ha hw {r} hr := by
    let : Powered M := ⟨full⟩
    let : Issued M := ⟨paid⟩
    obtain ⟨X,D,u,test⟩ := offer.survey (survey M W a (τ.K k)) (area_pos ha) hw
      (survey_valid ha hw) r hr
    refine ⟨X,D,u,fun c I P hp v hv h => ?_⟩
    rcases le_or_gt h 0 with h0|h0
    · rw [cone_zero hv h0]
      exact ⟨_,D.zero⟩
    revert I
    refine fit_induct (F := τ.K k) (h := h) hw (fun I e => ?_) ?_
    · let p : Fin g → Point (τ.K k) := fun i => ⟨_,hp i⟩
      obtain ⟨_,mate⟩ := test _ (survey_tested (c := c) ha hw (blk_good.mpr ⟨h0,e⟩) p
        (ratio_nonneg h0 ha hv))
      rw [show P = markOf p from rfl, cone_home ha hw h0 e p hv]
      exact ⟨_,mate.scale h⟩
    · rintro I J K z ⟨_,x⟩ ⟨_,y⟩
      rw [cone_split hv z]
      exact ⟨_,x.sup y⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck
