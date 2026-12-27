module
import Mathlib.Analysis.PSeries

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.OneTwist.OneTwist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.L
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Chebotarev
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Degree
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Partition
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldFactor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGlobal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal

/-!
# Ignoring primes of Dirichlet density zero in the Frobenius density test
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.OneTwist
open scoped Classical RepNotation
open _root_.Representation Representation Function Module

namespace Density
open BSD BSD.Common Filter Set Topology
open Real (exp log)

abbrev Q := Nat.Primes
def x (p : Q) := log p.val
def chunk (p : Q) := ⌊x p⌋₊
def cost (s : ℝ) (p : Q) := (p.val : ℝ) ^ (-s)
def vol (p : Q) := x p / p.val
def subtotal (f : Q → ℝ) (n : ℕ) := ∑' p, {p | chunk p = n}.indicator f p

lemma pos (p : Q) : 0 < (p.val : ℝ) := by exact_mod_cast p.prop.pos
lemma xmin (p : Q) : 1/2 ≤ x p := by
  apply le_trans _ (Real.log_le_log (by norm_num : (0:ℝ) < 2)
    (show 2 ≤ (p.val : ℝ) by exact_mod_cast p.prop.two_le))
  have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  linarith
lemma chunk_eq (p : Q) (n : ℕ) : chunk p = n ↔ n ≤ x p ∧ x p < n + 1 :=
  Nat.floor_eq_iff (le_trans (by norm_num) (xmin p))

variable {s : ℝ}

lemma cost_pos (p) : 0 < cost s p := Real.rpow_pos_of_pos (pos _) _

lemma series (hs : 1 < s) : Summable (cost s) :=
  (Real.summable_nat_rpow.mpr (neg_lt_neg hs)).comp_injective Subtype.val_injective

lemma bills (S : Set Q) (hs : 1 < s) :
    HasSum (subtotal (S.indicator (cost s))) (mass S s) :=
  (((series hs).indicator S).hasSum.tsum_fiberwise chunk).congr_fun
    fun _ => (tsum_subtype _ _).symm

lemma univ_pos (hs : 1 < s) : 0 < mass univ s := by
  rw [mass, Set.indicator_univ]
  exact (series hs).tsum_pos (fun _ => (cost_pos _).le) ⟨2,Nat.prime_two⟩ (cost_pos _)

def price (s : ℝ) (p : Q) := x p * exp (x p * (s - 1))
def cap (d : ℕ) := (1 + 2*(d+1:ℝ)) * exp (d+1:ℝ)

lemma cap_pos (d) : 0 < cap d := by unfold cap; positivity

lemma volume (p : Q) : vol p = price s p * cost s p := by
  unfold vol price cost x
  rw [Real.rpow_def_of_pos (pos _), mul_assoc, ← Real.exp_add,
    show log p.val * (s-1) + log p.val * -s = -log p.val by ring,
    Real.exp_neg, Real.exp_log (pos _), div_eq_mul_inv]

lemma price_le (hs : 1 < s) (lt : s < 2)
    {p q : Q} {d} (h : chunk q = chunk p + d) :
    price s q ≤ cap d * price s p := by
  have hq := ((chunk_eq _ _).mp h).2
  rw [Nat.cast_add] at hq
  have hqp : x q - x p ≤ d + 1 := by
    linarith [((chunk_eq p _).mp rfl).1]
  unfold price cap
  rw [mul_mul_mul_comm, ← Real.exp_add]
  apply mul_le_mul _ _ (Real.exp_pos _).le
  · exact mul_nonneg (by positivity) (le_trans (by norm_num) (xmin _))
  · nlinarith [mul_nonneg (sub_nonneg.mpr (xmin p)) (show (0:ℝ) ≤ d+1 by positivity)]
  · apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (show (0:ℝ) ≤ d+1 by positivity) (sub_nonneg.mpr lt.le)]

lemma chunk_sum (f : Q → ℝ) (n : ℕ) : Summable ({p | chunk p = n}.indicator f) :=
  summable_of_hasFiniteSupport ((P1.finite_place_log_le ℚ (n+1)).subset fun _ h =>
    have e := support_indicator_subset h
    ((chunk_eq _ _).mp e).2.le)

lemma exchange (S : Set Q) (hs : 1 < s) (lt : s < 2) (d n : ℕ) :
    subtotal (cost s) n * subtotal (S.indicator vol) (n+d) ≤
      subtotal vol n * (cap d * subtotal (S.indicator (cost s)) (n+d)) := by
  unfold subtotal
  rw [← tsum_mul_right, ← tsum_mul_right]
  refine Summable.tsum_le_tsum (fun p => ?_) ((chunk_sum _ _).mul_right _) ((chunk_sum _ _).mul_right _)
  by_cases hp : p ∈ {p | chunk p = n}
  · rw [indicator_of_mem hp, indicator_of_mem hp,
      ← tsum_mul_left, ← mul_assoc, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun q => ?_) ((chunk_sum _ _).mul_left _) ((chunk_sum _ _).mul_left _)
    by_cases hq : q ∈ {p | chunk p = n+d}
    · rw [indicator_of_mem hq, indicator_of_mem hq]
      by_cases h : q ∈ S
      · rw [indicator_of_mem h, indicator_of_mem h]
        change chunk p = n at hp
        subst n
        calc
          _ = price s q * (cost s p * cost s q) := by rw [volume (s := s)]; ring
          _ ≤ (cap d * price s p) * (cost s p * cost s q) :=
            mul_le_mul_of_nonneg_right (price_le hs lt hq) (mul_nonneg (cost_pos _).le (cost_pos _).le)
          _ = _ := by rw [volume (s := s)]; ring
      · simp [h]
    · rw [indicator_of_notMem hq, indicator_of_notMem hq, mul_zero, mul_zero]
  · rw [indicator_of_notMem hp, indicator_of_notMem hp, zero_mul, zero_mul]

lemma no_lower {B : Set Q} (zero : Tendsto (fun s => mass B s / mass univ s) (𝓝[>] 1) (𝓝 0))
    {a} (ha : 0 < a) (lo : ∀ᶠ n in atTop, a ≤ subtotal (B.indicator vol) n)
    (hi : BddAbove (range (subtotal vol))) : False := by
  obtain ⟨b,hb⟩ := hi
  obtain ⟨d,hd⟩ := eventually_atTop.mp lo
  let c := max 1 b * cap d
  have cp : 0 < c := mul_pos (by positivity) (cap_pos d)
  obtain ⟨s,contra,hs,lt⟩ := ((zero.eventually
    (gt_mem_nhds (div_pos ha cp))).and (Ioo_mem_nhdsGT (by norm_num : (1:ℝ)<2))).exists
  apply ((div_lt_div_iff₀ (univ_pos hs) cp).mp contra).not_ge
  have h := bills univ hs
  rw [indicator_univ] at h
  rw [← h.tsum_eq, ← (bills B hs).tsum_eq, mul_comm _ c, mul_comm a,
    ← tsum_mul_right, ← tsum_mul_left]

  have nn (n) : 0 ≤ subtotal (B.indicator (cost s)) n :=
    tsum_nonneg (indicator_nonneg fun _ _ => indicator_nonneg (fun _ _ => (cost_pos _).le) _)
  refine Summable.tsum_le_tsum_of_inj (· + d) (add_left_injective _)
    (fun n _ => mul_nonneg cp.le (nn n)) (fun n => ?_) (h.summable.mul_right _)
    ((bills B hs).summable.mul_left _)
  apply (mul_le_mul_of_nonneg_left (hd (n+d) (by omega)) (tsum_nonneg
    (indicator_nonneg fun _ _ => (cost_pos _).le))).trans
  apply (exchange B hs lt d n).trans
  rw [← mul_assoc]
  gcongr

  · exact nn _
  · exact mul_le_mul_of_nonneg_right ((hb (mem_range_self n)).trans (le_max_right _ _)) (cap_pos d).le

variable {L : Type} [Field L] [NumberField L] [Places L]

def charge (w : FPlace L) := w.localDegree / (finrank ℚ L : ℝ)
def total (P : Set (FPlace L)) (n : ℕ) :=
  ∑' w, {w | chunk w.p = n ∧ w ∈ P}.indicator (fun w => charge w * vol w.p) w

lemma total_sum (P : Set (FPlace L)) (n : ℕ) :
    Summable ({w | chunk w.p = n ∧ w ∈ P}.indicator (fun w => charge w * vol w.p)) :=
  summable_of_hasFiniteSupport ((P1.finite_place_log_le L (n+1)).subset fun _ h =>
    have e := support_indicator_subset h
    ((chunk_eq _ _).mp e.1).2.le)

lemma mono {P P' : Set (FPlace L)} (le : P ⊆ P') (n) : total P n ≤ total P' n := by
  refine Summable.tsum_le_tsum ?_ (total_sum _ _) (total_sum _ _)
  refine indicator_le_indicator_of_subset (fun _ h => ⟨h.1,le h.2⟩) ?_

  intro w
  exact mul_nonneg (by unfold charge; positivity)
    (div_nonneg (le_trans (by norm_num) (xmin _)) (pos _).le)

variable (L) in
lemma downstairs (S : Set Q) (n) :
    total (L := L) {w | w.p ∈ S} n = subtotal (S.indicator vol) n := by
  rw [total, ← ((total_sum _ _).hasSum.tsum_fiberwise (FPlace.below ℚ)).tsum_eq]
  unfold subtotal
  refine tsum_congr (fun v => ?_)
  let := Fintype.ofFinite {w : FPlace L // w.below ℚ = v}
  have rate : ∑' w : {w : FPlace L // w.below ℚ = v}, charge w.val = 1 := by
    unfold charge
    rw [tsum_fintype, ← Finset.sum_div, ← Nat.cast_sum, v.sum_localDegree L,
      FPlace.localDegree_rat, one_mul, div_self]
    exact_mod_cast (Module.finrank_pos (R:=ℚ) (M:=L)).ne'
  conv_rhs => rw [← one_mul (_root_.Set.indicator _ _ _), ← rate, ← tsum_mul_right]
  refine tsum_congr fun w => ?_
  have e : w.val.p = (v : Q) := (w.val.below_rat).symm.trans w.property
  simp [indicator, e, ite_and]

variable [IsGalois ℚ L]
lemma limit {S : Set Q} (hS : S ∈ cofinite) (g : Gal(L/ℚ)) :
    Tendsto (total {w | w.p ∈ S ∧ w.frobOver ℚ = g}) atTop (𝓝 (1 / finrank ℚ L)) := by
  have h := (P1.chebotarev_log hS g zero_le_one).comp tendsto_natCast_atTop_atTop
  rw [sub_zero] at h
  refine h.congr fun n => tsum_congr fun w => ?_
  have : log w.p.val - n ∈ Ico (0 : ℝ) 1 ↔ chunk w.p = n := by
    rw [chunk_eq, mem_Ico, sub_nonneg, sub_lt_iff_lt_add, add_comm]
    rfl
  simp only [_root_.Set.mem_ofPred, and_assoc, indicator, this, charge, vol, x, ← mul_div_assoc, and_comm, and_left_comm]

lemma upper : BddAbove (range (subtotal vol)) := by
  have h := (limit (univ_mem (f := cofinite)) (1 : Gal(ℚ/ℚ))).bddAbove_range
  suffices subtotal vol = total {w : FPlace ℚ | w.p ∈ univ ∧ w.frobOver ℚ = 1} by rwa [this]
  ext n
  have eq (w : FPlace ℚ) : w.frobOver ℚ = 1 := Subsingleton.elim _ _
  simpa [eq] using (downstairs ℚ univ n).symm

variable {B : Set Q} (zero : Tendsto (fun s => mass B s / mass univ s) (𝓝[>] 1) (𝓝 0))
include zero

lemma class_prime (g : Gal(L/ℚ)) {S : Set Q} (h : S ∈ cofinite) :
    ∃ w : FPlace L, w.p ∈ S ∧ w.frobOver ℚ = g ∧ w.p ∉ B := by
  by_contra! h'
  obtain ⟨a,ha,lt⟩ := exists_between (one_div_pos.mpr
    (show (0:ℝ) < finrank ℚ L by exact_mod_cast finrank_pos))
  refine no_lower zero ha ?_ upper
  filter_upwards [(limit h g).eventually (lt_mem_nhds lt)] with n hn
  rw [← downstairs L]
  exact hn.le.trans (mono (fun w hw => h' w hw.1 hw.2) n)

/- As in OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Density.Density, now ignoring B. -/
open GalAbs

lemma class_frob (i : L →ₐ[ℚ] AlgebraicClosure ℚ) (g : Gal(L/ℚ)) {P : Q → Prop}
    (h : ∀ᶠ q in cofinite, P q) :
    ∃ q, P q ∧ q ∉ B ∧ ∃ u, quotient i (u * (ratPlace q).arithFrob * u⁻¹) = g := by
  obtain ⟨w,⟨hw,unr⟩,he,good⟩ := class_prime zero g
    (h.and (FPlace.eventually_inertia_le (quotient_openKer i)))
  obtain ⟨j,hj⟩ := (ratPlace w.p).exists_over w.below_rat
  obtain ⟨t,ht,f⟩ := (ratPlace w.p).exists_frobOver_lift j
  rw [quotient_ker_eq i j] at unr
  rw [hj, he, map_mul, show quotient j t = 1 from unr ht, one_mul] at f

  obtain ⟨v,e⟩ := quotient_conj j i
  obtain ⟨u,rfl⟩ := quotient_surjective i v
  exact ⟨w.p, hw, good, u, by rw [map_mul, map_mul, map_inv, ← e, f]⟩

theorem sufficient : AV.Sufficient (· ∉ B) := by
  intro P closed ev g
  by_contra hn
  have t : Tendsto (g * ·) (𝓝 1) (𝓝 g) := by
    simpa using (continuous_id.const_mul g).tendsto (1 : GalAbs ℚ)
  have no : ∀ᶠ x in 𝓝 1, ¬ P (g*x) := t (closed.isOpen_compl.mem_nhds hn)
  obtain ⟨L,fail⟩ := exists_quotient_ker_subset no
  let : NumberField L := NumberField.of_module_finite ℚ _
  let := Places.canonical L
  let : IsGalois ℚ L := L.isGalois
  obtain ⟨q,h,good,u,e⟩ := class_frob zero L.val (quotient L.val g) ev
  have yes := h good u
  rw [← mul_inv_cancel_left g (u * _ * _)] at yes
  refine fail ?_ yes
  change quotient L.val _ = 1
  rw [map_mul, map_inv, inv_mul_eq_one]
  exact e.symm

end Density
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.OneTwist
