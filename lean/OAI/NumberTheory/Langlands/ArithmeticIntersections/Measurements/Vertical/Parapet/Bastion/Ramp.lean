module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Bastion.Plot
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Panel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Balance
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Wedge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.LambdaCells

/-!
Two strips and the interior rebate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Parapet

open Assembly Model Filter _root_.MeasureTheory

variable {p : ℕ} [Fact p.Prime] {N L : Type}
variable {Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L} [∀ n, Finite (Ls n)]

namespace Bastion

variable [Finite L] {D : Stage p N κ} {M : Model D.rawData}
variable {w v : World D} {a : Apt N} {t b : ℝ}
variable {q : Plane}

def north (k : ℕ) : Ribbon where
  l := (k+2:ℝ)⁻¹
  u := (k+2:ℝ)
  away := .inl (by positivity)
  lt := by
    have h : 1 < (k+2:ℝ) := by linarith
    exact (inv_lt_one_of_one_lt₀ h).trans h

def strip (k : ℕ) (j : Bool) : Ribbon :=
  if j then north k else
    ⟨-(north k).u,-(north k).l,neg_lt_neg (north k).lt,
      .inr (neg_neg_of_pos (by change 0 < (k+2:ℝ)⁻¹; positivity))⟩

def duo (k : ℕ) : Set Plane :=
  ((strip k true).cell : Set Plane) ∪ (strip k false).cell

lemma measurable_duo (k) : MeasurableSet (duo k) :=
  (Cell.measurableSet _).union (Cell.measurableSet _)

lemma strip_disjoint (k) {i j} (h : i ≠ j) :
    Disjoint (strip k i).cell (strip k j).cell := by
  have s : Disjoint (strip k true).cell (strip k false).cell := by
    rw [Cell.disjoint_iff_notMem]
    intro q a b
    have x := ((strip k true).mem.mp a).1
    have y := ((strip k false).mem.mp b).2
    exact ((show 0 < (k+2:ℝ)⁻¹ by positivity).trans x).asymm
      (y.trans (show -((k+2:ℝ)⁻¹) < 0 from neg_neg_of_pos (by positivity)))
  cases i <;> cases j <;> first | exact s | exact s.symm | exact (h rfl).elim

lemma duo_covers (h : q.im ≠ 0) : ∀ᶠ k in atTop, q ∈ duo k := by
  have t : Tendsto (fun k : ℕ => (k+2:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
  filter_upwards [t.eventually (eventually_gt_atTop |q.im|),
    t.inv_tendsto_atTop.eventually (gt_mem_nhds (abs_pos.mpr h))]
    with k hk e
  rcases h.lt_or_gt with h|h
  · rw [abs_of_neg h] at hk e
    exact .inr ((strip k false).mem.mpr ⟨neg_lt.mp hk,lt_neg.mp e⟩)
  · rw [abs_of_pos h] at hk e
    exact .inl ((strip k true).mem.mpr ⟨e,hk⟩)

namespace Plot

variable (G : Plot M w a t) (b : ℝ) (k : ℕ)

def ramp : Clause := by
  classical
  exact ⟨insert (vert t 0) ((frame G.C).walls.image
    (fun f => vert t (b+1) + (k:ℝ) • f)),Finset.insert_nonempty ..⟩

def rack : Rack Bool := ⟨strip k, fun _ => -k, fun _ => G.ramp b k⟩

def ask : Plane → ℝ := (G.rack b k).ask true

def earn (q : Plane) : ℝ :=
  max (G.ask b k q) (eval (vert t (b/G.n)) q)

lemma rate_ask : Rate (G.ask b k) := (G.rack b k).rate true
lemma rate_earn : Rate (G.earn b k) := (G.rate_ask b k).max (.affine _)


lemma zero_le_ask (q : Plane) : t*q.im ≤ G.ask b k q := by
  have e := (G.ramp b k).eval_le (f := vert t 0) (by simp [ramp]) q
  rw [eval_vert,add_zero] at e
  exact le_max_of_le_right e

lemma exterior (hq : q ∉ G.C) : t*q.im + (b+1) ≤ G.ask b k q := by
  change q ∉ (G.C : Set Plane) at hq
  rw [(frame G.C).region_eq,region,Set.mem_ofPred] at hq
  push Not at hq
  obtain ⟨f,hf,e⟩ := hq
  have l := (G.ramp b k).eval_le (f := vert t (b+1) + (k:ℝ) • f)
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hf)) q
  rw [eval_add,eval_vert,eval_smul] at l
  exact le_max_of_le_right ((le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg _) e)).trans l)

lemma interior (hq : q ∈ G.C) :
    ∀ᶠ k in atTop, G.ask b k q = t*q.im := by
  change q ∈ (G.C : Set Plane) at hq
  rw [(frame G.C).region_eq] at hq
  have e (f) (hf : f ∈ (frame G.C).walls) :
      ∀ᶠ k : ℕ in atTop, (k:ℝ)*eval f q ≤ -(b+1) :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg (hq f hf)).eventually
      (eventually_le_atBot _)

  filter_upwards [(eventually_all_finset _).mpr e, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (-(t*q.im)))] with k hk l
  refine le_antisymm (max_le (neg_le.mp l) ?_) (G.zero_le_ask ..)
  change (G.ramp b k).high q ≤ _
  obtain ⟨_,hf,eq⟩ := (G.ramp b k).highest q
  rw [eq]
  rcases Finset.mem_insert.mp hf with rfl | h
  · simp
  · obtain ⟨f,hf',rfl⟩ := Finset.mem_image.mp h
    rw [eval_add,eval_vert,eval_smul]
    linarith [hk f hf']

def lo := (G.rack b k).credit (fun _ => G.earn b k)
def prior := (G.rack b k).credit (fun _ => G.ask b k)
def charge := b / G.n * (Λ Plane).real G.C
def hi := G.prior b k + G.charge b

lemma charge_eq : G.charge b = b * (Λ Plane).real (G.C.dilate G.n) := by
  rw [charge,Measure.real,Measure.real,Λ_dilate _ G.npos.ne',abs_of_pos G.npos,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  ring

private lemma bonus :
    G.lo b k - G.prior b k =
      ∫ q in duo k, G.earn b k q - G.ask b k q ∂(Λ Plane) := by
  have i (r : Ribbon)  : Integrable (fun q => G.earn b k q - G.ask b k q) r.vol := ((G.rate_earn b k).int r).sub ((G.rate_ask b k).int r)
  rw [duo,setIntegral_union
    (Cell.disjoint_coe.mpr (strip_disjoint k (by decide : true ≠ false)))
    (Cell.measurableSet _) (i _) (i _)]

  have eq : G.lo b k - G.prior b k = ∑ j, changeBy (strip k j) (G.ask b k) (G.earn b k) := by
    rw [sub_eq_iff_eq_add',lo,prior,Rack.credit,Rack.credit,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ =>
      (change_cancel (.const _) (G.rate_ask b k) (G.rate_earn b k)).symm
  rw [eq,Fintype.sum_bool]
  rfl

open Topology
variable {b}

private lemma credit_limit (hb : 0 < b) :
    Tendsto (fun k => G.lo b k - G.prior b k) atTop (𝓝 (G.charge b)) := by
  let S := (G.C : Set Plane)
  have p : 0 < b/G.n := div_pos hb G.npos
  have eq : G.charge b = ∫ q, S.indicator (fun _ => b/G.n) q ∂(Λ Plane) := by
    rw [integral_indicator G.C.measurableSet,setIntegral_const,smul_eq_mul,mul_comm]
    rfl
  have off (q : Plane) (hq : q ∉ S) (k) : G.earn b k q = G.ask b k q := by
    rw [earn,eval_vert,max_eq_left]
    linarith [G.exterior b k hq,G.share_le hb.le]

  rw [eq]
  simp_rw [bonus, ← integral_indicator (measurable_duo _)]
  refine tendsto_integral_of_dominated_convergence (S.indicator (fun _ => b/G.n))
    (fun k => (((G.rate_earn b k).cont.sub (G.rate_ask b k).cont).aestronglyMeasurable).indicator
      (measurable_duo k))
    ((integrable_indicator_iff G.C.measurableSet).mpr
      (integrableOn_const (Cell.Λ_lt_top G.nc).ne)) (fun k => .of_forall fun q => ?_) ?_
  · refine (norm_indicator_le_norm_self _ _).trans ?_
    by_cases hq : q ∈ S
    · rw [Set.indicator_of_mem hq, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr (le_max_left ..)),earn,eval_vert,
        sub_le_iff_le_add,max_le_iff]
      constructor <;> linarith [G.zero_le_ask b k q]
    · simp [hq,off q hq]
  · filter_upwards [strip_ae 0] with q h
    refine tendsto_const_nhds.congr' ?_
    by_cases hq : q ∈ S
    · filter_upwards [G.interior b hq,duo_covers h] with k e d
      rw [Set.indicator_of_mem hq,Set.indicator_of_mem d,earn,eval_vert,e,
        max_eq_right (le_add_of_nonneg_right p.le)]
      ring
    · filter_upwards [duo_covers h] with k d
      rw [Set.indicator_of_notMem hq,Set.indicator_of_mem d,off q hq,sub_self]


lemma small_gap (hb : 0 < b) {r : ℝ} (hr : 0 < r) :
    ∃ k, G.hi b k - G.lo b k < r := by
  obtain ⟨k,h⟩ := ((G.credit_limit hb).eventually
    (lt_mem_nhds (sub_lt_self _ hr))).exists
  exact ⟨k, by unfold hi; linarith⟩

end Plot

end Bastion

end Parapet

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
