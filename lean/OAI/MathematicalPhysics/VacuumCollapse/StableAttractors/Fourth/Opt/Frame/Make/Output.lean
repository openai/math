module
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Frame.Make.Rates
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial.Smooth
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Deck.Valid

/-!
# Estimates on the framed boxes

Translation of band estimates into

* Low-price bounds. Weight, comparison of radii, and extraction of
  a uniform low-order cost at the point.
* The through-ribbon short-patch table. Including smoother far
  estimates via an intermediate-scale cutoff on the edge variable;
  and estimates with a simpler price counting coarse regular-coordinate
  derivatives regardless of the class.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Frame.Make

set_option autoImplicit false

open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section
open scoped Dominance

section

open Axial Rough ER Filter Topology

open Gauge

/-! ## Radius comparisons -/

def disp (p : Pack) (x : X 4) (i : Fin 2) := x (screen i) - p.mid i
def rel (i : Fin 2) (p : Pack) (x : X 4) := disp p x i / p.T (x 1) i
def r (p : Pack) (x : X 4) := Real.sqrt ((radius p).r2 x)
def w (p : Pack) (x : X 4) := (radius p).W x

lemma r2_pos {p : Pack} (hp : Base p) (x) : 0 < (radius p).r2 x :=
  add_pos_of_pos_of_nonneg (sq_pos_of_pos hp.pos.1) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma r_pos {p : Pack} (hp : Base p) (x) : 0 < r p x := Real.sqrt_pos_of_pos (r2_pos hp x)

lemma w_ge {p : Pack} (hp : Base p) (x) : 1 ≤ w p x :=
  le_add_of_nonneg_right (Real.rpow_nonneg (r2_pos hp x).le _)

lemma max2 (x : X 2) : ‖x‖ = max |x 0| |x 1| := by
  apply le_antisymm _ (max_le (norm_le_pi_norm x 0) (norm_le_pi_norm x 1))
  rw [pi_norm_le_iff_of_nonneg (by positivity), Fin.forall_fin_two]
  exact ⟨le_max_left _ _, le_max_right _ _⟩

lemma r2_eq (p : Pack) (x) :
    (radius p).r2 x = p.ℓ^2 + (rel 0 p x ^ 2 + rel 1 p x ^ 2) := by
  rw [Radius.r2, Fin.sum_univ_two]; rfl

lemma b_eq (p : Pack) (x) :
    b p x = min 1 (p.ℓ + max |p.χ 0 * disp p x 0| |p.χ 1 * disp p x 1|) := by
  rw [b, max2]; rfl

/-- Transverse radius in box units, capped at one. Convert from
`b` via `Study.gain` (spends a `d` gain in a width estimate). -/
def smallR (p : Pack) (x) := min 1 (r p x)

variable {P : ℋ Pack} {x : ℋ (X 4)} {G : Gauge} {K : Scale} {k : ℕ∞}

lemma ev_r_pos (hb : Ev (Base P)) (x : ℋ (X 4)) : Ev (0 < r P x) :=
  hb.mono fun hp => r_pos hp _

lemma ev_r2_pos (hb : Ev (Base P)) (x : ℋ (X 4)) : Ev (0 < (radius P).r2 x) :=
  hb.mono fun hp => r2_pos hp _

lemma le_r (x : ℋ (X 4)) : G.Dom P.ℓ (r P x) := by
  simp only [r, r2_eq]; dominance only

lemma rel_r (x : ℋ (X 4)) (i) : G.Dom (rel i P x) (r P x) := by
  simp only [r, r2_eq]
  fin_cases i
  · change G.Dom (rel 0 P x) _
    dominance only
  · change G.Dom (rel 1 P x) _
    dominance only

lemma Study.gain (h : Study K P k) (hx : Ev (x ∈ P.dom)) :
    K.g.Dom (P.d x * smallR P x) (b P x) := by
  obtain ⟨d, c⟩ := h.input.gain x hx
  have z (i) : K.g.Dom (P.d x * rel i P x) (P.χ i * disp P x i) := by
    unfold rel; dominance! only [c i]
  simp only [smallR, r, r2_eq, b_eq]
  dominance only [d, z 0, z 1, (h.air 0).ell]

lemma Point.T_pos (h : Point G P x) (i) : Ev (0 < P.T (x 1) i) := by
  simpa only [unitE] using h.unit_pos (screen i)

lemma Study.b_width (h : Study K P k) (hx : Ev (x ∈ P.dom))
    (hc : ∀ i, K.g.Dom (P.χ i * P.T (x 1) i) P.R) :
    K.g.Dom (b P x) (P.R * smallR P x) := by
  have z (i) : K.g.Dom (P.χ i * disp P x i) (P.R * r P x) := by
    have z := rel_r (G := K.g) (P := P) x i
    unfold rel at z
    dominance! only [hc i, z, (h.pt hx).T_pos i]
  simp only [b_eq, smallR]
  dominance only [z 0, z 1, h.R_ge, ev_r_pos h.input.base x, (h.air 0).ell,
    le_r (G := K.g) (P := P) x]

/-! ## Low output tolerances -/

def gap (p : Pack) (x : X 4) (f : Field) := |f p p.act x - f p p.host x|

/-- Pointwise comparisons, dimensionless; the last one allows
the Hardy weight for the higher flags. Sufficient to transfer
low-cost estimates from host. -/
structure Close (ps : List Probe) (p : Pack) (x : X 4) : Prop where
  ready : Ready p p.act
  row (i j) : gap p x (row i j) ≤ 1
  col (i j) : gap p x (col i j) ≤ 1
  lapse : gap p x lapse ≤ 1
  inv00 : gap p x (cf (CF.u 0 0)⁻¹) ≤ 1
  beta (i) : |β i p p.act x| ≤ smallR p x
  probes : ∀ a ∈ ps, gap p x (cf a.f) ≤ major (w p x) a.level

lemma ev_finite {ι : Type} [Finite ι] {r : ℋ (ι → Prop)} (h : ∀ i, Ev (r i)) :
    Ev (∀ i, r i) := eventually_all.mpr h

lemma ev_list {ι : Type} (l : List ι) {r : ℋ (ι → Prop)} (h : ∀ i ∈ l, Ev (r i)) :
    Ev (∀ i ∈ l, r i) := (eventually_all_finite l.finite_toSet).mpr h

variable {q : Dial} {ha : Air G P q} {i : Tier} {f : Field}

lemma Band.gap_one (hf : Band ha k i 1 f) (hx : Ev (x ∈ P.dom)) (hi : i ≤ .b := by decide) :
    Ev (gap P x f ≤ 1) := by
  have h := hf.tiny hx hi
  unfold Tiny at h
  unfold gap; dominance only [h]

lemma Band.gap_dom (hf : Band ha k i 1 f) (hx : Ev (x ∈ P.dom)) {s : ℋ ℝ}
    (he : G.Dom (edgeRate q i P x) s)
    (hc : Ev (Core P x) → G.Dom (carrierRate q i P x) s) :
    G.Dom (gap P x f) s :=
  (hf.err hx (by simpa) (by simpa)).norm

/-- Also useful in the short table. -/
def hot (p : Pack) (x : X 4) := 1 + p.ℓ / smallR p x ^ 2

/-- Localization bound (up to soft loss). -/
def saving (p : Pack) (x : X 4) (i : Axial.Flag) :=
  if i = .S then p.ℓ / smallR p x ^ 2 else Real.sqrt p.ℓ * hot p x

lemma ev_smallR (hb : Ev (Base P)) (x : ℋ (X 4)) : Ev (0 < smallR P x) := by
  evt [ev_r_pos hb x] with z; unfold smallR; positivity

lemma Band.hot_gap {j} (hf : Band ha k (tier j) 1 f) (hx : Ev (x ∈ P.dom))
    (hg : G.Dom (P.d x * smallR P x) (b P x)) :
    G.Dom (gap P x f) ((q P)^4 * saving P x j) := by
  have e := ha.ell
  have s := ev_smallR ha.base x
  have d := ha.gain x hx
  have q := ha.big
  unfold saving hot
  by_cases hj : j = .S
  · simp only [ite_eq_left hj]; subst j
    apply hf.gap_dom hx
    · simp only [edgeRate, tier, fee, edgeSize]; dominance
    · intro hz; simp only [carrierRate, tier, fee, carrierSize]; dominance [ha.core hz]
  · simp only [ite_eq_right hj]
    apply (hf.mono (by cases j <;> (first | contradiction | decide) : tier j ≤ .s)).gap_dom hx
    · simp only [edgeRate, fee, edgeSize]; dominance
    · intro hz; simp only [carrierRate, fee, carrierSize]; dominance [ha.core hz]

lemma Band.le_major {j} (hf : Band ha k (tier j) 1 f) (hx : Ev (x ∈ P.dom))
    (hg : G.Dom (P.d x * smallR P x) (b P x)) :
    Ev (gap P x f ≤ major (w P x) j) := by
  have e := ha.ell
  have pos := ev_r2_pos ha.base x
  have low := le_r (G := G) (P := P) x
  have z := hf.hot_gap hx hg
  clear hg
  have v := ha.small
  have u := ha.big
  unfold major w Radius.W
  unfold r at low
  unfold saving hot smallR r at z
  cases j
  · exact hf.gap_one hx
  · exact hf.gap_one hx
  · simp only [reduceCtorEq, ↓reduceIte] at z ⊢; dominance
  · simp only [reduceCtorEq, ↓reduceIte] at z ⊢; dominance
  · simp only [↓reduceIte] at z ⊢; dominance

lemma Study.beta_small (h : Study K P k) (hx : Ev (x ∈ P.dom))
    (hc : ∀ i, K.g.Dom (P.χ i * P.T (x 1) i) P.R) (i) :
    Ev (|β i P P.act x| ≤ smallR P x) := by
  have a := h.air 0
  have e := a.ell
  have s := a.small
  have q := a.big
  have b := a.b_low x
  have d := a.gain x hx
  have z := (h.beta i).gap_dom hx (s := Real.sqrt P.ℓ * Frame.b P x)
    (by simp only [edgeRate, fee, edgeSize]; dominance)
    (fun _ => by simp only [carrierRate, fee, carrierSize]; dominance)
  unfold gap at z
  have l : Ev (β i P P.host x = 0) := by
    evt [hx, h.beta_null i] with hx n; exact n x hx
  dominance [h.b_width hx hc, a.lo, ev_smallR a.base x]

lemma Study.close (h : Study K P k) (hx : Ev (x ∈ P.dom))
    (hc : ∀ i, K.g.Dom (P.χ i * P.T (x 1) i) P.R) (ps) :
    Ev (Close ps P x) := by
  have r : Ev (∀ i j, gap P x (row i j) ≤ 1) :=
    ev_finite fun i => ev_finite fun j => (h.rows i j).gap_one hx
  have c : Ev (∀ i j, gap P x (col i j) ≤ 1) :=
    ev_finite fun i => ev_finite fun j => (h.cols i j).gap_one hx
  have p : Ev (∀ a ∈ ps, gap P x (cf a.f) ≤ major (w P x) a.level) :=
    ev_list ps fun a _ => (h.tagged a.ok le_rfl).le_major hx (h.gain hx)
  evt [h.ready_act, r, c, h.lapse_band.gap_one hx, h.inv00.gap_one hx,
    ev_finite (h.beta_small hx hc), p] with hr r c l i b p
  exact ⟨hr, r, c, l, i, b, p⟩

/-! ## Drift of the Hardy weight -/

/-- Costs for differentiating relative radius, to control weight drift. -/
def radialCap (p : Pack) (x : X 4) :=
  four 1 1 (fun i => (p.T (x 1) i * smallR p x)⁻¹)

namespace Point

variable (h : Point G P x)
include h

local notation "rad " f:arg s:arg => (G.Sym 1 f x (radialCap P x) s)

lemma radial_cost (i) : G.Dom (uc P x i) (radialCap P x i) := by
  unfold uc radialCap smallR
  cases i using cases4
  · simp only [unit0, four0, inv_one]; exact .refl
  · simp only [unit1, four1, inv_one]; exact .refl
  · simp only [unitE, fourE]; dominance! only [ev_r_pos h.base x]

lemma radial_disp (i) :
    rad (fun y => disp P y i) (r P x * P.T (x 1) i) := by
  refine ((Drift.coord_self (screen i) ?_).sub (.const _)).sym ?_
  · simp only [radialCap, fourE, smallR]
    dominance! only [ev_r_pos h.base x, h.T_pos i]
  · change G.Dom (disp P x i) _
    have a := rel_r (G := G) (P := P) x i
    unfold rel at a
    dominance! only [a, h.T_pos i]

lemma radial_rel (i) : rad (rel i P) (r P x) := by
  have a := ((h.mild.unit (screen i)).lower (by decide : (1 : ℕ∞) ≤ 25)).cost h.radial_cost
  have e (p) : unit p (screen i) = fun y => p.T (y 1) i := funext (unitE p · i)
  simp only [e] at a
  unfold rel; simp only [div_eq_mul_inv]
  exact ((h.radial_disp i).mul (inv_rel a (h.T_pos i))).mono (by dominance only)

lemma radial_square : rad (radius P).r2 ((radius P).r2 x) := by
  have lo := le_r (G := G) (P := P) x
  have a : rad (radius P).r2 (r P x ^ 2) :=
    (Sym.const (a := P.ℓ^2) (by dominance only [lo])).add
      (Sym.sum _ fun i _ => (h.radial_rel i).pow 2)
  apply a.mono
  unfold r
  dominance only [ev_r2_pos h.base x]

lemma radial_w : rad (w P) (w P x) := by
  unfold w Radius.W
  have a := ev_r2_pos h.base x
  exact ((Sym.fixed 1).mono (by dominance only [a])).add
    ((h.radial_square.drift.rpow .refl a _).mono (by dominance only [a]))

lemma drift (hb : ∀ i, G.Dom (β i P P.act x) (smallR P x)) :
    G.Dom ((install P P.act).der 0 (w P) x) (w P x) := by
  refine Dom.sum _ (fun i _ => ?_)
  simp only [install, smul_eq_mul, row, four0]
  have a := (h.radial_w.pd (l := 0) i (by decide)).val
  unfold radialCap at a
  cases i using cases4
  · simp only [four0, Pi.zero_apply, zero_mul]; exact .zero
  · simpa only [unit1, four1, Pi.one_apply, one_mul, mul_one] using a
  · rename_i i _
    simp only [unitE, fourE] at a ⊢
    dominance! only [a, hb i]

end Point

/-! ## Uniform cost for low probes -/

lemma det_dom {n} {A : ℋ (Mat n)} (h : ∀ i j, G.Dom (A i j) 1) : G.Dom A.det 1 :=
  (det_sym (k := 0) (E := ℝ) (x := 0) (c := 1) (μ := ⊤)
    (Sym.const (Dom.pi fun i => Dom.pi (h i)))).val

lemma volume {p : Pack} (hb : Base p) {x} (hx : x ∈ p.dom) :
    density (install p p.act) x * ∏ i, p.T (x 1) i =
      |(rows p p.act x).det|⁻¹ := by
  have e : ∏ i, unit p i x = ∏ i, p.T (x 1) i := by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, unit0, show (0 : Fin 3).succ = 1 from rfl,
      unit1, one_mul, one_mul, Fin.prod_univ_two, Fin.prod_univ_two]
    rfl
  have a : 0 < ∏ i, p.T (x 1) i := Finset.prod_pos (fun i _ => (hb.scales _ hx).2.1 i)
  rw [density, Ready.det_fr_eq, e, abs_mul, abs_of_pos a, mul_inv,
    mul_assoc, inv_mul_cancel₀ a.ne', mul_one]

/-- Use this to certify `LowAt` with any large price: geometry
on the host is bounded (at this point) and actual sufficiently close
in pointwise comparisons. This argument can use a different gauge
from the sharp estimates. -/
structure Checked (G : Gauge) (P : ℋ Pack) (x : ℋ (X 4)) (ps : List Probe) (A : ℋ ℝ) :
    Prop where
  pt : Point G P x
  close : Ev (Close ps P x)
  pos : Ev (0 < A)
  large : ¬G.Dom A 1

lemma actual_dom (hf : G.Dom (f P P.host x) 1)
    (he : Ev (gap P x f ≤ 1)) :
    G.Dom (f P P.act x) 1 := by
  unfold gap at he; dominance

namespace Checked
variable {ps : List Probe} {A : ℋ ℝ} (h : Checked G P x ps A)
include h

lemma row_bound (i j) : G.Dom (row i j P P.act x) 1 :=
  actual_dom (h.pt.calm.rows i j).val (h.close.mono fun z => z.row i j)

lemma col_bound (i j) : G.Dom (col i j P P.act x) 1 :=
  actual_dom (h.pt.calm.cols i j).val (h.close.mono fun z => z.col i j)

lemma ready : Ev (Ready P P.act) := h.close.mono fun z => z.ready

lemma screen_inv : Ev (∀ i j,
    |P.T (x 1) i * ((install P P.act).frame x).inv (screen i) j| ≤ A) := by
  refine ev_finite fun i => ev_finite fun j => ?_
  have d : Ev (|P.T (x 1) i * (col (screen i) j P P.act x * (P.T (x 1) i)⁻¹)| ≤ A) := by
    dominance only [h.pos, h.large, h.col_bound (screen i) j]
  evt [d, h.ready, h.pt.mem] with d r m
  simpa only [r.inv_fr m, unitE]

lemma det_interval : Ev (|(rows P P.act x).det|⁻¹ ∈ Set.Icc A⁻¹ A) := by
  have a : G.Dom (rows P P.act x).det 1 := det_dom h.row_bound
  have b : G.Dom (cols P P.act x).det 1 := det_dom h.col_bound
  have e : Ev ((rows P P.act x).det * (cols P P.act x).det = 1) := by
    evt [h.ready, h.pt.mem] with r m; exact r.det_pair m
  simp only [Set.mem_Icc, Ev.and_iff]
  constructor <;> dominance [h.pos, h.large]

lemma L : Ev (A⁻¹ ≤ (install P P.act).L x 0) := by
  have a : Ev (0 < lapse P P.act x) := by
    evt [h.ready, h.pt.mem] with r m; exact r.lap _ m
  have b := actual_dom h.pt.calm.lapse_sym.val (h.close.mono fun z => z.lapse)
  simp only [install, Box.L, row, four1, four0, unit0, Pi.inv_apply, mul_one]
  dominance only [a, b, h.pos, h.large]

lemma inv00 : Ev (CF.u 0 0 P.act x ≤ -A⁻¹) := by
  have a : Ev (0 < -CF.u 0 0 P.act x) := by
    evt [h.ready, h.pt.mem] with r m; exact neg_pos.mpr (r.bare.temporal _ (r.patch m))
  have b : G.Dom (CF.u 0 0 P.act x)⁻¹ 1 := by
    refine actual_dom (f := cf (CF.u 0 0)⁻¹) ?_ (h.close.mono fun z => z.inv00)
    change G.Dom (CF.u 0 0 P.host x)⁻¹ 1
    dominance only [h.pt.mild.inv00]
  have c : Ev (A⁻¹ ≤ -CF.u 0 0 P.act x) := by dominance [h.pos, h.large]
  exact c.mono fun z => by simpa only [neg_neg] using neg_le_neg z

lemma drift : Ev (|(install P P.act).der 0 (w P) x| ≤ A * w P x) := by
  have d := h.pt.drift fun i => Dom.of_le (h.close.mono fun z =>
    (z.beta i).trans (le_abs_self _))
  have b : Ev (0 < w P x) := h.pt.base.mono fun hp => zero_lt_one.trans_le (w_ge hp _)
  dominance [h.pos, h.large]

lemma probes : Ev (∀ a ∈ ps, |cf a.f P P.act x| ≤ A * major (w P x) a.level) := by
  refine ev_list ps fun a ha => ?_
  have e := (h.pt.tagged (j := 0) a.ok (by decide)).val
  have d := h.close.mono fun z => z.probes a ha
  unfold gap at d
  have l : Ev (1 ≤ major (w P x) a.level) := by
    evt [h.pt.base] with hb
    cases a.level
    · exact le_rfl
    · exact le_rfl
    · exact w_ge hb _
    · exact w_ge hb _
    · exact one_le_pow₀ (w_ge hb _)
  dominance [h.pos, h.large]

lemma low : Ev (LowAt ps (install P P.act) (radius P) A x) := by
  evt [h.L, h.inv00, h.pt.base, h.pt.mem, h.screen_inv, h.det_interval, h.drift, h.probes]
    with l i hp hx s v d b
  refine ⟨l, i, hp.pos.1, (hp.scales _ hx).1, (hp.scales _ hx).2.1, s, ?_, d, b⟩
  rwa [show (radius P).T = P.T from rfl, volume hp hx]

end Checked

/-- Contradiction/compactness trick to extract a uniform real
price. Note the objective here doesn't involve the ribbon bounds at
all; only `Close`. -/
lemma uniform_cost (ps : List Probe) (c : ℝ) :
    ∃ A₀, ∀ A ≥ A₀, ∀ p x, Close ps p x → x ∈ p.dom → |charge p x| ≤ c →
      LowAt ps (install p p.act) (radius p) A x := by
  by_contra! h
  obtain ⟨u, b, pos⟩ := Dom.exists_big ordinary
  have e : Ev (∃ A p x, u ≤ A ∧ Close ps p x ∧ x ∈ p.dom ∧ |charge p x| ≤ c ∧
      ¬LowAt ps (install p p.act) (radius p) A x) := by
    evt []
    obtain ⟨A, a, p, x, z⟩ := h u
    exact ⟨A, p, x, a, z⟩
  simp only [Ev.exists_iff, Ev.and_iff, Ev.not_iff] at e
  obtain ⟨A, P, x, ha, hz, hx, hc, hno⟩ := e
  have hb : Ev (Base P) := hz.mono fun z => z.ready.base
  have pt : Point ordinary P x :=
    ⟨hb, hx, (mild_iff hb hx).mpr (by dominance only [hc])⟩
  have t : Checked ordinary P x ps A := by
    refine ⟨pt, hz, ?_, by dominance only [ha, b, pos]⟩
    evt [ha, pos] with a p; exact zero_lt_one.trans_le (p.trans a)
  exact hno t.low

lemma low (ps : List Probe) (c : ℝ) :
    ∃ A₀ : ℝ, ∀ {K : Scale} {P : ℋ Pack} {k : ℕ∞}, Input K P k → 25 ≤ k →
      ∀ x : ℋ (X 4), Ev (x ∈ P.dom ∧ |charge P x| ≤ c) →
      (∀ i, K.g.Dom (P.χ i * P.T (x 1) i) P.R) →
      Ev (∀ A ≥ A₀, LowAt ps (install P P.act) (radius P) A x) := by
  obtain ⟨A₀, h⟩ := uniform_cost ps c
  refine ⟨A₀, fun {K P k} hi hk x hx hc => ?_⟩
  evt [hx, Study.close ⟨hi, hk⟩ (Ev.and_iff.mp hx).1 hc ps] with hx z
  exact fun A a => h A a _ _ z hx.1 hx.2

end

section

open Axial Rough ER Filter Topology

open Gauge

/-! ## Far cutoff and deck -/

def lengthFar (p : Pack) := p.ℓ ^ (0.92 : ℝ)

def probe (p : Pack) (x : X 4) : X 2 :=
  (lengthFar p)⁻¹ • (p.χ * (X.tail (X.tail x) - p.mid))

def bump : ContDiffBump (0 : X 2) := ⟨1, 2, by norm_num, by norm_num⟩

/-- The far cutoff: transitions around `b` of order `ℓ^0.92`,
between the core size and unit size. -/
def far (p : Pack) (x : X 4) := 1 - bump (probe p x)

def deck (p : Pack) : Deck :=
  { p.toDeck with host := install p p.host, act := install p p.act, farCut := far p }

lemma deck_same (p : Pack) (e : p.act = p.host) : (deck p).act = (deck p).host :=
  congrArg (install p) e

lemma continuous_probe (p) : Continuous (probe p) := by
  unfold probe X.tail; fun_prop

lemma far_inner (p x) (h : ‖probe p x‖ < 1) : ∀ᶠ y in 𝓝 x, far p y = 0 := by
  filter_upwards [(continuous_probe p).continuousAt.norm.eventually
    (gt_mem_nhds h)] with y hy
  change ‖probe p y‖ < 1 at hy
  unfold far
  rw [bump.one_of_mem_closedBall, sub_self]
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hy.le

lemma far_outer (p x) (h : 2 ≤ ‖probe p x‖) : far p x = 1 := by
  unfold far
  rw [bump.zero_of_le_dist, sub_zero]
  rwa [dist_zero_right]

/-- Namespace for short-chart estimates. -/
abbrev Cruise := Short

variable {K : Scale} {P : ℋ Pack} {loss cost : ℋ ℝ} {x : ℋ (X 4)} {q : Dial}

namespace Cruise
variable (h : Cruise K P loss cost)
include h

lemma study : Study K P ⊤ := ⟨h.input, le_top⟩

lemma valid : Ev (deck P).Valid := by
  evt [h.study.valid, h.input.base, h.convex, h.off, h.sigma.off] with v hp cv off σ
  refine ⟨v.1, v.2.1, hp.same, cv, v.2.2, fun x hx hu => ?_⟩
  obtain ⟨y, g, a⟩ := off x hx hu
  have d := hp.depth x hx
  refine ⟨y, g, a, d, σ x hx hu, fun i => congr_install (fun _ _ => ?_) i⟩
  have e : P.act.y =ᶠ[𝓝 x] P.host.y := by
    filter_upwards [hp.act.open_dom.eventually_mem hx,
      (continuous_apply 0).abs.continuousAt.eventually (lt_mem_nhds hu)] with z hz zu
    exact (off z hz zu).1
  unfold m Box.metric tensor Box.J jac
  rw [d, g, e.fderiv_eq]

lemma ready {R : Pack → Box → Prop}
    (z : ∀ p B, Ready p B → p.T = 1 → R p B) :
    Ev (R P P.host) ∧ Ev (R P P.act) := by
  rw [← Ev.and_iff]
  evt [h.study.ready_host_ev, h.study.ready_act, h.transverse] with a b t
  exact ⟨z _ _ a t, z _ _ b t⟩

lemma unit_eq (x : ℋ (X 4)) (i) : Ev (unit P i x = 1) :=
  h.transverse.mono fun ht => unit_short ht i x

lemma ell : Ev (0 < P.ℓ) := (h.study.air 0).ell

lemma ell_small : K.g.Dom P.ℓ 1 := by dominance only [h.input.r, h.input.margin]

lemma loss_one : K.g.Dom (1 : ℋ ℝ) loss := by dominance only [h.loss_big, h.input.r]

lemma loss_R : K.g.Dom P.R loss := by dominance only [h.loss_big, h.input.r]

lemma cost_ge : Ev (1 ≤ cost) := h.scale.mono fun hs => hs.2.2

lemma length_pos : Ev (0 < lengthFar P) := by
  evt [h.ell] with hp; exact Real.rpow_pos_of_pos hp _

omit h in
lemma mul_drift {g : ℋ (X 4 → ℝ)} {c : ℋ (Fin 4 → ℝ)} {s : ℋ ℝ}
    (hf : K.g.Drift ⊤ g x c s) (t : ℋ ℝ) :
    K.g.Drift ⊤ (fun y => t * g y) x c (t*s) :=
  hf.map (L := t • ContinuousLinearMap.id ℝ ℝ) (by dominance only)

lemma far_sym (x : ℋ (X 4)) :
    K.g.Sym ⊤ (far P) x (cap loss (lengthFar P)) 1 := by
  by_cases e : Ev (‖probe P x‖ ≤ 2)
  · have safe : K.g.Safe (Metric.closedBall 0 2) (probe P x) :=
      Safe.of_compact (isCompact_closedBall _ _) (by simpa)
    have z : K.g.Drift ⊤ (probe P) x (cap loss (lengthFar P)) 1 := by
      refine Drift.pi fun i => ?_
      simp only [show ∀ p y, probe p y i = (lengthFar p)⁻¹ * (p.χ i * (y (screen i)-p.mid i))
        by intro p y; fin_cases i <;> rfl]
      refine (mul_drift (mul_drift ((Drift.coord_self
        (s := lengthFar P / loss) (screen i) ?_).sub (.const _)) _) _).mono ?_
      · have n : ¬(screen i).val < 2 := by fin_cases i <;> decide
        simp only [cap, ite_eq_right n]
        dominance only [h.length_pos, h.loss_one]
      · dominance! only [h.chi i, h.loss_R]
    exact (Sym.fixed 1).sub (z.smooth (fun _ _ => bump.contDiff.contDiffAt) safe)
  · refine (Sym.fixed 1).congr ?_
    evt [Ev.not_iff.mpr e] with e
    filter_upwards [(continuous_probe P).continuousAt.norm.eventually
      (lt_mem_nhds (not_le.mp e))] with y hy
    exact far_outer _ _ (le_of_lt hy)

omit h in
lemma radius_pos (x : ℋ (X 4)) : Ev (0 ≤ P.radius x) :=
  Ev.all (norm_nonneg _)

lemma radius_dom (x : ℋ (X 4)) : K.g.Dom (P.radius x) (r P x) := by
  have e : Ev (P.radius x = max |rel 0 P x| |rel 1 P x|) := by
    evt [h.transverse] with ht
    simp only [Deck.radius, max2, rel, ht, Pi.one_apply, div_one]
    rfl
  dominance only [e, rel_r (G := K.g) (P := P) x 0, rel_r (G := K.g) (P := P) x 1]

lemma localize (x : ℋ (X 4)) (j) :
    K.g.Dom (saving P x j)
      (weight (deck P) x * if j = .S then 1 else P.ℓ ^ (0.2 : ℝ)) := by
  change K.g.Dom _ ((1 + P.ℓ / (P.ℓ + P.radius x)^2) * _)
  unfold saving hot smallR
  by_cases hj : j = .S <;> simp only [hj, ↓reduceIte] <;>
    dominance only [radius_pos (P := P) x, h.radius_dom x, h.ell, h.ell_small,
      le_r (G := K.g) (P := P) x, ev_r_pos h.input.base x]

lemma fee_room (ha : Air K.g P q) : K.g.Dom ((q P)^4) loss := by
  dominance only [ha.hi, ha.r, h.loss_big]

lemma fee_loss (ha : Air K.g P q) : K.g.Dom (q P) loss := by
  dominance only [h.fee_room ha, ha.big]

lemma slow_cap (ha : Air K.g P q) (x : ℋ (X 4)) (i) : K.g.Dom (slow q P x i) loss := by
  unfold slow uc; dominance only [h.unit_eq x i, h.fee_loss ha]

lemma edge_cap (ha : Air K.g P q) {t : ℋ ℝ} (ht : K.g.Dom t (b P x)) (hne : Ev (t ≠ 0))
    (i) : K.g.Dom (edge q P x i) (cap loss t i) := by
  unfold edge tax cap
  by_cases z : i.val < 2 <;> simp only [z, ↓reduceIte] <;>
    dominance only [h.slow_cap ha x i, ht, hne]

lemma wave_cap (ha : Air K.g P q) (x : ℋ (X 4)) (i) :
    K.g.Dom (wave q P x i) (costPhase loss P.ℓ i) := by
  cases i with
  | inl i =>
    exact h.edge_cap ha (by dominance only [ha.b_low x, h.ell])
      (h.ell.mono fun p => p.ne') i
  | inr => exact h.fee_loss ha

lemma tab_dom (ha : Air K.g P q) (hx : Ev (x ∈ P.dom)) (j) :
    K.g.Dom (edgeRate q (tier j) P x) (loss * tab P.ℓ j) ∧
    K.g.Dom (carrierRate q (tier j) P x) (loss * tab P.ℓ j) := by
  cases j <;> simp only [tier, tab, edgeRate, carrierRate, edgeSize, carrierSize, fee] <;>
    constructor <;> dominance only [ha.ell, ha.gain x hx, ha.b_low x, h.ell_small,
      h.fee_room ha, ha.big]

variable {ha : Air K.g P q} {i : Tier} {f : Field} {s : Size} {u : ℋ ℝ}

lemma slow_of (hf : Band ha ⊤ i s f)
    (hs : On P fun x => K.g.Dom (s P x) u) :
    Opt.Slow K (deck P) loss u (f P P.host) :=
  fun x hx => ((hf.host x hx).cost (h.slow_cap ha x)).mono (hs x hx)

lemma envelope_of (hf : Band ha ⊤ i s f)
    (hs : On P fun x => K.g.Dom (s P x * edgeRate q i P x) u ∧
      K.g.Dom (s P x * carrierRate q i P x) u) :
    Envelope K (deck P) loss u (f P P.act - f P P.host) := by
  obtain ⟨g, H, e, a, b⟩ := hf.shell.witness ha.base
  refine ⟨(fun z => g z.1 + H z), ?_, fun x hx θ => ?_⟩
  · evt [e] with e
    intro x hx
    exact ⟨fun θ => by rw [(e x hx).2.1], (e x hx).1.symm⟩
  · exact (((lift (a x hx) θ).mono (hs x hx).1).add ((b x hx θ).mono
      (hs x hx).2)).cost (h.wave_cap ha x)

end Cruise

def Off (P : ℋ Pack) (f : Field) :=
  Ev (∀ x ∈ P.dom, P.w < |x 0| → f P P.act x = f P P.host x)

namespace Cruise
variable (h : Cruise K P loss cost)
include h
variable {ha : Air K.g P q} {j : Axial.Flag} {i : Tier} {f : Field}

lemma rated (hf : Band ha ⊤ (tier j) 1 f)
    (hl : Low K.g (deck P) (f P P.host)) (ho : Off P f) :
    Rated K (deck P) loss j (f P P.host) (f P P.act) where
  slow := h.slow_of hf (fun _ _ => Dom.refl)
  low := hl
  env := h.envelope_of hf fun x hx => by
    simp only [Pi.one_apply, one_mul]; exact h.tab_dom ha hx j
  off := ho
  localize x hx := by
    apply Dom.of_norm
    simp only [mul_assoc]
    exact (hf.hot_gap hx (h.study.gain hx)).trans
      ((h.fee_room ha).mul (h.localize x j))

/-! ## Far parts -/

lemma inner_size (hx : Ev (1 ≤ ‖probe P x‖)) : K.g.Dom (lengthFar P) (b P x) := by
  unfold b lengthFar
  simp only [probe, norm_smul, Real.norm_eq_abs, lengthFar] at hx
  dominance only [hx, h.ell, h.ell_small]

lemma outer_size (hx : Ev (‖probe P x‖ ≤ 2)) : K.g.Dom (b P x) (lengthFar P) := by
  unfold b lengthFar
  simp only [probe, norm_smul, Real.norm_eq_abs, lengthFar] at hx
  dominance only [hx, h.ell, h.ell_small]

lemma inner_not_core (hx : Ev (1 ≤ ‖probe P x‖)) : Ev (¬Core P x) := by
  simp only [Core, not_le]
  have e := h.inner_size hx
  unfold lengthFar at e
  dominance only [e, h.input.margin, h.input.r, h.ell, (h.study.air 0).b_positive x]

lemma far_band (hf : Band ha ⊤ .d 1 f) (hx : Ev (x ∈ P.dom)) :
    K.g.Sym ⊤ ((deck P).far (f P P.host) (f P P.act)) x (cap loss (lengthFar P)) (loss * P.ℓ) := by
  by_cases hi : Ev (1 ≤ ‖probe P x‖)
  · obtain ⟨g, H, e, a, _⟩ := hf.shell
    have gd := (a x hx).cost (h.edge_cap ha (h.inner_size hi)
      (h.length_pos.mono fun p => p.ne'))
    refine ((one_mul_sym (h.far_sym x) gd).mono ?_).congr ?_
    · simp only [Pi.mul_apply, Pi.one_apply, one_mul]
      exact (h.tab_dom ha hx .d).1
    · evt [ha.base, hx, e, h.inner_not_core hi] with hp hx e z
      filter_upwards [hp.act.open_dom.eventually_mem hx, (off_open P).eventually_mem z]
        with y hy z
      unfold Deck.far
      rw [(e y hy).1, phase, (e y hy).2.2 z, add_zero]; rfl
  · refine Sym.zero.congr ?_
    evt [Ev.not_iff.mpr hi] with z
    filter_upwards [far_inner _ _ (not_le.mp z)] with y hy
    change far P y * _ = _
    rw [hy, zero_mul]

/-- For the omitted (near) part we either have b gain in the edge
estimate or d gain from the transverse radius. -/
lemma far_error (hf : Band ha ⊤ i 1 f) (hx : Ev (x ∈ P.dom))
    (hi : i = .r ∨ (i = .d ∧ Ev (P.ℓ ^ (0.90 : ℝ) ≤ P.radius x))) :
    K.g.Dom (f P P.act x - f P P.host x - (deck P).far (f P P.host) (f P P.act) x)
      (loss * P.ℓ ^ (1.02 : ℝ)) := by
  change K.g.Dom (_ - far P x * _) _
  by_cases hz : Ev (‖probe P x‖ ≤ 2)
  · have r := h.outer_size hz
    unfold lengthFar at r
    have a : K.g.Dom (f P P.act x - f P P.host x) (loss * P.ℓ ^ (1.02 : ℝ)) := by
      apply hf.err hx
      · rcases hi with rfl | ⟨rfl, hd⟩
        · simp only [Pi.one_apply, edgeRate, edgeSize, fee]
          dominance only [r, ha.gain x hx, h.ell, h.ell_small, h.fee_loss ha]
        · have d := h.study.gain hx
          unfold smallR at d
          simp only [Pi.one_apply, edgeRate, edgeSize, fee]
          dominance only [r, d, hd, h.radius_dom x, ev_r_pos ha.base x,
            h.ell, h.ell_small, h.fee_loss ha]
      · intro _
        rcases hi with rfl | ⟨rfl, -⟩ <;>
          simp only [Pi.one_apply, carrierRate, carrierSize, fee] <;>
          dominance only [ha.gain x hx, h.ell, h.ell_small, h.fee_loss ha]
    dominance only [a, (h.far_sym x).val]
  · apply Dom.zero.congr
    evt [Ev.not_iff.mpr hz] with hz
    rw [far_outer _ _ (not_le.mp hz).le, one_mul, sub_self]

end Cruise

/-- Unit high bounds alongside low tangential ones, for leading fields. -/
structure Track (h : Cruise K P loss cost) (i : Tier) (f : Field) : Prop where
  band : Band (h.study.air 0) ⊤ i 1 f
  host : On P fun x => K.g.Sym 25 (f P P.host) x (uc P x) 1 tang

namespace Track

variable {h : Cruise K P loss cost} {i : Tier} {f g : Field}

lemma congr_ev (hf : Track h i f)
    (e : Ev (∀ x ∈ P.dom, g P P.host x = f P P.host x))
    (a : Ev (∀ x ∈ P.dom, g P P.act x = f P P.act x)) :
    Track h i g :=
  ⟨hf.band.congr e a, fun x hx => (hf.host x hx).congr (base_germ h.input.base e hx)⟩

lemma congr (hf : Track h i f)
    (e : ∀ {p B}, Ready p B → p.T = 1 → ∀ x ∈ p.dom, g p B x = f p B x) :
    Track h i g :=
  let z := h.ready (fun _ _ => e)
  hf.congr_ev z.1 z.2

lemma mul (hf : Track h i f) (hg : Track h i g) (hi : i ≤ .d := by decide) :
    Track h i (f * g) :=
  ⟨hf.band.mul_left hg.band le_rfl hi,
    fun x hx => one_mul_sym (hf.host x hx) (hg.host x hx)⟩

lemma sum {ι : Type} [Fintype ι] {f : ι → Field} (hf : ∀ a, Track h i (f a)) :
    Track h i (fun p B x => ∑ a, f a p B x) :=
  ⟨.sum (fun a => (hf a).band), fun x hx => .sum _ fun a _ => (hf a).host x hx⟩

lemma fixed (t : ℝ) : Track h i (fun _ _ _ => t) :=
  ⟨.fixed t, fun _ _ => .fixed t⟩

lemma mono (hf : Track h i f) {j} (e : i ≤ j) : Track h j f := ⟨hf.band.mono e, hf.host⟩

lemma rated (hf : Track h .d f) (ho : Off P f) :
    Rated K (deck P) loss .d (f P P.host) (f P P.act) :=
  h.rated hf.band (fun x hx => Point.short_cost h.transverse
    ((hf.host x hx).lower (by decide))) ho

lemma grad_low (hf : Track h i f) (a) :
    Low K.g (deck P) (pd (screen a) (f P P.host)) := by
  intro x hx
  apply ((Point.short_cost h.transverse (hf.host x hx)).pd_mask _
    (by decide) (tang.afterNe (screen.ne_zero a))).mono
  simpa only [Pi.one_apply, mul_one] using Dom.refl

lemma grad_band (hf : Track h .r f) (a) :
    Band (h.study.air 1) ⊤ .b 1 (fun p B => pd (screen a) (f p B)) := by
  refine Band.restore (h := h.study.air 0) ?_ (Study.cube (by decide))
    (fun x hx => (hf.grad_low a x hx).val)
  apply (hf.band.screen_grad h.study.avenues le_top .r a).congr <;>
    evt [h.transverse] with t <;> simp [partialUnit, unit_short t]

end Track

lemma off_pd (h : Cruise K P loss cost) {f} (ho : Off P f) (i) :
    Off P (fun p B => pd i (f p B)) := by
  unfold Off at *
  evt [h.valid, ho] with v o
  intro x hx hu
  exact pd_congr _ ((v.nhds_off x hx hu).mono fun y hy => o y hy.1 hy.2)

/-- Reads just frame values. -/
def Local (f : CF) : Prop :=
  ∀ B C x, (∀ i, B.fr i x = C.fr i x) → f B x = f C x

lemma Local.off {f} (z : Local f) (h : Cruise K P loss cost) : Off P (cf f) :=
  h.valid.mono fun v x hx hu => z _ _ _ (v.off x hx hu).2.2.2.2.2

lemma Track.leading {h : Cruise K P loss cost} {f} (hf : Track h .d (cf f)) (z : Local f) :
    Leading K (deck P) loss (f (deck P).host) (f (deck P).act) where
  toRated := hf.rated (z.off h)
  far _ hx := h.far_band (f := cf f) hf.band hx
  far_error _ hx hr := h.far_error (f := cf f) hf.band hx (.inr ⟨rfl, hr⟩)

lemma Track.regular {h : Cruise K P loss cost} {f} (hf : Track h .r (cf f)) (z : Local f) :
    Regular K (deck P) loss (f (deck P).host) (f (deck P).act) where
  toLeading := (hf.mono (by decide)).leading z
  global_error _ hx := h.far_error (f := cf f) hf.band hx (.inl rfl)
  transverse i := h.rated (j := .b) (hf.grad_band i) (hf.grad_low i) (off_pd h (z.off h) _)

def coord (i j : Fin 4) : CF := fun B x => B.fr i x j

lemma Local.coord (i j) : Local (coord i j) := fun _ _ _ e => congrFun (e i) j

namespace Cruise

variable (h : Cruise K P loss cost)
include h

lemma coord_track (a i) : Track h .d (cf (coord a i)) :=
  (show Track h .d (row a i) from
    ⟨h.study.rows a i, fun _ hx => ((h.study.pt hx).calm.rows a i)⟩).congr
      fun _ t _ _ => congrFun (install_fr t a i) _

lemma screen_track (a i) : Track h .r (cf (coord (screen a) i)) :=
  (show Track h .r (row (screen a) i) from
    ⟨h.study.rowE a i, fun _ hx => (h.study.pt hx).calm.rows _ i⟩).congr
      fun _ t _ _ => congrFun (install_fr t _ i) _

lemma gamma_track (a b) : Track h .r (cf fun B => B.gamma a b) :=
  .sum fun i => (h.screen_track i (screen a)).mul (h.screen_track i (screen b))

lemma beta_track (a) : Track h .r (cf fun B => B.beta a) :=
  (show Track h .r (β a) from
    ⟨(h.study.beta a).mono (by decide), fun _ hx => (h.study.pt hx).calm.beta a⟩).congr
      fun _ t _ _ => congrFun (install_beta t a) _

lemma lapse_track : Track h .r (cf Box.lapse) :=
  (show Track h .r lapse from
    ⟨h.study.lapse_band, fun _ hx => (h.study.pt hx).calm.lapse_sym⟩).congr
      fun _ _ _ _ => congrFun (install_lapse _ _) _

lemma inv_track : Track h .r lapse⁻¹ :=
  ⟨h.study.lapse_inv, fun _ hx => (h.study.pt hx).calm.inv_lapse⟩

lemma L_track : Track h .r (cf (coord 1 0)) :=
  h.inv_track.congr fun _ t _ _ => congrFun (install_fr t 1 0) _

lemma shift_track (a) : Track h .r (cf fun B => B.shift a) :=
  (show Track h .r (shift a) from
    ⟨h.study.shift_band a, fun _ hx => (h.study.pt hx).calm.shift a⟩).congr
      fun r t _ hx => r.install_shift t hx a

lemma v_track : Track h .d (cf Box.v) :=
  (show Track h .d v from
    ⟨h.study.v_band, fun _ hx => (h.study.pt hx).calm.v⟩).congr
      fun r _ _ hx => r.install_v hx

/-! ## Forcing estimate -/

lemma correction_track : Track h .r correction :=
  ⟨h.study.correction_band, fun _ hx => .sum _ fun a _ =>
    one_mul_sym ((h.study.pt hx).calm.shift a) ((h.study.pt hx).mild.metric _ _)⟩

lemma force_dom {u : ℋ ℝ} (hu : K.g.Dom (1 : ℋ ℝ) u)
    (a : Fin 2) (hx : Ev (x ∈ P.dom))
    (hm : K.g.Dom (pd (screen a) (m P P.act 0 0) x) u) :
    K.g.Dom (pd (screen a) (deck P).act.v x) u := by
  let d : Field := lapse⁻¹ * fun _ _ _ => 2⁻¹
  have t : Track h .r d := h.inv_track.mul (.fixed _)
  have e : Ev (pd (screen a) (deck P).act.v x =
      pd (screen a) (d P P.act) x * (m P P.act 0 0 x + correction P P.act x) +
      d P P.act x * (pd (screen a) (m P P.act 0 0) x + pd (screen a) (correction P P.act) x)) := by
    evt [hx, h.study.ready_act] with hx r
    have eq : (deck P).act.v =ᶠ[𝓝 x]
        (fun y => d P P.act y * (m P P.act 0 0 y + correction P P.act y)) :=
      (r.nhds hx).mono fun _ hy => r.install_v hy
    have dd : DifferentiableAt ℝ (d P P.act) x :=
      ((r.smooth_lapse_inv hx).diff le_top).mul_const _
    have dm := (r.smooth_m hx 0 0).diff le_top
    have dc := (r.smooth_correction hx).diff le_top
    rw [pd_congr _ eq, pd_mul _ dd (dm.fun_add dc), pd_add _ dm dc]
  have vm : K.g.Dom (m P P.act 0 0 x) 1 := h.study.m00.act hx
  have c := h.correction_track
  have vd : K.g.Dom (d P P.act x) 1 := t.band.act hx
  have vc : K.g.Dom (correction P P.act x) 1 := c.band.act hx
  have dd : K.g.Dom (pd (screen a) (d P P.act) x) 1 := (t.grad_band a).act hx
  have pc : K.g.Dom (pd (screen a) (correction P P.act) x) 1 := (c.grad_band a).act hx
  dominance

lemma force_v (a) (hx : Ev (x ∈ P.dom)) : K.g.Dom (pd (screen a) (deck P).act.v x) P.w⁻¹ := by
  have w := h.scale.mono fun z => z.1
  exact h.force_dom (by dominance only [w, h.width]) a hx (h.force a x hx)

lemma calm_v (a) (hx : Ev (x ∈ P.dom)) (hs : Ev (x ∉ P.strong)) :
    K.g.Dom (pd (screen a) (deck P).act.v x) 1 :=
  h.force_dom .refl a hx (h.calm a x hx hs)

lemma ell_act : Elliptic K.g (deck P).act :=
  elliptic h.study.ready_act h.transverse fun _ hx =>
    .pi fun i => .pi fun j => (h.study.back_band i j).act hx

end Cruise

/-! ## Jacobian -/

def jac (i j : Fin 4) : Field := fun _ B x => B.J x i j
def jacInv (i j : Fin 4) : Field := fun _ B x => (B.J x).inv i j

namespace Cruise

variable (h : Cruise K P loss cost)
include h

lemma jac_track (i j) : Track h .d (jac i j) :=
  (show Track h .d (fun p B => J p B i j) from
    ⟨h.study.jac i j, fun _ hx => (h.study.pt hx).mild.jac i j⟩).congr
      fun _ t _ _ => by simp only [J, unit_short t, mul_one, jac]

lemma fr_track (a i) : Track h .d (cf (CF.fr a i)) :=
  ⟨h.study.fr a i, fun _ hx => ((h.study.pt hx).fr a i).mask oneU.ofTang⟩

lemma ten_track (i j) : Track h .d (fun _ B x => tensor B.g (B.y x) i j) :=
  ⟨h.study.g _, fun _ hx => ((h.study.pt hx).mild.g _).mask oneU.ofTang⟩

/-- Obtain sharp symbol ranges after multiplying the inverse Jacobian
by the depth. This gives the unweighted range in the `MacroBounds`
situation; for coarser prices we can pay the full cost of inverse depth. -/
lemma numerator (i j) : Track h .d (cf Box.depth * jacInv i j) := by
  have rowd (a) : Track h .d (row a i) :=
    ⟨h.study.rows a i, fun _ hx => (h.study.pt hx).calm.rows a i⟩
  refine (Track.sum fun a => .sum fun b => .sum fun k =>
    (((rowd a).mul (.fixed (Box.η a b))).mul (h.fr_track b k)).mul
      (h.ten_track k j)).congr (fun {p B} r t x hx => ?_)
  change B.depth x * (B.J x).inv i j = _
  rw [r.J_inv hx, unit_short t, mul_one, mul_inv_cancel_left₀ (r.depth_pos hx).ne']; rfl

lemma jacInv_band (i j) :
    Band (h.study.air 0) ⊤ .d Study.depthSize⁻¹ (jacInv i j) := by
  refine h.study.congr ((h.numerator i j).band.mul_left
    (h.study.depth_inv.mono (j := .d) (by decide))) (fun {p B x} r hx => ?_)
  change _ = (B.depth x * _) * (B.depth x)⁻¹
  field_simp [(r.depth_pos hx).ne']

lemma jacInv_track (hn : Ev (∀ x ∈ P.dom, P.host.depth x = 1)) (i j) :
    Track h .d (jacInv i j) := by
  apply (h.numerator i j).congr_ev
  · evt [hn] with hn; intro x hx; change _ = P.host.depth x * _; rw [hn x hx, one_mul]
  · evt [hn, h.input.base] with hn hb
    intro x hx; change _ = P.act.depth x * _; rw [hb.depth x hx, hn x hx, one_mul]

lemma jac_off (i j) : Off P (jac i j) :=
  h.valid.mono fun z x hx hu => congrFun (congrFun (z.J_off x hx hu) i) j

lemma jacInv_off (i j) : Off P (jacInv i j) :=
  h.valid.mono fun z x hx hu =>
    congrFun (congrFun (congrArg Mat.inv (z.J_off x hx hu)) i) j

end Cruise

end

open Axial Rough ER Filter Topology

open Gauge

/-! ## Assembling coordinates -/

variable {K : Scale} {loss cost s t : ℋ ℝ}

section
variable {d : ℋ Deck} {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    {F U : ℋ (X 4 → ι → E)} {k : Axial.Flag}

lemma env_pi (a : ∀ i, Envelope K d loss s (fun x => F x i)) :
    Envelope K d loss s F := by
  unfold Envelope at a
  choose u b c using a
  refine ⟨(fun z i => u i z), ?_, fun x hx θ => .pi fun i => c i x hx θ⟩
  evt [ev_finite b] with b
  exact fun x hx => ⟨fun θ => funext fun i => (b i x hx).1 θ, funext fun i => (b i x hx).2⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma off_pi (h : ∀ i, Ev (∀ x ∈ d.dom, d.w < |x 0| → U x i = F x i)) :
    Ev (∀ x ∈ d.dom, d.w < |x 0| → U x = F x) :=
  (ev_finite h).mono fun e x hx hu => funext fun i => e i x hx hu

lemma pair_pi (h : ∀ i, Pair K d loss s (fun x => F x i) (fun x => U x i)) :
    Pair K d loss s F U where
  slow x hx := .pi fun i => (h i).slow x hx
  env := env_pi fun i => (h i).env
  off := off_pi fun i => (h i).off

lemma rated_pi (h : ∀ i, Rated K d loss k (fun x => F x i) (fun x => U x i)) :
    Rated K d loss k F U where
  slow x hx := .pi fun i => (h i).slow x hx
  low x hx := .pi fun i => (h i).low x hx
  env := env_pi fun i => (h i).env
  localize x hx := .pi fun i => (h i).localize x hx
  off := off_pi fun i => (h i).off

end

/-! ## Grade bounds -/

variable {P : ℋ Pack}

/-- High pair bounds for a field. -/
structure Duo (K : Scale) (P : ℋ Pack) (loss s : ℋ ℝ) (f : Field) : Prop where
  slow : Opt.Slow K (deck P) loss s (f P P.host)
  env : Envelope K (deck P) loss s (f P P.act)

lemma env_congr {d : ℋ Deck} {f g : ℋ (X 4 → ℝ)} (a : Envelope K d loss s f)
    (e : Ev (∀ x ∈ d.dom, g x = f x)) :
    Envelope K d loss s g := by
  obtain ⟨u, b, c⟩ := a
  refine ⟨u, ?_, c⟩
  evt [b, e] with b e
  intro x hx; rw [e x hx]; exact b x hx

lemma env_add {d : ℋ Deck} {f g : ℋ (X 4 → ℝ)} (a : Envelope K d loss s f)
    (b : Envelope K d loss s g) :
    Envelope K d loss s (fun x => f x + g x) := by
  obtain ⟨u, m, h⟩ := a; obtain ⟨v, n, z⟩ := b
  refine ⟨(fun x => u x + v x), ?_, fun x hx θ => (h x hx θ).add (z x hx θ)⟩
  evt [m, n] with m n
  intro x hx
  simp [(m x hx), (n x hx)]

namespace Duo
variable {f g : Field}

lemma mono (a : Duo K P loss s f) (h : K.g.Dom s t) : Duo K P loss t f where
  slow x hx := (a.slow x hx).mono h
  env := by
    obtain ⟨u, e, b⟩ := a.env
    exact ⟨u, e, fun x hx θ => (b x hx θ).mono h⟩

lemma add (a : Duo K P loss s f) (b : Duo K P loss s g) : Duo K P loss s (f + g) where
  slow x hx := (a.slow x hx).add (b.slow x hx)
  env := env_add a.env b.env

lemma mul (a : Duo K P loss s f) (b : Duo K P loss t g) : Duo K P loss (s*t) (f * g) where
  slow x hx := (a.slow x hx).mul (b.slow x hx)
  env := by
    obtain ⟨u, m, h⟩ := a.env; obtain ⟨v, n, z⟩ := b.env
    refine ⟨(fun x => u x * v x), ?_, fun x hx θ => (h x hx θ).mul (z x hx θ)⟩
    evt [m, n] with m n
    intro x hx; simp [m x hx, n x hx]

lemma fixed (c : ℝ) (hc : K.g.Dom c s) : Duo K P loss s (fun _ _ _ => c) :=
  ⟨fun _ _ => .const hc, (fun _ => c), by simp, fun _ _ _ => .const hc⟩

lemma sum {ι : Type} {f : ι → Field} (w : Finset ι) (h : ∀ i, Duo K P loss s (f i)) :
    Duo K P loss s (fun p B x => ∑ i ∈ w, f i p B x) := by
  simp only [← Finset.sum_apply]
  exact Finset.sum_induction _ _ (fun _ _ => add) (fixed 0 .zero) fun i _ => h i

lemma congr {f g : CF} (a : Duo K P loss s (cf f)) (hv : Ev (deck P).Valid)
    (e : Agree f g) : Duo K P loss s (cf g) where
  slow x hx := (a.slow x hx).congr (by
    evt [hv, hx] with v hx
    have n := v.host.open_dom.eventually_mem (v.same.symm ▸ hx)
    exact n.mono fun _ hy => (e _ v.host hy).symm)
  env := env_congr a.env (hv.mono fun v _ hx => (e _ v.act hx).symm)

lemma pair (a : Duo K P loss s f) (ho : Off P f) :
    Pair K (deck P) loss s (f P P.host) (f P P.act) :=
  ⟨a.slow, a.env, ho⟩

end Duo

namespace Cruise
variable (h : Cruise K P loss cost) {f : Field}
include h

lemma loss_cost : K.g.Dom loss cost := by
  dominance only [h.loss_small, h.cost_big, h.ell, h.ell_small]

lemma phase_cost : K.g.Dom (P.Ω * loss) cost := by
  dominance only [h.loss_small, h.cost_big, h.ell, h.ell_small, h.input.phase, h.loss_R]

lemma cap_cost (i) : K.g.Dom (cap loss P.ℓ i) cost := by
  unfold cap
  split <;> dominance only [h.loss_small, h.cost_big, h.ell, h.ell_small]

lemma duo_pd (a : Duo K P loss s f) (i) :
    Duo K P loss (s * cost) (fun p B => pd i (f p B)) where
  slow x hx := ((a.slow x hx).pd i le_top).mono (Dom.refl.mul h.loss_cost)
  env := by
    obtain ⟨u, e, b⟩ := a.env
    refine ⟨phaseD P i u, ev_on ?_, fun x hx θ => ?_⟩
    · intro x hx
      evt [e, h.input.base, hx, (b x hx (P.Ω*x 0)).uc.diff le_top] with e hb hx d
      have n := hb.act.open_dom.eventually_mem hx
      refine ⟨period_phaseD (n.mono fun y hy => (e y hy).1) _, ?_⟩
      change DifferentiableAt ℝ u (phase P x) at d
      exact (pd_phase d i).symm.trans (pd_congr i (n.mono fun y hy => (e y hy).2))
    · refine phaseD_sym (b x hx θ) le_top i (Dom.refl.mul (h.cap_cost i)) ?_
      change K.g.Dom (_ * (s * loss)) _
      unfold fast
      by_cases z : i = 0 <;> simp only [z, ↓reduceIte] <;> dominance only [h.phase_cost]

lemma duo {w : Size} (a : Band (h.study.air 0) ⊤ .d w f)
    (z : On P fun x => K.g.Dom (w P x) cost) :
    Duo K P loss cost f where
  slow := h.slow_of a z
  env := by
    have q := h.study.air 0
    have b : Envelope K (deck P) loss cost (f P P.host) := by
      refine ⟨(fun y => f P P.host y.1), by simp, fun x hx θ => ?_⟩
      exact ((lift ((a.host x hx).cost (slow_edge q.base)) θ).cost
        (h.wave_cap q x)).mono (z x hx)
    refine env_congr (env_add (h.envelope_of a ?_) b) (by simp)
    intro x hx
    obtain ⟨e, c⟩ := q.tiny hx (show Tier.d ≤ .b by decide)
    constructor <;> dominance only [z x hx, e.small, c.small]

lemma plain (a : Band (h.study.air 0) ⊤ .d 1 f) : Duo K P loss cost f :=
  h.duo a (fun _ _ => by simp only [Pi.one_apply]; dominance only [h.cost_ge])

lemma jacInv_duo (i j) : Duo K P loss cost (jacInv i j) :=
  h.duo (h.jacInv_band i j) h.cost_depth

/-- Each regular-coordinate derivative costs two powers:
inverse Jacobian and differentiation (including fast phase). -/
lemma reg {f : CF} {n : ℕ} (a : Duo K P loss (cost ^ n) (cf f)) (i) :
    Duo K P loss (cost ^ (n + 2)) (cf (CF.reg i f)) :=
  .sum (s := cost ^ (n+2)) Finset.univ
    (fun j => ((h.jacInv_duo j i).mul (h.duo_pd a j)).mono (by dominance only))

lemma grade {n f} (hf : Grade n f) : Duo K P loss (cost ^ n) (cf f) := by
  induction hf with
  | g i => simp only [pow_one]; exact h.plain (h.study.g i)
  | u i j => simp only [pow_one]; exact h.plain (h.study.u i j)
  | inv00 => simp only [pow_one]; exact h.plain h.study.inv00
  | aux i => simp only [pow_one]; exact h.plain (h.study.aux i)
  | fr a i => simp only [pow_one]; exact h.plain (h.study.fr a i)
  | depth => simp only [pow_one]; exact h.plain h.study.depth_plain
  | depth_inv => simp only [pow_one]; exact h.duo (h.study.depth_inv.mono (by decide)) h.cost_depth
  | scale => simp only [pow_one]; exact ⟨h.sigma.slow, h.sigma.env⟩
  | scale_inv => simp only [pow_one]; exact ⟨h.sigma_inv.slow, h.sigma_inv.env⟩
  | reg i _ ih => exact h.reg ih i
  | rat => simp only [pow_zero]; exact .fixed _ (.const _)
  | add _ _ a b => exact a.add b
  | mul _ _ a b => simp only [pow_add]; exact a.mul b
  | congr _ e a => exact a.congr h.valid e
  | mono _ e a => exact a.mono (by dominance only [e, h.cost_ge])

lemma generated {f} (a : Generated f) : Off P (cf f) :=
  h.valid.mono fun v => v.generated_off a

/-! ## Table -/

lemma tagged {f j} (a : Tagged 8 j f) :
    Rated K (deck P) loss j (f (deck P).host) (f (deck P).act) := by
  have b := h.study.tagged a (by decide)
  rw [Study.reserve, ENat.top_sub_natCast] at b
  exact h.rated b (fun _ hx => Point.short_cost h.transverse
    (((h.study.pt hx).tagged (j := 10) a (by decide)).mask (Point.tang_mask j)))
    (h.generated a.generated)

lemma table : Table K (deck P) loss cost where
  valid := h.valid
  scales := by
    evt [h.input.base, h.scale] with a b
    exact ⟨a.pos.1, a.pos.2.1, b.1, b.2.1, b.2.2, a.pos.2.2.2.1⟩
  phase := h.input.phase.trans h.loss_R
  phase_inv := h.phase_inv
  beta i := (h.beta_track i).regular (Local.coord 0 _)
  shift i := (h.shift_track i).regular (fun _ _ _ e => by
    simp only [Box.shift, Box.v, Box.lapse, Box.beta, Box.D, Box.L, e])
  lapse := h.lapse_track.regular (fun _ _ _ e => by simp only [Box.lapse, Box.L, e])
  lapse_inv := h.L_track.regular (Local.coord _ _)
  screen_vec i j := (h.screen_track i j).regular (Local.coord _ _)
  gamma i j := (h.gamma_track i j).regular (fun _ _ _ e => by simp only [Box.gamma, Box.E, e])
  ell_host := elliptic_host h.input.base h.transverse h.input.mild
  ell_act := h.ell_act
  v := h.v_track.leading (fun _ _ _ e => by simp only [Box.v, Box.lapse, Box.L, e])
  strong_info := h.strong_info
  force i _ := h.force_v i
  calm i _ := h.calm_v i
  tagged _ _ := h.tagged
  grade _ _ a := (h.grade a).pair (h.generated ⟨_, a⟩)
  frame i := rated_pi fun j => (h.coord_track i j).rated ((Local.coord i j).off h)
  jac := pair_pi fun i => pair_pi fun j =>
    (h.plain (h.jac_track i j).band).pair (h.jac_off i j)
  jac_inv := pair_pi fun i => pair_pi fun j => (h.jacInv_duo i j).pair (h.jacInv_off i j)

lemma macroBounds (t : ℋ ℝ) (hn : Ev (∀ x ∈ P.dom, P.host.depth x = 1 ∧
      P.host.y x 0 = x 1 + t ∧ P.act.y x 0 = x 1 + t)) :
    MacroBounds K (deck P) loss t where
  normal := by
    evt [hn, h.input.base] with n a
    intro x hx
    exact ⟨(n x hx).1, (a.depth x hx).trans (n x hx).1, (n x hx).2⟩
  jac := rated_pi fun i => rated_pi fun j => (h.jac_track i j).rated (h.jac_off i j)
  jac_inv := rated_pi fun i => rated_pi fun j =>
    (h.jacInv_track (hn.mono fun n x hx => (n x hx).1) i j).rated (h.jacInv_off i j)

end Cruise

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Frame.Make
