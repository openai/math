module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.RunnerBasin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Recovery.Story
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysWardEnergy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysLoadLoader
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Theory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.More
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Physical geometry for delivery

Tensors, cradle edges and placements used in paying the Ward gain while taking the
metric through to the quiet entrance conditions. ADS `jbelt`, `dstations`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pay

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc D

open scoped XPay
open Recovery EE.Spot Cal Filter
open scoped Matrix

variable [Zoom]

abbrev VF := K4 → Fin 4 → KC

section
variable [Request] [Design] [Forecast] {s : Stage} {c : Chamber} {G : Rest}
local notation "P" => c.pen s
local notation "N" => c.norm s
local notation "τ" => c.tick s

def carry (c : Chamber) (s : Stage) (V : VF) : VF :=
  fun X => c.toPenB s X (V (c.pen s X))

variable (k : c.Kit s G)
include k

lemma pair {u} (hu : u ∈ s.U) (F g : MF) :
    EE.pair (c.carry s F u) (c.pullG s g u) =
      (N * τ u) • EE.pair (F (P u)) (g (P u)) := by
  have p (a b : KM) : EE.pair a b = (a * bᵀ).trace := rfl
  rw [p, p, Room.pullG, Chamber.carry, Room.toPenD_apply, Room.toPenG_apply,
    Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
    Matrix.trace_smul, smul_smul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    ← mul_assoc, mul_assoc _ _ (_ᵀ), ← Matrix.transpose_mul, k.boost_lower_map hu,
    Matrix.transpose_one, mul_one, ← mul_assoc, Matrix.trace_mul_cycle, ← mul_assoc,
    k.boost_lower_map hu, one_mul]

private lemma chart {u} (hu : u ∈ s.U) : IsChartAt P u := ⟨k.pen_nice hu, k.boost_det hu⟩

omit k in
private lemma jac_eq (X : K4) :
    EE.Spot.jac KC P X = (c.boost s X).map (algebraMap K KC) := by
  ext i j : 1
  rw [EE.Spot.jac_apply]
  rfl

variable [ZoomTheory] [ArcTheory]

private lemma factor {u} (hu : u ∈ s.U) :
    ∃ a : K, ∀ᶠ x in nhdsZ u, N * τ x = (c.boost s x).det * a := by
  let f x := (c.boost s x).det
  have h : HolAt f u := (k.pen_nice hu).jac.det
  obtain ⟨p, hp⟩ := exists_low (k.boost_det hu)
  obtain ⟨q, hq⟩ := h.contAtZ p
  rcases (k.boost_det hu).lt_or_gt with huv|huv
  · refine ⟨-N, eventually_of_mem (disc_mem_nhdsZ q) fun x hx => ?_⟩
    have i := (abs_lt.mp (High.abs_lt (hq hx) hp)).2
    rw [abs_of_neg huv, sub_lt_iff_lt_add, neg_add_cancel] at i
    rw [Room.tick, abs_of_neg i, mul_neg, mul_neg, mul_comm]
  · refine ⟨N, eventually_of_mem (disc_mem_nhdsZ q) fun x hx => ?_⟩
    have i := (abs_lt.mp (High.abs_lt (hq hx) hp)).1
    rw [abs_of_pos huv, lt_sub_iff_add_lt, neg_add_cancel] at i
    rw [Room.tick, abs_of_pos i, mul_comm]

omit [Request] [Design] [Forecast] k [ZoomTheory] [ArcTheory] in
private lemma dcongr {f g : VF} {u} (e : f =ᶠ[nhdsZ u] g) :
    EE.Spot.div f u = EE.Spot.div g u :=
  Finset.sum_congr rfl fun i _ => difZ_congr (e.mono fun _ h => congrFun h i) _

lemma div_carry {u} (hu : u ∈ s.U) {V : VF} (hV : niceV V (P u)) :
    Recovery.div (carry c s V) u = (N * τ u) • Recovery.div V (P u) := by
  obtain ⟨a, ha⟩ := factor k hu
  let b := algebraMap K KC a
  have hdet x : (EE.Spot.jac KC P x).det = algebraMap K KC (c.boost s x).det := by
    rw [jac_eq]
    exact ((algebraMap K KC).map_det _).symm
  refine (dcongr ?_).trans (((chart k hu).div_pull (hV.smul (nice_const b))).trans ?_)
  · filter_upwards [ha, disc_mem_nhdsZ s.fee] with x e xe
    rw [carry, Room.toPenB_apply, e, hdet, jac_eq,
      Matrix.inv_eq_right_inv (k.boost_lower_map (k.disc_U hu xe)),
      Matrix.mulVec_smul, ← IsScalarTower.algebraMap_smul KC, map_mul, mul_smul]
  · have h : EE.Spot.div (fun y => b • V y) (P u) = b * EE.Spot.div V (P u) := by
      rw [EE.Spot.div, EE.Spot.div, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => D_const_mul b (hV i) i
    have e : N * τ u = (c.boost s u).det * a :=
      mem_of_mem_nhdsZ (x := u) (S := {x | N * τ x = (c.boost s x).det * a}) ha
    rw [hdet, h, e, Algebra.smul_def, map_mul, mul_assoc]
    rfl

end

private lemma root {a : K} (ha : 0 < a) {z : KC} (hz : 0 < z.re) :
    KC.sqrt ((a : KC)^2 * z) = (a : KC) * KC.sqrt z := by
  apply KC.sqrt_eq
  · simpa [pow_two] using mul_pos (mul_pos ha ha) hz
  · simpa using mul_pos ha (KC.sqrt_re_pos hz)
  · rw [mul_pow, KC.sq_sqrt hz]

private lemma boundary_smul [ZoomTheory] {a : KC} (ha : a ≠ 0) {g h : MF} {u}
    (hg : niceM g u) (hh : niceM h u) (μ : K4 → KC) {ν : K4 → KC}
    (hv : ν u = a ^ 2 * μ u) :
    boundary ν (fun x => a • g x) (fun x => a • h x) u = a • boundary μ g h u := by
  rw [boundary, boundary, hv, inv_smul ha, dm_const_smul _ hg, dm_const_smul _ hh]
  have i := EE.boundary_rescale (mul_inv_cancel₀ ha) 1 (a ^ 2) (μ u)
    (g u)⁻¹ (dm g u) (h u) (dm h u)
  simpa only [mul_one, pow_two, mul_assoc, mul_inv_cancel₀ ha] using i

section

variable [Request] [Design] [Forecast] {s : Stage} {c : Chamber} {G : Rest}
local notation "P" => c.pen s
local notation "N" => c.norm s
local notation "τ" => c.tick s
local notation "A" => algebraMap K KC

private lemma pullG (g : MF) :
    c.pullG s g = (fun x => A N • EE.Spot.pull P g x) := by
  funext x
  rw [Room.pullG, Room.toPenG_apply, IsScalarTower.algebraMap_smul,
    EE.Spot.pull, jac_eq]
  rfl

variable (k : c.Kit s G) {u : K4} (hu : u ∈ s.U) {g : MF} (sign : (g (c.pen s u)).det.re < 0)
include k hu sign

private lemma vol :
    Raw.vol (c.pullG s g) u =
      A N ^ 2 * (A (τ u) * Raw.vol g (P u)) := by
  let b := c.boost s u
  have det : (b.map A).det = A b.det := ((A).map_det _).symm
  have i : -(c.pullG s g u).det = A (N ^ 2 * τ u) ^ 2 * -(g (P u)).det := by
    rw [Room.pullG, Room.toPenG_apply, ← algebraMap_smul KC, Matrix.det_smul,
      Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Fintype.card_fin, det, Room.tick,
      ← map_pow _ _ 2, mul_pow, sq_abs, map_mul, map_pow, map_pow, map_pow]
    change -(A N ^ 4 * (A b.det * (g (P u)).det * A b.det)) =
      (A N ^ 2)^2 * A b.det ^ 2 * -(g (P u)).det
    ring
  rw [Raw.vol, i, Raw.vol]
  have j : 0 < (-(g (P u)).det).re := by simpa using sign
  refine (root (mul_pos (pow_pos k.norm_pos 2) (k.tick_pos hu)) j).trans ?_
  rw [show KC.ofK = ⇑A from rfl, map_mul, map_pow, mul_assoc]

variable [ZoomTheory] [EE.Theory] (hg : IsMetricAt g (c.pen s u))
include hg

lemma carry_E (Λ : KC) :
    Raw.E ((N : KC)⁻¹ * Λ) (c.pullG s g) u = c.carry s (Raw.E Λ g) u := by
  let μ := Raw.vol (c.pullG s g)
  let ν (_ : K4) := A (τ u) * Raw.vol g (P u)
  change density ((A N)⁻¹ * Λ) μ _ u = _
  have f := chart k hu
  have i := f.density_push hg Λ (Raw.vol g) (ν := ν) (A (τ u)) rfl
  rw [jac_eq] at i
  rw [pullG, density_smul ((map_ne_zero_iff A (RingHom.injective _)).mpr k.norm_pos.ne')
    (hg.pull f).nice Λ ν (vol k hu sign), Chamber.carry, Room.toPenD_apply,
    ← algebraMap_smul KC, Raw.E, ← Matrix.smul_mul, ← Matrix.mul_smul, ← i,
    ← mul_assoc, ← mul_assoc, k.lower_boost_map hu, one_mul,
    mul_assoc, ← Matrix.transpose_mul, k.lower_boost_map hu, Matrix.transpose_one, mul_one]

lemma carry_B {h : MF} (hn : niceM h (P u)) (hs : ∀ᶠ x in hood (P u), (h x).IsSymm) :
    boundary (Raw.vol (c.pullG s g)) (c.pullG s g) (c.pullG s h) u =
      carry c s (boundary (Raw.vol g) g h) u := by
  let μ := Raw.vol (c.pullG s g)
  let ν (_ : K4) := A (τ u) * Raw.vol g (P u)
  change boundary μ _ _ u = _
  have f := chart k hu
  have hh : IsSymmAt h (P u) := ⟨hn, hs⟩
  have i := f.boundary_pull hg hh (Raw.vol g) (ν := ν) (A (τ u)) rfl
  rw [jac_eq] at i
  rw [pullG, pullG, boundary_smul ((map_ne_zero_iff A (RingHom.injective _)).mpr k.norm_pos.ne')
    (hg.pull f).nice (hh.pull f.nice).nice ν (vol k hu sign), carry, Room.toPenB_apply,
    ← algebraMap_smul KC (N * τ u), map_mul, mul_smul, ← Matrix.mulVec_smul, ← i,
    Matrix.mulVec_mulVec, k.lower_boost_map hu, Matrix.one_mulVec]

end

/-! ## Vacuum on the quiet side -/

section
variable [ZoomTheory] {Λ a : K} {g : Metric} {u : K4}

private lemma ein_smul (ha : a ≠ 0) (hg : niceM g u) :
    einstein (a * Λ) (fun y => a⁻¹ • g y) u = einstein Λ g u := by
  rw [einstein, einstein, dm_const_smul _ hg, ddm_const_smul _ hg,
    inv_smul (inv_ne_zero ha), inv_inv]
  have i := EE.einstein_rescale (inv_mul_cancel₀ ha) 1 Λ (g u) (g u)⁻¹ (dm g u) (ddm g u)
  simpa only [one_pow, one_smul, mul_one] using i

private lemma jac_dil : Jac (dil a) u = Matrix.diagonal (dilWeight a) := by
  ext i j
  change D j (fun y => dilWeight a i * y i) u = _
  rw [D_const_mul _ (nice_proj i), D_proj,
    Matrix.diagonal_apply]
  simp only [eq_comm (a := i)]
  split <;> simp

private lemma dil_chart (ha : a ≠ 0) : IsChartAt (dil a) u where
  nice i := (nice_const _).mul (nice_proj i)
  det_ne := by
    rw [jac_dil, Matrix.det_diagonal]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    fin_cases i <;> simp [dilWeight, ha]

private lemma dil_pull :
    dilate a g = fun y => (a ^ 2)⁻¹ • EE.Spot.pull (dil a) g y := by
  ext y i j
  rw [dilate, Matrix.of_apply, EE.Spot.pull, EE.pull, jac_self, jac_dil, Matrix.smul_apply,
    Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul, smul_eq_mul,
    div_eq_mul_inv]
  ring

local notation "A" => algebraMap K KC

private lemma E_map (hg : IsMetricAt g u) (he : einstein Λ g u = 0) :
    Raw.E (A Λ) (fun x => (g x).map A) u = 0 := by
  let k := fun x => (g x).map A
  have hd : dm k u = fun i => (dm g u i).map A :=
    funext fun i => Matrix.ext fun m n => D_map (hg.nice m n) i
  have hdd : ddm k u = fun i j => (ddm g u i j).map A := by
    ext i j m n : 3
    have h := hg.nice m n
    exact (D_congr ((nice_map (E := KC) h).diff j) (h.eventually.mono fun _ hy => D_map hy j) i).trans
      (D_map (h.diff j) i)
  have hi : ((g u).map A)⁻¹ = (g u)⁻¹.map A :=
    Matrix.inv_eq_left_inv (by
      change (A).mapMatrix _ * (A).mapMatrix _ = _
      rw [← map_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg.det_ne), map_one])
  rw [Raw.E, density, EE.density, hi, hd, hdd, ← EE.map_einstein]
  rw [einstein] at he
  rw [he, Matrix.map_zero _ (map_zero _), EE.raise, mul_zero, zero_mul, smul_zero]

private lemma dil_vac [EE.Theory] (ha : a ≠ 0)
    (hg : IsMetricAt g (dil a u)) (he : einstein Λ g (dil a u) = 0) :
    Raw.E (A (a ^ 2 * Λ)) (fun x => (dilate a g x).map A) u = 0 := by
  have p := hg.pull (dil_chart ha)
  have b := pow_ne_zero 2 ha
  apply E_map
  · rw [dil_pull]
    exact p.smul (nice_const _) (inv_ne_zero b)
  rw [dil_pull, ein_smul b p.nice, (dil_chart ha).einstein_pull hg,
    EE.Spot.pull, he, EE.pull, mul_zero, zero_mul]
end

/-! ## The cradle -/

private lemma persist {u : K4} {f : K4 → K} (hf : ContAtZ f u) (h : 0 < f u) : ∀ᶠ x in hood u, 0 < f x := by
  obtain ⟨p, hp⟩ := exists_low h.ne'
  obtain ⟨q, hq⟩ := hf p
  refine eventually_of_mem (disc_mem_nhdsZ q) fun x hx => ?_
  have i := (abs_lt.mp (High.abs_lt (hq hx) hp)).1
  rwa [abs_of_pos h, lt_sub_iff_add_lt, neg_add_cancel] at i

variable [Request] [Design] [Forecast]

structure Decks (c : Chamber) (s : Stage) (G : Rest) (w : ℝ) (j : Metric) : Prop where
  ticket : c.Ticket s G w j
  seed : c.Seedling s G j
  kit : c.Kit s G
  inside : Recoil.Inside s c (0.70 * s.front)

namespace Decks

variable {s : Stage} {c : Chamber} {G : Rest} {w : ℝ} {j : Metric}
  (d : Decks c s G w j) {u : K4}
include d
local notation "Ω" => c.lowΩ s

omit d in
lemma build [LoaderTheory] [RoomTheory] [ArcTheory] (t : c.Ticket s G w j) (l : c.LoaderTicket s) :
    Decks c s G w j :=
  ⟨t, LoaderTheory.seedling t l, t.proper.kit, Basin.cradle_inside t.proper (Basin.low_front _)⟩

lemma hood_low (hu : u ∈ Ω) : ∀ᶠ x in hood u, x ∈ Ω :=
  eventually_of_mem (disc_mem_nhdsZ _) fun _ hx => d.inside.span.thick _ hu hx

lemma vacuum [ZoomTheory] [EE.Theory] (hu : u ∈ Ω) :
    Raw.E (G.pen s.α).lam (s.wash c.shh) u = 0 := by
  have b := d.ticket.whisper.quiet
  exact dil_vac (mon_pos _).ne' (b.metric _) (b.vacuum
    ((d.inside.narrow _ hu).high (by xpay s.weight_pos [])))

lemma wash_nice [ZoomTheory] : niceM (s.wash c.shh) u := by
  have h := ((d.ticket.whisper.quiet.metric _).pull
    (dil_chart (a := s.α) (u := u) (mon_pos _).ne')).nice.smul (nice_const ((s.α ^ 2)⁻¹))
  rw [← dil_pull] at h
  exact fun i j => nice_map (h i j)

lemma lambda : ((G.pen s.α).lam : KC) = ((c.norm s : K) : KC)⁻¹ * c.silent.Λ := by
  rw [d.ticket.lambda_eq, d.ticket.lambda, ← KC.ofK_inv, ← KC.ofK_mul,
    Room.norm, inv_inv, mul_comm c.len, mul_pow, mul_assoc, ← mul_assoc (c.len ^ 2),
    mul_inv_cancel₀ (pow_ne_zero 2 d.ticket.proper.len.pos.ne'), one_mul]
  rfl

lemma ξ_pos (u : K4) : 0 < s.ξ (u 3) :=
  d.ticket.proper.valid.frame.plane.ξ_pos _

section
variable [ArcTheory] [ZoomTheory]

private lemma nice_lane : nice (Soft.lane s) u :=
  have h : HolAt s.ξ (u 3) := ⟨_, d.ticket.proper.valid.frame.plane.ξ_reg.hol _⟩
  have i : nice (fun y => s.ξ (y 3)) u := h.comp (f := fun y : K4 => y 3) (nice_proj (x := u) 3)
  (nice_proj 2).div i (d.ξ_pos u).ne'

lemma lane_lt {x r : K} (h : x < r * Soft.lane s u) : ∀ᶠ y in hood u, x < r * Soft.lane s y := by
  let f y := r * Soft.lane s y - x
  have hf : HolAt f u := ((nice_const r).mul d.nice_lane).sub (nice_const x)
  exact (persist hf.contAtZ (sub_pos.mpr h)).mono fun _ => sub_pos.mp

variable {e : ℤˣ}

private lemma approach (hu : u ∈ half s c e) {P : K4 → Prop}
    (h : ∀ᶠ x in hood u, P x) :
    ∃ x ∈ half s c e, (∀ᶠ y in hood x, y ∈ half s c e) ∧ P x := by
  obtain ⟨q, hq⟩ := eventually_nhdsZ_iff.mp (h.and (d.hood_low hu.1))
  let a := ((e : ℤ) : K)
  let z := a * mon q
  let x := u + Pi.single 2 z
  have pz : Price q z := by
    rcases Int.units_eq_one_or e with rfl|rfl <;>
      simpa [z, a] using Price.mon q
  have px : Price q (x - u) := by
    rw [show x - u = _ from add_sub_cancel_left ..]
    intro i
    by_cases hi : i = 2
    · simpa only [hi, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hi]; exact Price.zero

  have step : -2 < a * Soft.lane s x := by
    refine lt_of_le_of_lt (show -2 ≤ a * Soft.lane s u from hu.2) ?_
    have x2 : x 2 = u 2 + z := by simp [x]
    have x3 : x 3 = u 3 := by simp [x]
    have aa : a * a = 1 := by rcases Int.units_eq_one_or e with rfl|rfl <;> simp [a]
    rw [Soft.lane, Soft.lane, x2, x3, add_div, mul_add, lt_add_iff_pos_right,
      ← mul_div_assoc, show z = a * mon q from rfl, ← mul_assoc, aa, one_mul]
    exact div_pos (mon_pos _) (d.ξ_pos u)
  exact ⟨x, ⟨(hq x px).2, step.le⟩,
    ((d.hood_low (hq x px).2).and (d.lane_lt step)).mono fun _ i => ⟨i.1, i.2.le⟩,
    (hq x px).1⟩

private lemma half_D {f g : K4 → KC}
    (hf : ∀ x ∈ half s c e, nice f x) (hg : ∀ x ∈ half s c e, nice g x)
    (h : Set.EqOn f g (half s c e)) (i : Fin 4) :
    Set.EqOn (Cal.D i f) (Cal.D i g) (half s c e) := by
  intro x hx
  by_contra hne
  obtain ⟨y, hy, he, hyne⟩ := d.approach hx
    ((((hf x hx).diff i).sub ((hg x hx).diff i)).eventually_ne (sub_ne_zero.mpr hne))
  exact sub_ne_zero.mp hyne (D_congr (hf y hy) (he.mono fun _ he => h he) i)

lemma half_E {g h : MF}
    (hg : ∀ x ∈ half s c e, niceM g x) (hh : ∀ x ∈ half s c e, niceM h x)
    (he : Set.EqOn g h (half s c e)) (Λ : KC) :
    Set.EqOn (Raw.E Λ g) (Raw.E Λ h) (half s c e) := by
  intro x hx
  have i (j m n) := d.half_D (fun u hu => hg u hu m n) (fun u hu => hh u hu m n)
    (fun _ hu => congrArg (fun M => M m n) (he hu)) j
  have i₁ : dm g x = dm h x := funext fun j => Matrix.ext fun m n => i j m n hx
  have i₂ : ddm g x = ddm h x :=
    funext fun k => funext fun j => Matrix.ext fun m n =>
      d.half_D (fun u hu => (hg u hu m n).diff j) (fun u hu => (hh u hu m n).diff j)
        (i j m n) k hx
  rw [Raw.E, Raw.E, density, density, Raw.vol, Raw.vol, he hx, i₁, i₂]

end

omit d in
lemma depth_nonneg (h : u ∈ Ω) : 0 ≤ c.depth s u :=
  h.2.2.nonneg (Basin.low_front s).pos.le

lemma active (hu : u ∈ s.U) (he : s.half (-1) u) : 0.8 * c.xJ ≤ c.depth s u :=
  (mul_le_mul_of_nonneg_right (by norm_num : (0.8 : K) ≤ 0.9)
    d.ticket.proper.positive_xJ.le).trans (d.seed.active hu he)

lemma active_trail (hu : u ∈ half s c (-1)) :
    c.pen s u ∈ c.Trail s (0.8 * c.xJ) :=
  ⟨hu.1.2.1, Fuzzy.of_le (d.active hu.1.1 hu.2)⟩

lemma strip_low (hu : u ∈ strip s) : u ∈ Ω :=
  (d.inside.inner u hu.1 hu.2).1

lemma order : left s ≤ right s :=
  (d.inside.middle 0 Price.zero).1.trans (d.inside.middle 0 Price.zero).2

lemma left_low (hu : u 2 = left s) : u ∈ Ω :=
  d.strip_low ⟨hu.ge, hu.trans_le d.order⟩

lemma right_low (hu : u 2 = right s) : u ∈ Ω :=
  d.strip_low ⟨d.order.trans hu.ge, hu.le⟩

omit d in
lemma χtail {x : K} (hx : 0 ≤ x) : s.χtail x = 1 :=
  K.smoothTransition.one_of_one_le ((by norm_num : (1 : K) ≤ 0 + 2).trans
    (add_le_add_left (div_nonneg hx (mon_pos _).le) _))

end Decks

section

variable [PlaneTheory] {s : Stage} (hs : s.Valid) {u : K4} {e : ℤˣ}
include hs

lemma right_far (h : u 2 = right s) : 2 < Soft.lane s u := by
  suffices 2 < ((↑(1 : ℤˣ) : ℤ) : K) * Soft.lane s u by simpa
  apply far hs
  rw [Units.val_one, Int.cast_one, one_mul, h, right, le_div_iff₀ (show 0 < s.α from mon_pos _)]
  exact (Basin.smaller ((Price.mon _).mul (Price.mon _))
    (ExactPrice.mon _).low (mon_pos _) (by xpay s.weight_pos [])).le

lemma wing_local [ZoomTheory] [ArcTheory] (h : ExactPrice (-s.belt) (Soft.lane s u)) :
    ∀ᶠ x in hood u, wing s e (x 2) = wing s e (u 2) := by
  let f (x : K4) := ((e : ℤ) : K) * x 2
  have hf : nice f u := (nice_const _).mul (nice_proj 2)
  rcases dichotomy hs (e := e) h with neg | ⟨lo, hi⟩
  · have a := persist (ArcTheory.contAtZ hf.neg) (neg_pos.mpr neg)
    exact a.mono fun _ ha => (wing_zero (neg_pos.mp ha).le).trans (wing_zero neg.le).symm
  · filter_upwards [persist (ArcTheory.contAtZ (hf.sub (nice_const _))) (sub_pos.mpr lo),
      persist (ArcTheory.contAtZ ((nice_const _).sub hf)) (sub_pos.mpr hi)] with y a b
    exact (wing_one (sub_pos.mp a).le (sub_pos.mp b).le).trans (wing_one lo.le hi.le).symm
end

section
open scoped Ultra.Auction

variable {s : Stage} {c : Chamber} {G : Rest} {w : ℝ} {j : Metric}
  (d : Decks c s G w j) {u : K4} {e : ℤˣ}

lemma half_of_far (h : 2 < ((e : ℤ) : K) * Soft.lane s u) : s.half e u :=
  (show (-2 : K) ≤ 2 by norm_num).trans h.le

lemma snap_far (h : 2 < ((e : ℤ) : K) * Soft.lane s u) :
    s.hush u = if e = 1 then 1 else 0 := by
  change snap (Soft.lane s u) = _
  rcases Int.units_eq_one_or e with rfl|rfl
  · rw [ite_eq_left rfl]
    apply K.smoothTransition.one_of_one_le
    norm_num at h
    linarith only [h]
  · rw [ite_eq_right (by decide)]
    apply K.smoothTransition.zero_of_nonpos
    norm_num at h
    linarith only [h]

lemma active_hush (h : 1 - s.hush u ≠ 0) : s.half (-1) u := by
  by_contra! nh
  have q := lt_of_not_ge nh
  change _ * Soft.lane s u < -2 at q
  exact sub_ne_zero.mp h (by rw [snap_far (e := 1) (by simpa using q), ite_eq_left rfl])

lemma quiet_hush (h : s.hush u ≠ 0) : s.half 1 u := by
  by_contra! nh
  have q := lt_of_not_ge nh
  change _ * Soft.lane s u < -2 at q
  exact h (by rw [snap_far (e := -1) (by simpa using neg_lt_neg q), ite_eq_right (by decide)])

lemma price_hush : Price 0 (s.hush u) :=
  Price.one.of_le (K.smoothTransition.nonneg _) (K.smoothTransition.le_one _)

lemma left_air (h : u 2 = left s) :
    ∀ᶠ x in hood u, ¬Price (s.fy (0.355 * s.w)) (s.α * x 2) := by
  let r := s.fy (0.355 * s.w)
  refine eventually_nhdsZ_iff.mpr ⟨r, fun x hx hp => ?_⟩
  have i := hp.sub (((Price.mon _).mul (hx 2)).mono
    (show r ≤ s.fy ((1 - s.β) / 2) + r by unfold r; xpay s.weight_pos []))
  change Price _ (s.α * x 2 - s.α * (x 2 - u 2)) at i
  rw [← mul_sub, sub_sub_cancel, h, left, mul_div_cancel₀ _ (show s.α ≠ 0 from (mon_pos _).ne')] at i
  exact (ExactPrice.mon (s.fy (0.335 * s.w))).neg.low (i.high (by xpay s.weight_pos []))

include d
attribute [local price_def] Params.frontCost

lemma Decks.front [RoomTheory] (hu : u ∈ s.U) (h : 0 ≤ c.depth s u)
    (h' : c.depth s u ≤ 10 * s.front) :
    s.hush u = 1 ∧ ¬ Price (s.fy (2.5 * s.w)) (s.α * u 2) := by
  have p : Price s.frontCost (c.depth s u) :=
    ((Price.ofNat 10).mul (Price.mon _)).mono (zero_add _).ge |>.of_le h h'
  refine ⟨?_, fun q => Basin.front_normal d.ticket.proper hu p
    (q.high (by xpay s.weight_pos []))⟩
  by_contra hne
  have a := Basin.anchor d.ticket
  exact (Basin.smaller p a.gate_exact.low a.gate_pos (by xpay s.weight_pos [])).not_ge
    (d.active hu (active_hush (sub_ne_zero.mpr (Ne.symm hne))))

lemma Decks.right_beacon (h : u 2 = right s) :
    s.wash c.shh =ᶠ[hood u] s.wash c.b := by
  refine eventually_nhdsZ_iff.mpr ⟨s.fy (1.1 * s.w), fun x hx => ?_⟩
  have p := (((Price.mon (s.fy ((1 - s.β) / 2))).mul (hx 2)).mono
    (show s.fy (1.1 * s.w) ≤ _ by xpay s.weight_pos []))
  change Price _ (s.α * (x 2 - u 2)) at p
  rw [mul_sub, h, right, mul_div_cancel₀ _ (show s.α ≠ 0 from (mon_pos _).ne')] at p

  have q := p.add (show Price _ s.edge from Price.mon _)
  rw [sub_add_cancel] at q
  rw [Stage.wash, Stage.wash, dilate, dilate, d.ticket.whisper.agree
    (y := dil s.α x) (q.mono (by xpay s.weight_pos []))]

end

/-! ## Placement after insertion

`patch` adds the edits to a lead metric above the quiet cutoff.
The through paste `tiptoe` is charged at the full wear price.
The other edits need only cost a fraction of the station cost;
near the new front they have a separate throughput test.
-/

abbrev range (s : Stage) : ℝ := 0.355 * s.w

structure Seam (c : Chamber) (s : Stage) {b : Book}
    (v : Speed b) (g : MF) : Prop where
  cut : c.Cut s g
  cargo : c.Cargo s v c.silent.cap (range s) s.lastBand g
  sym : SymF g
  real : bar g = g
  price : Price (s.fy (0.85 * s.cost)) g
  tether (u : K4) (hu : u ∈ s.U) (lo : 0 ≤ c.depth s u) (hi : c.depth s u ≤ 10 * s.front) :
    Price (c.z.f * c.z.menu.v 233.985) (c.pullG s g u)

def patch (c : Chamber) (s : Stage) (g : MF) : MF :=
  (c.lead.g 0 + c.tiptoe s) + g

section

variable {s : Stage} {c : Chamber} {G : Rest} {w : ℝ} {j : Metric}
  (d : Decks c s G w j) {u : K4}

lemma wash_add (g h : Metric) :
    s.wash (g + h) = s.wash g + s.wash h := by
  funext x; apply Matrix.ext; intro i k
  change algebraMap K KC (_ * (_ + _)) = _
  rw [mul_add, map_add]; rfl

private lemma wash_price {g : Metric} (hg : Price (s.fy s.cost) (g (dil s.α u))) :
    Price (s.fy (0.82 * s.cost)) (s.wash g u) := by
  have pa : Price 0 s.α := (Price.mon _).mono (by xpay s.weight_pos [])
  have pa2 : Price 0 (s.α ^ 2) := by simpa only [mul_zero] using pa.pow 2
  have wt i : Price 0 (dilWeight s.α i) := by
    fin_cases i <;> first | exact pa | exact pa2 | exact Price.one
  have a : ExactPrice (s.fy ((1 - s.β) / 2)) s.α := ExactPrice.mon _
  exact fun i j => ((((wt i).mul (wt j)).div (a.pow 2).low).mul (hg i j)).ofK.mono
    (by norm_num only [Nat.cast_ofNat]; xpay s.weight_pos [])

include d

private lemma quiet_fee :
    Price (s.fy (0.82 * s.cost)) (s.wash c.shh u - (G.pen s.α).gc u) := by
  have i := wash_add (s := s) (c.shh - G.g) G.g
  rw [sub_add_cancel, Stage.wash_gc] at i
  rw [i, Pi.add_apply, add_sub_cancel_right]
  exact wash_price ((d.ticket.whisper.quiet.close _).mono (by xpay s.weight_pos []))

private lemma active_fee (hu : u ∈ s.U)
    (hx : Price (s.fy (0.322 * s.w)) (c.depth s u))
    (nz : 1 - s.hush u ≠ 0) :
    Price (s.fy (0.82 * s.cost)) (c.pullG s (c.lead.g 0) u - (G.pen s.α).gc u) := by
  have t : Price (s.fy (s.entry + 100)) (c.pullG s (c.lead.g 0) u - s.wash (G.g + j) u) :=
    d.ticket.placement u hu (hx.mono (by xpay s.weight_pos [])) (d.active hu (active_hush nz))
  have m : 100 * w ≤ s.shirt :=
    (mul_le_mul_of_nonneg_left d.ticket.eligible.bound (by norm_num : (0:ℝ) ≤ 100)).trans
      (by xpay s.weight_pos [])
  have hp := d.ticket.report.price (dil s.α u) (High.mono hu m)
  rw [wash_add, Stage.wash_gc, Pi.add_apply, ← sub_sub] at t
  have a := wash_price (s := s) (hp.mono (by xpay s.weight_pos []))
  simpa only [sub_add_cancel] using (t.mono (by xpay s.weight_pos [])).add a

omit d in
lemma pull_add (f g : MF) : c.pullG s (f + g) = c.pullG s f + c.pullG s g :=
  funext fun _ => map_add _ _ _

lemma Decks.pull_patch (hu : u ∈ s.U) (hx : 0 ≤ c.depth s u) (g : MF) :
    c.pullG s (patch c s g) u =
      (1 - s.hush u) • c.pullG s (c.lead.g 0) u + s.hush u • s.wash c.shh u +
        c.pullG s g u := by
  rw [patch, pull_add, pull_add, Pi.add_apply, Pi.add_apply, d.seed.tiptoe hu,
    χtail (show 0 ≤ c.ann.level (c.pen s u) from hx), one_smul, smul_sub, sub_smul, one_smul]
  abel

lemma pull_price (hu : u ∈ s.U) {f : MF} {p}
    (hf : Price p (f (c.pen s u))) :
    Price (p - s.fy 10) (c.pullG s f u) := by
  have b : Price (-s.fee) ((c.boost s u).map (algebraMap K KC)) :=
    fun i j => (d.kit.boost_price hu i j).ofK
  have t : Price (-s.fee) ((c.boost s u).map (algebraMap K KC))ᵀ := fun i j => b j i
  refine (d.kit.norm_price.smul ((t.mul hf).mul b)).mono ?_
  rw [add_comm (-s.fee), add_assoc p, add_left_comm _ p, sub_eq_add_neg]
  exact add_le_add_right (by xpay s.weight_pos []) p

variable {b : Book} {v : Speed b} {g : MF} (h : Seam c s v g)
  (k : c.Harvest s v (range s) s.lastBand)

include h
private lemma placed (hu : u ∈ s.U) (hu₁ : 0 ≤ c.depth s u)
    (hx : Price (s.fy (0.322 * s.w)) (c.depth s u)) :
    Price (s.fy (0.82 * s.cost)) (c.pullG s (patch c s g) u - (G.pen s.α).gc u) := by
  have p := price_hush (s := s) (u := u)
  have i : Price (0 + s.fy (0.82 * s.cost))
      ((1 - s.hush u) • (c.pullG s (c.lead.g 0) u - (G.pen s.α).gc u)) := by
    by_cases nz : 1 - s.hush u = 0
    · rw [nz, zero_smul]
      exact Price.zero
    exact (Price.one.sub p).smul (active_fee d hu hx nz)
  have t := i.add (p.smul (quiet_fee d (u := u)))
  rw [zero_add, smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, sub_add_cancel, one_smul] at t
  rw [d.pull_patch hu hu₁, add_sub_right_comm]
  exact t.add ((pull_price d hu (h.price _)).mono (by xpay s.weight_pos []))

include k

lemma patch_cargo [HullTheory] :
    c.Cargo s v c.silent.cap (range s) s.lastBand (patch c s g - c.lead.g 0) := by
  rw [patch, add_sub_right_comm, add_sub_cancel_left]
  refine Chamber.Cargo.add ?_ h.cargo
  refine Chamber.Cargo.mono ?_ d.ticket.blank.cap_pos (le_refl _) (le_refl _)
  have e : c.tiptoe s = c.extra s true - c.extra s false := by
    simp [Chamber.extra]
  intro i j
  rw [e]
  simp only [Chamber.turn_sub_field]
  exact (k.extra i j).armor.copper

lemma doze [HullTheory] [RoomTheory] [RawTheory] : c.Doze s G (patch c s g) where
  wears := by
    have tip := d.ticket.wears.add d.seed.sym_tip
      (fun X i j => congrArg (fun f : MF => f X i j) d.seed.bar_tip)
      d.seed.wide.wide d.seed.price d.seed.wide.periodic
    refine tip.add h.sym (fun X i j => congrArg (fun f : MF => f X i j) h.real)
      h.cut.wide (h.price.mono ?_) h.cut.periodic
    xpay s.weight_pos [d.ticket.currency.advance, d.ticket.currency.future]
  changes X hn := by
    have lo : -2 * s.front ≤ c.ann.level X := by
      by_contra! b
      apply hn
      simp only [patch, Pi.add_apply, d.seed.wide.tail b.le, h.cut.tail b.le, add_zero]
    have rear : X ∈ c.forest s (range s) := by
      by_contra he
      exact hn (sub_eq_zero.mp ((patch_cargo d h k).rear he))
    exact ⟨lo, (k.rear_level rear lo).mono (by xpay s.weight_pos [])⟩
  placed _ := placed d h
  tether u hu lo hi := by
    rw [d.pull_patch hu lo, (d.front hu lo hi).1, sub_self, zero_smul, zero_add, one_smul]
    change Price _ (_ - s.wash c.shh u)
    rw [add_sub_cancel_left]
    exact h.tether u hu lo hi

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pay
