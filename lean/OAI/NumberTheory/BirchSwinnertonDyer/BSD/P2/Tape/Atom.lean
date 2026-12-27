module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Upper
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Degree
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.ArithBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Measure
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Reflect
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Sections
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorCut
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Neutral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Good
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Exact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.SlopeTensor


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology
open MeasureTheory

namespace BSD.P2.Tape
open SharedCat H

variable {A : Arith} {X : A.C} {T : Tape A} {s : Cut X}
    {F : Level} {p q : Profile} {w : ℝ}

local notation "σ[" s "]" => sigma (sat s : A.C)

def service (T : Tape A) (w : ℝ) (p : Profile) (s : Cut X) :=
  T.Γ w s ⊓ T.wall w p X

def supply (T : Tape A) (w : ℝ) (p q : Profile) (s : Cut X) :=
  sat (T.service w p s) ⊔ sat (T.wall w q X)

variable [Shifts A] [H.Good A] [T.Good] [Neutral X]

lemma Core.rational_service (hs : T.Core F s) (h : Safe F w p) :
    Rational (T.service w p s) :=
  (hs.clear_Γ w).rational.inf (T.rational_wall h X)

/-- The quotient injection's image is supply modulo wall: indeed the
service for q is just the intersection with the wall. -/
lemma Core.service_inf (hs : T.Core F s) (g : Inc F w p q) :
    sat (T.service w p s) ⊓ sat (T.wall w q X) = sat (T.service w q s) := by
  rw [← (hs.rational_service g.lo).sat_inf (T.rational_wall g.hi X), service,
    inf_assoc, inf_eq_right.mpr (T.wall_anti g _)]
  rfl

lemma Core.supply_lift_le (hs : T.Core F s) (g : Inc F w p q) :
    liftCut (T.supply w p q s) ≤ T.induced w p q s := by
  rw [supply, liftCut_sup, (hs.rational_service g.lo).liftCut_sat,
    (T.rational_wall g.hi X).liftCut_sat]
  exact sup_le (inf_le_inf (T.Γ_le_sweep ..) le_rfl) (T.wall_le_induced g s)

lemma Core.supply_le (hs : T.Core F s) (g : Inc F w p q)
    (ri : Rational (T.induced w p q s)) :
    T.supply w p q s ≤ sat (T.induced w p q s) :=
  ri.le_sat_iff.mpr (hs.supply_lift_le g)

lemma Core.size_service (hs : T.Core F s) (rs : Rational s) (h : Safe F w p) :
    size (T.service w p s) =
      ∫ x, max (x+(w-p.mu)) 0 ∂σ[s] := by
  rw [service, wall, hs.size_Γ_inf_kernel _ h.reg.basic, ← rs.H0_sat, H0_eq_integral]

lemma Core.full_rank (hs : T.Core F s) (rs : Rational s) (g : Inc F w p q) :
    liftCut (T.supply w p q s) = T.induced w p q s ↔
      (p.mu < q.mu → ∀ᵐ x ∂σ[s], q.mu-w ≤ x) := by
  have ee :
      liftCut (T.supply w p q s) = T.induced w p q s ↔
        size (liftCut (T.supply w p q s)) = size (T.induced w p q s) :=
    ⟨congrArg size, eq_of_le_of_size_eq (hs.supply_lift_le g)⟩
  rw [ee, hs.size_induced rs g, supply, liftCut_sup, slotMod, ← liftCut_inf,
    hs.service_inf g, (hs.rational_service g.lo).liftCut_sat,
    (hs.rational_service g.hi).liftCut_sat, (T.rational_wall g.hi X).liftCut_sat,
    hs.size_service rs g.lo, hs.size_service rs g.hi]
  suffices ((∫ x, (q.mu-p.mu) - (max (x+(w-p.mu)) 0 - max (x+(w-q.mu)) 0) ∂σ[s]) = 0 ↔
      p.mu < q.mu → ∀ᵐ x ∂σ[s], q.mu-w ≤ x) by
    rw [← this, integral_sub (integrable_const _) ((integrable_sigma_call ..).sub'
      (integrable_sigma_call ..)), integral_sub (integrable_sigma_call ..)
      (integrable_sigma_call ..), integral_const, smul_eq_mul, sigma_univ, rs.mass_sat]
    constructor <;> intro h <;> linarith only [h]
  rcases (Profile.mu_mono g.le).eq_or_lt with e|l
  · simp [e]
  rw [imp_iff_right l, integral_eq_zero_iff_of_nonneg]
  · apply eventually_congr (.of_forall fun x => ?_)
    rw [Pi.zero_apply]
    simp only [max_def]
    split_ifs <;> constructor <;> intro <;> linarith
  · intro x
    simp only [max_def, Pi.zero_apply]
    split_ifs <;> linarith
  · exact (integrable_const _).sub ((integrable_sigma_call ..).sub (integrable_sigma_call ..))

section Limit
omit [Shifts A] [H.Good A]
variable {Y : A.C}

/-- The tail-charge formula in the transpose calculation;
we work with the negative (non-increasing). -/
private lemma tail_charge [Bundle Y] {u : Cut Y} (r : Rational u) (v : ℝ) :
    Hcut u v - v * size u =
      ∫ z, -min v (-z) ∂σ[u] := by
  rw [← r.H0_sat, H0_eq_integral, mul_comm v, ← r.mass_sat, ← sigma_univ, ← smul_eq_mul,
    ← integral_const, ← integral_sub (integrable_sigma_call ..) (integrable_const _)]
  apply integral_congr_ae (.of_forall fun z => ?_)
  simp only [max_def, min_def]
  split_ifs <;> linarith

private lemma charge_anti [Bundle Y] {u : Cut Y} (r : Rational u) :
    Antitone fun v => Hcut u v - v * size u := by
  intro a b h
  dsimp only
  rw [tail_charge r, tail_charge r]
  exact integral_mono ((integrable_const _).inf (integrable_sigma _).neg).neg
    ((integrable_const _).inf (integrable_sigma _).neg).neg
    (fun z => neg_le_neg (min_le_min h le_rfl))

end Limit

private lemma section_count (hs : T.Core F s) (rs : Rational s) (h : Safe F w p)
    (v : ℝ) :
    Hcut (T.service w p s) v =
      ∫ x, Hcut (T.kernel (x+w) p) v ∂σ[s] ∧
    Integrable (fun x => Hcut (T.kernel (x+w) p) v) σ[s] := by
  have := tensorSlope_good A
  have r : Rational (T.kernel v p.transpose) :=
    T.rational_kernel h.reg.transpose.nonneg h.reg.transpose.compact h.reg.transpose.bv
  have eq :
      (fun x => Hcut (T.kernel (x+w) p) v) =
        (fun x => H0 (sat (T.kernel v p.transpose) : A.C) (x+w)) := by
    ext
    rw [r.H0_sat, ← T.size_diag _ _ h.reg.transpose.nonneg,
      ← T.size_diag _ _ h.reg.nonneg, ← T.transpose_diag _ _ h.reg.lsc, size_pushCut_mono]
  rw [service, wall, inf_comm, size_reflect hs h.reg, ← (r.tensor rs).H0_sat,
    r.sat_tensor rs, ← H0_iso (asIso (Subobject.tensorπ _ _)),
    H0_iso (β_ _ _), H0_tensor, eq]
  exact ⟨rfl,integrable_H0_tensor ..⟩

private lemma integrable_kernel_degree (T : Tape A) [T.Good] (Y : A.C)
    (h : Safe F w p) :
    Integrable (fun x => cutDeg (T.kernel (x+w) p)) (sigma Y) := by
  let a x := -((x+w-p.mu)*p.nu+p.energy)
  have f : Integrable a (sigma Y) :=
    ((((integrable_sigma _).add (integrable_const _)).sub (integrable_const _)).mul_const _
      |>.add (integrable_const _)).neg
  apply (f.indicator (measurableSet_Ioi (a := p.mu-w))).congr
  refine .of_forall fun x => ?_
  dsimp only
  rcases lt_or_ge p.mu (x+w) with l | k
  · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr (sub_lt_iff_lt_add.mpr l))]
    exact (neg_eq_iff_eq_neg.mp (T.cutDeg_kernel h.reg.nonneg h.reg.compact h.reg.bv l)).symm
  · rw [(T.kernel_eq_bot_iff _ h.reg.nonneg).mpr k, cutDeg_bot,
      Set.indicator_of_notMem (Set.notMem_Ioi.mpr (le_sub_iff_add_le.mpr k))]

/-- Degree as integral: apply the same kernel at width shifted by
the coefficient slope. The kernel is empty at all nonpositive widths. -/
lemma Core.service_degree_integral (hs : T.Core F s) (rs : Rational s) (h : Safe F w p) :
    cutDeg (T.service w p s) = ∫ x, cutDeg (T.kernel (x+w) p) ∂σ[s] := by
  have r x : Rational (T.kernel (x+w) p) :=
    T.rational_kernel h.reg.nonneg h.reg.compact h.reg.bv
  have ss :
      (fun x => max (x+(w-p.mu)) 0) = (fun x => size (T.kernel (x+w) p)) := by
    ext
    rw [T.size_kernel _ h.reg.nonneg, add_sub_assoc]
    rfl
  have si := integrable_sigma_call (sat s : A.C) (w-p.mu)
  rw [ss] at si
  have lim : Tendsto (fun v : ℕ => ∫ x, Hcut (T.kernel (x+w) p) v -
      v * size (T.kernel (x+w) p) ∂σ[s]) atTop
      (𝓝 (∫ x, cutDeg (T.kernel (x+w) p) ∂σ[s])) :=
    integral_tendsto_of_tendsto_of_antitone
      (fun v => (section_count hs rs h _).2.sub (si.const_mul _))
      (integrable_kernel_degree T _ h)
      (.of_forall fun x => (charge_anti (r x)).comp_monotone Nat.mono_cast)
      (.of_forall fun x => (r x).lim_Hcut.comp tendsto_natCast_atTop_atTop)
  refine tendsto_nhds_unique ((hs.rational_service h).lim_Hcut.comp tendsto_natCast_atTop_atTop)
    (lim.congr (fun v => ?_))
  rw [integral_sub (section_count hs rs h _).2 (si.const_mul _), integral_const_mul,
    ← (section_count hs rs h _).1, Function.comp_apply, hs.size_service rs h, ss]

/-- The injection source degree before saturation. -/
lemma Core.supply_degree_integral (hs : T.Core F s) (rs : Rational s) (g : Inc F w p q) :
    subdeg (T.supply w p q s) - cutDeg (T.wall w q X) =
      ∫ x, cutDeg (T.kernel (x+w) p) - cutDeg (T.kernel (x+w) q) ∂σ[s] := by
  have d := subdeg_modular (sat (T.service w p s)) (sat (T.wall w q X))
  rw [hs.service_inf g, subdeg_sat, subdeg_sat, subdeg_sat] at d
  rw [supply, integral_sub (integrable_kernel_degree T _ g.lo)
      (integrable_kernel_degree T _ g.hi), ← hs.service_degree_integral rs g.lo,
    ← hs.service_degree_integral rs g.hi]
  linarith only [d]

lemma Core.supply_degree (hs : T.Core F s) (rs : Rational s)
    (g : Inc F w p q) (hp : ∀ᵐ x ∂σ[s], p.mu-w < x)
    (hq : ∀ᵐ x ∂σ[s], q.mu-w ≤ x) :
    subdeg (T.supply w p q s) - cutDeg (T.wall w q X) =
      (cutDeg (T.kernel w p) - cutDeg (T.kernel w q)) * size s +
      (q.nu-p.nu) * cutDeg s -
      σ[s].real {q.mu-w} * q.energy := by
  let d := cutDeg (T.kernel w p) - cutDeg (T.kernel w q)
  let e := ({q.mu-w} : Set ℝ).indicator (fun _ => q.energy)
  have ep := T.cutDeg_kernel g.reg.nonneg g.reg.compact g.reg.bv g.lo.lt
  have eq := T.cutDeg_kernel g.hi.reg.nonneg g.hi.reg.compact g.hi.reg.bv g.hi.lt
  rw [hs.supply_degree_integral rs g]
  trans ∫ x, d + (q.nu-p.nu) * x - e x ∂σ[s]
  · apply integral_congr_ae
    filter_upwards [hp,hq] with x xp xq
    have h := T.cutDeg_kernel g.reg.nonneg g.reg.compact g.reg.bv
      (sub_lt_iff_lt_add.mp xp)
    dsimp only [d, e]
    rcases xq.eq_or_lt with k | k
    · rw [(T.kernel_eq_bot_iff _ g.hi.reg.nonneg).mpr (by linarith only [k]), cutDeg_bot,
        Set.indicator_of_mem (Set.mem_singleton_iff.mpr k.symm)]
      rw [← k] at h ⊢
      linarith only [ep,eq,h]
    · rw [Set.indicator_of_notMem (mt Set.mem_singleton_iff.mp k.ne')]
      linarith only [ep,eq,h,T.cutDeg_kernel g.hi.reg.nonneg g.hi.reg.compact g.hi.reg.bv
        (sub_lt_iff_lt_add.mp k)]
  · have hi := (integrable_sigma (sat s : A.C)).const_mul (q.nu-p.nu)
    have hi' : Integrable (fun x => d + (q.nu-p.nu) * x) σ[s] := (integrable_const _).add hi
    unfold e
    rw [integral_sub hi' ((integrable_const _).indicator
      (measurableSet_singleton _)), integral_add (integrable_const _) hi,
      integral_const_mul, ← deg_eq_integral, integral_const, sigma_univ, rs.mass_sat,
      integral_indicator (measurableSet_singleton _), setIntegral_const]
    rw [smul_eq_mul, mul_comm _ d]
    rfl

/-- Start equality at widths strictly above the slope threshold. -/
lemma Core.wideStart (hs : T.Core F s) (rs : Rational s)
    (g : Inc F w p q) (hi : ∀ᵐ x ∂σ[s], q.mu-w < x) :
    Rational (T.induced w p q s) ∧ T.degreeExcess w p q s = 0 ∧
      T.supply w p q s = sat (T.induced w p q s) := by
  have hq := hi.mono fun _ h => h.le
  have lift := (hs.full_rank rs g).mpr fun _ => hq
  have r : Rational (T.induced w p q s) := lift ▸ rational_liftCut _
  have d := hs.supply_degree rs g
    (hi.mono fun _ h => (sub_le_sub_right (Profile.mu_mono g.le) _).trans_lt h) hq
  have z : σ[s].real {q.mu-w} = 0 := by
    rw [measureReal_eq_zero_iff]
    exact measure_mono_null (Set.singleton_subset_iff.mpr (lt_irrefl _)) (ae_iff.mp hi)
  rw [z] at d
  have ub := hs.degreeExcess_nonpos rs g r
  have lb := subdeg_le_cutDeg (T.supply w p q s)
  rw [lift] at lb
  unfold degreeExcess at ub ⊢
  refine ⟨r, by linarith only [d,lb,ub], ?_⟩
  have e := saturated_of_cutDeg_le (S := T.supply w p q s) (by
    rw [lift]; linarith only [d,ub])
  rw [← lift, e.sat_liftCut]

end BSD.P2.Tape

end OAI.NumberTheory.BirchSwinnertonDyer
