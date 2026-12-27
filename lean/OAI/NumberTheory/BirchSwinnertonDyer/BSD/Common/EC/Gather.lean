module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Deplete
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.AffChart.Cove
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Bounce.Overcast
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Honda.Solution

/-!
# Constructing the modular parametrization

* Honda theory gives an integral expansion for the candidate analytic
  point in terms of a depleted primitive.
* A unipotent symmetry and analytic self-match give finite branching
  of its coordinates. Hence periods are torsion on the curve.
* Un-depletion controls all cusp values for the original candidate.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open Filter _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular Modular.Auto UpperHalfPlane CongruenceSubgroup
open scoped ModularForm Topology MatrixGroups OnePoint
open Nat (Primes)

variable (E : EC ℚ)

open PowerSeries Metric Honda Bounce

def skein (d : ℕ) (z : ℂ) : ℂ :=
  d * cuspFunction 1 (E.weft d) z

variable (d : ℕ) [NeZero d]

lemma skein_q (z : ℍ) : E.skein d (q z) = d * E.weft d z :=
  congrArg _ (disk_q (E.qSeries_weft d) z)

lemma analytic_skein : AnalyticOnNhd ℂ (E.skein d) (ball 0 1) :=
  fun z hz => analyticAt_const.mul (disk_analytic (E.qSeries_weft d) one_pos z hz)

lemma skein_coeff (n) :
    coeff n (jet (E.skein d)) = d * (E.comb d n / (n:ℂ)) := by
  unfold skein
  rw [jet_mul analyticAt_const ((E.qSeries_weft d).analytic one_pos),
    jet_const, coeff_C_mul, disk_coeff (E.qSeries_weft d) one_pos]

lemma skein_zero : E.skein d 0 = 0 := by simpa using E.skein_coeff d 0

lemma skein_pass (p : Primes) (hp : ¬ p.val ∣ d) (hc : ¬ p.val ∣ E.conductor) :
    Pass p (E.ap p) (jet (E.skein d)) := by
  refine pass_of_hecke (b := fun n => d * (E.comb d n : ℂ)) ?_ (by simp [skein_zero])
    (fun n => mul_mem (natCast_mem ..) (intCast_mem ..)) ?_
  · intro n
    rw [skein_coeff,mul_assoc]
    obtain rfl | hn := eq_or_ne n 0
    · simp [comb]
    · rw [div_mul_cancel₀ _ (by exact_mod_cast hn)]
  · intro n
    rw [E.comb_mul hp, bit, _root_.ite_eq_right hc]
    split <;> push_cast <;> ring

lemma skein_small (p : Primes) (hp : p.val ∣ d) (n) :
    coeff n (jet (E.skein d)) ∈ small p := by
  rw [skein_coeff, comb]
  split
  · rename_i h
    have hn := p.prop.coprime_iff_not_dvd.mp (h.of_dvd_right hp).symm
    rw [mem_small,mul_div_right_comm]
    refine mul_mem ?_ (by rw [div_eq_mul_inv]; exact mul_mem (intCast_mem ..) (loc_inv_nat p hn))
    obtain ⟨k,rfl⟩ := hp
    rw [Nat.cast_mul,mul_div_cancel_left₀ _ (by exact_mod_cast p.prop.ne_zero)]
    exact natCast_mem _ _
  · simp

lemma skein_honda :
    ∃ (P : Palette E.toGS) (v : E.Lie), E.lieExtend ℂ v ≠ 0 ∧
      ∃ d, d ≠ 0 ∧ ∀ p : Primes, P.Whole v p (jet (E.skein d)) := by
  obtain ⟨P,v,hv,h⟩ := solution E
  let T (p : Primes) := (¬ p.val ∣ E.conductor) ∧ P.Criterion v p (E.ap p)
  have ht : ∀ᶠ p in cofinite, T p := by
    filter_upwards [h,E.degree_eventually] with p hp he
    exact ⟨(E.degree_two p).mp he,hp _ (E.euler_of_two he)⟩
  have hf : {p | ¬ T p}.Finite := ht
  let d := ∏ p ∈ hf.toFinset, p.val
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => p.prop.ne_zero
  have : NeZero d := ⟨hd⟩
  refine ⟨P,v,hv.nonzero,d,hd, fun p => ?_⟩
  by_cases hp : p.val ∣ d
  · exact hv.whole_small (by simp [skein_zero]) (E.skein_small d p hp)
  have hh : T p := by
    by_contra hn
    exact hp (Finset.dvd_prod_of_mem _ (hf.mem_toFinset.mpr hn))
  exact (hh.2 _ (E.analytic_skein d _ (mem_ball_self one_pos))
    (E.skein_zero d)).mpr (E.skein_pass d p hp hh.1)

variable {M : ℕ}

lemma skein_low (hc : IsCuspForm (Gamma M) 2 (E.carded d)) (z : ℍ) :
    E.skein d (q (low M • z)) = E.skein d (q z) := by
  have hg : low M ∈ Gamma M := by simp [low,Gamma_mem]
  have e := E.fringe_gamma d hc hg (0:ℚ)
  have : GQ.int (low M) • ((0:ℚ) : OnePoint ℚ) = (0:ℚ) := by
    simp [GQ.smul_coe,low]
  rw [this] at e
  simp only [left_eq_add] at e
  rw [skein_q, skein_q, E.weft_gamma d hc hg, e, add_zero]

variable (P : Palette E.toGS) (v : E.Lie)

lemma skein_repeat [NeZero M] (hc : IsCuspForm (Gamma M) 2 (E.carded d))
    (hw : ∀ p : Primes, P.Whole v p (jet (E.skein d))) (gs : ℕ → SL(2,ℤ)) :
    ∃ z : ℍ, ∃ n m : ℕ, n ≠ m ∧
      sail v (E.skein d (q (gs n • z))) = sail v (E.skein d (q (gs m • z))) := by
  let Y (z) := sail v (E.skein d z)
  have y0 : Y 0 = 0 := by simp [Y, skein_zero]
  have hz : P.c.contains (Y 0) := by rw [y0]; exact P.origin' _
  have a := E.analytic_skein d
  have an (z) (hz : z ∈ ball 0 1) : E.AnalyticPtAt Y z :=
    (analytic_sail v _).comp (a z hz)
  have m := mem_ball_self (x:=(0:ℂ)) one_pos
  obtain ⟨hit,mer⟩ := P.c.meromorphicOn isOpen_ball (convex_ball ..).isPreconnected an m hz
  refine repeat_value M Y (fun y i => P.c.coord (P.w i) y)
    (fun i => ⟨(an _ m).coord P.c hz _, mer _, ?_⟩) {y | P.c.contains y}
    (fun _ hx _ hy eq => P.separate hx hy (congrFun eq)) hit
    (fun z => congrArg (sail v) (E.skein_low d hc z)) gs
  change jet (fun z => P.track v i (E.skein d z)) ∈ _
  rw [jet_comp (P.track_analytic v i) (a _ m) (E.skein_zero d)]
  exact mem_swarm.mpr (fun k => ints_of_loc (fun p => mem_swarm.mp (hw p i) k))

lemma fringe_torsion [NeZero M] (hc : IsCuspForm (Gamma M) 2 (E.carded d))
    (hw : ∀ p : Primes, P.Whole v p (jet (E.skein d)))
    (g) (hg : g ∈ Gamma M) :
    IsOfFinAddOrder (sail v (E.fringe d (GQ.int g • ∞))) := by
  obtain ⟨z,n,m,ne,eq⟩ := E.skein_repeat d P v hc hw (fun n => g^n)
  have h (k : ℕ) :
      sail v (E.skein d (q (g^k • z))) =
      sail v (E.skein d (q z)) + k • d • sail v (E.fringe d (GQ.int g • ∞)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_smul, add_nsmul, one_nsmul, ←add_assoc, ←ih, skein_q, skein_q,
        E.weft_gamma d hc hg, mul_add,map_add,←nsmul_eq_mul,←nsmul_eq_mul,map_nsmul,map_nsmul]
  rw [h,h, add_right_inj] at eq
  refine IsOfFinAddOrder.of_nsmul ?_ (NeZero.ne d)
  exact of_not_not fun hn => ne ((injective_nsmul_iff_not_isOfFinAddOrder.mpr hn) eq)

theorem gather :
    ∃ v : E.Lie, v ≠ 0 ∧ ∀ u, E.bob u • E.lieExtend ℂ v ∈ E.betti := by
  obtain ⟨P,v,hv,d,hd,hw⟩ := E.skein_honda
  have : NeZero d := ⟨hd⟩
  obtain ⟨M,hM,hc⟩ := E.cusp_carded d
  have : NeZero M := ⟨hM⟩
  obtain ⟨n,hn,e⟩ := E.bob_periods d (sail v) hc (E.fringe_torsion d P v hc hw)
  have vn : v ≠ 0 := fun h => hv (by rw [h,map_zero])
  refine ⟨n • v, ?_, fun u => ?_⟩
  · rw [←Nat.cast_smul_eq_nsmul ℚ]
    exact smul_ne_zero (by exact_mod_cast hn.ne') vn
  · rw [GS.mem_betti,map_nsmul,smul_comm,map_nsmul]
    exact e u

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
