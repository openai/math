module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Port

/-!
# Logbook of a trace class

Order, and the self-pairing test.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSDSpec Conductor Polynomial _root_.Function Function

namespace BSD.P8.Voyager
open Common Shoal

variable (p : Nat.Primes)

open scoped Classical in
def winds (n : ℕ) (Θ : Polynomial ℤ) :=
  n.divisors.filter (fun d => ¬ fac p d ∣ ink p Θ)

def haul (n : ℕ) (Θ : Polynomial ℤ) := p.val ^ (winds p n Θ).card

instance (n : ℕ) (Θ : Polynomial ℤ) : NeZero (haul p n Θ) :=
  ⟨pow_ne_zero _ p.prop.ne_zero⟩

variable {p} {n m : ℕ}

lemma Hop.divisors (a : Hop p n m) :
    n.divisors = insert n m.divisors := by
  have hpp : PP p n := a.eq.symm ▸ a.pow.mul
  ext d
  rw [Nat.mem_divisors,Finset.mem_insert,Nat.mem_divisors,and_iff_left hpp.pos.ne',and_iff_left a.pow.pos.ne']
  constructor
  · intro hd
    rcases (Nat.le_of_dvd hpp.pos hd).eq_or_lt with eq | lt
    · exact .inl eq
    · have := (hpp.of_dvd hd).next_dvd hpp lt
      rw [a.eq,Nat.mul_dvd_mul_iff_right p.prop.pos] at this
      exact .inr this
  · rintro (rfl|hd)
    · exact dvd_rfl
    · exact hd.trans a.d

namespace Chart
open scoped Classical

variable [zn : NeZero n]
    {E : AV ℚ} {P : Biext E.toGS E.toGS} {y : E.pts ℚ}
    {q : Nat.Primes} {χ : Character q n} {Θ : Polynomial ℤ}
    (c : Chart P y p χ Θ)
include c

omit [NeZero n] in
theorem winds_eq : winds p n Θ = n.divisors.filter
    (fun d => 1 < d ∧ ∃ z : ℂ, IsPrimitiveRoot z d ∧ χ.theta E.spec z ≠ 0) := by
  refine Finset.filter_congr (fun d hd => ?_)
  have h := (Nat.mem_divisors.mp hd).1
  have hp := (c.pp.of_dvd h).pos
  rcases (show 1 ≤ d from hp).eq_or_lt with rfl | lt
  · rw [fac_one,←T_one]
    simp [c.augmentation]
  rw [and_iff_right lt]
  have step {z : ℂ} (hz : IsPrimitiveRoot z d) : χ.theta E.spec z = 0 ↔ fac p d ∣ ink p Θ := by
    rw [←χ.theta_lower E.spec h hz.pow_eq_one]
    exact (c.lower h).theta_zero lt hz
  have hz := Complex.isPrimitiveRoot_exp d hp.ne'
  exact ⟨fun hf => ⟨_,hz,mt (step hz).mp hf⟩, fun ⟨_,h',hne⟩ => mt (step h').mpr hne⟩

theorem little_haul (h : n ≤ 2) : haul p n Θ = 1 := by
  have : winds p n Θ = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun d hd hne =>
      let e := (Nat.mem_divisors.mp hd).1
      hne ((fac_dvd (c.pp.of_dvd e)).trans ((T_dvd e).trans (c.low_theta dvd_rfl h)))
  simp [haul,this]

theorem haul_zero (a : Hop p n m) (hz : χ.V E.spec = 0) :
    haul p n Θ = haul p m Θ := by
  rw [haul,winds,a.divisors,Finset.filter_insert,
    ite_eq_right (not_not.mpr ((c.fac_iff a.one).mpr hz))]
  rfl

theorem haul_step (a : Hop p n m) (hz : χ.V E.spec ≠ 0) :
    haul p n Θ = haul p m Θ * p.val := by
  rw [haul,winds,a.divisors,Finset.filter_insert,ite_eq_left (mt (c.fac_iff a.one).mp hz),
    Finset.card_insert_of_notMem,pow_succ]
  · rfl
  · intro h
    exact a.lt.not_ge (Nat.le_of_dvd a.pow.pos
      (Nat.mem_divisors.mp (Finset.mem_filter.mp h).1).1)

theorem aug_range (z : E.pts ℚ) :
    (∃ x, (χ.wheel E).aug.onPts ℚ x = z) ↔ ∃ y, haul p n Θ • y = z := by
  induction n using Nat.strong_induction_on generalizing zn z with
  | h n ih =>
    rcases (show 1 ≤ n from NeZero.pos n).eq_or_lt with e | gt
    · rw [c.little_haul (by omega)]
      exact iff_of_true ((χ.wheel E).absolute.tr_surjective_one
        (by rw [Wheel.degree_absolute,←e]) z) ⟨z,one_smul ..⟩
    let m := n / p.val
    have a : Hop p n m := hop c.pp gt
    have : NeZero m := ⟨a.pow.pos.ne'⟩
    let V := (χ.lower a.d).wheel E
    let L := χ.layer E a.d
    have step (x) : V.aug.onPts ℚ (L.tr.onPts ℚ x) = (χ.wheel E).aug.onPts ℚ x :=
      congrArg (fun f : (χ.wheel E).X.Hom E => f.onPts ℚ x) L.tr_aug
    have down (z) : (∃ y, V.aug.onPts ℚ y = z) ↔ ∃ y, haul p m Θ • y = z :=
      ih m a.lt (c.lower a.d) z
    by_cases hz : χ.V E.spec = 0
    · rw [c.haul_zero a hz, ←down]
      exact ⟨fun ⟨x,hx⟩ => ⟨_,(step x).trans hx⟩, fun ⟨y,hy⟩ =>
        let ⟨x,hx⟩ := c.trace_onto a hz y; ⟨x,by rw [←step,hx]; exact hy⟩⟩
    rw [c.haul_step a hz,mul_comm]

    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨y,hy⟩ := (c.trace a hz _).mp ⟨x,rfl⟩
      obtain ⟨u,hu⟩ := (down _).mp ⟨y,rfl⟩
      exact ⟨u,by rw [←step,←hy,map_nsmul,mul_smul,hu]⟩
    · rintro ⟨u,rfl⟩
      obtain ⟨y,hy⟩ := (down _).mpr ⟨u,rfl⟩
      obtain ⟨x,hx⟩ := (c.trace a hz _).mpr ⟨y,rfl⟩
      exact ⟨x,by rw [←step,hx,map_nsmul,mul_smul,hy]⟩

theorem tau_order : addOrderOf ((χ.wheel E).absolute.tau y) = haul p n Θ := by
  apply Nat.dvd_antisymm
  · rw [addOrderOf_dvd_iff_nsmul_eq_zero,←map_nsmul,(χ.wheel E).absolute.tau_eq_zero]
    exact (c.aug_range _).mpr ⟨y,rfl⟩
  · let d := addOrderOf ((χ.wheel E).absolute.tau y)
    obtain ⟨z,hz⟩ := (c.aug_range (d • y)).mp
      (((χ.wheel E).absolute.tau_eq_zero _).mp (by rw [map_nsmul]; exact addOrderOf_nsmul_eq_zero _))
    obtain ⟨k,rfl⟩ := c.gen z
    rw [←Int.natCast_dvd_natCast]
    refine ⟨k,c.iso.1 ?_⟩
    beta_reduce
    rw [mul_smul,natCast_zsmul,natCast_zsmul]; exact hz.symm

theorem upper (d : keel p ∣ n) :
    haul p n Θ ∣ n / keel p ∧
    (haul p n Θ = n / keel p ↔ (χ.wheel E).X.rank = keel p) := by
  induction n using Nat.strong_induction_on generalizing zn with
  | h n ih =>
    rcases (Nat.le_of_dvd (NeZero.pos n) d).eq_or_lt with rfl | lt
    · rw [Nat.div_self (NeZero.pos _), c.little_haul (keel_le _),
        (c.little (keel_le _)).2.2]
      simp
    let m := n / p.val
    have gt := c.pp.big.mpr lt
    have a : Hop p n m := hop c.pp (by omega)
    have : NeZero m := ⟨a.pow.pos.ne'⟩
    have dm := a.keel_dvd gt
    obtain ⟨h,h'⟩ := ih m a.lt (c.lower a.d) dm
    have step : n / keel p = (m / keel p) * p.val := by
      rw [a.eq,mul_comm,Nat.mul_div_assoc _ dm,mul_comm]
    rw [step]
    by_cases hv : χ.V E.spec = 0
    · rw [c.haul_zero a hv]
      have lt : haul p m Θ < (m / keel p) * p.val := by
        have hm : 0 < m / keel p := Nat.div_pos (Nat.le_of_dvd (NeZero.pos _) dm) (NeZero.pos _)
        exact lt_of_le_of_lt (Nat.le_of_dvd hm h) (lt_mul_of_one_lt_right hm p.prop.one_lt)
      refine ⟨dvd_mul_of_dvd_left h _,iff_of_false lt.ne (fun e => ?_)⟩
      exact (c.steady a).mpr (le_antisymm
        (e.le.trans ((c.lower a.d).rank_keel dm)) (χ.layer E a.d).rank_le) hv
    · rw [c.haul_step a hv,mul_left_inj' p.prop.ne_zero,(c.steady a).mp hv]
      exact ⟨mul_dvd_mul_right h _,h'⟩

local notation "W" => χ.wheel E
local notation "L" => Wheel.absolute W

theorem local_y : (L).IsLocal y := (c.hushed L).isLocal y

def returnClass : (L).A.ShaPrimary p := (c.hushed L).tauP c.stage y

theorem returnOrder : addOrderOf c.returnClass = haul p n Θ :=
  ((c.hushed L).tauP_order c.stage y).trans c.tau_order

theorem contact : χ.contact P y y = (L).ringP P p c.returnClass c.returnClass :=
  (W).contact_eq P c.local_y c.local_y

theorem cost_dvd : addOrderOf (χ.contact P y y) ∣ haul p n Θ := by
  rw [c.contact,←c.returnOrder,addOrderOf_dvd_iff_nsmul_eq_zero,←map_nsmul,
    addOrderOf_nsmul_eq_zero,map_zero]

theorem cost_eq :
    addOrderOf (χ.contact P y y) = haul p n Θ ↔ NoP (W).X.Sha p := by
  rw [c.contact,←c.returnOrder]
  exact (c.hushed L).contact_iff c.stage (c.flat p) c.dual c.gen

variable (hn : 2 < n)
include hn

theorem win_cost :
    Win E p q ↔ addOrderOf (χ.contact P y y) = n / keel p := by
  obtain ⟨d,full⟩ := c.upper (c.below hn)
  rw [c.win hn,land_iff E p χ,←full,←c.cost_eq]
  constructor
  · exact fun ⟨h,k⟩ => k.trans h
  · intro e
    have := Nat.dvd_antisymm c.cost_dvd (e.symm ▸ d)
    exact ⟨this.symm.trans e,this⟩

theorem cost_upper : addOrderOf (χ.contact P y y) ∣ n / keel p :=
  c.cost_dvd.trans (c.upper (c.below hn)).1

variable (hw : Win E p q)
include hw

theorem win_rank : (W).X.rank = keel p :=
  ((land_iff E p χ).mp ((c.win hn).mp hw)).1

theorem win_rank_A : (L).A.rank = keel p - 1 := by
  have : (W).X.rank = E.rank + (L).A.rank := (L).rank_eq
  rw [c.win_rank hn hw,c.rank] at this
  omega

theorem win_class : ∃ e : ZMod (n / keel p) ≃+ (L).A.ShaPrimary p, e 1 = c.returnClass := by
  have hg : ∀ x, x ∈ AddSubgroup.zmultiples c.returnClass :=
    (c.hushed L).generated c.stage c.gen (c.win_flat hw)
  have card : Nat.card ((L).A.ShaPrimary p) = n / keel p := by
    rw [←addOrderOf_eq_card_of_forall_mem_zmultiples hg,c.returnOrder]
    exact (c.upper (c.below hn)).2.mpr (c.win_rank hn hw)
  exact ⟨_,zmodAddEquivOfGenerator_apply_one hg card⟩

end Chart
end BSD.P8.Voyager

end OAI.NumberTheory.BirchSwinnertonDyer
