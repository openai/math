module
public import OAI.NumberTheory.BSD.RADCOM.EC.Local.Green
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Bill
public import OAI.NumberTheory.RankCircuits.EC.Quadratic
import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Principal
import OAI.NumberTheory.BSD.RADCOM.EC.Local.Algebraic
import OAI.NumberTheory.BSD.RADCOM.EC.Metric.Kappa
import OAI.NumberTheory.ShaFiniteness.Green.Height

/-!
# Absolute height formula, quadraticity, and the seed
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Curve
open Filter OAI.NumberTheory.RankCircuits.EC

variable (E : Curve) {F : NF} {r : RP} {p : Nat.Primes}

public section

theorem contact_cofinite (P) :
    ∀ᶠ r in cofinite, ∀ v : Abs r, E.contact v P = 0 := by
  rw [RP.cofinite_iff]
  filter_upwards [Abs.cofinite_le_one P.x] with p hp v
  simp [contact, max_eq_left (hp v)]

/-- Absolute local height bill. -/
def lheight (P : E.Point KB) : Bill where
  fn _ v := - Real.log (E.greenV v P)
  cofinite := by
    rw [RP.cofinite_iff]
    filter_upwards [E.eventually_good, RP.cofinite_iff.mp (E.contact_cofinite P)]
      with p hp h v
    exact (E.contact_good hp v P).symm.trans (h v)
  field := ⟨E.pointField P, fun _ _ _ hv => by
    rw [E.greenV_congr (E.rational_pointField P) hv]⟩

theorem lheight_apply (P) (v : Abs r) :
    E.lheight P v = -Real.log (E.greenV v P) := by rfl

theorem lheight_over {P} (hp : P ∈ E.rational F) : (E.lheight P).Over F :=
  fun _ _ _ hv => by rw [lheight_apply, lheight_apply, E.greenV_congr hp hv]

end

/-- Transport the sector mean to SF absolute sums. -/
private theorem height_eq_aux {P} (hp : P ∈ E.rational F) :
    (E.lheight P).deg = E.height P := by
  let e := F.field.equivMap (algebraMap KB ℂ).toRatAlgHom
  let i : F →+* F.ambField := e.toRingHom
  have hm (x : F) : (i x : ℂ) = algebraMap KB ℂ x := rfl
  have : NumberField F.ambField := by
    let e' : F ≃ₐ[ℚ] F.ambField := e
    have := Module.Finite.equiv e'.toLinearEquiv
    constructor
  have hc := (E.lheight P).cofinite_extend F
  rw [(E.lheight_over hp).deg_eq_psum, ← OAI.NumberTheory.ShaFiniteness.psum_restrict i hc,
    ← OAI.NumberTheory.ShaFiniteness.asum_spec F.ambField _ (OAI.NumberTheory.ShaFiniteness.cofinite_restrict i hc),
    height, OAI.NumberTheory.ShaFiniteness.height, ← OAI.NumberTheory.ShaFiniteness.asum_neg]
  apply OAI.NumberTheory.ShaFiniteness.asum_congr
  intro w
  rw [lheight_apply, E.greenV_eq_over hp _ w]
  · rfl
  intro x hx
  let y : F := ⟨x,hx⟩
  change _ = (RCPlace.extend _).abs y
  rw [RCPlace.abs_extend]
  conv_lhs =>
    change w.v (algebraMap KB ℂ ↑y)
    rw [← hm, ← OAI.NumberTheory.ShaFiniteness.place_abs]
  cases OAI.NumberTheory.ShaFiniteness.place F.ambField w <;> rfl

public section

@[simp] theorem deg_lheight (P) : (E.lheight P).deg = E.height P :=
  E.height_eq_aux (E.rational_pointField _)

theorem height_nonneg (P) : 0 ≤ E.height P :=
  OAI.NumberTheory.ShaFiniteness.height_nonneg (E.uc_algebraic P)

theorem quadratic_height : Quadratic E.height := by
  intro P Q
  unfold height
  simp only [map_add, map_sub]
  exact OAI.NumberTheory.ShaFiniteness.height_parallelogram (E.uc_algebraic P) (E.uc_algebraic Q)

@[simp] theorem height_zero : E.height 0 = 0 := E.quadratic_height.zero

@[simp] theorem height_neg (P) : E.height (-P) = E.height P := E.quadratic_height.neg P

theorem height_nsmul (n : ℕ) (P) : E.height (n • P) = n^2 * E.height P :=
  E.quadratic_height.nsmul ..

theorem height_zsmul (n : ℤ) (P) : E.height (n • P) = n^2 * E.height P :=
  E.quadratic_height.zsmul ..

theorem height_tors {P} (h : P ∈ E.tors) : E.height P = 0 :=
  E.quadratic_height.tors h

theorem height_add_tors (P) {Q} (h : Q ∈ E.tors) : E.height (P+Q) = E.height P :=
  E.quadratic_height.add_tors _ h

theorem height_cauchy (P Q) :
    (E.height (P+Q) - E.height P - E.height Q)^2 ≤ 4 * E.height P * E.height Q :=
  OAI.NumberTheory.ShaFiniteness.quadratic_cauchy E.quadratic_height E.height_nonneg P Q

theorem height_sum_le {ι : Type*} (s : Finset ι) (f : ι → E.Point KB) :
    E.height (∑ i ∈ s, f i) ≤ s.card * ∑ i ∈ s, E.height (f i) := by
  unfold height
  rw [map_sum, map_sum]
  exact OAI.NumberTheory.ShaFiniteness.height_sum_le (fun _ _ => E.uc_algebraic _)

@[simp] theorem height_gal (g : Gal(KB/ℚ)) (P) :
    E.height (E.gal g P) = E.height P := by
  let f := (algebraMap KB ℂ).comp g.toAlgHom.toRingHom
  let σ : Emb KB none := f
  obtain ⟨e,he⟩ := Emb.exists_arch σ
  have ht := E.arch_eq σ e he P
  unfold height
  rw [gal_def, uc, map_map]
  change OAI.NumberTheory.ShaFiniteness.height E.geo (E.arch σ P) = _
  rw [ht, OAI.NumberTheory.ShaFiniteness.height_auto e (E.uc_algebraic _)]
  rfl

open Classical in
/-- Contact depth bill, restricted to a set of rational places. -/
def contactBill (P : E.Point KB) (U : Set RP) : Bill where
  fn r v := if r ∈ U then E.contact v P else 0
  cofinite := by
    filter_upwards [E.contact_cofinite P] with r hr v
    simp [hr]
  field := ⟨E.pointField P, fun _ _ _ hv => by
    rw [E.contact_congr (E.rational_pointField P) hv]⟩

open Classical in
theorem contactBill_apply (P U) (v : Abs r) :
    E.contactBill P U v = if r ∈ U then E.contact v P else 0 := by rfl

theorem contactBill_over {P} (hp : P ∈ E.rational F) (U) :
    (E.contactBill P U).Over F := fun _ _ _ hv => by
  rw [contactBill_apply, contactBill_apply, E.contact_congr hp hv]

theorem contactBill_nonneg (P U) : 0 ≤ E.contactBill P U := fun _ v => by
  rw [Bill.zero_apply, contactBill_apply]
  classical
  exact ite_nonneg (E.contact_nonneg v P) le_rfl

@[simp] theorem contactBill_univ (P) (v : Abs r) :
    E.contactBill P Set.univ v = E.contact v P := by
  rw [contactBill_apply, ite_eq_left (Set.mem_univ _)]

theorem contact_sub_lheight (P) (v : Abs r) :
    |E.contact v P - E.lheight P v| ≤ Real.log E.geo.Cgeo / 2 := by
  rw [contact, lheight_apply]
  obtain ⟨lo,hi⟩ := E.greenV_x v P
  have hg := E.greenV_pos v P
  have hx : 0 < max 1 (v.abs P.x) := lt_of_lt_of_le one_pos (le_max_left ..)
  have hc : 0 < (E.geo.Cgeo : ℝ) := one_pos.trans_le E.Cgeo_ge
  have l := Real.log_le_log (by positivity) lo
  have u := Real.log_le_log (by positivity) hi
  rw [one_div, Real.log_inv] at l
  rw [Real.log_mul (by positivity) hx.ne', Real.log_pow] at l u
  push_cast at l u
  rw [abs_le]
  constructor <;> linarith

end

private def goodSet (E : Curve) : Set RP := some '' {p | E.Good p}

public section

/-- Uniform absolute bound on contact minus local height, by a Bill
defined over the base field. -/
theorem exists_contact_error : ∃ d : Bill, d.Over ((⊥ : NF) : Ground) ∧
    ∀ P, ∀ ⦃r⦄ (v : Abs r), |E.contact v P - E.lheight P v| ≤ d v := by
  classical
  have hs : E.goodSet ∈ cofinite := by
    show ∀ᶠ r in cofinite, r ∈ E.goodSet
    rw [RP.cofinite_iff]
    exact E.eventually_good.mono fun p hp => ⟨p,hp,rfl⟩
  let c (r : RP) := if r ∈ E.goodSet then 0 else Real.log E.geo.Cgeo / 2
  let d : Bill := {
    fn := fun r _ => c r
    cofinite := (eventually_mem_set.mpr hs).mono fun _ h _ => ite_eq_left h
    field := ⟨⊥, fun _ _ _ _ => rfl⟩
  }
  refine ⟨d, fun _ _ _ _ => rfl, ?_⟩
  intro P r v
  change _ ≤ c r
  by_cases h : r ∈ E.goodSet
  · rw [show c r = 0 from ite_eq_left h]
    obtain ⟨p,hp,rfl⟩ := h
    rw [E.contact_good hp, lheight_apply, sub_self, abs_zero]
  · rw [show c r = _ from ite_eq_right h]
    exact E.contact_sub_lheight ..

theorem height_contact :
    ∃ C : ℝ, ∀ P, |(E.contactBill P Set.univ).deg - E.height P| ≤ C := by
  obtain ⟨d,_,hd⟩ := E.exists_contact_error
  refine ⟨d.deg,fun P => ?_⟩
  rw [abs_le, ← deg_lheight, ← Bill.deg_sub, ← Bill.deg_neg]
  constructor
  · exact Bill.deg_mono fun _ v => by simpa using (abs_le.mp (hd P v)).1
  · exact Bill.deg_mono fun _ v => by simpa using (abs_le.mp (hd P v)).2

theorem affine_exists (x : KB) : ∃ P : E.Point KB, P ≠ 0 ∧ P.x = x := by
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (x^3 + E.a * x + E.b)
    (by decide : 0 < (2:ℕ))
  exact ⟨E.affine x y hy, E.affine_ne_zero _ _ _, rfl⟩

theorem seed_spec : 0 < E.height E.seed ∧ ∃ n : ℕ, E.seed.x = n := by
  suffices h : ∃ P, 0 < E.height P ∧ ∃ n : ℕ, P.x = n from Classical.epsilon_spec h
  obtain ⟨C,hC⟩ := E.height_contact
  obtain ⟨n,hn⟩ := exists_nat_gt (Real.exp (2*C))
  obtain ⟨P,_,hP⟩ := E.affine_exists n
  refine ⟨P,?_,n,hP⟩
  have hm : 2*C < Real.log (max 1 n) :=
    (Real.lt_log_iff_exp_lt (by positivity)).mpr (hn.trans_le (le_max_right ..))
  have h := Bill.localDeg_le (E.contactBill_nonneg P Set.univ) none
  have ha : ∀ v : Abs none, E.contactBill P Set.univ v = Real.log (max 1 n) / 2 := by
    intro v
    rw [contactBill_univ, contact, hP, v.nat_none]
  rw [Bill.localDeg_const ha] at h
  linarith [(abs_le.mp (hC P)).2]

theorem seed_pos : 0 < E.height E.seed := E.seed_spec.1

theorem seed_not_tors : E.seed ∉ E.tors := fun h => E.seed_pos.ne' (E.height_tors h)

end
end OAI.NumberTheory.BSD.RADCOM.Curve
