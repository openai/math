module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.B.Positive

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}

namespace B
open Stock Filter
open scoped Topology

variable {I J : Band}


/-!
# The finite Frobenius comparison

View the core in B_dR, and `turn` as a partial Frobenius (expect
`turn x` to sometimes be `left y`). This chapter proves:

* On any finite stable subspace of the core, elements are in B_cris
  and the partial Frobenius agrees with crystalline Frobenius.
* Conversely anything in the image of crystalline Frobenius which
  belongs to B_dR^+ already lies in the core. If its next iterate
  is also in B_dR^+, the Frobenius agrees there too.

One can clear poles by powers of t in using these assertions.
-/

open Band

def realize (p : Nat.Primes) : Core p →ₐ[ℚ_[p]] BDR p :=
  (IsScalarTower.toAlgHom _ _ _).comp (dr (has_core p))

def period (p : Nat.Primes) : Core p := t p (core p)

lemma realize_apply (x : Core p) :
    realize p x = algebraMap _ _ (dr (has_core p) x) := rfl

lemma realize_period (p : Nat.Primes) : realize p (period p) = BDR.t p := by
  rw [realize_apply, period, dr_t]
  rfl

lemma realize_gal (g : Gp p) (x : Core p) :
    realize p (g • x) = g • realize p x := by
  rw [realize_apply, realize_apply, dr_gal, BDRPlus.algebraMap_smul]

lemma realize_plus (x : Core p) : realize p x ∈ BDR.plus p :=
  (BDR.mem_plus ..).mpr ⟨_,rfl⟩

lemma realize_inj (p : Nat.Primes) : Function.Injective (realize p) :=
  (BDRPlus.inj p).comp (dr_core_inj p)

lemma left_inj (p : Nat.Primes) : Function.Injective (left p) := res_injective_impl _

lemma turn_inj (p : Nat.Primes) : Function.Injective (turn p) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  apply res_injective_impl (core p).pt_hi
  rw [map_zero, ← norm_eq_zero]
  exact (norm_phi (J:=pt c) (core p).pt_hi x).symm.trans (by
    change ‖turn p x‖ = 0
    rw [hx, norm_zero])

lemma turn_period (p : Nat.Primes) :
    turn p (period p) = left p ((p : Core p) * period p) := by
  rw [turn, period, phi_t_all, map_mul, map_natCast, left, res_t_all]

lemma left_period_unit (p : Nat.Primes) : IsUnit (left p (period p)) := by
  rw [left, period, res_t_all]
  exact unit_t_impl _ (core p).pt_lo (by change (3/4:ℝ) < 1; norm_num)

lemma expan_core_ker (n : ℕ) (x : Core p) :
    expan (has_core p) n x = 0 ↔ period p ^ n ∣ x := by
  rw [expan_ker, period]
  exact ((t_assoc le_rfl).pow_pow ..).dvd_iff_dvd_left

lemma period_dvd (n : ℕ) (x : Core p) :
    period p ^ n ∣ x ↔ realize p x ∈ BDR.fil p n := by
  rw [← expan_core_ker, ← dr_expan, Jet.eq_zero, realize_apply, BDR.mem_fil_nat]

lemma saturated {z : BDR p} (hz : z ∈ BDR.plus p) (n : ℕ)
    (h : ∃ x, realize p x = BDR.t p ^ n * z) :
    ∃ x, realize p x = z := by
  obtain ⟨x,hx⟩ := h
  have hn := pow_ne_zero n (BDR.t_ne_zero p)
  have hd : period p ^ n ∣ x := by
    rwa [period_dvd, hx, BDR.mem_fil, zpow_natCast, mul_div_cancel_left₀ _ hn]
  obtain ⟨y,rfl⟩ := hd
  rw [map_mul, map_pow, realize_period] at hx
  exact ⟨y, mul_left_cancel₀ hn hx⟩

namespace Cycle

def Linked (x : Core p) (z : Disc p) : Prop :=
  disc at_r z = res (has_core p) x

lemma same (x : Core p) (z : Disc p) (h : Linked x z) :
    realize p x = algebraMap _ _ z := by
  rw [← dr_disc, h, dr_res]
  rfl

lemma outer (p : Nat.Primes) : r ≤ (core p).hi := (has_core p).2

def advance (p : Nat.Primes) : Disc p →ₐ[ℚ_[p]] Core p :=
  (phi le_rfl).comp (disc (outer p))

lemma advance_linked (z : Disc p) : Linked (advance p z) (Disc.phi z) := by
  rw [Linked, advance, AlgHom.comp_apply, res_phi]
  exact (disc_phi at_r _ _ z).symm

lemma advance_realize (z : Disc p) :
    realize p (advance p z) = algebraMap _ _ (Disc.phi z) :=
  same _ _ (advance_linked z)

lemma advance_left {x : Core p} {z : Disc p} (h : Linked x z) :
    left p (advance p z) = turn p x := by
  let I : Band := ⟨r, (core p).hi, outer p⟩
  have hi : I ≤ core p := ⟨(has_core p).1, le_rfl⟩
  have hr : r ≤ I.lo := le_rfl
  have hh : disc hr z = res hi x := by
    apply res_injective_impl I.pt_lo
    rw [disc_res, res_res]
    exact h
  have htip : (pt c).shift p ≤ I := I.pt_hi
  rw [left, advance, AlgHom.comp_apply, res_phi, turn, ← phi_res hi htip, ← hh]
  have k : (pt c).shift p ≤ (core p).shift p := shift_mono p (core p).pt_lo
  rw [← phi_res k le_rfl, ← phi_res htip le_rfl, disc_res, disc_res]

open InvertP

lemma twice (z : Disc p) :
    algebraMap _ (BDR p) (Disc.phi z) ∈ BDR.cris p ∧
    BDR.phi (algebraMap _ (BDR p) (Disc.phi z)) = algebraMap _ (BDR p) (Disc.phi (Disc.phi z)) := by
  obtain ⟨n,w,hw⟩ := clear p z
  have he : Disc.phi z = ((p : ℚ_[p]) ^ (-(n:ℤ))) • algebraMap _ _ (DiscInt.phi w) := by
    rw [← Disc.phi_discInt, ← map_smul, ← hw, Algebra.smul_def,
      InvertP.algebraMap_zpow, ← pp_natCast, pp_neg_mul_cancel]
  rw [he, map_smul (Disc.phi), Disc.phi_acris]
  have hs (c : ℚ_[p]) (x : ACris p) :
      algebraMap (Disc p) (BDR p) (c • algebraMap _ _ x) = c • algebraMap _ _ x := by
    rw [IsScalarTower.algebraMap_apply _ (Disc p) (BDR p) x]
    exact map_smul (IsScalarTower.toAlgHom ℚ_[p] (Disc p) (BDR p)) c _
  rw [hs, hs, map_smul, ACris.algebraMap_phi]
  exact ⟨(BDR.cris p).smul_mem (BDR.acris_cris p ((BDR.mem_acris_iff ..).mpr ⟨_, rfl⟩)) _, rfl⟩

lemma step (z : Disc p) :
    turn p (advance p z) = left p (advance p (Disc.phi z)) ∧
    realize p (advance p z) ∈ BDR.cris p ∧
    BDR.phi (realize p (advance p z)) = realize p (advance p (Disc.phi z)) := by
  rw [advance_realize, advance_realize]
  exact ⟨(advance_left (advance_linked z)).symm, twice z⟩

end Cycle
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.B.Cycle

/-- Finite comparison in the Frobenius-stable direction. -/
lemma finite_crystalline
    (D : Submodule ℚ_[p] (Core p)) [Module.Finite ℚ_[p] D]
    (h : ∀ x ∈ D, ∃ y ∈ D, left p y = turn p x)
    {x} (hx : x ∈ D) :
    realize p x ∈ BDR.cris p ∧
    ∃ y, turn p x = left p y ∧ BDR.phi (realize p x) = realize p y := by
  have hle : D.map (turn p).toLinearMap ≤ D.map (left p).toLinearMap := by
    rintro _ ⟨x,hx,rfl⟩
    exact h x hx
  have he : D.map (turn p).toLinearMap = D.map (left p).toLinearMap := by
    apply Submodule.eq_of_le_of_finrank_eq hle
    have eq (f : Core p →ₗ[ℚ_[p]] Tip p) (hf : Function.Injective f) :=
      (D.equivMapOfInjective f hf).finrank_eq
    rw [← eq _ (turn_inj p), ← eq _ (left_inj p)]
  obtain ⟨z,hz,hzx⟩ : ∃ z ∈ D, turn p z = left p x :=
    show left p x ∈ D.map (turn p).toLinearMap from by rw [he]; exact ⟨x,hx,rfl⟩
  obtain ⟨a,ha⟩ := finite_disc D h hz
  rw [← left_inj p ((advance_left ha).trans hzx)]
  exact ⟨(step a).2.1, _, (step a).1, (step a).2.2⟩

/-- Every de-Rham-integral crystalline Frobenius image is already in the core. -/
lemma from_phi (z : BDR p) (hz : z ∈ BDR.cris p) (h : BDR.phi z ∈ BDR.plus p) :
    ∃ x, realize p x = BDR.phi z := by
  obtain ⟨n,a,_,ha⟩ := BDR.phi_lift_disc hz
  apply saturated h n
  refine ⟨(((p : ℚ_[p]) ^ n)⁻¹) • advance p a, ?_⟩
  rw [map_smul, advance_realize, ha, mul_pow, mul_comm (BDR.phi z), mul_assoc]
  rw [inv_smul_eq_iff₀ (pow_ne_zero n (Nat.cast_ne_zero.mpr p.property.ne_zero)),
    Algebra.smul_def, map_pow, map_natCast]

lemma unit_p_core (p : Nat.Primes) : IsUnit (p : Core p) := by
  rw [← map_natCast (algebraMap ℚ_[p] (Core p))]
  exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr p.property.ne_zero)).map _

/-- Compatibility for two consecutive lifts from crystalline Frobenius. -/
lemma turn_from_phi (z : BDR p) (hz : z ∈ BDR.cris p)
    (x y : Core p) (hx : BDR.phi z = realize p x)
    (hy : BDR.phi (realize p x) = realize p y) :
    turn p x = left p y := by
  obtain ⟨n,a,_,ha⟩ := BDR.phi_lift_disc hz
  have h1 : advance p a = x * (p * period p) ^ n := by
    apply realize_inj p
    rw [advance_realize, ha, hx, map_mul, map_pow, map_mul, map_natCast, realize_period]
  have hs : (p : BDR p) ∈ BDR.st p := (BDR.st p).natCast_mem _
  have hm := (BDR.st p).mul_mem hs (BDR.t_mem_st p)
  have hxst : realize p x ∈ BDR.st p :=
    hx ▸ BDR.cris_le_st p (BDR.phi_mem_cris hz)
  have hp : BDR.phi (p : BDR p) = p := by
    rw [← map_natCast (algebraMap ℚ_[p] (BDR p)), BDR.phi_padic]
  have h2 : advance p (Disc.phi a) = y * (p * (p * period p)) ^ n := by
    apply realize_inj p
    rw [← (step a).2.2, advance_realize, ha, hx, BDR.phi_mul hxst ((BDR.st p).pow_mem hm n),
      BDR.phi_pow hm, BDR.phi_mul hs (BDR.t_mem_st p), hp, BDR.phi_t, hy]
    simp only [map_mul, map_pow, map_natCast, realize_period]
  have hstep := (step a).1
  rw [h1,h2] at hstep
  simp only [map_mul, map_pow, map_natCast, turn_period] at hstep
  have hu := (unit_p_core p).map (left p)
  rw [map_natCast] at hu
  exact ((hu.mul (hu.mul (left_period_unit p))).pow n).mul_right_cancel hstep

lemma turn_fixed (x : Core p) (h : turn p x = left p x) :
    ∃ c : ℚ_[p], x = c • (1 : Core p) := by
  let D := Submodule.span ℚ_[p] ({x} : Set (Core p))
  have hs : ∀ y ∈ D, ∃ z ∈ D, left p z = turn p y := by
    intro y hy
    refine ⟨y, hy, ?_⟩
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [map_smul, map_smul, h]
  obtain ⟨z,hz⟩ := finite_disc D hs (Submodule.mem_span_singleton_self x)
  have hx : advance p z = x := left_inj p ((advance_left hz).trans h)
  have hf : Disc.phi z = z := by
    apply Disc.inj p
    rw [← advance_realize, hx, same x z hz]
  obtain ⟨c,rfl⟩ := Disc.fixed hf
  exact ⟨c, by rw [← hx, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]⟩

/-! ## The finite-band Frobenius difference sequence -/

lemma correct {E : Type*} [MetricSpace E] [IsUltrametricDist E] [CompleteSpace E]
    (f : E → ℝ) (cf : Continuous f) (hf : ∀ x, 0 ≤ f x)
    (q C : ℝ) (hq : 0 ≤ q) (hq' : q < 1) (hC : 0 ≤ C)
    (x : E) (step : ∀ z, f z ≤ f x → ∃ y, dist z y ≤ C * f z ∧ f y ≤ q * f z) :
    ∃ y, dist x y ≤ C * f x ∧ f y = 0 := by
  let : Nonempty E := ⟨x⟩
  choose! g hg using step
  have hpow (b : ℝ) (hb : 0 ≤ b) (n : ℕ) : b * q^n ≤ b :=
    mul_le_of_le_one_right hb (pow_le_one₀ hq hq'.le)
  let a (n : ℕ) := g^[n] x
  have hs (n) : a (n+1) = g (a n) := Function.iterate_succ_apply' ..
  have hb (n) : f (a n) ≤ f x * q ^ n := by
    induction n with
    | zero => rw [pow_zero, mul_one]; exact le_rfl
    | succ n ih =>
      rw [hs, pow_succ, ← mul_assoc, mul_comm _ q]
      exact (hg _ (ih.trans (hpow _ (hf x) n))).2.trans (mul_le_mul_of_nonneg_left ih hq)
  have hd (n) : dist (a n) (a (n+1)) ≤ C * f x * q ^ n := by
    rw [hs, mul_assoc]
    exact (hg _ ((hb n).trans (hpow _ (hf x) n))).1.trans
      (mul_le_mul_of_nonneg_left (hb _) hC)
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ hq' hd)
  refine ⟨y, le_of_tendsto' (tendsto_const_nhds.dist hy) ?_, ?_⟩
  · intro n
    induction n with
    | zero => exact (dist_self x).le.trans (mul_nonneg hC (hf x))
    | succ n ih =>
      exact (IsUltrametricDist.dist_triangle_max x (a n) _).trans
        (max_le ih ((hd _).trans (hpow _ (mul_nonneg hC (hf x)) _)))
  · apply tendsto_nhds_unique ((cf.tendsto _).comp hy)
    apply squeeze_zero (fun _ => hf _) hb
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').const_mul (f x)

private lemma as_small (x : Tilt p) (hx : ‖x‖ < 1) :
    ∃ y, y ^ p.val - y = x ∧ ‖y‖ ≤ ‖x‖ := by
  let f y := y ^ p.val - y - x
  have hf : ‖f 0‖ = ‖x‖ := by simp [f, zero_pow p.property.ne_zero]
  suffices ∃ y, dist 0 y ≤ 1 * ‖f 0‖ ∧ ‖f y‖ = 0 by
    simpa [hf, f, sub_eq_zero, zero_pow p.property.ne_zero, and_comm] using this
  refine correct _ (by unfold f; fun_prop) (fun _ => norm_nonneg _)
    ‖x‖ 1 (norm_nonneg _) hx zero_le_one 0 (fun z hz => ?_)
  · refine ⟨z + f z, by simp, ?_⟩
    have he : f (z + f z) = (f z)^p.val := by
      unfold f
      rw [add_pow_char]
      ring
    rw [hf] at hz
    rw [he, norm_pow]
    apply (pow_le_pow_of_le_one (norm_nonneg _) (hz.trans hx.le) p.property.two_le).trans
    rw [sq]
    exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)

open IsUltrametricDist

open Polynomial in
private lemma as_root (x : Tilt p) :
    ∃ y, y ^ p.val - y = x ∧ ‖y‖ ≤ ‖x‖ ∧ ‖y ^ p.val‖ ≤ ‖x‖ := by
  suffices ∃ y, y ^ p.val - y = x ∧ ‖y‖ ≤ ‖x‖ by
    obtain ⟨y,rfl,h⟩ := this
    exact ⟨y,rfl,h, by simpa only [sub_add_cancel] using
      (norm_add_le_max (y ^ p.val - y) y).trans (max_le le_rfl h)⟩
  rcases lt_or_ge ‖x‖ 1 with h|h
  · exact as_small x h
  let P := (Polynomial.X ^ p.val - C x) - Polynomial.X
  have hd : P.degree = p.val := by
    rw [degree_sub_eq_left_of_degree_lt, degree_X_pow_sub_C p.property.pos]
    rw [degree_X, degree_X_pow_sub_C p.property.pos]
    exact_mod_cast p.property.one_lt
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_aeval_eq_zero (Tilt p) P (by rw [hd]; exact_mod_cast p.property.ne_zero)
  have he : y^p.val = x+y := by
    simpa [P, sub_sub, sub_eq_zero] using hy
  refine ⟨y, sub_eq_iff_eq_add.mpr he, ?_⟩
  by_contra! hn
  have hh := pow_lt_pow_right₀ (h.trans_lt hn) p.property.one_lt
  rw [pow_one, ← norm_pow, he] at hh
  exact hh.not_ge ((norm_add_le_max ..).trans (max_le hn.le le_rfl))

private lemma carry_sub (s : Rad) (x y : Tilt p) (h : ‖y‖ ≤ ‖x-y‖) :
    ‖T (pt s) x - T (pt s) y - T (pt s) (x-y)‖ ≤ q p * ‖T (pt s) (x-y)‖ := by
  by_cases he : x = y
  · simp [he]
  let z := x-y
  have hz : z ≠ 0 := sub_ne_zero.mpr he
  let b : TiltInt p := ⟨y/z, show ‖y/z‖ ≤ 1 by
    rw [norm_div, div_le_one (norm_pos_iff.mpr hz)]; exact h⟩
  let a := 1 + b
  have hy : y = b.val * z := (div_mul_cancel₀ _ hz).symm
  have hx : x = a.val * z := by
    change x = (1 + b.val) * z
    rw [add_mul, one_mul, ← hy]
    exact (sub_add_cancel x y).symm
  have hd : ‖T (pt s) a.val - T (pt s) b.val - 1‖ ≤ q p := by
    have ht := norm_error (pt s) (AInf.teich a - AInf.teich b)
    rw [map_sub, W_teich, W_teich, map_sub, AInf.red_teich, AInf.red_teich,
      show a - b = 1 from add_sub_cancel_right _ _, show (1 : TiltInt p).val = 1 from rfl,
      map_one] at ht
    exact ht
  change ‖_ - T _ z‖ ≤ _ * ‖T (pt s) z‖
  rw [hx, hy, map_mul, map_mul, ← sub_mul, ← sub_one_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right hd (norm_nonneg _)

private def Hit (x : Tip p) : Prop :=
  ∃ y, ‖y‖ ≤ ‖x‖ ∧ ‖turn p y - left p y - x‖ ≤ q p * ‖x‖

private lemma hit_atom (x : Tilt p) : Hit (T (pt c) x) := by
  obtain ⟨y, rfl, hy, hyp⟩ := as_root x
  refine ⟨T _ y, ?_, ?_⟩
  · rw [norm_boundary]
    have he : ‖res (core p).pt_hi (T _ y)‖ = ‖phi (J:=pt c) (core p).pt_hi (T _ y)‖ :=
      (norm_phi (J:=pt c) (core p).pt_hi (T _ y)).symm
    rw [he,
      phi_T, res_T, norm_pt_T, norm_pt_T, norm_pt_T]
    exact max_le (Real.rpow_le_rpow (norm_nonneg _) hy c.2.le)
      (Real.rpow_le_rpow (norm_nonneg _) hyp c.2.le)
  · rw [turn, phi_T, left, res_T]
    exact carry_sub _ _ _ hy

private lemma hit_closed (p : Nat.Primes) : IsClosed {x : Tip p | Hit x} := by
  apply isClosed_of_closure_subset
  intro x hx
  by_cases hz : x = 0
  · exact ⟨0, by simp [hz]⟩
  have hp := norm_pos_iff.mpr hz
  obtain ⟨x',h',hh⟩ := (Metric.mem_closure_iff ..).mp hx _ (mul_pos (q_pos p) hp)
  rw [dist_comm, dist_eq_norm_sub] at hh
  have hn := same_norm (hh.trans (mul_lt_of_lt_one_left hp (q_lt_one p)))
  obtain ⟨y,hy,hy'⟩ := h'
  rw [hn] at hy hy'
  refine ⟨y,hy, ?_⟩
  rw [← sub_add_sub_cancel _ x' x]
  exact (norm_add_le_max ..).trans (max_le hy' hh.le)

private lemma hit_any (x : Tip p) : Hit x := by
  induction x using clean_induction with
  | closed => exact hit_closed p
  | atom a t =>
    obtain ⟨y,hy,hy'⟩ := hit_atom t
    refine ⟨a • y, ?_⟩
    rw [map_smul, map_smul, ← smul_sub, ← smul_sub, norm_smul, norm_smul,
      norm_smul, mul_left_comm (q p)]
    exact ⟨mul_le_mul_of_nonneg_left hy (norm_nonneg _),
      mul_le_mul_of_nonneg_left hy' (norm_nonneg _)⟩
  | add x z hx hz h =>
    specialize h le_rfl
    simp only [res_refl, max_le_iff] at h
    obtain ⟨a,ha,ha'⟩ := hx
    obtain ⟨b,hb,hb'⟩ := hz
    refine ⟨a+b, (norm_add_le_max ..).trans (max_le (ha.trans h.1) (hb.trans h.2)), ?_⟩
    rw [map_add, map_add, add_sub_add_comm, add_sub_add_comm]
    exact (norm_add_le_max ..).trans (max_le
      (ha'.trans (mul_le_mul_of_nonneg_left h.1 (q_pos p).le))
      (hb'.trans (mul_le_mul_of_nonneg_left h.2 (q_pos p).le)))

lemma turn_solve (x : Tip p) : ∃ y, ‖y‖ ≤ ‖x‖ ∧ turn p y - left p y = x := by
  let f (y : Core p) := turn p y - left p y - x
  have cf : Continuous f := by unfold f turn left; fun_prop
  suffices ∃ y, dist 0 y ≤ 1 * ‖f 0‖ ∧ ‖f y‖ = 0 by simpa [f, sub_eq_zero] using this
  refine correct _ cf.norm (fun _ => norm_nonneg _) (q p) 1
    (q_pos p).le (q_lt_one p) zero_le_one 0 fun z _ => ?_
  obtain ⟨a,ha,ha'⟩ := hit_any (f z)
  refine ⟨z-a, by rw [dist_eq_norm_sub, sub_sub_cancel, one_mul]; exact ha, ?_⟩
  rw [show f (z-a) = f z - (turn p a - left p a) by
    unfold f; rw [map_sub, map_sub]; abel, norm_sub_rev]
  exact ha'

end B
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
