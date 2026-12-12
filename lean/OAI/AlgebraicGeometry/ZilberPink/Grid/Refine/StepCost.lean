module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Refine.Pair
import OAI.AlgebraicGeometry.ZilberPink.Grid.Calibrate.Anchor

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.GridRefinement
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard PadCalculus ValuedLattice
variable [Nonempty Arena]

open Wire.Register
private def pay := (Calibration.anchor rate).choose
omit [Nonempty Arena] in
private theorem pay_pos : 0 < pay := (Calibration.anchor rate).choose_spec.1

omit [Nonempty Arena] in
private theorem buffer [M : World] [Arith M] {r h : ★ ℝ} (hr : Huge r) (hh : Tiny h)
    (u : ℚ) (hu : 0 < u) :
    ∃ ε : ℚ, ∃ δ : ★ ℝ, 0 < ε ∧ 0 < (ε:★ ℝ) ∧ (ε:★ ℝ) ≤ 1 ∧
     160*(ε:★ ℝ) < u ∧ 0 < δ ∧ δ * (pay:★ ℝ)^20 ≤ (ε:★ ℝ)^3 ∧
     1 ≤ δ*δ*r ∧ pay / sSqrt r ≤ ε ∧ h ≤ δ*δ/pay := by
  obtain ⟨ε,p,q⟩ := exists_between (lt_min (div_pos hu (by decide : (0:ℚ)<160)) zero_lt_one)
  let δ : ℚ := ε^3/(pay:ℚ)^20
  have pn : 0 < (pay:ℚ) := by exact_mod_cast pay_pos
  have d : 0 < δ := div_pos (by positivity) (pow_pos pn _)
  obtain ⟨c,l⟩ := lt_min_iff.mp q
  refine ⟨ε,δ,p,by positivity,by exact_mod_cast l.le,?_,by positivity,?_,?_,?_,?_⟩
  · exact_mod_cast (lt_div_iff₀' (by decide : (0:ℚ)<160)).mp c
  · dsimp [δ]
    push_cast
    have : 0 < (pay:★ ℝ) := by exact_mod_cast pay_pos
    rw [div_mul_cancel₀ _ (by positivity)]
  · rw [← div_le_iff₀' (by positivity)]
    simpa using ((Limited.ratCast (1/(δ*δ))).lt hr).le
  · exact le_of_abs_le (((Limited.natCast _).div_huge hr.sqrt) ε p).le
  · simpa using le_of_abs_le (hh (δ*δ/pay) (div_pos (mul_pos d d) pn)).le

omit [Nonempty Arena] in
private theorem reduce [M : World] [Arith M] {x y : ★ ℝ}
    (p : ∀ u : ℚ, 0 < u → ∃ ε : ℚ, 0 < ε ∧
      (x ≤ ε → y ^ 2 < u) ∧ (y ≤ ε → x ^ 2 < u)) : Tiny x ↔ Tiny y := by
  constructor
  · intro h
    refine tiny_sq.mp fun u hu => ?_
    obtain ⟨ε,e,i,_⟩ := p u hu
    rw [abs_of_nonneg (sq_nonneg _)]
    exact i (le_of_abs_le (h ε e).le)
  · intro h
    refine tiny_sq.mp fun u hu => ?_
    obtain ⟨ε,e,_,i⟩ := p u hu
    rw [abs_of_nonneg (sq_nonneg _)]
    exact i (le_of_abs_le (h ε e).le)

private theorem transfer_anchor : ∀ᵂ M, ∀ {e : ★ Engine} {x y : ShortPad e},
    Huge (engineK e) → x.Viable → y.Viable → Beat x y →
    Tiny (engineK e * x.H y / r e) →
    ∀ K : Band, (K.wire .unit).cost ≤ 3 * r e →
    ∀ A, (A = cold _ rig _ ∨ A = hot _ rig _) →
    (Near (r e) (x.band K) A ↔ Near (r e) (y.band K) A) := by
  eventually M =>
  intro e x y hk hx hy s h K c A ora
  refine reduce fun v vp => ?_
  obtain ⟨d,δ,dp,data⟩ := buffer hk.log h v vp
  refine ⟨d,dp,?_⟩
  generalize (d : ★ ℝ) = ε at *
  generalize (v : ★ ℝ) = u at *
  have big := hk 10
  have pos := hk.log.pos
  transfer [hx,hy,s,c,ora,data,big,pos]
  simp only [Nat.cast_ofNat] at *
  rcases data with ⟨ep,es,small,posδ,dp,rise,much,fee⟩
  have k := zero_lt_one.trans_le e.fuel.k_one
  have go := (Calibration.anchor rate).choose_spec.2 e ScaleCap
    (by rw [rig_width]; norm_num) big.le ε δ ep es posδ dp rise much x y hx.2 hy.2 s
      (by rw [← mul_div_assoc, le_div_iff₀ k, mul_comm _ e.k]
          exact (div_le_iff₀ pos).mp fee) K c
  obtain ⟨mode,eq⟩ : ∃ mode : Bool, A = e.arena.anchor _ (cond mode ScaleCap.l ScaleCap.u) :=
    ora.elim (fun t => ⟨true,t⟩) (fun t => ⟨false,t⟩)
  subst A
  constructor
  · intro a
    rw [div_pow,Real.sq_sqrt pos.le]
    exact ((div_le_iff₀ pos).mpr
      (go mode true ((div_le_iff₀ (Real.sqrt_pos.mpr pos)).mp a))).trans_lt small
  · intro a
    rw [div_pow,Real.sq_sqrt pos.le]
    exact ((div_le_iff₀ pos).mpr
      (go mode false ((div_le_iff₀ (Real.sqrt_pos.mpr pos)).mp a))).trans_lt small

theorem propagate : ∀ᵂ M, ∀ [BandRules M] {e} (b : Base e) {K : Band},
    (K.line Unit).mass (r e) = 2 →
    ∀ Z, (Z = ⊥ ∨ Z = ⊤) → ∀ p q : ℤ,
      (band K (b.N p q) = Z ↔ band K (b.N (p+1) (q-1)) = Z) := by
  eventually M =>
  intro _ e b K mass Z z p q
  obtain ⟨A,o,rp⟩ : ∃ A, (A = cold _ rig _ ∨ A = hot _ rig _) ∧ b.Rep A Z := by
    rcases z with rfl|rfl
    · exact ⟨_,Or.inl rfl,b.rep_cold _⟩
    exact ⟨_,Or.inr rfl,b.rep_hot _⟩
  have n : (K.line Unit).Narrow (r e) := by rw [Wire.Narrow,mass]; exact Limited.ofNat _
  have c : (K.line Unit).cost ≤ 3 * r e := by
    by_contra! gt
    have ge := zoom_mono b.huge.nonneg gt.le
    unfold Wire.mass at mass
    rw [mass,zoom_apply,mul_div_cancel_right₀ _ b.huge.ne_zero,
      trim_ofNat] at ge
    norm_num at ge
  have iff (i j) : band K (b.N i j) = Z ↔ Near (r e) ((b.S i j).band K) A :=
    let r := (b.rep i j).band K
    ⟨fun g => (g ▸ r).near rp,
      fun h => r.uniq (rp.of_near n r.caps h.symm)⟩
  rw [iff,iff]
  exact ‡transfer_anchor b.huge_k (b.rep p q).viable
    (b.rep (p+1) (q-1)).viable (‡beat b p q (p+1) (q-1)) (b.stepH p q) K c A o

end OAI.AlgebraicGeometry.ZilberPink.Grid.GridRefinement
