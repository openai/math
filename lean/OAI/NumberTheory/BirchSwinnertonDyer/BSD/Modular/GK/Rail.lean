module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Vectors
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GK.Costs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Torsion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Manin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Stage

/-!
# Reduction to fixed-width levels

Take invariants under the principal diagonal units (costing at most
the linear factor p^n in the dimension), then shift. The result lives
at a level with cusp width bounded independently of n.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

namespace GK
open Auto GF Geo Common Real Filter
open scoped LaurentSeries MatrixGroups

variable {p : Nat.Primes} (X : Start p)

/-- Residual fiber at a finite level. -/
def Y (K : Level) : AddSubgroup X.H where
  carrier := {x | X.Residual x ∧ Fixed K x}
  zero_mem' := ⟨.zero,.zero⟩
  add_mem' hx hy := ⟨hx.1.add hy.1, hx.2.add hy.2⟩
  neg_mem' hx := ⟨⟨by rw [smul_neg, hx.1.1, neg_zero],
    fun g => by rw [map_neg,hx.1.2,smul_neg]⟩, hx.2.neg⟩

instance (K : Level) : Finite (Y X K) :=
  show Set.Finite (Y X K : Set X.H) from
    (H.finite_fixed_killed _ K 1).subset fun _ h => ⟨h.2, by simpa using h.1.1⟩

/-- A pair M ∣ Q. We work with level principal M intersect K₀(Q),
and width M. -/
structure Rail (p : Nat.Primes) (M : ℕ) where
  Q : ℕ
  ne : Q ≠ 0
  base : p.val ∣ M
  dvd : M ∣ Q
  good : ∀ q : Nat.Primes, M < q.val → ¬ q.val ∣ Q

namespace Rail

variable {M : ℕ} (R : Rail p M)

instance : NeZero R.Q := ⟨R.ne⟩

include R in
lemma pos : 0 < M :=
  Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero R.ne R.dvd)

include R in
lemma le : p.val ≤ M :=
  Nat.le_of_dvd R.pos R.base

def U : Level := Level.principal M ⊓ Level.kZero R.Q

lemma principal : Level.principal R.Q ≤ R.U :=
  le_inf (Level.principal_le R.ne R.dvd) (Level.principal_le_kZero _)

lemma marked : Marked R.U := ⟨M, p.property.two_le.trans R.le, inf_le_left⟩

lemma top (q : Nat.Primes) (h : M < q.val) : R.U q = ⊤ := by
  apply top_unique
  simpa [Level.principal_at (R.good _ h)] using R.principal q

/-- The family to use for the estimate at depth n. -/
def stage [NeZero M] (h : p.val ∣ M) (n : ℕ) : Rail p M where
  Q := M * p.val^(2*n)
  ne := NeZero.ne _
  base := h
  dvd := dvd_mul_right ..
  good q l := by
    intro c
    apply l.not_ge
    rcases q.property.dvd_mul.mp c with a|a
    · exact Nat.le_of_dvd (NeZero.pos M) a
    · exact Nat.le_of_dvd (NeZero.pos M) ((q.property.dvd_of_dvd_pow a).trans h)

private lemma stage_local [NeZero M] (h : p.val ∣ M) (n : ℕ) :
    (stage h n).U p ≤ LocalLevel.ball p 1 ⊓ LocalLevel.borel p (2*n) := by
  refine inf_le_inf (LocalLevel.ball_anti ?_) (LocalLevel.borel_anti ?_)
  · exact (p.property.pow_dvd_iff_le_factorization (NeZero.ne M)).mp (by simpa)
  · exact (p.property.pow_dvd_iff_le_factorization (stage h n).ne).mp (dvd_mul_left ..)

end Rail

private abbrev TailGroup (p : Nat.Primes) := (reduceUnit p).ker

private lemma tail_power (a : TailGroup p) (n : ℕ) :
    reduceUnitN p n ((a ^ (p.val^n)).val) = 1 := by
  apply Units.ext
  rw [coe_reduceUnitN, SubgroupClass.coe_pow, Units.val_pow_eq_pow_val, Units.val_one,
    ← map_one (PadicInt.toZModPow n), ← sub_eq_zero, ← map_sub, mod_pow_eq_zero]
  have c : PadicInt.toZMod (a.val : ℤ_[p]) = 1 := congrArg Units.val a.property
  have d : (p.val : ℤ_[p]) ∣ (a.val : ℤ_[p]) - 1 :=
    (mod_eq_zero _).mp (by rw [map_sub,map_one,c,sub_self])
  refine (pow_dvd_pow _ (Nat.le_succ n)).trans ?_
  simpa using dvd_sub_pow_of_dvd_sub d n

private def Invariant {V : Type} [MulAction G V] (p : Nat.Primes) (x : V) : Prop :=
  ∀ a : TailGroup p, hereK p (GL2.diag a.val 1) • x = x

private lemma tail_cost (K : Level) (n : ℕ) (h : K p = LocalLevel.ball p n) :
    Nat.card (Y X K) ≤ Nat.card {x : Y X K // Invariant p x.val} ^ (p.val^n) := by
  let a (g : TailGroup p) := hereK p (GL2.diag g.val 1)
  have an (g : TailGroup p) : a g ∈ Subgroup.normalizer K.sub := by
    rw [Level.hereK_normalizer,h,Subgroup.normalizer_eq_top]
    trivial
  let ρ (g : TailGroup p) : Y X K →+ Y X K := {
    toFun x := ⟨_, x.2.1.translate (a g), Fixed.translate x.2.2 (an g)⟩
    map_add' _ _ := Subtype.ext (smul_add ..)
    map_zero' := Subtype.ext (smul_zero _)
  }
  let code (g : TailGroup p) : ZMod (p.val^n) := reduceUnitN p n g.val
  have one (x) : ρ 1 x = x := Subtype.ext (by change a _ • _ = _; simp [a])
  have factors (g j) (e : code g = code j) : ρ g = ρ j := by
    have e' : reduceUnitN p n g.val = reduceUnitN p n j.val := Units.ext e
    refine AddMonoidHom.ext fun x => Subtype.ext (Fixed.smul_eq x.2.2 ?_)
    rw [← map_inv, ← map_mul, Level.hereK_mem,h,LocalLevel.mem_ball]
    simp only [map_mul,map_inv,reduceKn_diag,e', inv_mul_cancel]
  refine (invariant_cost (p := p) (fun x => Subtype.ext x.2.1.1) ρ one ?_ ?_ code factors).trans ?_
  · intro g j x
    apply Subtype.ext
    change a _ • _ = a _ • a _ • _
    simp [← mul_smul,a, ← map_mul, GL2.diag_mul]
  · intro g
    have h₁ : code (g^(p.val^n)) = 1 := congrArg Units.val (tail_power g n)
    exact ⟨n, fun x => by rw [factors _ 1 (h₁.trans (by simp [code])), one]⟩
  · rw [Nat.card_eq_fintype_card (α := ZMod _), ZMod.card]
    exact Nat.pow_le_pow_left (Nat.card_le_card_of_injective
      (fun x => ⟨x.val, fun g => congrArg Subtype.val (x.2 g)⟩)
      (fun _ _ e => Subtype.ext (by have := congrArg Subtype.val e; exact this))) _

private def boost (t : ℚ_[p]ˣ) : GL2 ℚ_[p] :=
  GL2.diag t 1

private lemma conjugate (n : ℕ) (t : ℚ_[p]ˣ)
    (ht : ‖(t : ℚ_[p])‖ = ((p.val : ℝ)⁻¹)^n)
    (k : GL2 ℤ_[p])
    (hk : k ∈ (LocalLevel.ball p 1 ⊓ LocalLevel.borel p (2*n)).sub) :
    ∃ a d : TailGroup p, (includeK p (GL2.diag a.val d.val))⁻¹ *
      (boost t * includeK p k * (boost t)⁻¹) ∈ (LocalLevel.ball p n).image := by
  have e : reduceK p k = 1 := (LocalLevel.mem_ball_one _).mp hk.1
  have c : ‖(k 1 0 : ℚ_[p])‖ ≤ ((p.val : ℝ)⁻¹)^(2*n) :=
    (mod_pow_eq_zero_norm _ _).mp ((LocalLevel.mem_borel _ _).mp hk.2)
  have lift (i : Fin 2) : ∃ a : TailGroup p, k i i = a.val := by
    have h : PadicInt.toZMod (k i i) = 1 := by rw [← reduceK_apply,e]; simp
    have u := (mod_nonzero_iff_unit _).mp (h ▸ one_ne_zero)
    exact ⟨⟨u.unit,Units.ext h⟩, rfl⟩
  obtain ⟨a,ha⟩ := lift 0
  obtain ⟨d,hd⟩ := lift 1
  refine ⟨a,d, (LocalLevel.mem_ball_image ..).mpr ⟨?_,?_⟩⟩
  · simp [mul_comm (GL2.det (boost t))]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [boost, GL2.mul_apply, ha,hd, ht]
    · rw [mul_comm (t : ℚ_[p]), mul_assoc]; simp
    · exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)
    · rw [two_mul, pow_add, inv_pow] at c
      apply (mul_le_mul_of_nonneg_right c (by positivity)).trans
      rw [mul_assoc, inv_mul_cancel₀ (by have := p.prop.pos; positivity), mul_one]

private lemma boost_fixed {V : Type} [MulAction G V] {x : V} {n : ℕ}
    (hx : FixedAt p (LocalLevel.ball p n) x)
    (hc : Central x) (hi : Invariant p x)
    (t : ℚ_[p]ˣ) (ht : ‖(t : ℚ_[p])‖ = ((p.val : ℝ)⁻¹)^n) :
    FixedAt p (LocalLevel.ball p 1 ⊓ LocalLevel.borel p (2*n))
      (here p ((boost t)⁻¹) • x) := by
  intro k hk
  obtain ⟨a,d,h⟩ := conjugate n t ht k hk
  change here p (includeK p k) • _ = _
  rw [← inv_smul_eq_iff, ← mul_smul, ← mul_smul, ← map_inv, ← map_mul, ← map_mul,
    inv_inv, ← hx.smul_eq h]
  change hereK p _ • x = x
  have e : GL2.diag a.val d.val =
      GL2.diag (a/d).val 1 * GL2.scalar d.val := by
    rw [← GL2.diag_self, GL2.diag_mul]; simp
  rw [e,map_mul,mul_smul,hc,hi]
  simp only [hereK,MonoidHom.comp_apply,includeK_scalar]
  exact here_scalar_mem_center _

theorem stage_cost {M : ℕ} [NeZero M] (K : Level)
    (h : p.val ∣ M) (hle : Level.principal M ≤ K) (n : ℕ) :
    Nat.card (Y X (K.update p (LocalLevel.ball p n))) ≤
      Nat.card (Y X (Rail.stage h n).U) ^ (p.val ^ n) := by
  let L := K.update p (LocalLevel.ball p n)
  have lp : L p = LocalLevel.ball p n := Level.update_self ..
  refine (tail_cost X L n lp).trans (Nat.pow_le_pow_left ?_ _)
  let t := Units.mk0 ((p.val : ℚ_[p]) ^ n) (NeZero.ne _)
  have ht : ‖(t : ℚ_[p])‖ = ((p.val : ℝ)⁻¹)^n := by rw [Units.val_mk0,norm_pow,Padic.norm_p]
  let g := here p ((boost t)⁻¹)
  have step (x : Y X L) (hi : Invariant p x.val) : g • x.val ∈ Y X (Rail.stage h n).U := by
    have f : Fixed L x.val := x.2.2
    refine ⟨x.2.1.translate g, (H.smooth _).fixed_iff.mpr ?_⟩
    intro q
    by_cases eq : q = p
    · subst q
      exact (boost_fixed (f.fixedAt lp) (H.central _) hi t ht).mono (Rail.stage_local h n)
    · refine ((f.here q).away (g := g) (by simp [g,eq])).mono ?_
      change _ ≤ (K.update ..) q
      rw [Level.update_ne _ _ eq]
      exact inf_le_left.trans (hle q)
  refine Nat.card_le_card_of_injective (fun x => ⟨_, step x x.2⟩) ?_
  intro x y e
  exact Subtype.ext (Subtype.ext (MulAction.injective g (congrArg Subtype.val e)))

/-! ### Packaging the strategy -/

/-- A choice of tests in each level, satisfying the Hecke step and
terminal estimate. -/
def Strategy (M : ℕ) [NeZero M] : Prop :=
  ∃ (S : Scope) (T : Type) (_ : Finite T) (k : ℕ),
    ∀ (R : Rail p M), ∃ tests : T → Y X R.U →+ Wild p,
      (∀ x, Together S tests 1 x) ∧
      (∀ d, 0 < d → ∀ q : Nat.Primes, M < q.val → q.val ∣ d →
        ∀ x, Together S tests d x → Together S tests (d+1) x) ∧
      (let N := R.Q * p.val
       TerminalBound S p M N →
         Nat.card {x // Together S tests (scale N ^ 2) x} ≤ scale N ^ k)

variable [∀ q : Nat.Primes, IsIntegrallyClosed (Disk q)]

theorem stage_bound {M : ℕ} [NeZero M] (h : p.val ∣ M) (hs : Strategy X M) :
    ∃ k, ∀ᶠ n : ℕ in atTop, Nat.card (Y X (Rail.stage h n).U) ≤ 2^(n^k) := by
  obtain ⟨S,T,ft,K,hs⟩ := hs
  use 2*(M+1)+4
  filter_upwards [cost_bound S p (M+1) K T, level_bound p M,
    (level_top p M).eventually (eventually_terminal_bound S p M)] with n cost size term
  obtain ⟨tests,start,free,last⟩ := hs (Rail.stage h n)
  exact cost ((Rail.stage h n).Q * p.val) _ tests
    (pow_pos (NeZero.pos _) _) size start free (last term)

theorem via_strategy (hs : ∀ M [NeZero M], Strategy X M)
    (K : Level) (D n : ℕ) :
    ∃ t ≥ n, Nat.card (Y X (K.update p (LocalLevel.ball p t))) ^ D <
      2 ^ (p.val ^ t * p.val ^ t) := by
  obtain ⟨b,b0,bK⟩ := K.exists_principal_le
  have : NeZero b := ⟨b0⟩
  have h : p.val ∣ p.val * b := dvd_mul_right ..
  have hle := (Level.principal_le (NeZero.ne _) (dvd_mul_left b p.val)).trans bK
  obtain ⟨k,cost⟩ := stage_bound X h (hs _)
  obtain ⟨t,ht,c,g⟩ := ((eventually_ge_atTop n).and (cost.and (growth_gap p k D))).exists
  exact ⟨t,ht,lt_of_le_of_lt (Nat.pow_le_pow_left ((stage_cost X K h hle t).trans
    (Nat.pow_le_pow_left c _)) _) g⟩

end GK
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
