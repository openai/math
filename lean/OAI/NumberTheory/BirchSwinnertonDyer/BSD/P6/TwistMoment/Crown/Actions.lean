module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Upgrade
public import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
Capped levels and the Hecke actions for a system of eigenvalues.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Crown

open BSD.Modular BSD.Modular.Hecke
open UpperHalfPlane CongruenceSubgroup
open scoped ModularForm MatrixGroups ComplexConjugate
local notation "𝟚" => (2 : ℤ)

/-- Determinant character and trace data, at good primes
(those not dividing the cap). The cap is a square
with character modulus dividing its square root. -/
structure Targets where
  M : ℕ
  L : ℕ
  pos : 0 < L
  small : M ∣ L
  ε : DirichletCharacter ℂ M
  τ : Nat.Primes → ℂ
  real (p : Nat.Primes) (good : ¬ p.val ∣ L) : ε p.val * conj (τ p) = τ p

/-- Hecke operator with determinant adjustment d. -/
def Op (p : Nat.Primes) (d : ℂ) : (ℍ → ℂ) →ₗ[ℂ] (ℍ → ℂ) :=
  U p + d • V p

theorem op_apply (p d f) : Op p d f = U p f + d • V p f := rfl

variable {f g : ℍ → ℂ} {a : ℕ → ℂ} {p : Nat.Primes} {d c : ℂ}

def Rule (p : Nat.Primes) (d c : ℂ) (a : ℕ → ℂ) : Prop :=
  ∀ n, a (p*n) + d * (p.val * (if p.val ∣ n then a (n/p) else 0)) = c * a n

theorem op_q (h : QSeries 1 f a) :
    QSeries 1 (Op p d f) (fun n =>
      a (p*n) + d * (p.val * (if p.val ∣ n then a (n/p) else 0))) :=
  (h.heckeU p).add ((h.heckeV p).smul d)

theorem op_eq (h : QSeries 1 f a) :
    Op p d f = c • f ↔ Rule p d c a := by
  constructor
  · intro e
    have h' := op_q (p:=p) (d:=d) h
    rw [e] at h'
    exact congrFun (h'.unique (h.smul c) zero_lt_one)
  · intro he
    apply (op_q h).ext
    convert h.smul c using 1
    exact funext he

namespace Targets

structure Fits (T : Targets) (H : ℕ) (f : ℍ → ℂ) : Prop where
  level : H ∣ T.L ^ 2
  cusp : IsCuspForm (Gamma1 H) 2 f
  eigen (p : Nat.Primes) (good : ¬ p.val ∣ T.L) :
    Op p (T.ε p.val) f = T.τ p • f

variable {T : Targets} {H h : ℕ}

lemma Fits.q (hf : T.Fits H f) : QSeries 1 f (qcoef 1 f) :=
  hf.cusp.controlled.qseries zero_lt_one hf.cusp.invariant.period_one'

lemma Fits.pos (hf : T.Fits H f) : 0 < H :=
  Nat.pos_of_dvd_of_pos hf.level (pow_pos T.pos _)

lemma Fits.mono (hf : T.Fits h f) (dh : h ∣ H) (dH : H ∣ T.L ^ 2) :
    T.Fits H f :=
  ⟨dH, ⟨⟨hf.cusp.controlled, invariant_gamma1_iff.mpr
      ⟨hf.cusp.invariant.mono ((gamma_mono dh).trans (gamma_le_gamma1 h)),
        hf.cusp.invariant.period_one'⟩⟩, hf.cusp.vanishing⟩, hf.eigen⟩

lemma Fits.smul (hf : T.Fits H f) (x : ℂ) : T.Fits H (x • f) :=
  ⟨hf.level, hf.cusp.smul x, fun p good => by
    rw [map_smul,hf.eigen p good,smul_comm]⟩

lemma Fits.sub (hf : T.Fits H f) (hg : T.Fits H g) : T.Fits H (f-g) :=
  ⟨hf.level, hf.cusp.sub hg.cusp, fun p good => by
    rw [map_sub,hf.eigen p good,hg.eigen p good,smul_sub]⟩

lemma M_cap (T : Targets) : T.M ∣ T.L ^ 2 :=
  T.small.trans (dvd_pow_self _ (by decide))

local instance (T : Targets) : NeZero (T.L^2 : ℕ) := ⟨(pow_pos T.pos 2).ne'⟩

lemma good_coprime (good : ¬ p.val ∣ T.L) : p.val.Coprime (T.L ^ 2) :=
  (p.prop.coprime_iff_not_dvd.mpr good).pow_right _

lemma good_unit (good : ¬ p.val ∣ T.L) : IsUnit (p.val : ZMod T.M) :=
  (ZMod.isUnit_iff_coprime ..).mpr ((good_coprime good).of_dvd_right T.M_cap)

lemma Fits.diamond (hf : T.Fits H f) {γ : SL(2,ℤ)} (hg : γ ∈ Gamma0 H)
    {r : ℤ} (ur : IsUnit (r : ZMod (T.L^2))) (hd : (γ 1 1 : ZMod H) = r) :
    f ∣[𝟚] γ = T.ε r • f := by
  have : NeZero H := ⟨hf.pos.ne'⟩
  have form := hf.cusp.form.mono (gamma_le_gamma1 H)
  apply sub_eq_zero.mp
  refine V_escape ((form.slash_gamma γ).sub (form.smul _)) fun n => ?_
  obtain ⟨p,hp,pprime,eq⟩ := Nat.forall_exists_prime_gt_and_eq_mod ur (max n T.L)
  let ℓ : Nat.Primes := ⟨p,pprime⟩
  refine ⟨ℓ,lt_of_le_of_lt (le_max_left ..) hp,?_⟩
  have good : ¬ ℓ.val ∣ T.L :=
    fun d => hp.not_ge ((Nat.le_of_dvd T.pos d).trans (le_max_right ..))
  have d : (γ 1 1 : ZMod H) = ℓ.val := by
    rw [hd]
    simpa using congrArg (ZMod.castHom hf.level (ZMod H)) eq.symm
  have m : (ℓ.val : ZMod T.M) = r := by
    simpa using congrArg (ZMod.castHom T.M_cap (ZMod T.M)) eq
  have : Fact ℓ.val.Prime := ⟨pprime⟩
  have inv := invariant_corrected hf.cusp.invariant hg d
  have ev := hf.eigen ℓ good
  rw [m,op_apply] at ev
  have cmp := inv.sub (ev.symm ▸ hf.cusp.invariant.smul (T.τ ℓ))
  simpa [map_sub] using cmp.mono (gamma_le_gamma1 H)

section
variable (hf : T.Fits H f) (bad : p.val ∣ T.L)
include hf bad

omit hf in
private lemma bad_coprime {ℓ : Nat.Primes} (good : ¬ ℓ.val ∣ T.L) :
    p.val.Coprime ℓ.val :=
  ((ℓ.prop.coprime_iff_not_dvd.mpr good).of_dvd_right bad).symm

private lemma u_eigen (ℓ : Nat.Primes) (good : ¬ ℓ.val ∣ T.L) :
    Op ℓ (T.ε ℓ.val) (U p f) = T.τ ℓ • U p f := by
  rw [← map_smul, ← hf.eigen ℓ good, op_apply, op_apply, map_add, map_smul,
    U_U_comm ℓ hf.q, U_V_comm hf.q (bad_coprime bad good)]

private lemma v_eigen (ℓ : Nat.Primes) (good : ¬ ℓ.val ∣ T.L) :
    Op ℓ (T.ε ℓ.val) (V p f) = T.τ ℓ • V p f := by
  rw [← map_smul, ← hf.eigen ℓ good, op_apply, op_apply, map_add, map_smul,
    V_V_comm, U_V_comm hf.q (bad_coprime bad good).symm]

lemma Fits.of_u (dh : h ∣ T.L ^ 2) (i : Invariant (Gamma1 h) 2 (U p f)) :
    T.Fits h (U p f) :=
  ⟨dh, ⟨⟨hf.cusp.controlled.heckeU p, i⟩, hf.cusp.vanishing.heckeU p⟩,
    u_eigen hf bad⟩

lemma Fits.of_v (dh : h ∣ T.L ^ 2) (i : Invariant (Gamma1 h) 2 (V p f)) :
    T.Fits h (V p f) :=
  ⟨dh, ⟨⟨hf.cusp.controlled.heckeV p, i⟩, hf.cusp.vanishing.heckeV p⟩,
    v_eigen hf bad⟩

lemma Fits.outside (out : ¬ p.val ∣ H) :
    ∃ ℓ : Nat.Primes, ¬ ℓ.val ∣ T.L ∧ (ℓ.val : ZMod H) = p.val ∧
      T.Fits H (Op p (T.ε ℓ.val) f) := by
  have cp := p.prop.coprime_iff_not_dvd.mpr out
  have : NeZero H := ⟨hf.pos.ne'⟩
  obtain ⟨r,hr,rprime,eq⟩ := Nat.forall_exists_prime_gt_and_eq_mod
    ((ZMod.isUnit_iff_coprime ..).mpr cp) T.L
  let ℓ : Nat.Primes := ⟨r,rprime⟩
  have good : ¬ ℓ.val ∣ T.L := fun d => hr.not_ge (Nat.le_of_dvd T.pos d)
  refine ⟨ℓ,good,eq,hf.level,⟨⟨(hf.cusp.controlled.heckeU _).add
    ((hf.cusp.controlled.heckeV _).smul _),?_⟩, (hf.cusp.vanishing.heckeU _).add
    ((hf.cusp.vanishing.heckeV _).smul _)⟩, ?_⟩
  · let γ : SL(2,ℤ) := ⟨!![p.val.gcdA H, -p.val.gcdB H; H,p.val], by
      have e := Nat.gcd_eq_gcd_ab p H
      rw [cp, Nat.cast_one] at e
      simp
      linear_combination -e⟩
    have hg : γ ∈ Gamma0 H := by simp [γ]
    have hd : (γ 1 1 : ZMod H) = p.val := by simp [γ]
    have ur : IsUnit ((ℓ.val : ℤ) : ZMod (T.L ^ 2)) := by
      rw [Int.cast_natCast]
      exact (ZMod.isUnit_iff_coprime ..).mpr (good_coprime good)
    have i := invariant_corrected hf.cusp.invariant hg hd
    rw [hf.diamond hg ur (by rw [hd,Int.cast_natCast]; exact eq.symm),
      map_smul, Int.cast_natCast] at i
    exact i
  · intro q g
    rw [op_apply p, map_add, map_smul, u_eigen hf bad q g, v_eigen hf bad q g,
      smul_add, smul_comm (T.ε _)]

end

open Delta

private lemma u_delta (dp : p.val ∣ h) {γ δ : SL(2,ℤ)} (hg : γ ∈ Gamma1 h)
    {b : ZMod p} {j : Idx p} (e : right (rep (some b)) γ = δ • rep j) :
    (∃ x, j = some x) ∧ δ ∈ Gamma0 (p*h) ∧ (δ 1 1 : ZMod h) = 1 := by
  obtain ⟨ga,gd,gc⟩ := (Gamma1_mem _ _).mp hg
  cases j with
  | none =>
    have c := congrArg (ZMod.castHom dp (ZMod p)) gc
    have a := congrArg (ZMod.castHom dp (ZMod p)) ga
    rw [map_intCast,map_zero] at c
    rw [map_intCast,map_one] at a
    have k := congrArg (fun A => (A.1 0 0 : ZMod p)) e
    simp [val_right, val_smul, rep, Matrix.mul_apply, Fin.sum_univ_two, c,a] at k
  | some x =>
    have c := congrArg (fun A => A.1 1 0) e
    have d := congrArg (fun A => A.1 1 1) e
    simp [val_right,val_smul,rep,Matrix.mul_apply,Fin.sum_univ_two] at c d
    refine ⟨⟨x,rfl⟩,?_,?_⟩
    · rw [Gamma0_mem,ZMod.intCast_zmod_eq_zero_iff_dvd,← c,Nat.cast_mul]
      exact mul_dvd_mul_left _ ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp gc)
    · rw [← c] at d
      have eq : δ 1 1 = γ 1 1 - γ 1 0 * x.cast := by
        apply mul_left_cancel₀ (show (p.val : ℤ) ≠ 0 by exact_mod_cast p.prop.ne_zero)
        linear_combination -d
      simp [eq,gc,gd]

private lemma u_inv (dp : p.val ∣ h)
    (hf : ∀ δ ∈ Gamma0 (p*h), (δ 1 1 : ZMod h) = 1 → f ∣[𝟚] δ = f) :
    Invariant (Gamma1 h) 2 (U p f) := by
  intro γ hg
  obtain ⟨π,hπ⟩ := perm (ℓ := p) γ
  have k (b) : ∃ x, π (some b) = some x := by
    obtain ⟨δ,hδ⟩ := hπ (some b)
    exact (u_delta dp hg hδ).1
  choose t ht using k
  have hi : Function.Injective t := by
    intro b b' e
    exact Option.some.inj (π.injective (by rw [ht,ht,e]))
  rw [U_apply,SlashAction.sum_slash]
  refine Fintype.sum_equiv (Equiv.ofBijective t (Finite.injective_iff_bijective.mp hi))
    _ _ fun b => ?_
  obtain ⟨δ,hδ⟩ := hπ (some b)
  rw [ht] at hδ
  obtain ⟨_,d,e⟩ := u_delta dp hg hδ
  rw [Equiv.ofBijective_apply, ← rat_some, slash_rel _ _ hδ,hf δ d e,rat_some]

lemma bad_of_level (le : H ∣ T.L ^ 2) (dp : p.val ∣ H) : p.val ∣ T.L :=
  p.prop.dvd_of_dvd_pow (dp.trans le)

lemma Fits.inside (hf : T.Fits H f) (dp : p.val ∣ H) : T.Fits H (U p f) :=
  hf.of_u (bad_of_level hf.level dp) hf.level
    (u_inv dp fun δ d =>
      hf.cusp.invariant.gamma1_mem δ (gamma0_mono (dvd_mul_left ..) d))

/-- Level has the full exponent at p. -/
def Full (T : Targets) (p : Nat.Primes) (H : ℕ) : Prop :=
  ∃ d, T.L ^ 2 = H*d ∧ p.val.Coprime d

lemma Full.level (full : T.Full p H) : H ∣ T.L ^ 2 :=
  let ⟨_,e,_⟩ := full
  ⟨_,e⟩

lemma Full.two (full : T.Full p H) (bad : p.val ∣ T.L) : p.val ^ 2 ∣ H := by
  obtain ⟨d,e,c⟩ := full
  exact (c.pow_left _).dvd_of_dvd_mul_right (e ▸ pow_dvd_pow_of_dvd bad _)

/-- Lift d ≡ 1 mod h preserving its value mod ph and
becoming trivial mod L; possible by fullness. -/
private lemma Full.lift (full : T.Full p (p*h))
    {d : ℤ} (hd : (d : ZMod h) = 1) :
    ∃ r : ℤ, (d : ZMod (p*h)) = r ∧ IsUnit (r : ZMod (T.L^2)) ∧ (r : ZMod T.M) = 1 := by
  have bad := bad_of_level full.level (dvd_mul_right ..)
  obtain ⟨n,e,c⟩ := full
  obtain ⟨x,hx⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub 1 d h).mp (by simp [hd])
  obtain ⟨k,hk⟩ : T.L ∣ h*n := Nat.dvd_of_mul_dvd_mul_left p.prop.pos
    (by rw [← mul_assoc, ← e, sq]; exact mul_dvd_mul_right bad _)
  let a := p.val.gcdA n
  let b := p.val.gcdB n
  have cg : (1 : ℤ) = p.val*a + n*b := by
    simpa [a,b,c] using Nat.gcd_eq_gcd_ab p n
  let t : ℤ := k*b*x
  refine ⟨1 + T.L*t,?_,?_,?_⟩
  · rw [ZMod.intCast_eq_intCast_iff_dvd_sub,Nat.cast_mul]
    refine ⟨-(x*a),?_⟩
    have hk' : (h : ℤ)*n = T.L*k := by exact_mod_cast hk
    unfold t
    linear_combination -hx - b*x*hk' - h*x*cg
  · push_cast
    apply IsUnit.of_mul_eq_one (1 - T.L*(t : ZMod (T.L^2)))
    have z : (T.L : ZMod (T.L^2))^2 = 0 := by rw [← Nat.cast_pow,ZMod.natCast_self]
    linear_combination - (t: ZMod (T.L^2))^2*z
  · have z : (T.L : ZMod T.M) = 0 := (ZMod.natCast_eq_zero_iff ..).mpr T.small
    simp [z]

lemma Fits.lower (hf : T.Fits (p*h) f) (full : T.Full p (p*h)) :
    T.Fits h (U p f) := by
  have bad := bad_of_level full.level (dvd_mul_right ..)
  have dp : p.val ∣ h := Nat.dvd_of_mul_dvd_mul_left p.prop.pos (by simpa [sq] using full.two bad)
  apply hf.of_u bad ((dvd_mul_left ..).trans hf.level)
  refine u_inv dp fun δ d e => ?_
  obtain ⟨r,eq,ur,m⟩ := full.lift e
  rw [hf.diamond d ur eq, m, map_one, one_smul]

/-! ## V and its converse -/

open BSD.Modular.Auto

lemma injective_v (p : Nat.Primes) : Function.Injective (V p) := by
  intro f g e
  apply sub_eq_zero.mp
  apply (SlashAction.slash_eq_zero_iff 𝟚 (vMat p) _).mp
  rw [← V_apply,map_sub,e,sub_self]

private lemma v_slash {γ δ : SL(2,ℤ)}
    (ha : γ 0 0 = δ 0 0) (hb : δ 0 1 = p.val*γ 0 1)
    (hc : γ 1 0 = p.val*δ 1 0) (hd : γ 1 1 = δ 1 1) :
    (V p f) ∣[𝟚] γ = V p (f ∣[𝟚] δ) := by
  have e : vMat p * GQ.int γ = GQ.int δ * vMat p := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [GQ.mul_apply,ha,hb,hc,hd,mul_comm]
  rw [V_apply,V_apply,← GQ.slash_int,← SlashAction.slash_mul,e,
    SlashAction.slash_mul,GQ.slash_int]

lemma Fits.raise (hf : T.Fits h f) (level : p.val*h ∣ T.L^2) :
    T.Fits (p*h) (V p f) := by
  apply hf.of_v (bad_of_level level (dvd_mul_right ..)) level
  intro γ hg
  obtain ⟨-,d,c⟩ := (Gamma1_mem _ _).mp hg
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp c
  rw [Nat.cast_mul,mul_assoc] at hk
  let δ : SL(2,ℤ) := ⟨!![γ 0 0, p.val*γ 0 1; h*k,γ 1 1], by
    have e := γ.property
    rw [Matrix.det_fin_two,hk] at e
    simp
    linear_combination e⟩
  rw [v_slash (γ:=γ) (δ:=δ) rfl rfl hk rfl, hf.cusp.invariant.gamma1_mem δ]
  · simp [δ]
  · simpa [δ] using congrArg (ZMod.castHom (dvd_mul_left h p) (ZMod h)) d

private lemma corner (hi : Invariant (Gamma1 (p*h)) 2 (V p f))
    {δ : SL(2,ℤ)} (b : (δ 0 1 : ZMod p) = 0) (c : (δ 1 0 : ZMod h) = 0)
    (d : (δ 1 1 : ZMod (p*h)) = 1) : f ∣[𝟚] δ = f := by
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp b
  let γ : SL(2,ℤ) := ⟨!![δ 0 0,k; p.val*δ 1 0,δ 1 1], by
    have e := δ.property
    rw [Matrix.det_fin_two,hk] at e
    simp
    linear_combination e⟩
  apply injective_v p
  rw [← v_slash (γ:=γ) (δ:=δ) rfl hk rfl rfl, hi.gamma1_mem γ _ d]
  rw [Gamma0_mem,ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_mul]
  exact mul_dvd_mul_left _ ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp c)

open ModularGroup (coe_T_zpow)

lemma v_converse (hi : Invariant (Gamma1 (p*h)) 2 (V p f)) (per : Period 1 f) :
    Invariant (Gamma1 h) 2 f := by
  have translate (n : ℤ) : f ∣[𝟚] (ModularGroup.T ^ n) = f :=
    (slash_T_eq_iff ..).mpr (by simpa using per.int_mul n)
  have step (δ : SL(2,ℤ)) (c : (δ 1 0 : ZMod h) = 0)
      (d : (δ 1 1 : ZMod (p*h)) = 1) : f ∣[𝟚] δ = f := by
    have d' : (δ 1 1 : ZMod p) = 1 := by
      simpa using congrArg (ZMod.castHom (dvd_mul_right ..) (ZMod p)) d
    suffices k : f ∣[𝟚] (ModularGroup.T ^ (-δ 0 1) * δ) = f by
      rwa [SlashAction.slash_mul,translate] at k
    apply corner hi <;> simp [coe_T_zpow, Matrix.mul_apply, Fin.sum_univ_two,d,d',c]
  have nextStep (δ : SL(2,ℤ)) (c : (δ 1 0 : ZMod h) = 0) (d : (δ 1 1 : ZMod h) = 1)
      (b : (δ 0 1 : ZMod p) ≠ 0) : f ∣[𝟚] δ = f := by
    obtain ⟨x,hx⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub 1 (δ 1 1) h).mp (by simp [d])
    obtain ⟨t,ht⟩ := ZMod.intCast_surjective (-(x : ZMod p)/(δ 0 1 : ZMod p))
    let low : SL(2,ℤ) := ⟨!![1,0;h*t,1], by simp⟩
    have lf : f ∣[𝟚] low = f := step low (by simp [low]) (by simp [low])
    suffices k : f ∣[𝟚] (low*δ) = f by rwa [SlashAction.slash_mul,lf] at k
    apply step
    · simp [low, Matrix.mul_apply, Fin.sum_univ_two,c]
    have z : ((t*δ 0 1 + x : ℤ) : ZMod p) = 0 := by
      push_cast
      rw [ht,div_mul_cancel₀ _ b,neg_add_cancel]
    conv => rhs; rw [← Int.cast_one]
    rw [eq_comm,ZMod.intCast_eq_intCast_iff_dvd_sub,Nat.cast_mul]
    have eq : (low*δ) 1 1 - 1 = (t*δ 0 1 + x)*h := by
      simp [low, Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination hx
    rw [eq]
    exact mul_dvd_mul_right ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp z) _
  intro δ hδ
  obtain ⟨-,d,c⟩ := (Gamma1_mem _ _).mp hδ
  by_cases b : (δ 0 1 : ZMod p) = 0
  · suffices k : f ∣[𝟚] (ModularGroup.T ^ (1:ℤ) * δ) = f by
      rwa [SlashAction.slash_mul, translate] at k
    have ne : (δ 1 1 : ZMod p) ≠ 0 := by
      intro dd
      have e := congrArg (fun x : ℤ => (x : ZMod p)) δ.property
      rw [Matrix.det_fin_two] at e
      simp [b,dd] at e
    apply nextStep <;>
      rw [Matrix.SpecialLinearGroup.coe_mul,coe_T_zpow] <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two,c,d,b,ne]
  · exact nextStep δ c d b

end Targets
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Crown
