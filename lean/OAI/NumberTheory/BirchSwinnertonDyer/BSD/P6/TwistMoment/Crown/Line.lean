module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Crown.Actions

/-!
The support argument and level-lowering induction to find a
primitive cusp form.
A form whose Fourier coefficients are supported on multiples of p
is a V-shift from lower level if p divides the level. Otherwise it
vanishes. Induction on the primes of the level gives `Carries.point`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Crown

open BSD.Modular BSD.Modular.Hecke
open UpperHalfPlane CongruenceSubgroup
open scoped ModularForm MatrixGroups ComplexConjugate
local notation "𝟚" => (2 : ℤ)

namespace Targets

variable {f g : ℍ → ℂ} {T : Targets} {H h : ℕ} {p : Nat.Primes}

/-- Coefficients supported at multiples of p. -/
def Supported (p : Nat.Primes) (f : ℍ → ℂ) : Prop :=
  ∀ n, ¬ p.val ∣ n → qcoef 1 f n = 0

lemma Fits.const (hf : T.Fits H f) : qcoef 1 f 0 = 0 :=
  (hf.q.vanishes_iff zero_lt_one).mp hf.cusp.vanishing.vanishes

private lemma Fits.eq_zero (hf : T.Fits H f) (hz : ∀ n, qcoef 1 f n = 0) : f = 0 := by
  have q := hf.q
  rw [show qcoef 1 f = 0 from funext hz] at q
  exact q.ext QSeries.zero

lemma Fits.project (hf : T.Fits H f) (p : Nat.Primes) :
    QSeries 1 ((p.val : ℂ)⁻¹ • V p (U p f))
      (fun n => if p.val ∣ n then qcoef 1 f n else 0) := by
  convert ((hf.q.heckeU p).heckeV p).smul (p.val:ℂ)⁻¹ using 1
  funext n
  have ne : (p.val : ℂ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  by_cases d : p.val ∣ n
  · simp [d,Nat.mul_div_cancel' d,ne]
  · simp [d]

lemma Fits.vu (hf : T.Fits H f) (hs : Supported p f) :
    V p (U p f) = (p.val : ℂ) • f := by
  have ne : (p.val : ℂ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  rw [← inv_smul_eq_iff₀ ne]
  apply (hf.project p).ext
  convert hf.q using 1
  funext n
  split
  · rfl
  · exact (hs n ‹_›).symm

lemma Fits.decrease (hf : T.Fits H f) (hs : Supported p f)
    (bad : p.val ∣ T.L) (lo : h ∣ H) (hi : H ∣ p*h) :
    T.Fits h (U p f) := by
  apply hf.of_u bad (lo.trans hf.level)
  refine v_converse (p:=p) ?_ ((hf.q.heckeU p).period one_ne_zero)
  rw [hf.vu hs]
  refine (invariant_gamma1_iff.mpr ⟨?_,hf.cusp.invariant.period_one'⟩).smul _
  exact hf.cusp.invariant.mono ((gamma_mono hi).trans (gamma_le_gamma1 _))

private lemma Fits.stays (hf : T.Fits H f) (hs : Supported p f)
    (bad : p.val ∣ T.L) (out : ¬ p.val ∣ H) :
    T.Fits H (V p f) ∧ Supported p (V p f) := by
  constructor
  · obtain ⟨ℓ,good,_,fit⟩ := hf.outside bad out
    have ne := ((good_unit good).map T.ε).ne_zero
    simpa [op_apply, ne] using
      (fit.sub (hf.decrease hs bad dvd_rfl (dvd_mul_left ..))).smul (T.ε ℓ.val)⁻¹
  · intro n nd
    simp only [(hf.q.heckeV p).qcoef_eq zero_lt_one, _root_.ite_eq_right nd,mul_zero]

open ModularGroup (S)

/-- Support outside the level forces zero. -/
lemma Fits.escape (hf : T.Fits H f) (hs : Supported p f)
    (bad : p.val ∣ T.L) (out : ¬ p.val ∣ H) : f = 0 := by
  have : NeZero H := ⟨hf.pos.ne'⟩
  have pos : (0 : ℝ) < H := by exact_mod_cast hf.pos
  have q {g} (hg : T.Fits H g) :=
    ((hg.cusp.form.mono (gamma_le_gamma1 H)).slash_gamma S).qseries
  apply (SlashAction.slash_eq_zero_iff 𝟚 S f).mp
  apply (q hf).ext
  convert QSeries.zero using 1
  funext n
  change _ = 0
  induction n using Nat.strong_induction_on generalizing f with
  | _ n ih =>
    rcases n.eq_zero_or_pos with rfl|hn
    · exact ((q hf).vanishes_iff pos).mp (hf.cusp.vanishing S)
    obtain ⟨hv,hvs⟩ := hf.stays hs bad out
    have shift := ((q hv).stretch p.prop.pos (vMat_smul p)).smul p.val
    rw [← V_S_V p f, V_apply, funext (slash_vMat _ p)]
    refine (congrFun (shift.qcoef_eq pos) n).trans ?_
    simp [ih _ (Nat.div_lt_self hn p.prop.one_lt) hv hvs]

/-! ## Induction -/

def Carries (T : Targets) (H : ℕ) : Prop :=
  ∃ f, T.Fits H f ∧ f ≠ 0

private def Deep (T : Targets) (S : Finset ℕ) (H : ℕ) : Prop :=
  ∀ p : Nat.Primes, p.val ∉ S → T.Full p H

private lemma Deep.shrink {S : Finset ℕ} (d : T.Deep S (p*H)) (mem : p.val ∈ S) :
    T.Deep S H := by
  intro ℓ n
  have cp := (Nat.coprime_primes ℓ.prop p.prop).mpr (fun e => n (e.symm ▸ mem))
  obtain ⟨k,eq,c⟩ := d ℓ n
  exact ⟨p*k,by rw [eq,mul_comm p.val H,mul_assoc],cp.mul_right c⟩

private def Detects (T : Targets) (S : Finset ℕ) (H : ℕ) : Prop :=
  ∀ f, T.Fits H f → (∀ n, (∀ p ∈ S, ¬ p ∣ n) → qcoef 1 f n = 0) → f = 0

private lemma Detects.support {S : Finset ℕ} (d : T.Detects S H)
    (hf : T.Fits H f) (bad : p.val ∣ T.L) (full : T.Full p H)
    (van : ∀ n, (∀ ℓ ∈ insert p.val S, ¬ ℓ ∣ n) → qcoef 1 f n = 0) :
    Supported p f := by
  have dp : p.val ∣ H := (dvd_pow_self _ (by decide)).trans (full.two bad)
  obtain ⟨h,rfl⟩ := dp
  let proj := (p.val : ℂ)⁻¹ • V p (U p f)
  have hp : T.Fits (p*h) proj := ((hf.lower full).raise hf.level).smul _
  have eq : f - proj = 0 := by
    apply d _ (hf.sub hp)
    intro n hn
    dsimp [proj]
    rw [(hf.q.sub (hf.project p)).qcoef_eq zero_lt_one]
    simp only [Pi.sub_apply]
    split
    · simp
    · rename_i nd
      rw [van n (by simpa using And.intro nd hn), sub_self]
  intro n nd
  have q := hf.project p
  change QSeries 1 proj _ at q
  conv at q => arg 2; rw [← sub_eq_zero.mp eq]
  exact (congrFun (q.qcoef_eq zero_lt_one) n).trans (_root_.ite_eq_right nd)

private def Stage (T : Targets) (S : Finset ℕ) : Prop :=
  ∃ H, T.Deep S H ∧ T.Carries H ∧ T.Detects S H

private lemma Stage.step {S : Finset ℕ} (s : T.Stage S)
    (bad : p.val ∣ T.L) (new : p.val ∉ S) : T.Stage (insert p.val S) := by
  classical
  obtain ⟨H,deep,c,det⟩ := s
  let ok K := K ∣ H ∧ T.Deep (insert p.val S) K ∧ T.Carries K
  have e : ∃ K, ok K :=
    ⟨H,dvd_rfl,fun ℓ n => deep ℓ (fun m => n (Finset.mem_insert_of_mem m)),c⟩
  obtain ⟨K,⟨le,d,cK⟩,min⟩ : ∃ K, ok K ∧ ∀ n, ok n → K ≤ n :=
    ⟨_,Nat.find_spec e,fun _ => Nat.find_min' e⟩
  refine ⟨K,d,cK,fun f hf van => ?_⟩
  have full := deep p new
  have hs := det.support (hf.mono le full.level) bad full van
  by_cases dp : p.val ∣ K
  · obtain ⟨k,rfl⟩ := dp
    have fit := hf.decrease hs bad (dvd_mul_left ..) dvd_rfl
    have u : U p f = 0 := by
      by_contra n
      have lk := min k ⟨(dvd_mul_left ..).trans le, d.shrink (by simp), _,fit,n⟩
      exact (lt_mul_of_one_lt_left fit.pos p.prop.one_lt).not_ge lk
    have vu := hf.vu hs
    rw [u,map_zero] at vu
    exact (smul_eq_zero.mp vu.symm).resolve_left (by exact_mod_cast p.prop.ne_zero)
  · exact hf.escape hs bad dp

private lemma stage (c : T.Carries (T.L^2)) {S} (s : S ⊆ T.L.primeFactors) :
    T.Stage S := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨_,fun p _ => ⟨1,(mul_one _).symm,Nat.coprime_one_right _⟩, c,
      fun _ hf van => hf.eq_zero fun n => van n (by simp)⟩
  | @insert p S new ih =>
    obtain ⟨m,s'⟩ := Finset.insert_subset_iff.mp s
    obtain ⟨prime,bad,_⟩ := Nat.mem_primeFactors.mp m
    exact (ih s').step (p:=⟨p,prime⟩) bad new

private lemma Detects.done (d : T.Detects T.L.primeFactors H) (hf : T.Fits H f)
    (a : qcoef 1 f 1 = 0) : f = 0 := by
  apply d f hf
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro out
  rcases n.eq_zero_or_pos with rfl|pos
  · exact hf.const
  by_cases one : n = 1
  · exact one ▸ a
  obtain ⟨r,pr,k,rfl⟩ := Nat.exists_prime_and_dvd one
  let ℓ : Nat.Primes := ⟨r,pr⟩
  have good : ¬ r ∣ T.L := fun bad =>
    out r (Nat.mem_primeFactors.mpr ⟨pr,bad,T.pos.ne'⟩) (dvd_mul_right ..)
  have eq := (op_eq hf.q).mp (hf.eigen ℓ good) k
  have out' : ∀ p ∈ T.L.primeFactors, ¬ p ∣ k :=
    fun p mem pd => out p mem (dvd_mul_of_dvd_right pd _)
  have lt := lt_mul_of_one_lt_left (Nat.pos_of_mul_pos_left pos) pr.one_lt
  rw [ih k lt out', mul_zero] at eq
  split at eq
  · rename_i div
    rw [ih _ (lt_of_le_of_lt (Nat.div_le_self ..) lt)
      (fun p mem pd => out' p mem (pd.trans (Nat.div_dvd_of_dvd div))),
      mul_zero, mul_zero, add_zero] at eq
    exact eq
  · rw [mul_zero,mul_zero,add_zero] at eq
    exact eq

/-- Normalized eigenform at a level admitting no match at proper divisors. -/
structure Point (T : Targets) where
  H : ℕ
  f : ℍ → ℂ
  fits : T.Fits H f
  one : qcoef 1 f 1 = 1
  detects (g : ℍ → ℂ) (hg : T.Fits H g) (hz : qcoef 1 g 1 = 0) : g = 0

lemma Carries.point (c : T.Carries (T.L^2)) : Nonempty T.Point := by
  obtain ⟨H,_,⟨f,hf,n⟩,d⟩ := stage c Finset.Subset.rfl
  have ne : qcoef 1 f 1 ≠ 0 := fun z => n (d.done hf z)
  refine ⟨⟨H,_,hf.smul (qcoef 1 f 1)⁻¹,?_,fun _ => d.done⟩⟩
  rw [(hf.q.smul _).qcoef_eq zero_lt_one]
  simp [ne]

namespace Point

variable (x : T.Point)

lemma minimal (c : T.Carries h) (le : h ∣ x.H) : h = x.H := by
  obtain ⟨f,hf,n⟩ := c
  obtain ⟨k,eq⟩ := le
  by_cases o : k = 1
  · rw [eq,o,mul_one]
  obtain ⟨r,prime,d⟩ := Nat.exists_prime_and_dvd o
  let p : Nat.Primes := ⟨r,prime⟩
  have le : p.val*h ∣ x.H := by rw [eq,mul_comm]; exact mul_dvd_mul_left _ d
  have fit := (hf.raise (le.trans x.fits.level)).mono le x.fits.level
  refine (n (injective_v p ((x.detects _ fit ?_).trans (map_zero _).symm))).elim
  have : NeZero p.val := ⟨p.prop.ne_zero⟩
  simp [(hf.q.heckeV p).qcoef_eq zero_lt_one,p.prop.ne_one]

lemma u_zero (bad : p.val ∣ T.L) (full : T.Full p x.H) : U p x.f = 0 := by
  obtain ⟨h,e⟩ : p.val ∣ x.H :=
    (dvd_pow_self _ (by decide)).trans (full.two bad)
  have fit := x.fits
  rw [e] at fit full
  have low := fit.lower full
  by_contra n
  have eq := x.minimal ⟨_,low,n⟩ (by rw [e]; exact dvd_mul_left ..)
  exact (lt_mul_of_one_lt_left low.pos p.prop.one_lt).ne (eq.trans e)

lemma ne : x.f ≠ 0 := by
  intro eq
  have one := x.one
  rw [eq,QSeries.zero.qcoef_eq zero_lt_one] at one
  exact zero_ne_one one

lemma span {a : ℂ} (fit : T.Fits x.H g) (e : qcoef 1 g 1 = a) : g = a • x.f := by
  apply sub_eq_zero.mp
  apply x.detects _ (fit.sub (x.fits.smul a))
  rw [(fit.q.sub (x.fits.q.smul a)).qcoef_eq zero_lt_one]
  simp [e,x.one]

def coeff (n : ℕ) : ℂ := qcoef 1 x.f n

lemma trace_op (p : Nat.Primes) (d : ℂ) : qcoef 1 (Op p d x.f) 1 = x.coeff p := by
  simp [(op_q x.fits.q).qcoef_eq zero_lt_one,p.prop.ne_one,coeff]

lemma trace_good (good : ¬ p.val ∣ T.L) : x.coeff p = T.τ p := by
  rw [← x.trace_op p (T.ε p.val), x.fits.eigen p good,
    (x.fits.q.smul _).qcoef_eq zero_lt_one]
  simp [x.one]

lemma trace_full (bad : p.val ∣ T.L) (full : T.Full p x.H) : x.coeff p = 0 := by
  rw [← x.trace_op p 0, op_apply, zero_smul, add_zero, x.u_zero bad full,
    QSeries.zero.qcoef_eq zero_lt_one]
  rfl

structure Action (p : Nat.Primes) (d : ℂ) : Prop where
  rule : Rule p d (x.coeff p) x.coeff
  good (h : ¬ p.val ∣ T.L) : d = T.ε p.val
  inside (h : p.val ∣ x.H) : d = 0
  outside (h : ¬ p.val ∣ x.H) :
    ∃ ℓ : Nat.Primes, ¬ ℓ.val ∣ T.L ∧ (ℓ.val : ZMod x.H) = p.val ∧ d = T.ε ℓ.val

lemma exists_action (p : Nat.Primes) : ∃ d, x.Action p d := by
  have rule {d} (fit : T.Fits x.H (Op p d x.f)) : Rule p d (x.coeff p) x.coeff :=
    (op_eq x.fits.q).mp (x.span fit (x.trace_op _ _))
  by_cases good : ¬ p.val ∣ T.L
  · refine ⟨_,rule ?_,fun _ => rfl,fun h => (good (bad_of_level x.fits.level h)).elim,
      fun _ => ⟨p,good,rfl,rfl⟩⟩
    rw [x.fits.eigen p good]
    exact x.fits.smul _
  by_cases inside : p.val ∣ x.H
  · refine ⟨0,rule ?_,fun h => (good h).elim,fun _ => rfl,fun h => (h inside).elim⟩
    rw [op_apply,zero_smul,add_zero]
    exact x.fits.inside inside
  · obtain ⟨ℓ,g,e,fit⟩ := x.fits.outside (not_not.mp good) inside
    exact ⟨_,rule fit,fun h => (good h).elim,fun h => (inside h).elim,
      fun _ => ⟨ℓ,g,e,rfl⟩⟩

def det (p : Nat.Primes) : ℂ := (x.exists_action p).choose
lemma action (p : Nat.Primes) : x.Action p (x.det p) :=
  (x.exists_action p).choose_spec

end Point
end Targets

/-! ## Consequences of the coefficient rule -/

lemma Rule.agree {a b : ℕ → ℂ} {m : ℕ}
    (step : ∀ p : Nat.Primes, p.val.Coprime m →
      ∃ d c, Rule p d c a ∧ Rule p d c b)
    (base : a 1 = b 1) (n : ℕ) (pos : 0 < n) (cp : n.Coprime m) : a n = b n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  by_cases o : n = 1
  · exact o ▸ base
  obtain ⟨p,prime,k,rfl⟩ := Nat.exists_prime_and_dvd o
  obtain ⟨c1,c2⟩ := Nat.coprime_mul_iff_left.mp cp
  obtain ⟨d,c,ha,hb⟩ := step ⟨p,prime⟩ c1
  rw [eq_sub_of_add_eq (ha k), eq_sub_of_add_eq (hb k)]
  have kp := Nat.pos_of_mul_pos_left pos
  have lt := lt_mul_of_one_lt_left kp prime.one_lt
  rw [ih k lt kp c2]
  split
  · rename_i div
    rw [ih _ (lt_of_le_of_lt (Nat.div_le_self ..) lt) (Nat.div_pos (Nat.le_of_dvd kp div)
      prime.pos) (c2.of_dvd_left (Nat.div_dvd_of_dvd div))]
  · rfl

lemma Targets.Point.mult {T : Targets} (x : T.Point) (m n : ℕ)
    (pos : 0 < n) (cp : n.Coprime m) :
    x.coeff (m*n) = x.coeff m * x.coeff n := by
  have o : x.coeff 1 = 1 := x.one
  refine Rule.agree (a:=fun k => x.coeff (m*k)) (b:=fun k => x.coeff m*x.coeff k)
    ?_ (by simp [o]) n pos cp
  intro p good
  have rule := (x.action p).rule
  refine ⟨x.det p,x.coeff p,fun k => ?_,fun k => ?_⟩
  · have dvd : p.val ∣ m*k ↔ p.val ∣ k :=
      ⟨good.dvd_of_dvd_mul_left, fun d => dvd_mul_of_dvd_right d _⟩
    dsimp only
    rw [mul_left_comm m p.val, ← rule (m*k)]
    simp only [dvd]
    split
    · rw [Nat.mul_div_assoc m (show p.val ∣ k by assumption)]
    · rfl
  · have h := rule k
    split_ifs at * <;> linear_combination x.coeff m * h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Crown
