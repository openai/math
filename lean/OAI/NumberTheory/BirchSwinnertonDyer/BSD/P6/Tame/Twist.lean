module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Bay.Hail
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Purl
import Mathlib.FieldTheory.KummerExtension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalLog

/-!
# Field extensions and choice of sample divisor

* Towers of prime-power degree over a field with a primitive root
  for that prime, obtained by adjoining prime power radicals.
* Uniform descent cost for powers from cyclotomic extensions.
* Samples approaching the Gauss point from inside the disk.
-/

set_option maxHeartbeats 30000

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame
open Common IntermediateField
open scoped LocalNorm Bay
variable {q : Nat.Primes}

namespace Bay
variable {K L M : Bay q} {y : Ω q} {l : Nat.Primes}
open Polynomial

lemma deg_refl (K : Bay q) [K.Small] : deg (le_refl K) = 1 :=
  Nat.eq_of_mul_eq_mul_left Module.finrank_pos ((mul_deg _).trans (mul_one _).symm)

lemma deg_trans [K.Small] (h : K ≤ L) (g : L ≤ M) :
    deg (h.trans g) = deg h * deg g := by
  apply Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R := ℚ_[q]) (M := K))
  rw [mul_deg, ← mul_assoc, mul_deg, mul_deg]

private lemma tower (F K L : Type) [Field F] [Field K] [Field L] [Algebra F K]
    [Algebra F L] [Algebra K L] [IsScalarTower F K L] :
    Module.finrank F K * Module.finrank K L = Module.finrank F L :=
  Module.finrank_mul_finrank F K L

private lemma shrink [K.Small] (L : IntermediateField K (Ω q)) [FiniteDimensional K L] :
    ∃ h : K ≤ L.restrictScalars ℚ_[q],
      Small (L.restrictScalars ℚ_[q]) ∧ deg h = Module.finrank K L := by
  have h : K ≤ L.restrictScalars ℚ_[q] := fun z hz => L.algebraMap_mem ⟨z,hz⟩
  exact ⟨h,FiniteDimensional.trans ℚ_[q] K L,
    Nat.eq_of_mul_eq_mul_left Module.finrank_pos ((mul_deg h).trans (tower ℚ_[q] K L).symm)⟩

private lemma finrank_radical (K E : Type) [Field K] [Field E] [Algebra K E] (y : E)
    (i : IsIntegral K y) (a : K) (h : y ^ l.val = algebraMap _ _ a) (r : ¬ ∃ x, x ^ l.val = a) :
    Module.finrank K K⟮y⟯ = l.val := by
  have ir : Irreducible (X ^ l.val - C a) :=
    X_pow_sub_C_irreducible_of_prime l.prop (fun b e => r ⟨b,e⟩)
  rw [adjoin.finrank i, ← minpoly.eq_of_irreducible_of_monic ir
    (by rw [map_sub,map_pow,aeval_X,aeval_C,h,sub_self]) (monic_X_pow_sub_C a l.prop.ne_zero),
    natDegree_X_pow_sub_C]

private lemma single_radical [K.Small] (w : K.μ l.val)
    (hy : K.Has (y ^ l.val)) (p : ℕ) (hp : Nat.Coprime p l.val) :
    ∃ M : Bay q, ∃ h : K ≤ M, M.Small ∧ Nat.Coprime p (deg h) ∧ M.Has y := by
  let a : K := ⟨_,hy.mem⟩
  have nz : y ≠ 0 := fun h => hy.nz (by rw [h,zero_pow l.prop.ne_zero])
  by_cases r : ∃ x : K, x ^ l.val = a
  · obtain ⟨x,h⟩ := r
    refine ⟨K,le_rfl,inferInstance,by simp [deg_refl],?_,nz⟩
    have e : x.val ^ l.val = y ^ l.val := congrArg Subtype.val h
    have nx : x.val ≠ 0 := fun h => hy.nz (by rw [← e,h,zero_pow l.prop.ne_zero])
    obtain ⟨i,-,eq⟩ := (zeta_primitive q l.val).eq_pow_of_pow_eq_one
      (show (y / x.val) ^ l.val = 1 by rw [div_pow,e,div_self hy.nz])
    rw [← (eq_div_iff nx).mp eq]
    exact K.mul_mem (pow_mem (S := K) w _) x.prop
  let L := K⟮y⟯
  have i := (Algebra.IsIntegral.isIntegral y (R := K))
  have : FiniteDimensional K L := adjoin.finiteDimensional i
  obtain ⟨h,sm,sz⟩ := shrink L
  refine ⟨_,h,sm,?_,mem_adjoin_simple_self K y,nz⟩
  rw [sz,finrank_radical _ _ _ i a rfl r]
  exact hp

lemma lift_radical [K.Small] (w : K.μ l.val) (m : ℕ)
    (hy : K.Has (y ^ (l.val ^ m))) (p : ℕ) (hp : Nat.Coprime p l.val) :
    ∃ M : Bay q, ∃ h : K ≤ M, M.Small ∧ Nat.Coprime p (deg h) ∧ M.Has y := by
  induction m generalizing y with
  | zero => exact ⟨K,le_rfl,inferInstance,by simp [deg_refl],by simpa using hy⟩
  | succ m ih =>
    rw [pow_succ',pow_mul] at hy
    obtain ⟨L,hL,sL,cL,h⟩ := ih hy
    obtain ⟨M,hM,sM,cM,k⟩ := single_radical (w.mono hL) h p hp
    exact ⟨_,hL.trans hM,sM,by rw [deg_trans hL hM]; exact cL.mul_right cM,k⟩

/-! Uniform cyclotomic descent. -/

variable {N : ℕ} [NeZero N] {x : Ω q}

/-- The cyclotomic stage for N-th powers. -/
@[expose] def stage (K : Bay q) (N : ℕ) : Bay q :=
  K ⊔ ℚ_[q]⟮zeta q N⟯

omit [NeZero N] in
instance stage_small [K.Small] : (K.stage N).Small := by
  have : Small ℚ_[q]⟮zeta q N⟯ :=
    adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  unfold Small stage
  infer_instance

omit [NeZero N] in
lemma stage_μ : (K.stage N).μ N :=
  (show ℚ_[q]⟮zeta q N⟯ ≤ K.stage N from le_sup_right) (mem_adjoin_simple_self _ _)

private lemma angle (K : Bay q) (g : GalAbs K) :
    ∃ n : ℕ, K.act g (zeta q N) = zeta q N ^ n := by
  have z := zeta_primitive q N
  obtain ⟨n,-,e⟩ := z.eq_pow_of_pow_eq_one
    (show K.act g (zeta q N) ^ N = 1 by rw [← map_pow,z.pow_eq_one,map_one])
  exact ⟨n,e.symm⟩

private lemma swap (hy : y ∈ K.stage N) (g h : GalAbs K) :
    K.act h (K.act g y) = K.act g (K.act h y) := by
  rw [stage, ← restrictScalars_adjoin_eq_sup] at hy
  change y ∈ K⟮zeta q N⟯ at hy
  induction hy using adjoin_induction with
  | mem y e =>
    obtain ⟨m,d⟩ := angle (N := N) K g
    obtain ⟨n,f⟩ := angle (N := N) K h
    rw [show y = zeta q N from e,d,f,map_pow,map_pow,d,f,pow_right_comm]
  | algebraMap y =>
    change K.act h (K.act g y.val) = _
    rw [K.act_fix _ y.prop,K.act_fix _ y.prop]
    change y.val = K.act g (K.act h y.val)
    rw [K.act_fix _ y.prop,K.act_fix _ y.prop]
  | add x y _ _ a b => simp only [map_add,a,b]
  | inv x _ a => simp only [map_inv₀,a]
  | mul x y _ _ a b => simp only [map_mul,a,b]

private lemma saves (hy : y ∈ K.stage N) (hy' : y^N = x) (hx : K.Has x)
    (g : GalAbs K) :
    ∃ d : ℕ, K.act g (zeta q N) = zeta q N ^ (d+1) ∧ ∃ z ∈ K, z^N = x^d := by
  have zr := zeta_primitive q N
  obtain ⟨d,en⟩ : ∃ d : ℕ, K.act g (zeta q N) = zeta q N ^ (d+1) := by
    obtain ⟨n,e⟩ := angle (N := N) K g
    exact ⟨n+N-1,by rw [Nat.sub_add_cancel (by have := NeZero.pos N; omega),
      pow_add,zr.pow_eq_one,mul_one,e]⟩
  refine ⟨d,en, y^(d+1) / K.act g y, ?_, ?_⟩
  · apply (mem_iff ..).mpr
    intro h
    have : (K.act h y / y)^N = 1 := by
      rw [div_pow, ← map_pow,hy',K.act_fix h hx.mem,div_self hx.nz]
    obtain ⟨j,-,e⟩ := zr.eq_pow_of_pow_eq_one this
    have eq : (K.act h y / y)^(d+1) = K.act g (K.act h y / y) := by
      rw [← e,map_pow,en,pow_right_comm]
    rw [map_div₀,map_pow,swap hy]
    have yn : y ≠ 0 := fun z => hx.nz (by rw [← hy',z,zero_pow (NeZero.ne _)])
    have gy := (_root_.map_ne_zero (K.act g)).mpr yn
    have ghy := (_root_.map_ne_zero (K.act g)).mpr ((_root_.map_ne_zero (K.act h)).mpr yn)
    rw [div_pow,map_div₀,div_eq_div_iff (pow_ne_zero _ yn) gy] at eq
    rw [div_eq_div_iff ghy gy,eq,mul_comm]
  · rw [div_pow,pow_right_comm, ← map_pow,hy',K.act_fix _ hx.mem,pow_succ,
      mul_div_cancel_right₀ _ hx.nz]

private lemma conductor (q : Nat.Primes) (F : Type) [NontriviallyNormedField F]
    [CharZero F] [IsUltrametricDist F]
    [NormedAlgebra ℚ_[q] F] [FiniteDimensional ℚ_[q] F] :
    ∃ d : ℕ, 0 < d ∧ ∀ x ∈ Metric.sphere (0 : F) 1,
      ∀ n : ℕ, n ≠ 0 → x^n = 1 → x^d = 1 := by
  let := FiniteDimensional.proper ℚ_[q] F
  apply (isCompact_sphere (0 : F) 1).induction_on
    (p := fun s => ∃ d : ℕ, 0 < d ∧ ∀ x ∈ s,
      ∀ n : ℕ, n ≠ 0 → x^n = 1 → x^d = 1)
  · exact ⟨1,one_pos,by simp⟩
  · rintro s t h ⟨d,p,k⟩
    exact ⟨d,p,fun x hx => k x (h hx)⟩
  · rintro s t ⟨d,p,h⟩ ⟨e,u,k⟩
    refine ⟨d*e,mul_pos p u,?_⟩
    rintro x (hs|ht) n hn he
    · rw [pow_mul,h x hs n hn he,one_pow]
    · rw [mul_comm,pow_mul,k x ht n hn he,one_pow]
  intro x hx
  have ux : ‖x‖ = 1 := by simpa using hx
  obtain ⟨j,hj⟩ := (((isLogUnit_of_norm_one ux).factorial q).eventually
    (Metric.ball_mem_nhds (1 : F) (show (0:ℝ)<1/2 by norm_num))).exists
  refine ⟨{y | y ^ j.factorial ∈ Metric.ball 1 (1/2)}, ?_,
    j.factorial,j.factorial_pos,fun y hy n hn he => ?_⟩
  · exact mem_nhdsWithin_of_mem_nhds
      ((continuous_id.pow _).continuousAt (Metric.isOpen_ball.mem_nhds hj))
  have : ‖y ^ j.factorial - 1‖ < 1/2 := by rw [← dist_eq_norm]; exact hy
  have one : ulog q (y ^ j.factorial) = 0 := by
    have heq := ulog_pow q (isLogUnit_of_near (this.trans (by norm_num))) n
    rw [pow_right_comm,he,one_pow,ulog_one,nsmul_eq_mul] at heq
    exact (mul_eq_zero.mp heq.symm).resolve_left (Nat.cast_ne_zero.mpr hn)
  exact sub_eq_zero.mp (norm_eq_zero.mp (by rw [← ulog_norm q this,one,norm_zero]))

lemma descends (K : Bay q) [K.Small] :
    ∃ d : ℕ, 0 < d ∧ ∀ (r : ℕ) [NeZero r] (x : Ω q), K.Has x →
      (∃ y ∈ K.stage r, y^r = x) → ∃ z ∈ K, z^r = x^d := by
  classical
  obtain ⟨d,pos,e⟩ := conductor q K
  refine ⟨d,pos,?_⟩
  rintro r _ x hx ⟨y,hy,eq⟩

  -- Let t be least positive saving. Every saving a multiple.
  let P (u : ℕ) := ∃ z ∈ K, z^r = x^u
  have pr : P r := ⟨x,hx.mem,rfl⟩
  have hp : ∃ u, 0 < u ∧ P u := ⟨r,NeZero.pos _,pr⟩
  let t := Nat.find hp
  obtain ⟨ht,z,hz,ez⟩ : 0 < t ∧ P t := Nat.find_spec hp
  have least (u : ℕ) (pu : P u) : t ∣ u := by
    apply Nat.dvd_of_mod_eq_zero
    by_contra hn
    apply Nat.find_min hp (Nat.mod_lt u ht)
    obtain ⟨a,ha,ea⟩ := pu
    refine ⟨Nat.pos_of_ne_zero hn,a / z^(u/t),K.div_mem ha (pow_mem hz _),?_⟩
    rw [div_pow,ea,pow_right_comm,ez, ← pow_mul,
      div_eq_iff (pow_ne_zero _ hx.nz), ← pow_add,Nat.mod_add_div]

  -- Therefore μ_t fixed.
  obtain ⟨u,eu⟩ := least _ pr
  let v := zeta q r ^ u
  have zr := zeta_primitive q r
  have et : v^t = 1 := by rw [← pow_mul,Nat.mul_comm, ← eu,zr.pow_eq_one]

  have hv : v ∈ K := by
    apply (mem_iff ..).mpr
    intro g
    obtain ⟨n,angle,pn⟩ := saves hy eq hx g
    obtain ⟨a,ea⟩ := least n pn
    rw [map_pow,angle,pow_right_comm,pow_succ,ea,pow_mul]
    change (v ^ t)^a * v = v
    rw [et,one_pow,one_mul]

  let V : K := ⟨v,hv⟩
  have et' : V^t = 1 := Subtype.ext et
  have nV : ‖V‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one ht.ne').mp
    rw [← norm_pow,et',norm_one,one_pow]
  have dv : v^d = 1 :=
    congrArg Subtype.val (e V (by simpa) t ht.ne' et')
  rw [← pow_mul,zr.pow_eq_one_iff_dvd,eu] at dv
  obtain ⟨a,ea⟩ := dv
  have un : u ≠ 0 := fun h => NeZero.ne r (eu.trans (by rw [h,mul_zero]))
  rw [Nat.mul_comm t, Nat.mul_assoc] at ea
  refine ⟨z^a,pow_mem hz _,?_⟩
  rw [pow_right_comm,ez, ← pow_mul,mul_left_cancel₀ un ea]

end Bay

namespace Bud

variable {I : Type} [Fintype I]

/-- Test the degree-zero divisor indexed by (x,y) at a point a:
does the monic product detect this disk (modulo N-th powers)? -/
@[expose] def Touches (N : ℕ) (x y : I → Ω q) (c a : Ω q) : Prop :=
  let t := if ‖a‖ < 1 then c else 1
  let z := ∏ i, ((x i - a) / (y i - a))
  z ≠ 0 ∧ ‖z - t‖ < ‖(N : Ω q)‖ / 2 * ‖t‖

lemma Touches.not_there {N} {x y : I → Ω q} {c a} (h : Touches N x y c a) (i : I) :
    x i - a ≠ 0 ∧ y i - a ≠ 0 := by
  have n := Finset.prod_ne_zero_iff.mp h.1 i (Finset.mem_univ _)
  exact div_ne_zero_iff.mp n

open Filter Topology

private lemma tiny (L : Bay q)
    (r : ℝ) (hr : 0 < r) (Z : Set (Ω q)) (hZ : Z.Countable) :
    ∃ b, L.Has b ∧ ‖b‖ < r ∧ b ∉ Z := by
  obtain ⟨u : ℚ_[q],pn,pu⟩ := NormedField.exists_norm_lt ℚ_[q] hr
  let j := algebraMap ℚ_[q] (Ω q)
  have co := count_pull (f := fun t => j (u*t)) (fun x y e =>
    mul_left_cancel₀ (norm_pos_iff.mp pn) (j.injective e))
  have : ∀ᶠ v in cocountable, v ∉ Z := by
    simpa [eventually_iff,mem_cocountable]
  obtain ⟨t,nt,h⟩ := count_unit (co.eventually this)
  have en : ‖j (u*t)‖ = ‖u‖ := by rw [norm_algebraMap',norm_mul,nt,mul_one]
  exact ⟨j (u*t),⟨L.algebraMap_mem _,norm_pos_iff.mp (by rw [en];exact pn)⟩,en.trans_lt pu,h⟩

private lemma aim (b c : Ω q) (bc : b ≠ 0) (nc : c ≠ 0)
    (r : ℝ) (rr : 0 < r)
    (hb : ‖b‖ < min 1 r) (hb' : ‖c*b‖ < min 1 r) (a : Ω q) :
    ∀ᶠ n : ℕ in atTop,
      let t := if ‖a‖ < 1 then c else 1
      let z := (a^n-c*b) / (a^n-b)
      z ≠ 0 ∧ ‖z-t‖ < r * ‖t‖ := by
  by_cases h : ‖a‖ < 1
  · simp only [_root_.ite_eq_left h]
    have zero : Tendsto (fun n : ℕ => a^n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one h
    have e : (0-c*b)/(0-b)=c := by rw [zero_sub,zero_sub,neg_div_neg_eq,mul_div_cancel_right₀ _ bc]
    have lim := (zero.sub_const (c*b)).div (zero.sub_const b) (by simpa)
    rw [e] at lim
    filter_upwards [lim.eventually (isOpen_ne.mem_nhds nc),
      lim.eventually (Metric.ball_mem_nhds c (mul_pos rr (norm_pos_iff.mpr nc)))] with n nz t
    exact ⟨nz,by rwa [← dist_eq_norm]⟩

  simp only [_root_.ite_eq_right h,norm_one,mul_one]
  refine Eventually.of_forall fun n => ?_
  have lo : 1 ≤ ‖a^n‖ := by rw [norm_pow]; exact one_le_pow₀ (not_lt.mp h)
  have k (x : Ω q) (hx : ‖x‖ < min 1 r) : 1 ≤ ‖a^n-x‖ := by
    rw [norm_sub_rev,norm_sub_of_lt ((lt_min_iff.mp hx).1.trans_le lo)]
    exact lo
  have kp := zero_lt_one.trans_le (k b hb)
  refine ⟨div_ne_zero
    (norm_pos_iff.mp (zero_lt_one.trans_le (k _ hb'))) (norm_pos_iff.mp kp),?_⟩
  rw [div_sub_one (norm_pos_iff.mp kp),show a^n-c*b-(a^n-b)=b-c*b by ring,norm_div,
    div_lt_iff₀ kp]
  rw [sub_eq_add_neg]
  have h := IsUltrametricDist.norm_add_le_max b (-(c*b))
  rw [norm_neg] at h
  exact (h.trans_lt
    (max_lt (lt_min_iff.mp hb).2 (lt_min_iff.mp hb').2)).trans_le (le_mul_of_one_le_right rr.le (k b hb))

private lemma enters (r : ℝ) (hr : r < 1) (b : Ω q) (bn : b ≠ 0) (hb : ‖b‖ < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ x, x^n = b → ‖x‖ ∈ Set.Ioo r 1 := by
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one (le_max_right ..)
    (max_lt hr zero_lt_one)).eventually (gt_mem_nhds (norm_pos_iff.mpr bn))]
    with n h x hx
  subst b
  rw [norm_pow] at hb h
  exact ⟨lt_of_not_ge (fun e => h.not_ge (pow_le_pow_left₀ (norm_nonneg _) (e.trans
    (le_max_left ..)) n)),lt_of_not_ge fun e => hb.not_ge (one_le_pow₀ e)⟩

lemma wash (L : Bay q) [L.Small] (l : Nat.Primes) (w : L.μ l.val)
    (N : ℕ) [NeZero N] (hN : N.Coprime l.val)
    (c : Ω q) (hc : L.Has c) (S : Set (Ω q)) (hS : S ∈ Ev q)
    (D : List (Ω q)) :
    ∃ M : Bay q, ∃ h : L ≤ M, M.Small ∧ N.Coprime (Bay.deg h) ∧
    ∃ (I : Type) (_ : Fintype I) (x y : I → Ω q),
      (∀ i, x i ∈ S ∧ y i ∈ S ∧ x i ∈ M ∧ y i ∈ M) ∧
      (∀ a ∈ D, Touches N x y c a) := by
  obtain ⟨P,p,R,r,H⟩ := mem_inf_iff.mp hS
  obtain ⟨U,u,k⟩ := mem_comap.mp r
  obtain ⟨ρ,rho,V⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp u
  have inS (x : Ω q) (p : x ∈ P) (r : ‖x‖ ∈ Set.Ioo ρ 1) : x ∈ S :=
    by rw [H]; exact ⟨p,k (V r)⟩

  -- Choose b so all roots of b and cb avoid the exceptional set.
  let Z := ⋃ n : ℕ, (fun x => x^n) '' Pᶜ
  have ct : Z.Countable := Set.countable_iUnion (fun _ => (mem_cocountable.mp p).image _)
  let r := ‖(N : Ω q)‖ / 2
  have rr : 0 < r := half_pos (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (NeZero.ne _)))
  have pos := norm_pos_iff.mpr hc.nz
  obtain ⟨b,hb,low,ok⟩ :=
    tiny L (min (min 1 r) (min 1 r / ‖c‖)) (by positivity) (Z ∪ (fun x => c*x) ⁻¹' Z)
      (ct.union (ct.preimage (fun _ _ => mul_left_cancel₀ hc.nz)))
  rw [lt_min_iff,lt_div_iff₀ pos,mul_comm _ ‖c‖, ← norm_mul] at low
  have inP (n : ℕ) (x : Ω q) (e : x^n=b ∨ x^n=c*b) : x ∈ P := by
    by_contra bad
    apply ok
    rcases e with e|e
    · exact .inl (Set.mem_iUnion.mpr ⟨n,x,bad,e⟩)
    · exact .inr (Set.mem_iUnion.mpr ⟨n,x,bad,e⟩)

  have F := (eventually_all_finite (List.finite_toSet D)).mpr
    (fun a _ => aim b c hb.nz hc.nz r rr low.1 low.2 a)
  obtain ⟨m,t,ib,ic⟩ := ((tendsto_pow_atTop_atTop_of_one_lt l.prop.one_lt).eventually
    (F.and ((enters _ rho b hb.nz (lt_min_iff.mp low.1).1).and
      (enters _ rho (c*b) (hc.mul hb).nz (lt_min_iff.mp low.2).1)))).exists

  let n := l.val ^ m
  let ζ := zeta q n
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (c*b) (NeZero.pos n)
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq b (NeZero.pos n)
  have hz : ζ^n = 1 := (zeta_primitive _ _).pow_eq_one
  obtain ⟨A,u,sA,cA,X⟩ := Bay.lift_radical w m (hx.symm ▸ hc.mul hb) N hN (y := x)
  obtain ⟨B,v,sB,cB,Y⟩ := Bay.lift_radical (w.mono u) m (hy.symm ▸ hb.mono u) N hN (y := y)
  obtain ⟨M,k,sM,cM,z⟩ := Bay.lift_radical ((w.mono u).mono v) m
    (hz.symm ▸ Bay.Has.one B) N hN (y := ζ)

  refine ⟨M,u.trans (v.trans k),sM,?_,ZMod n,inferInstance,
    fun i => ζ^i.val*x,fun i => ζ^i.val*y,?_,?_⟩
  · rw [Bay.deg_trans u (v.trans k),Bay.deg_trans v k]
    exact cA.mul_right (cB.mul_right cM)
  · intro i
    have h : (ζ^i.val)^n = 1 := by rw [pow_right_comm,hz,one_pow]
    have d : (ζ^i.val*x)^n=c*b := by rw [mul_pow,h,one_mul,hx]
    have e : (ζ^i.val*y)^n=b := by rw [mul_pow,h,one_mul,hy]
    exact ⟨inS _ (inP n _ (.inr d)) (ic _ d),inS _ (inP n _ (.inl e)) (ib _ e),
      ((z.pow _).mul ((X.mono v).mono k)).mem, ((z.pow _).mul (Y.mono k)).mem⟩
  · intro a ha
    have id (d e : Ω q) : (d-a)/(e-a)=(a-d)/(a-e) :=
      by rw [← neg_div_neg_eq, neg_sub,neg_sub]
    simp only [Touches]
    simp_rw [id]
    rw [Finset.prod_div_distrib,Bay.μ.powered,Bay.μ.powered,hx,hy]
    exact t a ha

end Bud
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame
