module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.First
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Attach
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Crown.Night
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Slice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Minimal


namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment

open BSD.Common

noncomputable section
namespace Crown

open BSD.Modular UpperHalfPlane CongruenceSubgroup Filter
open scoped ComplexConjugate

lemma Rule.twist {p d c a} (h : Rule p d c a) (u : ℕ → ℂ)
    (mult : ∀ m n, u (m*n) = u m * u n) :
    Rule p (u p^2 * d) (u p*c) (fun n => u n * a n) := by
  intro n
  dsimp only
  rw [mult]
  have hn := h n
  split_ifs at * with div
  · have e : u p * u (n / p) = u n := by rw [← mult,Nat.mul_div_cancel' div]
    linear_combination u p * u n * hn + (p.val : ℂ) * d * u p * a (n / p) * e
  · linear_combination u p * u n * hn

structure Scene where
  s : Setup
  q : ℕ+
  cp : q.Coprime s.M0
  E : EC ℚ
  P : Spec E
  spin : s.Spins q P.setup
  ψ : DirichletCharacter ℂ s.M0

namespace Scene
variable (s : Scene)

-- Short, explicit parameters.
abbrev M := s.s.M0

def L : ℕ := s.M.val^4 * s.q

lemma small : s.M.val ∣ s.L :=
  dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _

def trace (p : Nat.Primes) : ℂ := s.ψ p.val * s.E.ap p

def target : Targets where
  M := s.M
  L := s.L
  pos := by unfold L; positivity
  small := s.small
  ε := s.ψ^2
  τ := s.trace
  real p good := by
    have u : IsUnit (p.val : ZMod s.M) := (ZMod.isUnit_iff_coprime ..).mpr
      ((p.prop.coprime_iff_not_dvd.mpr good).of_dvd_right s.small)
    have e := char_conj s.ψ u
    rw [trace,map_mul,map_intCast]
    rw [sq,MulChar.mul_apply]
    linear_combination s.ψ p.val * (s.E.ap p : ℂ) * e

lemma level : s.E.conductor = s.s.N.val * s.q.val^2 :=
  congrArg PNat.val s.spin.level

lemma cap : s.target.L^2 = s.M.val^8 * s.q.val^2 :=
  by change (_ ^ 4 * _) ^ 2 = _; ring

lemma room : s.E.conductor * s.M.val ^ 2 ∣ s.target.L ^ 2 := by
  rw [s.level,s.cap,mul_right_comm]
  apply mul_dvd_mul_right
  have d : s.s.N.val ∣ s.M.val := PNat.dvd_iff.mp s.s.level
  rw [show (8:ℕ) = 6 + 2 from rfl,pow_add]
  exact mul_dvd_mul_right (d.trans (dvd_pow_self _ (by decide))) _

variable {p : Nat.Primes}

def raw (n : ℕ) := s.ψ n * (s.E.an n : ℂ)

lemma raw_one : s.raw 1 = 1 := by simp [raw]

def det (p : Nat.Primes) : ℂ :=
  if p.val ∣ s.E.conductor then 0 else s.ψ p.val ^ 2

lemma rule (p : Nat.Primes) : Rule p (s.det p) (s.trace p) s.raw := by
  let d : ℂ := if p.val ∣ s.E.conductor then 0 else 1
  have ell : Rule p d (s.E.ap p) (fun n => s.E.an n) := by
    intro n
    dsimp only
    rw [s.E.an_mul,s.E.detCoeff_eq]
    unfold d
    split_ifs <;> simp
  have e : s.det p = s.ψ p.val ^ 2 * d := by simp [d,det]
  rw [e]
  exact ell.twist (fun n => s.ψ n) (by simp)

lemma good_det (good : ¬ p.val ∣ s.target.L) :
    s.det p = s.target.ε p.val := by
  have nc : ¬ p.val ∣ s.E.conductor :=
    fun h => good (p.prop.dvd_of_dvd_pow ((dvd_mul_of_dvd_left h _).trans s.room))
  rw [det,_root_.ite_eq_right nc]
  change _ = (s.ψ ^ 2) _
  rw [sq,sq,MulChar.mul_apply]

/-- First twist the strong form itself, as a cusp form. -/
lemma start : s.target.Carries (s.target.L^2) := by
  obtain ⟨f,cusp,q⟩ := s.E.qSeries_form.change (s.E.cusp_form.mono (gamma_le_gamma0 _))
    (show Function.Periodic (fun n : ℕ => s.ψ n) s.M.val by intro n; simp)
  change QSeries 1 f s.raw at q
  have i := (cusp.mono (gamma_mono s.room)).invariant
  refine ⟨f, ⟨dvd_rfl, ⟨⟨cusp.controlled,invariant_gamma1_iff.mpr
    ⟨i,q.period one_ne_zero⟩⟩,cusp.vanishing⟩,fun p good => ?_⟩,?_⟩
  · rw [op_eq q, ← s.good_det good]
    exact s.rule p
  · intro z
    rw [z] at q
    have e := congrFun (q.unique QSeries.zero zero_lt_one) 1
    rw [s.raw_one] at e
    exact one_ne_zero e

variable (x : s.target.Point)

lemma many : ∀ᶠ p : Nat.Primes in cofinite, ¬ p.val ∣ s.target.L := by
  refine eventually_cofinite.mpr ?_
  refine (((s.target.L.primeFactors).finite_toSet).preimage
    (Set.injOn_of_injective Subtype.val_injective)).subset fun p hp =>
    Nat.mem_primeFactors.mpr ⟨p.prop,not_not.mp hp,s.target.pos.ne'⟩

lemma untwisted (good : ¬ p.val ∣ s.target.L) :
    Rule p 1 (s.E.ap p) (fun n => conj (s.ψ n) * x.coeff n) := by
  have r : Rule p (s.target.ε p.val) (s.trace p) x.coeff :=
    (op_eq x.fits.q).mp (x.fits.eigen p good)
  have h := r.twist (fun n => conj (s.ψ n)) (by simp)
  have norm : conj (s.ψ p.val) * s.ψ p.val = 1 := by
    rw [mul_comm]
    exact char_conj s.ψ (Targets.good_unit good)
  have d : s.target.ε p.val = s.ψ p.val ^ 2 := by
    change (s.ψ^2) (p.val : ZMod s.M) = _
    rw [sq,sq,MulChar.mul_apply]
  rwa [d, ← mul_pow,norm,one_pow,trace,← mul_assoc,norm,one_mul] at h

/-- Untwisting stays within the same cost in level.
Since it recovers the elliptic good system, we can test against
the exact conductor in the original strong modularity result. -/
lemma conductor : s.E.conductor ∣ x.H * s.M.val^2 := by
  have pos := mul_pos x.fits.pos (pow_pos s.M.pos 2)
  obtain ⟨f,cusp,q⟩ := x.fits.q.change (x.fits.cusp.mono (gamma_le_gamma1 _))
    (show Function.Periodic (fun n : ℕ => conj (s.ψ n)) s.M.val by intro n; simp)
  change QSeries 1 f (fun n => conj (s.ψ n) * x.coeff n) at q
  have upgrade : IsForm (Gamma0 (x.H * s.M.val^2)) 2 f := by
    apply Hecke.upgrade cusp.form (q.period one_ne_zero)
    filter_upwards [s.many] with p good
    have e : Hecke.T p f = (s.E.ap p : ℂ) • f := by
      have k := (op_eq q).mpr (s.untwisted x good)
      rwa [op_apply,one_smul] at k
    rw [e]
    exact cusp.invariant.smul _
  apply conductor_dvd s.E pos ⟨upgrade,cusp.vanishing⟩ q
  · intro z
    simpa [Targets.Point.coeff,x.one] using congrFun z 1
  filter_upwards [s.many] with p good
  intro n
  simpa only [one_mul,mul_ite,mul_zero] using eq_sub_of_add_eq (s.untwisted x good n)

lemma retained : s.q.val ^ 2 ∣ x.H := by
  have cp := ((PNat.coprime_coe ..).mpr s.cp).pow_left 2 |>.pow_right 2
  apply cp.dvd_of_dvd_mul_right
  exact dvd_trans (by rw [s.level]; exact dvd_mul_left ..) (s.conductor x)

lemma ample (div : p.val ∣ s.q.val) : s.target.Full p x.H := by
  obtain ⟨k,hk⟩ := x.fits.level
  obtain ⟨h,hh⟩ := s.retained x
  refine ⟨k,hk,?_⟩
  rw [s.cap,hh,mul_comm _ (s.q.val^2),mul_assoc] at hk
  have e := mul_left_cancel₀ (pow_ne_zero _ s.q.pos.ne') hk
  exact ((((PNat.coprime_coe ..).mpr s.cp).of_dvd_left div).pow_right 8).of_dvd_right
    (by rw [e]; exact dvd_mul_left ..)

lemma away (cp : p.val.Coprime s.M.val) :
    x.coeff p = s.trace p ∧ x.det p = s.det p ∧
      x.det p = (chi s.q p.val * s.ψ p.val)^2 := by
  by_cases d : p.val ∣ s.q.val
  · have level : p.val ∣ s.E.conductor := by
      rw [s.level]; exact dvd_mul_of_dvd_right (dvd_pow d (by decide)) _
    have bad : p.val ∣ s.target.L := dvd_mul_of_dvd_right d _
    have zh : chi s.q (pp p) = 0 := by
      rw [← not_ne_iff,chi_ne,← PNat.coprime_coe]
      exact fun c => p.prop.coprime_iff_not_dvd.mp c d
    have e := s.spin.coeff (pp p)
    change (s.E.an p : ℂ) * _ = _ at e
    rw [s.E.an_prime,zh,mul_zero] at e
    have zero := (mul_eq_zero.mp e).resolve_right (Complex.exp_ne_zero _)
    rw [x.trace_full bad (s.ample x d),
      (x.action p).inside ((dvd_pow d (by decide)).trans (s.retained x))]
    change chi s.q p.val = 0 at zh
    simp only [det,trace,level,zero,zh]
    simp
  · have pq := p.prop.coprime_iff_not_dvd.mpr d
    have good : ¬ p.val ∣ s.target.L :=
      p.prop.coprime_iff_not_dvd.mp ((cp.pow_right 4).mul_right pq)
    refine ⟨x.trace_good good,?_⟩
    rw [(x.action p).good good,s.good_det good]
    have cs : chi s.q p.val * chi s.q p.val = 1 :=
      chi_sq_one (c:=pp p) ((PNat.coprime_coe ..).mp pq)
    rw [mul_pow,sq,cs,one_mul]
    refine ⟨rfl,?_⟩
    change (s.ψ^2) _ = _
    rw [sq,sq,MulChar.mul_apply]

lemma agrees {n : ℕ+} (cp : n.Coprime s.M) : x.coeff n = s.raw n := by
  apply Rule.agree _ (x.one.trans s.raw_one.symm) n n.pos ((PNat.coprime_coe ..).mpr cp)
  intro p hp
  refine ⟨s.det p,s.trace p,?_,s.rule p⟩
  rw [← (s.away x hp).1,← (s.away x hp).2.1]
  exact (x.action p).rule

lemma normalized {n : ℕ+} (cp : n.Coprime s.M) :
    x.globe.a n = s.s.L n * chi s.q n * s.ψ n := by
  rw [← s.spin.coeff]
  change x.coeff n * _ = ((s.E.an n : ℂ) * _) * _
  rw [s.agrees x cp, raw]
  ring

lemma finish : ∃ G : Globe, G.N ∣ s.M^8*s.q^2 ∧ s.q^2 ∣ G.N ∧ G.Shadows s.s ∧
      ∀ p : Nat.Primes, (pp p).Coprime s.M →
      G.a (pp p) = s.s.L (pp p) * chi s.q p.val * s.ψ p.val ∧
      G.det p = (chi s.q p.val * s.ψ p.val)^2 := by
  obtain ⟨x⟩ := s.start.point
  refine ⟨x.globe, PNat.dvd_iff.mpr (x.fits.level.trans (dvd_of_eq s.cap)), PNat.dvd_iff.mpr (s.retained x),
    ?_,fun p cp => ⟨s.normalized x cp, (s.away x ((PNat.coprime_coe ..).mpr cp)).2.2⟩⟩
  intro n cp
  rw [s.normalized x cp,norm_mul,norm_mul,mul_assoc]
  apply mul_le_of_le_one_right (norm_nonneg _)
  exact _root_.le_trans (_root_.mul_le_of_le_one_left (norm_nonneg _) (by simpa using (tab_chi s.q n).le)) (s.ψ.norm_le_one _)

end Scene
end Crown

public lemma Setup.panorama_of_spins (s : Setup)
    (h : ∀ q : ℕ+, Squarefree q.val → q.Coprime s.M0 →
      ∃ (E : EC ℚ) (P : Spec E), s.Spins q P.setup) :
    s.Panorama := by
  constructor
  · intro q hs hc
    obtain ⟨E,P,sp⟩ := h q hs hc
    exact ⟨_,sp⟩
  · intro q hs hc ψ
    obtain ⟨E,P,sp⟩ := h q hs hc
    exact Crown.Scene.finish ⟨s,q,hc,E,P,sp,ψ⟩

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment
