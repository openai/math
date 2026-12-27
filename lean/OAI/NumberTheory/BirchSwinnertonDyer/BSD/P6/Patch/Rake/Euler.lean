module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.RakeLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand.Warp

/-!
Euler derivative at a finite level.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch

open Common Function
open Nat (Primes)
variable {p : Primes} {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Rake
open Brand
open scoped PowerSeries.WithPiTopology MvPowerSeries.WithPiTopology

variable {S : Finset Primes} {ρ : RepMat Γ ι ℤ_[p]} {τ : Branch p} {z : Γ → ι → Λ p}
    (e : Euler S ρ τ z) (ready : Ready S ρ) (mem : p ∈ S)
    {q : Primes} (hq : q ≠ p) (hu : Usable p S e.avoid {q})

local notation "a" => Units.val (gen p (singleton q) q)
variable (u : Γ)

include ready mem hu in
private lemma local_step :
    let F := MulAut.conj u (ratPlace q).arithFrob
    ∃ v, e.entry {q} (MulAut.conj u (rotor p q)) = (a-1) • v ∧
      (a-1) • (e.entry {q} F + act (1 - crew ρ τ {q} F) v) = 0 := by
  intro F
  obtain ⟨hn,-,hq,-⟩ := hu q (by simp)
  have hr := rotor_mem p q
  have ht : z (MulAut.conj u (rotor p q)) = 0 := by
    rw [e.relative.law.conj_eq
      ((e.relative.quiet q hn _ hr).trans e.relative.law.one.symm)
      (((ready.lead τ mem).quiet q hn _ hr).trans (map_one _).symm),
      map_one, e.relative.law.one]
  have hd (i) : a - 1 ∣ e.entry {q} (MulAut.conj u (rotor p q)) i := by
    apply gen_sub_dvd
    rw [e.trim_entry hu,ht,Pi.zero_apply,mul_zero]
  choose v hv using hd
  refine ⟨v,funext hv,?_⟩
  have quiet (g) (hg : g ∈ (ratPlace q).inertia) :
      crew ρ τ {q} g = (galAux τ {q} g).val • 1 := by
    rw [crew_apply, ready.quiet q hn _ hg, gust_apply, show Matrix.map 1 _ = (1 : Matrix ι ι (A p {q})) from
      (algebraMap ℤ_[p] _).mapMatrix.map_one]
  have rt := quiet _ hr
  rw [galAux_rotor p q hq] at rt
  have he : a^q.val = a := by
    obtain ⟨n,hn⟩ := gain_dvd p q
    rw [← Nat.sub_add_cancel q.prop.one_le, hn, pow_succ, pow_mul,
      ← Units.val_pow_eq_pow_val, gen_pow, Units.val_one, one_pow, one_mul]
  have : Tight (A p {q}) := Tight.of_finite (Λ p) _
  have r := e.rel hu
  have hf := r.law.frob_mul (ready.crew τ mem).continuous r.continuous hq (by
    intro g hg
    refine ⟨power p q, ?_⟩
    change _ ^ gain p q = _
    rw [quiet _ hg, galAux_inertia _ _ hq hg, smul_pow, one_pow, ← Units.val_pow_eq_pow_val,
      ← pow_mul, mul_comm, pow_mul, gen_pow, one_pow, Units.val_one, one_smul])
    (f := (ratPlace q).arithFrob) (by simp) hr
  rw [smul_add, r.law.ft_scalar rt q.val he hf u
    (r.law.pow_eq (scalar_conj rt u) _ he (show _ = _ • v from funext hv))]
  rw [show _ = (a-1) • v from funext hv, ← act_smul,
    ← add_act, sub_add_sub_cancel, sub_self, zero_act]

include hq in
private lemma wheel_step {R : Type} [CommRing R] (π : Λ p →+* R)
    (zero : π ((p.val : Λ p) ^ power p q) = 0) :
    π (wheel ρ q (algebraMap ℤ_[p] _) (wind τ)) =
      π ((1 - lead ρ τ (MulAut.conj u (ratPlace q).arithFrob)).det) := by
  have hd : (p.val : Λ p)^power p q ∣ (q.val : Λ p)-1 := by
    simpa [gain,Nat.cast_sub q.prop.one_le] using
      (map_dvd (Nat.castRingHom (Λ p)) (gain_dvd p q))
  replace hd := map_dvd π hd
  rw [zero, zero_dvd_iff, map_sub, map_natCast, map_one, sub_eq_zero] at hd
  have ee := (π.comp (algebraMap ℤ_[p] _)).map_one
  let f := (ratPlace q).arithFrob
  rw [← map_one (κ p), ← mul_inv_cancel f, map_mul, map_mul] at ee
  have kf : κ p f = q.val := cyc_frob p q hq
  rw [kf,map_natCast,hd,one_mul,RingHom.comp_apply] at ee
  rw [det_conj, wheel, RingHom.map_det, RingHom.map_det, ← Matrix.det_transpose,
    map_sub, map_sub, map_one, Matrix.transpose_sub, Matrix.transpose_one]
  congr 2
  rw [pushM_apply, arithDual, starM_apply, inv_inv, lead_apply]
  ext i j
  unfold f at ee
  rw [PowerSeries.algebraMap_eq] at ee
  simp [ee]

include hq in
private lemma det_vertical :
    ¬ (p.val : Λ p) ∣ (1 - lead ρ τ (MulAut.conj u (ratPlace q).arithFrob)).det := by
  rw [det_conj, lead_apply, ← eval₂_charpolyRev, PowerSeries.algebraMap_eq]
  apply (rich_frob τ hq).eval₂_of_coeff (i := 0)
  rw [Polynomial.coeff_zero_eq_eval_zero]
  change IsUnit (Polynomial.eval₂ _ _ _)
  rw [eval₂_charpolyRev]
  simp

include ready mem hu in
lemma finite_step (i : ι) :
    let F := MulAut.conj u (ratPlace q).arithFrob
    let M := 1 - lead ρ τ F
    ∃ b, e.entry {q} (MulAut.conj u (rotor p q)) i = (a-1) * b ∧
      (p.val : Λ p) ^ power p q ∣ trim p {q} b + act M.adjugate (z F) i := by
  intro F M
  have hq := (hu q (by simp)).2.2.1
  obtain ⟨v,hv,h⟩ := local_step e ready mem hu u
  refine ⟨_,congrFun hv i,(vertical_prime p).pow_dvd_of_dvd_mul_left _
    (show ¬ _ ∣ M.det from det_vertical hq u) ?_⟩
  let N := 1 - crew ρ τ {q} F
  let t := trim p {q}
  have hm : t.mapMatrix N = M := by
    rw [show N = _ - _ from rfl, map_sub, map_one]
    change 1 - pushM (trim p {q}) (crew ρ τ {q}) F = M
    rw [trim_crew]
  replace h := congrArg (act N.adjugate) h
  rw [act_zero,act_smul,act_add, ← mul_act, Matrix.adjugate_mul, smul_act, one_act] at h
  have d := trim_ann p q (congrFun h i)
  change _ ∣ t (act N.adjugate (e.entry {q} F) i + N.det * v i) at d
  rw [map_add,map_mul,RingHom.map_det,hm,act_eq,t.map_mulVec, ← act_eq] at d
  have mat : N.adjugate.map t = M.adjugate := by
    change t.mapMatrix _ = _
    rw [RingHom.map_adjugate,hm]
  have norm : t ∘ e.entry {q} F = wheel ρ q (algebraMap ℤ_[p] _) (wind τ) • z F := by
    ext; simp [t,e.trim_entry hu]
  rw [mat,norm,act_smul,Pi.smul_apply,smul_eq_mul] at d
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem] at d ⊢
  rw [map_add,map_mul, wheel_step hq u _ (by simp)] at d
  rw [mul_add, add_comm, map_add, map_mul]
  exact d

end Rake

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch
