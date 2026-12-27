module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.AAn
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Ray
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Frob
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# Recovering ray Euler products
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Common
open Nat (Primes)

open scoped West

open Shifts Set
namespace RaySum

variable {p : Primes} (ξ : GLabel p →* ℂ) (s : ℂ)

private def f : Gauss ℤ →* ℂ where
  toFun a := (MulChar.ofUnitHom ξ.toHomUnits) (gCast _ a) / (gNorm a : ℂ)^s
  map_one' := by simp
  map_mul' a b := by
    simp only [map_mul, Nat.cast_mul, Complex.natCast_mul_natCast_cpow, mul_div_mul_comm]

private theorem f_eq {a} (u : GLabel p) (hu : gCast _ a = u.val) :
    f ξ s a = ξ u / (gNorm a : ℂ)^s := by
  simp only [f, MonoidHom.coe_mk, OneHom.coe_mk, hu, MulChar.ofUnitHom_coe]
  rfl

private theorem f_zero (a) (ha : ¬ IsUnit (gCast (ZMod p) a)) : f ξ s a = 0 := by
  simp [f, MulChar.map_nonunit _ ha]

private abbrev Good (p : Primes) := {w // w ∉ rayS p}

private def rate (w : Good p) : ℂ := ξ (ray p w.val.arithFrob) / (w.val.q : ℂ)^s

variable {s}

private theorem bound (hs : 1 < s.re) (w : Good p) :
    ‖rate ξ s w‖ = (w.val.q : ℝ) ^ (-s.re) := by
  rw [rate, norm_div, Complex.norm_natCast_cpow_of_re_ne_zero _ (by linarith),
    (ξ.isOfFinOrder (isOfFinOrder_of_finite (ray p w.val.arithFrob))).norm_eq_one,
    Real.rpow_neg (by positivity), one_div]

private theorem rate_ne (hs : 1 < s.re) (w : Good p) : 1 - rate ξ s w ≠ 0 := by
  have : ‖rate ξ s w‖ < 1 := by
    rw [bound ξ hs]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast w.val.one_lt_q) (by linarith)
  exact sub_ne_zero.mpr (fun h => by rw [←h, norm_one] at this; exact lt_irrefl _ this)

open Filter Topology in
private theorem multipliable (hs : 1 < s.re) :
    Multipliable (fun w => (1 - rate ξ s w)⁻¹) := by
  have hu : Summable (fun w => ‖-rate ξ s w‖) := by
    simp_rw [norm_neg, bound ξ hs]
    exact (Euler.Base.summable (ι:=FPlace gField) hs).subtype _
  have h := (Complex.multipliable_one_add_of_summable (summable_norm_iff.mp hu)).hasProd
  have ht := Filter.Tendsto.inv₀ h (tprod_one_add_ne_zero_of_summable (rate_ne ξ hs) hu)
  exact ⟨_, ht.congr (fun _ => (Finset.prod_inv_distrib _).symm)⟩

private abbrev Fiber (p q : Primes) := {w : Good p // w.val.p = q}

private theorem f_rate {q : Primes} {a : Gauss ℤ} (w : Fiber p q)
    (hr : (ray p w.val.val.arithFrob).val = gCast _ a)
    (hn : gNorm a = q.val ^ w.val.val.inertiaDeg ℚ) :
    f ξ s a = rate ξ s w.val := by
  rw [f_eq ξ s _ hr.symm, hn, rate, w.val.val.q_eq_pow ℚ, FPlace.below_rat, w.property]
  rfl

private theorem fiber (hs : 1 < s.re) (q : Primes) :
    ∃ u t d, Shift (f ξ s) q t d ∧ (1-t+d)*u=1 ∧
      HasProd (fun w : Fiber p q => (1-rate ξ s w.val)⁻¹) u := by
  classical
  by_cases h : q = evenPrime ∨ q = p
  · have : IsEmpty (Fiber p q) :=
      ⟨fun w => w.val.property ((mem_rayS _ _).mpr (by rw [w.property]; exact h))⟩
    refine ⟨1, 0, 0, ?_, by simp, by simp⟩
    rcases h with rfl|rfl
    · exact shift_bad _ (fun h => (sound_ref_iff _).mp h rfl)
    · refine shift_zero _ (fun a _ hd => f_zero _ _ _ ?_)
      rw [isUnit_gCast_mod_norm, Nat.coprime_comm, q.prop.coprime_iff_not_dvd]
      simpa using hd

  let w (σ) : Fiber p q :=
    ⟨⟨sheet q σ, by rw [mem_rayS, p_sheet]; exact h⟩, p_sheet ..⟩
  have hq : Sound q := sound_ref _ fun e => h (.inl (Subtype.ext e))
  have hp : ¬ q.val ∣ p.val := fun hd => h (.inr (Subtype.ext
    ((Nat.prime_dvd_prime_iff_eq q.prop p.prop).mp hd)))
  by_cases hi : IsInert q
  · refine ⟨_, _, _, shift_inert _ hi, ?_, hasProd_single (w 1) (fun v hv =>
      (hv (Subtype.ext (Subtype.ext (degree_inert q hi _ v.property).2))).elim)⟩
    have e : f ξ s (-q.val) = rate ξ s (w 1).val :=
      f_rate ξ (w 1) (by rw [key_inert hi hp (w 1).property];simp)
        (by rw [(degree_inert q hi _ (w 1).property).1]; simp)
    rw [e, sub_zero, ←sub_eq_add_neg]
    exact mul_inv_cancel₀ (rate_ne ξ hs _)
  obtain ⟨π,hf⟩ := (split_or_inert hq).resolve_right hi
  have hπ := hf.split
  have b := hf.betaMod hp
  obtain ⟨e1,e2⟩ := key_split hq hi hp
  have y1 := f_rate ξ (s:=s) (a:=π) (w 1) ((congrArg Units.val e1).trans b)
    (by rw [degree_split q hq hi _ (w 1).property, pow_one, hπ.norm])
  have y2 := f_rate ξ (s:=s) (a:=star π) (w qbarConj)
    ((congrArg Units.val e2).trans (by simp [b]))
    (by rw [degree_split q hq hi _ (w qbarConj).property, pow_one, hπ.star.norm])
  have hw (v : Fiber p q) : v ∈ ({w 1, w qbarConj} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact (sheet_cases q _ v.property).imp (fun e => Subtype.ext (Subtype.ext e))
      (fun e => Subtype.ext (Subtype.ext e))
  refine ⟨_, _, _, shift_split _ hπ, ?_, hasProd_prod_of_ne_finset_one
    (fun v hv => (hv (hw v)).elim)⟩
  have ne : w 1 ≠ w qbarConj := fun e =>
    sheet_ne q hq hi (congrArg (fun v : Fiber p q => v.val.val) e)
  rw [Finset.prod_pair ne, y1, y2]
  exact pair (rate_ne ξ hs _) (rate_ne ξ hs _)
where
  pair {x y : ℂ} (hx : 1-x ≠ 0) (hy : 1-y ≠ 0) :
      (1-(x+y)+x*y)*((1-x)⁻¹*(1-y)⁻¹)=1 := by
    rw [← mul_inv, show 1-(x+y)+x*y=(1-x)*(1-y) by ring]
    exact mul_inv_cancel₀ (mul_ne_zero hx hy)

end RaySum

def pour (p : Primes) : Paint (4*p.val) →* GLabel p :=
  (dropLabel (dvd_mul_left ..)).comp (mainGroup _).subtype

open RaySum

theorem ray_euler {p : Primes} (ξ : GLabel p →* ℂ)
    (s L : ℂ) (hs : 1 < s.re)
    (h : HasSum (fun x : Levels (4*p.val) => ξ (pour p x.1) / (gNorm x.2.val : ℂ)^s) L) :
    HasProd (fun w : {w // w ∉ rayS p} =>
      (1 - ξ (ray p w.val.arithFrob) / (w.val.q : ℂ)^s)⁻¹) L := by
  have hh : HasSum (fun a : box univ => f ξ s a) L := by
    refine by_level (4*p.val) _ ?_ (h.congr_fun ?_)
    · intro a ha hn
      refine f_zero _ _ _ (fun hc => hn ?_)
      rw [isUnit_gCast_mod_norm] at *
      exact (gConductor_ref ▸ ha.coprime).mul_right hc
    · intro x
      apply f_eq
      rw [← gMod_cast (dvd_mul_left p.val 4), x.2.property.2]
      rfl
  choose u t d hu using fiber ξ hs
  have h1 := euler (f:=f ξ s) hh.summable u (fun q => ⟨_, _, (hu q).1, (hu q).2.1⟩)
  obtain ⟨L', h'⟩ := multipliable ξ hs
  have h2 : HasProd u L' := ((Equiv.sigmaFiberEquiv (fun w : Good p => w.val.p)).hasProd_iff.mpr
    h').sigma (fun q => (hu q).2.2)
  have e : L' = L := (h2.unique h1).trans hh.tsum_eq
  rw [←e]
  exact h'

@[simp] theorem pour_chip (p : Primes) (g : GalAbs ℚ) :
    pour p (chip _ g) = betaMod p g :=
  dropLabel_betaMod (dvd_mul_left ..) (NeZero.ne _) g

@[simp] theorem pour_star (p : Primes) (x : Paint (4*p.val)) :
    pour p (star x) = star (pour p x) := dropLabel_star _ _

theorem pour_surjective {p : Primes} (hp : p.val ≠ 2) : Function.Surjective (pour p) := by
  intro x
  obtain ⟨g,_,hx⟩ := betaMod_onto (p.prop.coprime_iff_not_dvd.mpr
    (sound_iff.mp (sound_ref p hp))).symm x
  exact ⟨chip _ g,(pour_chip p g).trans hx⟩

theorem pair_paint : ∃ a : Paint 4, a ≠ 1 ∧
    gCast _ (1 + gF) = a.val.val ∧ (Finset.univ : Finset (Paint 4)) = {1,a} := by
  have hm : IsMain (1 + gF) := isMain_ref.mpr (by rw [add_sub_cancel_left])
  obtain ⟨a,ha⟩ : MainAt 4 (1 + gF) := gConductor_ref ▸ hm
  refine ⟨a,fun e => ?_,ha,?_⟩
  · subst a
    have hh : gCast (ZMod 4) gF = 0 := by simpa using ha
    revert hh
    norm_num [QuadraticAlgebra.ext_iff,gF]
    decide
  refine (Finset.eq_univ_iff_forall.mpr ?_).symm
  intro b
  obtain ⟨x,hx⟩ := gCast_mod_surjective 4 b.val.val
  obtain ⟨y,hy⟩ := four_to_F (a:=x) ⟨b,hx⟩
  have r (z : Gd 4) : gCast _ gF * z = 0 ∨ gCast _ gF * z = gCast _ gF := by
    rcases z with ⟨u,v⟩
    simp [QuadraticAlgebra.ext_iff,gF]
    revert u v
    decide
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rw [sub_eq_iff_eq_add.mp hy,map_add,map_one,map_mul] at hx
  rcases r (gCast _ y) with h|h
  · left; exact Subtype.ext (Units.ext (by simp [←hx,h]))
  · right; exact Subtype.ext (Units.ext (by rw [←hx,h,←ha,map_add,map_one,add_comm]))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim
