module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Wheel.Normal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.TateVanishing
import Mathlib.Analysis.Normed.Module.Complemented

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}

open Common Filter
open scoped Topology
open Module

namespace Wheel


variable (p : Nat.Primes) (n : ℕ)

private lemma gamma_root (x : PadicAlgCl p) (hx : x^p.val = 1) :
    gamma p x = x := by
  have h1 : x ^ (p.val ^ 1) = 1 := by rwa [pow_one]
  have cg : (cyc ℚ_[p] p (gamma p)).val = ↑(1 + q p) := by
    apply Subtype.ext
    rw [PadicInt.coe_natCast]
    change chiQp p (gamma p) = _
    rw [chi_gamma,Nat.cast_add,Nat.cast_one]
  rw [cycMod_spec _ h1, ← cyc_toZModPow, cg, map_natCast,ZMod.val_natCast,
    ←pow_eq_pow_mod _ h1,pow_add,pow_one]
  obtain ⟨k,hk⟩ := dvd_q p
  rw [hk,pow_mul,hx,one_pow,mul_one]

private lemma gap (x : Space p) (y : Low p n) :
    ‖y.val‖ ≤ (p.val:ℝ) * ‖delta p n x - y.val‖ := by
  have hp : 0 < (p.val:ℝ) := by exact_mod_cast p.2.pos
  let σ := gamma p ^ (p.val^n)
  let a := y.val.val
  change ‖a‖ ≤ _ * ‖(delta p n x).val - a‖
  by_cases ha : a = 0
  · rw [ha,norm_zero]
    positivity
  have obs := Cp.obstruction (x:=x.val/a) (fun g hg => by
    have h' : g ∈ H' p := sub_H' p (by rw [mem_H,chiQp_apply,hg]; simp)
    rw [smul_div₀',x.property _ h']
    exact congrArg _ (y.val.property g h')) σ (by
      unfold σ
      intro z hz
      generalize p.val ^ n = k
      induction k with
      | zero => rw [pow_zero]; rfl
      | succ k ih => rw [pow_succ']; change gamma p ((gamma p ^ k) z) = z; rw [ih,gamma_root p z hz])
  have low : σ • a = a := by
    have t := delta_val p n y.val
    rw [(mem_low p n y.val).mp y.property] at t
    exact sub_eq_zero.mp t.symm
  rw [smul_div₀',low,←sub_div, dist_eq_norm, div_sub_one ha, norm_div,
    le_div_iff₀ (norm_pos_iff.mpr ha), inv_mul_le_iff₀ hp] at obs
  rw [delta_val]
  exact obs

abbrev Tail := (High p n).topologicalClosure

lemma tail_bound (x : Tail p n) :
    ‖x.val‖ ≤ (p.val : ℝ)^3 * ‖delta p n x.val‖ := by
  obtain ⟨y,h⟩ := ax p n x.val
  have g : ‖y.val‖ ≤ (p.val:ℝ) * ‖x.val - y.val‖ := by
    have c : IsClosed {z | ‖y.val‖ ≤ (p.val:ℝ) * ‖z - y.val‖} :=
      isClosed_le continuous_const (by fun_prop)
    apply closure_minimal (s := (High p n : Set _)) _ c x.property
    rintro _ ⟨w,rfl⟩
    exact gap p n w y
  have hp : (1:ℝ) ≤ p.val := by exact_mod_cast p.2.one_lt.le
  have hx := IsUltrametricDist.norm_add_le_max (x.val-y.val) y.val
  rw [sub_add_cancel] at hx
  rw [pow_succ',mul_assoc]
  refine hx.trans (le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity)))
  exact max_le (le_mul_of_one_le_left (norm_nonneg _) hp) g

lemma complementary : IsCompl (Low p n) (Tail p n) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro x xl xt
    have := tail_bound p n ⟨x,xt⟩
    change ‖x‖ ≤ _ * ‖delta p n x‖ at this
    rwa [(mem_low ..).mp xl, norm_zero,mul_zero,norm_le_zero_iff] at this
  · have c := Submodule.isClosed_sup_finiteDimensional (Tail p n) (Low p n)
      (High p n).isClosed_topologicalClosure
    rw [sup_comm] at c
    rw [codisjoint_iff,eq_top_iff]
    intro x _
    exact closure_minimal (show Low p n ⊔ High p n ≤ Low p n ⊔ Tail p n
      from sup_le_sup le_rfl (High p n).le_topologicalClosure) c (dense_sup p n x)

lemma delta_surj (x : Tail p n) : ∃ y : Tail p n, delta p n y.val = x.val := by
  let f := (delta p n).comp (Tail p n).subtypeL
  have c : IsClosed (Set.range f) :=
    (f.antilipschitz_of_bound (K := ⟨(p.val:ℝ)^3, by positivity⟩) (tail_bound p n)).isClosed_range
      f.uniformContinuous
  change x.val ∈ Set.range f
  refine closure_minimal (s := (High p n : Set _)) ?_ c (show x.val ∈ closure (High p n : Set _) from x.property)
  rintro _ ⟨z,rfl⟩
  have hz : z ∈ Low p n ⊔ Tail p n := by rw [(complementary p n).sup_eq_top]; trivial
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hz
  refine ⟨⟨b,hb⟩,?_⟩
  change delta p n b = delta p n (a+b)
  rw [map_add,(mem_low ..).mp ha,zero_add]

lemma split : Submodule.IsTopCompl (Low p n) (Tail p n) :=
  Submodule.IsCompl.isTopCompl_of_isClosed (complementary p n)
    (Low p n).closed_of_finiteDimensional (High p n).isClosed_topologicalClosure

def cut := Submodule.projectionOntoL _ _ (split p n)

lemma cut_low (x : Low p n) : cut p n x.val = x :=
  Submodule.projectionOntoL_apply_left _ _

lemma cut_surj : Function.Surjective (cut p n) :=
  fun x => ⟨_,cut_low p n x⟩

lemma cut_zero (x) : cut p n x = 0 ↔ x ∈ Tail p n :=
  Submodule.projectionOntoL_apply_eq_zero_iff _

lemma cut_delta (x) : cut p n (delta p n x) = 0 :=
  (cut_zero ..).mpr ((High p n).le_topologicalClosure ⟨_,rfl⟩)

lemma cut_zero_iff (x) : cut p n x = 0 ↔ ∃ y, delta p n y = x := by
  constructor
  · intro h
    obtain ⟨y,hy⟩ := delta_surj p n ⟨x,(cut_zero ..).mp h⟩
    exact ⟨_,hy⟩
  · rintro ⟨_,rfl⟩; exact cut_delta ..

lemma delta_S (x) : delta p n (S p x) = S p (delta p n x) := by
  change (S p ^ _) (S p x) - _ = S p (_ - x)
  rw [map_sub]
  congr 1
  change (_ * S p) x = (S p * _) x
  rw [←pow_succ,←pow_succ']

def lowS : Low p n →L[ℚ_[p]] Low p n :=
  (S p).restrict (by
    intro x hx
    rw [mem_low,delta_S,(mem_low ..).mp hx,map_zero])

lemma cut_S (x) : cut p n (S p x) = lowS p n (cut p n x) := by
  obtain ⟨y,e⟩ := (cut_zero_iff p n (x - (cut p n x).val)).mp (by rw [map_sub,cut_low,sub_self])
  have h := cut_delta p n (S p y)
  rw [delta_S,e,map_sub,map_sub] at h
  rw [sub_eq_zero.mp h]
  exact cut_low _ _ (lowS p n (cut p n x))

def tailS : Tail p n →L[ℚ_[p]] Tail p n :=
  (S p).restrict (by
    intro x hx
    rw [← cut_zero, cut_S, (cut_zero ..).mpr hx,map_zero])

lemma tail_pow (k : ℕ) (x) : ((tailS p n ^ k) x).val = (S p ^ k) x.val := by
  induction k with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ k ih =>
    rw [pow_succ',pow_succ']
    exact congrArg (S p) ih

lemma tail_norm (k : ℕ) (x) : ‖(tailS p n ^ k) x‖ = ‖x‖ := by
  change ‖((tailS p n ^ k) x).val.val‖ = ‖x.val.val‖
  rw [tail_pow,pow_S]
  simpa using (isometry_smul (Cp p) (gamma p ^ k)).dist_eq x.val.val 0

lemma tail_delta (x) :
    ((tailS p n ^ (p.val ^ n) - 1) x).val = delta p n x.val :=
  congrArg (· - x.val) (tail_pow p n _ x)

lemma tail_invert :
    let T := tailS p n ^ (p.val ^ n) - 1
    Function.Bijective T ∧ ∀ x, ‖x‖ ≤ (p.val : ℝ)^3 * ‖T x‖ := by
  intro T
  have b x : ‖x‖ ≤ (p.val : ℝ)^3 * ‖T x‖ := by
    have := tail_bound p n x
    rw [← tail_delta] at this
    exact this
  refine ⟨⟨(T.antilipschitz_of_bound (K:=⟨_,?_⟩) b).injective, fun x => ?_⟩, b⟩
  · positivity
  · obtain ⟨y,h⟩ := delta_surj p n x
    exact ⟨y, Subtype.ext ((tail_delta ..).trans h)⟩

lemma base_division (x : Space p) :
    ∃ a : ℚ_[p], ∃ y : Space p, x.val =
      a • (1: Cp p) + (gamma p • y.val - y.val) := by
  let v : Space p := ⟨1, fun _ _ => smul_one _⟩
  let z : Low p 0 := ⟨v,(mem_low ..).mpr (Subtype.ext (by
    rw [delta_val]
    change _ • (1:Cp p) - 1 = 0
    rw [smul_one,sub_self]))⟩
  have nz : z ≠ 0 := by
    intro h
    exact one_ne_zero (show (1:Cp p) = 0 from
      congrArg (fun t : Low p 0 => t.val.val) h)
  have dim : finrank ℚ_[p] (Low p 0) = 1 :=
    (finrank_eq_card_basis (normal_low p 0).choose).trans (by rw [ZMod.card,pow_zero])
  obtain ⟨a,ha⟩ := (finrank_eq_one_iff_of_nonzero' z nz).mp dim (cut p 0 x)
  obtain ⟨y,hy⟩ := (cut_zero_iff p 0 (x - (a • z).val)).mp
    (by rw [map_sub,cut_low,ha,sub_self])
  refine ⟨a,y,?_⟩
  have t := congrArg Subtype.val hy
  rw [delta_val,pow_zero,pow_one] at t
  rw [t]
  exact (add_sub_cancel ..).symm

lemma base_indep (y : Space p) (a : ℚ_[p])
    (h : gamma p • y.val - y.val = a • (1:Cp p)) : a = 0 := by
  let v : Space p := ⟨1, fun _ _ => smul_one _⟩
  have hx : delta p 0 y = a • v := Subtype.ext (by
    rw [delta_val,pow_zero,pow_one,h]
    rfl)
  have low : v ∈ Low p 0 := (mem_low ..).mpr (Subtype.ext (by
    rw [delta_val]
    change _ • (1:Cp p) - 1 = 0
    rw [smul_one,sub_self]))
  have t : a • v = 0 :=
    Submodule.disjoint_def.mp (complementary p 0).disjoint _
      (Submodule.smul_mem _ a low) ((High p 0).le_topologicalClosure ⟨y,hx⟩)
  exact (smul_eq_zero.mp (show a • (1:Cp p) = 0 from congrArg Subtype.val t)).resolve_right
    one_ne_zero

end Wheel
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
