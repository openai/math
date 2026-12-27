module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Wheel.Step.Quiet.Quiet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Rotor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Shoal.Splice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RelativeFinite

/-!
# Selmer presentations on a wheel

Relation ideals in Z_p[X]; subfield and norm quotients.
Which ideals occur will be decided using primitive components.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Polynomial _root_.Function Function

namespace BSD.P8
open Common GS Shoal Smolder

attribute [local instance_reducible] AddMonoid.End
attribute [local instance] AV.fg

namespace Rotor
variable {p : Nat.Primes} {G : AV ℚ} {r : Rotor p (G.SelPri p)}

theorem sel_turn_p (r : Rotor p (G.SelPri p)) (x : G.SelPri p) :
    r.turn p.val x = p.val • x := by
  rw [map_natCast]
  rfl

theorem Cycled.saturated (h : r.Cycled) :
    Saturated r.walls ↔ NoP G.Sha p := by
  rw [Saturated,←h.surjective_iff]
  simp_rw [Surjective,r.sel_turn_p]
  constructor
  · exact G.noP_sha_of_div p
  · intro hs x
    simpa only [pow_one] using G.selPri_div p hs 1 x

theorem Cycled.positive (h : r.Cycled) (ht : NoP (G.pts ℚ) p) (hr : G.rank ≠ 0) :
    index r.walls = 0 := by
  rw [index,h.card]
  cases finite_or_infinite (G.SelPri p) with
  | inl hfin => exact (hr (G.rank_zero_of_finite_selPri p ht)).elim
  | inr hinf => exact Nat.card_eq_zero_of_infinite

theorem Cycled.zero (h : r.Cycled) (ht : NoP (G.pts ℚ) p) (hr : G.rank = 0) :
    index r.walls = Nat.card (G.ShaPrimary p) := by
  rw [index,h.card]
  exact Nat.card_congr (Equiv.ofBijective _ (G.selObsPri_bijective p ht hr))

theorem Cycled.level (h : r.Cycled) (ht : NoP (G.pts ℚ) p) :
    index (ad r.walls p.val) = p.val ^ G.rank * Nat.card (ntors G.Sha p) := by
  have e : K (r.turn p.val) = ntors (G.SelPri p) p :=
    AddSubgroup.ext (fun x => by rw [inK,r.sel_turn_p]; rfl)
  rw [index,h.card_kernel,e,G.card_ntors_selPri p (Slice.lev_le_pri p) ht,
    G.card_selLev_noP p (Slice.lev_le_pri p) ht]
  rfl

theorem Cycled.positive_primitive (h : r.Cycled) (ht : NoP (G.pts ℚ) p) (hr : G.rank ≠ 0)
    {n : ℕ} (hn : PP p n) (hf : fac p n ∈ r.walls) :
    r.walls = line (fac p n) ∧ NoP G.Sha p ∧ G.rank = n.totient := by
  have eq := index_inj hn hf (line_le.mp le_rfl)
    ((h.positive ht hr).trans (index_line hn).symm)
  have hs : NoP G.Sha p := h.saturated.mp (by
    rw [eq]
    intro g hg
    exact mem_line.mpr (((fac_prime hn).dvd_or_dvd (mem_line.mp hg)).resolve_left (not_fac_p hn)))
  have := hs.lev_subsingleton
  refine ⟨eq,hs,pow_right_strictMono₀ p.prop.one_lt |>.injective ?_⟩
  rw [←index_p hn,both,←eq,h.level ht,Nat.card_unique,mul_one]

end Rotor

namespace Wheel

variable {E : AV ℚ} {n m : ℕ} [NeZero n] [NeZero m]
  {W : Wheel E n} {V : Wheel E m} (L : Step W V)
  {P : Biext E.toGS E.toGS} {p : Nat.Primes}

def rotor (W : Wheel E n) (p : Nat.Primes) : Rotor p (W.S p) where
  wind := W.σ p ^ (n-1)
  primary := W.X.pri_selPri

abbrev J (W : Wheel E n) (p : Nat.Primes) := (W.rotor p).walls

theorem wind_period (W : Wheel E n) (p : Nat.Primes) :
    (W.rotor p).wind ^ n = 1 := by
  change (_ ^ (n-1)) ^ n = _
  rw [←pow_mul,mul_comm,pow_mul,W.σ_pow,one_pow]

theorem mem_J : T p n ∈ W.J p := by
  change (W.rotor p).turn (T p n) = 0
  rw [T,map_sub,map_one,map_pow,Rotor.turn_X,wind_period,sub_self]

theorem wind_left (W : Wheel E n) (p : Nat.Primes) (k : ℕ) :
    W.σ p ^ k * (W.rotor p).wind ^ k = 1 := by
  change _ * ((W.σ p) ^ (n-1)) ^ _ = _
  rw [←pow_mul,←pow_add,←one_add_mul,Nat.add_sub_of_le (show 1 ≤ n from NeZero.pos n),pow_mul,W.σ_pow,one_pow]

theorem wind_right (W : Wheel E n) (p : Nat.Primes) (k : ℕ) :
    (W.rotor p).wind ^ k * W.σ p ^ k = 1 := by
  rw [←wind_left W p k]
  change ((W.σ p) ^ (n-1)) ^ _ * _ = _ * ((W.σ p) ^ (n-1)) ^ _
  rw [←pow_mul,←pow_add,add_comm,pow_add]

theorem wind_fixed (k : ℕ) (x : W.S p) :
    ((W.rotor p).wind ^ k) x = x ↔ (W.σ p ^ k) x = x := by
  constructor <;> intro h
  · nth_rw 1 [←h]; rw [←mul_op,wind_left]; rfl
  · nth_rw 1 [←h]; rw [←mul_op,wind_right]; rfl

theorem turn_T (k : ℕ) (x : W.S p) :
    (W.rotor p).turn (T p k) x = 0 ↔ (W.σ p ^ k) x = x := by
  rw [T,map_sub,map_pow,map_one,Rotor.turn_X,diff,sub_eq_zero,wind_fixed]

namespace Step

def rotorA (p : Nat.Primes) : Rotor p (L.SA p) where
  wind := L.ρ p ^ (n-1)
  primary := L.A.pri_selPri

abbrev JA (p : Nat.Primes) := (L.rotorA p).walls

def relNorm (p : Nat.Primes) : RingOf p := ∑ i ∈ Finset.range L.degree, (Polynomial.X ^ m) ^ i

theorem prime_degree (eq : n = m * p.val) : L.degree = p.val :=
  Nat.eq_of_mul_eq_mul_right (NeZero.pos m) (by rw [L.degree_mul,mul_comm]; exact eq)

theorem prime_norm (c : Stage W p) (eq : n = m * p.val) :
    L.relNorm p = fac p n := by
  rw [relNorm,L.prime_degree eq]
  exact (fac_mul (c.down L).order).symm.trans (congrArg _ eq.symm)

private theorem rev {R : Type*} [Ring R] (a b : R) (h : a * b = 1)
    (d : ℕ) (ha : a ^ d = 1) :
    ∑ i ∈ Finset.range d, b ^ i = ∑ i ∈ Finset.range d, a ^ i := by
  have step (k : ℕ) : a ^ k * ∑ i ∈ Finset.range k, b ^ i =
      (∑ i ∈ Finset.range k, a ^ i) * a := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [geom_sum_succ,Finset.sum_range_succ,mul_add,mul_one,add_mul,pow_succ,
        mul_assoc,←mul_assoc a,h,one_mul,ih]
  have := geom_sum_mul a d
  rw [ha,sub_self,mul_sub,mul_one,sub_eq_zero] at this
  simpa only [ha,one_mul,this] using step d

theorem turn_norm (x : W.S p) :
    (W.rotor p).turn (L.relNorm p) x = L.up p (L.pushS p x) := by
  rw [relNorm,map_sum]
  simp_rw [map_pow,Rotor.turn_X]
  rw [rev _ _ (W.wind_left p m) _ (by rw [←pow_mul,mul_comm,L.degree_mul,W.σ_pow]),L.up_push]

variable {L}

theorem Hushed.norm_slice (h : L.Hushed) (s : L.Sound) (c : Stage W p) :
    (W.rotor p).Slice (L.rotorA p) (L.inA p) (L.relNorm p) :=
  ⟨L.inA_pow _, L.inj_inA c, fun x => by
    rw [turn_norm,map_eq_zero_iff _ (L.inj_up s c)]
    exact h.exact_trace p x⟩

theorem Calm.slice (h : L.Calm p) (s : L.Sound) (c : Stage W p) :
    (W.rotor p).Slice (V.rotor p) (L.up p) (T p m) := by
  refine ⟨fun x => ?_, L.inj_up s c, fun x => (turn_T _ _).trans (h.fixed x)⟩
  have e : (((W.rotor p).wind ^ 1) ((W.σ p ^ 1) (L.up p (((V.rotor p).wind ^ 1) x)))) =
      ((W.rotor p).wind ^ 1) (L.up p x) := by
    rw [←L.up_pow,←mul_op,wind_left]; rfl
  rw [←mul_op,wind_right] at e
  simp only [pow_one] at e
  exact e

theorem Calm.clear (h : L.Calm p) (s : L.Sound) (c : Stage W p) :
    L.Clear p ↔ T p m ∈ W.J p := by
  change _ ↔ (W.rotor p).turn _ = 0
  rw [DFunLike.ext_iff]
  exact forall_congr' (fun x => ((h.slice s c).exact x).symm)

end Step

theorem cycled (s : W.absolute.Sound) (c : Stage W p) (h : W.absolute.Calm p) (hs : NoP E.Sha p)
    (hr : E.rank = 1) : (W.rotor p).Cycled := by
  have e := (c.down W.absolute).card_bottom hs
  change _ = _ ^ E.rank at e
  rw [hr,pow_one] at e
  have hcyc := CyclicOf.mk p.prop.ne_zero (isAddCyclic_of_prime_card e) e
  obtain ⟨w,hw⟩ := QModZ.dual_surjective
    ((W.absolute.up p).comp (ntors _ p).subtype)
    ((W.absolute.inj_up s c).comp Subtype.val_injective) hcyc.embed
  refine ⟨w,Rotor.guides_of_detects c.order (W.wind_period p) ?_⟩
  intro x hx hp hxw
  obtain ⟨y,rfl⟩ := (h.fixed x).mp ((wind_fixed 1 x).mp (by rw [pow_one,hx]))
  rw [←map_nsmul,map_eq_zero_iff _ (W.absolute.inj_up s c)] at hp
  have e : (⟨y,hp⟩ : ntors _ p) = 0 := hcyc.injective_embed (by rw [map_zero,←hw]; exact hxw)
  rw [show y = 0 from Subtype.ext_iff.mp e,map_zero]

end Wheel
end BSD.P8

end OAI.NumberTheory.BirchSwinnertonDyer
