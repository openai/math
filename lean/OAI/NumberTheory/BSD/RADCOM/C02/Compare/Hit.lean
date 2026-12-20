module
public import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Trade

/-!
# Controlling local hits

Using speed of dawn convergence of distances,
each matrix hit with meter subtracted lies between the stamp
of its port and that plus a score cap.
-/

open OAI.NumberTheory.RankCircuits Filter Topology
open Asymptotics

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open Dusk

variable {S : Scene}

lemma Dusk.dist_drift (p : Nat.Primes) {x y : S.Site} {d} (h : Scene.Step x y d)
    {f : ℕ+ → ℝ} (hf : f =O[atTop] fun t => Real.log (t : ℝ)) :
    Tendsto (fun i => |i.q.dist x y - d| * f ⟨i.t, i.pos⟩) (dawn S p) (𝓝 0) := by
  classical
  have ht : Tendsto (fun i => (⟨i.t, i.pos⟩ : ℕ+)) (dawn S p) atTop :=
    tendsto_atTop.2 fun b => (tendsto_t S p).eventually (eventually_ge_atTop b.val)
  have hz : (fun i => |i.q.dist x y - d|) =O[dawn S p] (fun i => i.q.dist x y - d) :=
    isBigO_norm_left.mpr (isBigO_refl ..)
  refine (hz.mul (hf.comp_tendsto ht)).trans_tendsto ?_
  refine tendsto_dawn S p (.of_forall fun _ u hu => ?_)
  obtain ⟨w,hw,hw'⟩ := hu.width {x,y} (by simp)
  simp_rw [← QPrice.dist_eq] at hw hw'
  obtain rfl : d = w := tendsto_nhds_unique (hu.step h) hw
  exact hw'

lemma Dusk.pack_le_coin {p : Nat.Primes} {A : Type} [CommRing A] [Algebra (Cp p) A]
    {x y : ∀ i : State S p, Aero.Asset i.market A}
    {r : State S p → ℝ} {b : ℝ} (h : Tendsto r (dawn S p) (𝓝 b))
    (h' : ∀ᶠ i in dawn S p, x i ≤ y i + Aero.coin (r i)) :
    pack x ≤ pack y + cash b := by
  rw [← pack_coin_lim h, ← pack_add]
  exact pack_mono h'

lemma Dusk.pack_le_soft {p : Nat.Primes} {A : Type} [CommRing A] [Algebra (Cp p) A]
    {x y : ∀ i : State S p, Aero.Asset i.market A}
    {r : State S p → ℝ} (h : Tendsto r (dawn S p) (𝓝 0))
    (h' : ∀ᶠ i in dawn S p, x i ≤ y i + Aero.coin (r i)) :
    pack x ≤ pack y := by
  simpa using pack_le_coin h h'

variable {α : Type}

namespace Charge.Card

variable {K : Type} [Field K] {C : Card K}

lemma Good.dusk_ctrl (h : C.Good) (v : FinPlace K) (x : α → C.X)
    {p q : S.Site} {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r)
    (hd : Scene.Step p q (s * C.H)) :
    stamp S v.1 q x ≤ C.dusk v x p q s r ∧
    C.dusk v x p q s r ≤ stamp S v.1 q x + cash (r * C.Δ) := by
  obtain ⟨m,hm⟩ := h.inner (.fin v.2)
  have ht := dist_drift v.1 hd h.col_poly
  constructor
  · have hlim := ht.add
      ((tendsto_const_nhds (x := 1 * m)).div_atTop (tendsto_t_real S v.1))
    rw [add_zero] at hlim
    refine Dusk.pack_le_soft hlim (.of_forall fun i => ?_)
    exact (hm i.pf x ⟨_,i.pos⟩ p q _ _ _ hs hr le_rfl).1
  · have hlim := ht.add_const (r * C.Δ)
    rw [zero_add] at hlim
    refine Dusk.pack_le_coin hlim (.of_forall fun i => ?_)
    exact (hm i.pf x ⟨_,i.pos⟩ p q _ _ _ hs hr le_rfl).2

lemma Good.dusk_eq (h : C.Good) (hΔ : C.Δ = 0) (v : FinPlace K) (x : α → C.X)
    {p q : S.Site} {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r)
    (hd : Scene.Step p q (s * C.H)) :
    C.dusk v x p q s r = stamp S v.1 q x := by
  obtain ⟨l,u⟩ := h.dusk_ctrl v x hs hr hd
  rw [hΔ, mul_zero, map_zero, add_zero] at u
  exact le_antisymm u l

end Charge.Card

namespace CT.Play
open Fan

lemma hit_dist {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (o d : Base) :
    dist (a • (o + b • d)) (a • o) = a * b * ‖d‖ := by
  rw [dist_eq_norm, ← smul_sub, add_sub_cancel_left, smul_smul, norm_smul,
    Real.norm_of_nonneg (mul_nonneg ha hb)]

lemma hit_eq_tell {F M A} (c : Camp F M A) {s k : ℝ}
    (hs : 0 < s) (hk : 0 < k)
    {C : Charge.Card F} (h : C.Good) (hΔ : C.Δ = 0)
    (o : Base) {d : Base} (hd : ‖d‖ = C.H) (x : α → C.X) :
    hit c s k o d C x = tell c s o x := by
  refine ext fun l v =>
    h.dusk_eq hΔ _ _ (mul_nonneg (factor_pos hs l).le (cut_pos hk l).le)
      (factor_pos hs l).le ?_
  rw [← hd, ← hit_dist (factor_pos hs l).le (cut_pos hk l).le o]
  exact .apt ..

end CT.Play
end OAI.NumberTheory.BSD.RADCOM
