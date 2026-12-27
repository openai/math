module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub.Pull
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Recognition

/-!
# Calculus of arrows

This file works with the actual enamel. Arrows are preserved by
composition, lengths are priced by pitches, and coset representatives
can be changed.
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD BSD.P3 BSD.P3.Timepiece BSD.Common.Hodge
open BSDSpec.Timepiece.Recognition
open WeilGroup Cyc Hub

variable {p : Nat.Primes} {W : Subgroup (WeilGroup p)} {f g : WeilGroup p}
  {H K U : Level p} {σ : J p}

namespace BSD.P3.Timepiece.Hub

abbrev Cross (W : Subgroup (WeilGroup p)) (g : WeilGroup p) (H K : Level p) :=
  Arrow (enamel p) W g H K

abbrev spanDeg (g : WeilGroup p) (H K : Level p) :=
  BSDSpec.Timepiece.Recognition.degree (enamel p) g H K

abbrev twist (g : WeilGroup p) (x : Tilt p) : Tilt p := (enamel p).twist g x

/-- W contains the cyclotomic kernel. -/
def Admits (W : Subgroup (WeilGroup p)) : Prop :=
  ∀ g, gal g • (epsilon p).val = (epsilon p).val → g ∈ W

lemma Admits.of_χ (hw : Admits W) (h : χ g = 1) : g ∈ W := by
  -- via param
  have e := param_smul g
  rw [h] at e
  change gal g • (epsilon p - 1) = epsilon p - 1 at e
  rw [smul_sub, smul_one, sub_left_inj] at e
  exact hw g (congrArg Subtype.val e)

lemma Admits.mem (hw : Admits W) (σ : J p) : σ.val ∈ W :=
  hw.of_χ (mem_J.mp σ.property).2

lemma Admits.mem_anchor (hw : Admits W) : anchor p ∈ W :=
  hw.of_χ (χ_anchor p)

lemma cross_iff :
    Cross W g H K ↔ g ∈ W ∧ g.deg ≤ 0 ∧ K ≤ turn g H := by
  constructor
  · intro h
    refine ⟨h.acts,h.negative,fun σ hσ => mem_turn.mpr ?_⟩
    obtain ⟨τ,hτ,e⟩ := h.restricts _ hσ
    have ee : adj g⁻¹ σ = τ := Subtype.ext (by rw [adj_val, inv_inv]; exact e)
    rwa [ee]
  · rintro ⟨ha,hn,hl⟩
    refine ⟨ha,hn,?_⟩
    intro σ hσ
    refine ⟨adj g⁻¹ σ, mem_turn.mp (hl hσ), ?_⟩
    change _ = (adj g⁻¹ _).val
    rw [adj_val, inv_inv]

lemma cross_one (W : Subgroup (WeilGroup p)) (h : K ≤ H) :
    Cross W 1 H K :=
  cross_iff.mpr ⟨one_mem _, by simp, by rwa [turn_one]⟩

lemma cross_turn (hg : g ∈ W) (hn : g.deg ≤ 0) (H : Level p) :
    Cross W g H (turn g H) :=
  cross_iff.mpr ⟨hg,hn,le_rfl⟩

lemma Admits.cross_adj (hw : Admits W) (σ : J p) (H : Level p) :
    Cross W σ.val H (turn σ.val H) :=
  cross_turn (hw.mem σ) σ.property.1.le H

lemma Admits.cross_stable (hw : Admits W) (h : Stable H σ.val) :
    Cross W σ.val H H := by
  have := hw.cross_adj σ H
  rwa [h.turn] at this

lemma Admits.cross_mem (hw : Admits W) (h : σ ∈ H) :
    Cross W σ.val H H :=
  hw.cross_stable (stable_mem h)

lemma deg_anchor_pow (p : Nat.Primes) (n : ℕ) :
    (anchor p ^ n).deg = -(n:ℤ) := by rw [deg_pow, deg_anchor, mul_neg_one]

lemma Admits.cross_pow (hw : Admits W) (n : ℕ) (H : Level p) :
    Cross W (anchor p ^ n) H (turn (anchor p ^ n) H) :=
  cross_turn (pow_mem hw.mem_anchor _) (by rw [deg_anchor_pow]; omega) H

lemma Admits.cross_anchor (hw : Admits W) (H : Level p) :
    Cross W (anchor p) H (turn (anchor p) H) :=
  cross_turn hw.mem_anchor (by rw [deg_anchor]; omega) H

lemma spanDeg_eq (h : K ≤ turn g H) :
    spanDeg g H K = (p : ℕ) ^ (-g.deg).toNat * rel (turn g H) K := by
  rw [rel_eq h, idx_turn]; rfl

lemma spanDeg_turn (g : WeilGroup p) (H : Level p) :
    spanDeg g H (turn g H) = (p : ℕ) ^ (-g.deg).toNat := by
  rw [spanDeg_eq le_rfl, rel_eq le_rfl, Nat.div_self (idx_pos _), mul_one]

lemma spanDeg_one (h : K ≤ H) :
    spanDeg 1 H K = rel H K := by
  rw [spanDeg_eq (by rwa [turn_one]), turn_one]; simp

lemma twist_eq (hn : g.deg ≤ 0) (x : Tilt p) :
    twist g x = (gal g • x) ^ ((p : ℕ) ^ (-g.deg).toNat) := by
  have e : ((-g.deg).toNat : ℤ) = -g.deg := by omega
  change ((frobeniusEquiv (Tilt p) p) ^ (-g.deg)) _ = _
  conv_lhs => rw [← e, zpow_natCast, ← iterateFrobeniusEquiv_eq_pow]
  rfl

lemma twist_anchor_pow (x : Tilt p) (n : ℕ) :
    twist (anchor p ^ n) x = (gal (anchor p ^ n) • x) ^ ((p : ℕ) ^ n) := by
  rw [twist_eq (by rw [deg_anchor_pow]; omega), deg_anchor_pow, neg_neg, Int.toNat_natCast]

lemma twist_deg_zero (h : g.deg = 0) (x : Tilt p) :
    twist g x = gal g • x := by rw [twist_eq h.le, h]; simp

lemma twist_one (x : Tilt p) : twist 1 x = x := by
  rw [twist_deg_zero (by simp), map_one, one_smul]

lemma twist_mul (hf : f.deg ≤ 0) (hg : g.deg ≤ 0) (x : Tilt p) :
    twist (f*g) x = twist f (twist g x) := by
  rw [twist_eq (by rw [deg_mul]; exact add_nonpos hf hg), twist_eq hf, twist_eq hg,
    smul_pow', ← pow_mul, map_mul, mul_smul, ← pow_add, deg_mul, neg_add_rev,
    Int.toNat_add (by omega) (by omega)]

end BSD.P3.Timepiece.Hub

namespace BSDSpec.Timepiece.Recognition.Arrow

lemma mem (h : Cross W g H K) : g ∈ W := h.acts
lemma deg (h : Cross W g H K) : g.deg ≤ 0 := h.negative
lemma le (h : Cross W g H K) : K ≤ turn g H := (cross_iff.mp h).2.2

lemma mul (hf : Cross W f K U) (hg : Cross W g H K) : Cross W (f*g) H U := by
  rw [cross_iff, deg_mul, turn_mul]
  exact ⟨mul_mem hf.mem hg.mem, add_nonpos hf.deg hg.deg, hf.le.trans (turn_mono _ hg.le)⟩

lemma positive (h : Cross W g H K) : 0 < spanDeg g H K := by
  rw [spanDeg_eq h.le]
  exact mul_pos (pow_pos p.2.pos _) (rel_pos ..)

lemma price (h : Cross W g H K) :
    (spanDeg g H K : ℝ) * pitch K = (p : ℝ)^(-g.deg) * pitch H := by
  have e : ((-g.deg).toNat : ℤ) = -g.deg := by have := h.deg; omega
  rw [← e, zpow_natCast, spanDeg_eq h.le, Nat.cast_mul, Nat.cast_pow, mul_assoc,
    mul_comm _ (pitch K), pitch_mul_rel h.le, pitch_turn]

lemma product (hf : Cross W f K U) (hg : Cross W g H K) :
    spanDeg (f*g) H U = spanDeg f K U * spanDeg g H K := by
  apply Nat.cast_injective (R := ℝ)
  apply mul_right_cancel₀ (pitch_pos U).ne'
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast p.2.pos.ne'
  rw [(hf.mul hg).price, Nat.cast_mul, mul_comm (spanDeg f K U : ℝ), mul_assoc _ _ (pitch U),
    hf.price, mul_left_comm _ _ (pitch K), hg.price, deg_mul, neg_add, zpow_add₀ hp, mul_assoc]

lemma twist_stage (h : Cross W g H K) {x : Tilt p} (hx : x ∈ stage H) :
    twist g x ∈ stage K := by
  rw [twist_eq h.deg]
  exact pow_mem (stage_anti h.le (stage_smul g hx)) _

lemma twist_order (h : Cross W g H K) {n : ℤ} {x : Tilt p} (hx : Order H n x) :
    Order K ((spanDeg g H K) * n) (twist g x) := by
  have ho := order_smul g hx
  rw [order_valp, pitch_turn] at ho
  rw [twist_eq h.deg, order_valp, (valp p).map_pow, ho, ← WithTop.coe_nsmul, nsmul_eq_mul,
    Int.cast_mul, Int.cast_natCast, spanDeg_eq h.le, Nat.cast_mul]
  have e : pitch H = pitch K * rel (turn g H) K := by
    rw [pitch_mul_rel h.le, pitch_turn]
  rw [e]
  congr 1
  ring

end BSDSpec.Timepiece.Recognition.Arrow

namespace BSDSpec.Timepiece.Recognition.Diagram

variable {R : Type*} [CommRing R] (D : Diagram (enamel p) W R)

lemma id_actual (H : Level p) (x) : D.φ 1 H H x = x :=
  D.trivial (one_mem H) x

lemma coset (hw : Admits W) (h : Cross W g H K) (hσ : σ ∈ H) (x) :
    D.φ (g * σ.val) H K x = D.φ g H K x := by
  exact (D.composition (hw.cross_mem hσ) h x).trans (congrArg _ (D.trivial hσ x))

/-- Commuting past a central power. Here c could be e.g. a sufficiently divisible
power of the anchor. -/
lemma square (hw : Admits W) (h : Cross W g H K) {c : WeilGroup p} (hc : c ∈ W)
    (hn : c.deg ≤ 0) (hH : Central H c) (hK : Stable K c) (x) :
    D.φ c K K (D.φ g H K x) = D.φ g H K (D.φ c H H x) := by
  have a := cross_turn hc hn H
  have b := cross_turn hc hn K
  rw [hH.stable.turn] at a
  rw [hK.turn] at b
  obtain ⟨σ,hσ,e⟩ := hH g
  rw [← D.composition h b, ← D.composition a h, e]
  exact D.coset hw (h.mul a) hσ x

end BSDSpec.Timepiece.Recognition.Diagram

namespace BSD.P3.Timepiece.Hub

/-- Generate all arrows from changes of level, degree-zero action and a chosen Frobenius. -/
lemma generate (hw : Admits W) (P : WeilGroup p → Level p → Level p → Prop)
    (mul : ∀ {f g H K U}, Cross W f K U → Cross W g H K → P f K U → P g H K → P (f*g) H U)
    (one : ∀ {H K}, K ≤ H → P 1 H K)
    (weigh : ∀ {g}, g ∈ W → g.deg = 0 → ∀ H, P g H (turn g H))
    (frobenius : ∀ H, P (anchor p) H (turn (anchor p) H)) {g H K}
    (h : Cross W g H K) : P g H K := by
  suffices P g H (turn g H) from one_mul g ▸
    mul (cross_one W h.le) (cross_turn h.mem h.deg H) (one h.le) this
  have hp (n : ℕ) : P (anchor p ^ n) H (turn (anchor p ^ n) H) := by
    induction n with
    | zero => rw [pow_zero, turn_one]; exact one le_rfl
    | succ n ih =>
        rw [pow_succ', turn_mul]
        exact mul (hw.cross_anchor _) (hw.cross_pow n H) (frobenius _) ih
  let n := (-g.deg).toNat
  let f := g * (anchor p ^ n)⁻¹
  have hfw : f ∈ W := mul_mem h.mem (inv_mem (pow_mem hw.mem_anchor n))
  have hfd : f.deg = 0 := by
    rw [show f = _ * _ from rfl, deg_mul, deg_inv, deg_anchor_pow]
    have := h.deg
    omega
  have e : g = f * anchor p ^ n := (inv_mul_cancel_right ..).symm
  rw [e, turn_mul]
  exact mul (cross_turn hfw hfd.le _) (hw.cross_pow n H) (weigh hfw hfd _) (hp n)

end BSD.P3.Timepiece.Hub

end OAI.NumberTheory.BirchSwinnertonDyer
