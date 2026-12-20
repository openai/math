module
public import OAI.NumberTheory.EllipticRank.Flux.Rich
public import OAI.NumberTheory.EllipticRank.Gate.Cast

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank
open Gems

theorem Gems.Shape.finite_code (g : Grid) (h : ∀ c, 0 < g.mass c) (x : ℝ) :
    Finite {a : Shape.Code g // a.shape.vol ≤ x} := by
  classical
  let := Fintype.ofFinite g.C
  let m := (∑ c, (g.mass c)⁻¹) + 1
  have hm : 0 ≤ m := add_nonneg (Finset.sum_nonneg fun c _ => inv_nonneg.mpr (h c).le) zero_le_one
  have hm' (c : g.C) : 1 ≤ g.mass c * m := by
    rw [← div_le_iff₀' (h c), one_div]
    apply le_add_of_le_of_nonneg _ zero_le_one
    exact Finset.single_le_sum (fun c _ => inv_nonneg.mpr (h c).le) (Finset.mem_univ c)
  obtain ⟨N, hN⟩ := exists_nat_gt (x * m)
  have H (a : Shape.Code g) (ha : a.shape.vol ≤ x) : a.n < N := by
    have h₁ : (a.n : ℝ) ≤ a.shape.vol * m := by
      change _ ≤ (∑ᶠ i, g.mass (a.cell i)) * m
      rw [finsum_eq_sum_of_fintype, Finset.sum_mul]
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hm' (a.cell i))
    exact_mod_cast lt_of_le_of_lt (h₁.trans (mul_le_mul_of_nonneg_right ha hm)) hN
  let p : (Σ i : Fin N, Fin i.val → g.C) → Shape.Code g :=
    fun z => ⟨z.1, z.2⟩
  exact Finite.of_injective (fun a => (⟨⟨a.val.n, H a.val a.property⟩, a.val.cell⟩ :
    Σ i : Fin N, Fin i.val → g.C)) (fun _ _ e => Subtype.ext (congrArg p e))

namespace Inv.Roll

open scoped BigOperators

/-- Dyadic rolls; total bit width `bits+1` (includes fair bit). -/
def dyadic (bits : ℕ) : Roll where
  Ω := Fin (2^bits) × Bool
  bit := Prod.snd
  fair f := by
    simp [Finset.expect, Fintype.sum_prod_type, NNRat.smul_def]
    field_simp
    ring

@[simp] theorem card_dyadic (bits : ℕ) :
    Fintype.card (dyadic bits).Ω = 2^(bits+1) := by
  change Fintype.card (Fin _ × Bool) = _
  simp [pow_succ]

end Inv.Roll

namespace Gate

namespace Stage

variable (t : Stage)

abbrev SmallCode := {a : Shape.Code (t.g .one) // a.shape.vol ≤ t.I.M}

instance : Finite (SmallCode t) :=
  Shape.finite_code _ (fun c => div_pos (mul_pos (t.ω_pos c) t.width_pos) t.W_pos) _

/-- Broad script lines. -/
def Line (U : Type) (roll : Inv.Roll) :=
  Σ (n : Fin (t.I.M+1)) (_ : Fin n.val → Option U)
    (src : t.SmallCode) (dst : roll.Ω → t.SmallCode),
     (j : roll.Ω) →
       (src.val.shape.prod (.pi fun _ : Fin n.val => t.Pair .one)).Hom (dst j).val.shape

variable {t} {U : Type} {roll : Inv.Roll}

local instance {R A B : Type} [Semiring R] [AddCommMonoid A] [AddCommMonoid B]
    [Module R A] [Module R B] [Finite A] [Finite B] : Finite (A →ₗ[R] B) :=
  Finite.of_injective _ DFunLike.coe_injective

set_option synthInstance.maxSize 4096 in
instance [Finite U] : Finite (t.Line U roll) := by unfold Line; infer_instance

abbrev Line.demand (l : t.Line U roll) : Demand t U roll where
  src := l.2.2.1.1.shape
  dst i := (l.2.2.2.1 i).1.shape
  noise := .ofFamily l.2.1
  test := l.2.2.2.2
  src_le := l.2.2.1.2
  dst_le i := (l.2.2.2.1 i).2
  noise_le := by
    change Fintype.card (Fin l.1.val) ≤ _
    simpa using Nat.le_of_lt_succ l.1.isLt

end Stage

namespace Script

variable (t : Script)

/-- Covers all lines, including all needed normalized demands
  with noise eligibility `Eligible` (see `rich`). -/
def Broad : Prop :=
  ∀ l : t.toStage.Line t.U t.roll, ∃ j : t.J, t.demand j = l.demand

def Eligible (k : t.Key) : Prop := ∃ u, k = .mark (.mask u)

private abbrev req (r : Shard) (d : Demand t.toStage t.U t.roll) : Inv.Coupon (t.cat r) t.roll where
  src := t.adjust r d.src
  fog := .pi fun _ : d.noise.I => t.Pair r
  noise := SlotList.wrap (t.cat r) (d.noise.map fun u => Key.mark (.mask u))
  dst i := t.adjust r (d.dst i)
  test := d.test
  S := 0

open Inv.Palette

theorem rich (b : t.Broad) {r : Shard} {x : Cast t r} {m : x.Meets} {E : (x.palette m).Extra}
    (h : ∀ j, RichAt E (t.request r j 0)) : Rich E t.Eligible := by
  intro src dst n ks
  dsimp only
  intro hs _ hd hn he
  choose u hu using he
  have : ks = fun i => Key.mark (.mask (u i)) := funext hu
  subst ks
  intro test
  have hG : (t.I.G : ℝ) ≤ t.I.M := by lcash [t.G_large, t.I.G_le]
  have gn : n ≤ t.I.M := hn.trans (by exact_mod_cast hG)
  let l : t.toStage.Line t.U t.roll := ⟨⟨n, Nat.lt_succ_of_le gn⟩, u,
    ⟨⟨src.n, src.cell⟩, hs.trans hG⟩,
    (fun i => ⟨⟨(dst i).n, (dst i).cell⟩, (hd i).trans hG⟩), test⟩
  obtain ⟨j,hj⟩ := b l
  change RichAt E (req t r l.demand)
  rw [← hj]
  exact h j

end Script
end Gate
end OAI.NumberTheory.EllipticRank
