module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Gale.Special
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Isogeny
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.HomFinite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.DimensionKernel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.TorusMatrix

/-!
# Frobenius traces at finite fields

We derive two consequences of the Frobenius equation for elliptic curves:
isogenous curves have equal traces; traces after extension are given by
the familiar recurrence.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Surface.Local
open Common CategoryTheory Limits Gale

/-- Power sums for the roots of `x²-a x+q`. -/
@[expose] def recur (a q : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => a
  | n+2 => a * recur a q (n+1) - q * recur a q n

private lemma recur_law {R : Type*} [Ring R] (a q : ℤ) (X : R)
    (h : X^2 - a * X + q = 0) (n : ℕ) :
    (X^n)^2 - recur a q n * X^n + (q : R)^n = 0 := by
  let Y : R := a - X
  have cy : Commute Y X := (Commute.intCast_left ..).sub_left (.refl _)
  have ha : (a : R) = X + Y := by dsimp [Y]; abel
  have hq : (q : R) = Y * X := by
    rw [ha, add_mul, sq] at h
    exact by linear_combination (norm := abel) h
  have e (i : ℕ) : (recur a q i : R) = X^i + Y^i := by
    induction i using Nat.twoStepInduction with
    | zero => norm_num [recur]
    | one => simpa [recur] using ha
    | more i hi hi' =>
      rw [recur, Int.cast_sub, Int.cast_mul, Int.cast_mul, hi, hi', ha, hq,
        mul_add (Y * X), show Y * X * Y^i = X * Y * Y^i by rw [cy.eq]]
      simp only [show i+2 = i+1+1 from rfl, pow_succ']
      noncomm_ring
  rw [e, hq, cy.mul_pow]
  noncomm_ring

variable {k : Type} [Field k] {G H : GS k} [G.IsAV] [H.IsAV]

lemma id_ne_zero (d : G.dim = 1) : 𝟙 G ≠ 0 := by
  intro h
  have := G.dim_zero_iff.mpr (GS.finiteFree_iff_isZero.mpr
    ((IsZero.iff_id_eq_zero G).mpr h))
  omega

omit [H.IsAV] in
lemma isogeny_ne_zero {u : G ⟶ H} (d : G.dim = 1) (hu : u.IsIsogeny) :
    u ≠ 0 := by
  obtain ⟨n, hn, v, huv, -⟩ := hu
  rintro rfl
  rwa [zero_comp, eq_comm, smul_eq_zero,
    or_iff_left (id_ne_zero d), eq_false hn.ne'] at huv

variable [Finite k]

omit [G.IsAV] in
private lemma equation {a : ℤ} (ha : Law (Nat.card k) a G.arith) :
    a • G.frob = (G.frob ≫ G.frob) + Nat.card k • 𝟙 G := by
  have e := ha
  unfold Law at e
  rw [sub_add_eq_add_sub, sub_eq_zero, sq, ← zsmul_eq_mul,
    ← nsmul_one] at e
  exact e.symm

private lemma unique {a b : ℤ}
    (ha : Law (Nat.card k) a G.arith)
    (hb : Law (Nat.card k) b H.arith)
    {u : G ⟶ H} (hu : u ≠ 0) : a = b := by
  have e := congrArg (u ≫ ·) (equation hb)
  rw [Preadditive.comp_zsmul, Preadditive.comp_add, Preadditive.comp_nsmul,
    Category.comp_id, ← Category.assoc] at e
  have hz : (u ≫ H.frob) ≠ 0 := by
    intro h
    rw [h, smul_zero, zero_comp, zero_add] at e
    exact smul_ne_zero (Nat.card_pos.ne') hu e.symm
  apply smul_left_injective ℤ hz
  beta_reduce
  rw [e, ← GS.frob_naturality, ← Preadditive.zsmul_comp, equation ha,
    Preadditive.add_comp, Preadditive.nsmul_comp, Category.id_comp,
    Category.assoc, Category.assoc, GS.frob_naturality u]

lemma trace_eq (dG : G.dim = 1) (dH : H.dim = 1) (h : G.Isogenous H) :
    av_a G = av_a H := by
  obtain ⟨u, hu⟩ := h
  exact unique (av_law _ dG).2 (av_law _ dH).2 (isogeny_ne_zero dG hu)

lemma trace_bc (d : G.dim = 1) (L : Type) [Field L] [Algebra k L] [Finite L] :
    av_a (G.bc (algebraMap k L)) =
      recur (av_a G) (Nat.card k) (Module.finrank k L) := by
  have d' : (G.bc (algebraMap k L)).dim = 1 := by rw [GS.bc_dim, d]
  refine unique (av_law _ d').2 ?_ (id_ne_zero d')
  let i : End G →+* End (G.bc (algebraMap k L)) :=
    { toFun := fun f => f.bc _
      map_zero' := rfl
      map_one' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl }
  rw [show (G.bc (algebraMap k L)).arith = i (G.arith ^ _) from
    (GS.bc_frob_pow G L).symm]
  refine Law.map ?_ i
  unfold Law
  rw [Module.natCard_eq_pow_finrank (K := k) (V := L), Nat.cast_pow]
  simpa using recur_law (av_a G) (Nat.card k) G.arith
    (by push_cast; exact (av_law _ d).2) (Module.finrank k L)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Surface.Local
