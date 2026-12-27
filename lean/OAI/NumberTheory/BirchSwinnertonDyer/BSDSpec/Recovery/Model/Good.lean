module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Coordinator
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Data.Reduction
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Data.Theory
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SpreadEmbedding
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.P5RecoveryTarget

/-!
# Predicting counts at almost all primes from a model over ℚ
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model

open CategoryTheory Filter BSD.Common

namespace Data

open scoped nonZeroDivisors

open RingNet in
lemma spread
    {I : Type} [Preorder I] [IsDirectedOrder I] [Nonempty I]
    {R K : Type} [CommRing R] [Field K] [CharZero K]
    {D : RingNet I K} {a : R →+* K} (b : D.Base a) (A : AV K)
    (X : Sch R) (h : X.FP) (e : X.bc a ≅ A.space) :
    ∀ᶠ i in atTop, ∃ G : GS (D.obj i), G.AbDim A.dim ∧
      Nonempty (G.bc (D.ι i) ≅ A.toGS) ∧ Nonempty (G.space ≅ X.bc (b.of i)) := by
  obtain ⟨i,G,hg,⟨eg⟩⟩ := (D.eventually_abDim A.toGS).exists
  obtain ⟨d⟩ : Nonempty (G.space.bc (D.ι i) ≅ (X.bc (b.of i)).bc (D.ι i)) := by
    change Nonempty (_ ≅ X.bc ((D.ι i).comp (b.of i)))
    rw [b.ι_of]
    exact ⟨(GS.forgetSpace K).mapIso eg ≪≫ e.symm⟩
  obtain ⟨_,_,_⟩ := hg.fp
  obtain ⟨_,_,_⟩ := h.bc (b.of i)
  apply Base.eventually_tail (i := i)
  refine ((D.tailBase i).eventually_iso d).mono ?_
  rintro j ⟨e',-⟩
  refine ⟨G.bc (D.map j.le), hg.bc _, ?_, ?_⟩
  · change Nonempty (G.bc ((D.ι _).comp (D.map j.le)) ≅ _)
    rw [D.ι_map]
    exact ⟨eg⟩
  · rw [← b.map_of j.le]
    exact ⟨e'⟩

variable {M : Data} {T : Target}

public theorem Displays.counted (h : M.Displays T.A) :
    ∀ᶠ p : ℕ in atTop, p.Prime → M.Counted T p := by
  obtain ⟨X,-,hx,⟨e⟩,hc⟩ := Displays.presentation (A := T.av.av) h
  let D := RingNet.locNet ℚ ℤ⁰
  let b : D.Base (algebraMap ℤ ℚ) := RingNet.locBase ℚ ℤ⁰
  obtain ⟨N,hN,hn,-,G,hg,⟨eg⟩,⟨d⟩⟩ := exists_loc_even (spread b T.av.av X hx e)
  let i : RingNet.LocStage ℤ⁰ := ⟨N,hN⟩
  have card (F : Type) [Field F] [Finite F] (f : D.obj i →+* F) :
      (Nat.card (G.pt f) : ℚ) = M.count F := by
    have hd : Nat.card (G.pt f) = Nat.card (X.pt (f.comp (b.of i))) :=
      Nat.card_congr (Equiv.ofBijective _ ((Sch.isIso_iff_app d.hom).mp inferInstance f))
    rw [hd, Subsingleton.elim (f.comp _) (algebraMap ℤ F)]
    exact hc F
  have := hg.isSmooth
  have := hg.connected
  have := hg.proper
  have H := (M.of_abelian_scheme T N hn (D.ι i) G eg card).2
  filter_upwards [eventually_gt_atTop N] with p hp
  exact fun hp' => H p hp' (Nat.not_dvd_of_pos_of_lt hn hp)

open Polynomial in
lemma scale_eq (T : Target) (p : ℕ) :
    (T.scale p : ℂ) = ((eigen (T.P p)).map (fun z : ℂ => 1 - z/p)).prod := by
  have h : (T.scale p : ℂ) = evalRingHom (p : ℂ)⁻¹ (toC (T.P p)) := by
    change Rat.castHom ℂ (T.scale p) = (toC _).eval _
    rw [Target.scale, hom_eval₂, toC, eval_map, map_inv₀, map_natCast,
      Subsingleton.elim ((Rat.castHom ℂ).comp _) (Int.castRingHom ℂ)]
  rw [h, toC_eq_prod (T.constant p), map_multiset_prod, Multiset.map_map]
  simp [div_eq_mul_inv]

public theorem Counted.raw {p : ℕ} (h : M.Counted T p) (hp : p.Prime) :
    T.raw p = M.count (ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hc := h 1 (by decide) (ZMod p) (by simp [Nat.card_eq_fintype_card])
  simp only [one_mul, pow_one, ← scale_eq] at hc
  have hn : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  apply Rat.cast_injective (α := ℂ)
  rw [Target.raw, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, ← hc,
    mul_div_cancel₀ _ (pow_ne_zero _ hn)]

end Data

public theorem point_counts : PointCounts := by
  intro T M h
  exact (Data.Displays.counted (T := T) h).mono fun p hc hp => (hc hp).raw hp

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model
