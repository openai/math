module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Priced
public import OAI.NumberTheory.Langlands.Tensor.ScoresAPI
public import Mathlib.Algebra.BigOperators.Expect
import OAI.NumberTheory.Langlands.Tensor.Format.Map
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Tri.Sound
import Mathlib.Analysis.Convex.Jensen

/-! Priced product subgradient: tensor-rectangle estimate. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Rectangle

open Tensor Tri
open scoped BigOperators

variable {F R B C : Type} [Field F] [Fintype R] [Fintype B] [Fintype C]
variable {X : Tri F R B C} {E : Type} [PseudoMetricSpace E]
variable {rwy : Runway E} (D : Format E B) {p : Price E F}
variable {τ : Tariff F} (V : rwy.VolLaw p τ) (S : p.ScoreLaw τ) (hX : X.Sound) (l : ℝ)

section
include V S hX

private theorem convexOn :
    ConvexOn ℝ Set.univ fun f : C → ℝ ↦ rwy.priced p D (X.bump f) l := by
  refine ⟨convex_univ, ?_⟩
  intro f _ g _ a b ha hb e
  simp only [smul_eq_mul]
  apply WithBot.coe_le_coe.mp
  rw [WithBot.coe_add, WithBot.coe_mul, WithBot.coe_mul, ← V.score _ (hX.bump _),
    ← V.score _ (hX.bump _), ← V.score _ (hX.bump _)]
  have m : (X.bump (a • f + b • g)).scores =
      fun i ↦ a * (X.bump f).scores i + b * (X.bump g).scores i := by
    funext i
    simp only [scores, bump, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -X.score i.2.2 * e
  rw [m]
  exact S.convex X.entries (rwy.scores_local ..) (rwy.scores_local ..) ha hb e

private theorem average {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (f : C → ℝ) (d e : ℝ) (g : Ω → C → ℝ)
    (he : ∀ c, f c + d ≤ 𝔼 ω, g ω c) (hp : ∀ ω, rwy.priced p D (X.bump (g ω)) l = e) :
    rwy.priced p D (X.bump f) l + d ≤ e := by
  let w := (Fintype.card Ω : ℝ)⁻¹
  have hw : (Fintype.card Ω : ℝ) ≠ 0 := by positivity
  let z := ∑ ω, w • g ω
  refine le_trans (b := rwy.priced p D (X.bump z) l) ?_ ?_
  · rw [← le_sub_iff_add_le, sub_eq_add_neg]
    apply WithBot.coe_le_coe.mp
    rw [WithBot.coe_add, ← V.score _ (hX.bump _), ← V.score _ (hX.bump _)]
    refine S.mono (rwy.scores_local ..) _ fun i _ ↦ ?_
    simp only [scores, bump, add_assoc, add_le_add_iff_left, ← sub_eq_add_neg,
      le_sub_iff_add_le]
    simpa only [z, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
      w, Fintype.expect_eq_sum_div_card, div_eq_inv_mul] using he i.2.2
  · have hw' : 0 ≤ w := by unfold w; positivity
    have m := (convexOn D V S hX l).map_sum_le (t := Finset.univ) (p := g)
      (fun _ _ ↦ hw') (by simp [w, hw]) (fun _ _ ↦ Set.mem_univ _)
    simpa [hp, w, ← mul_assoc, hw] using m

end

omit [PseudoMetricSpace E] in
include S in
private theorem equate {R' B' C' : Type} [Fintype R'] [Fintype B'] [Fintype C']
    {Y : Tri F R' B' C'} (r : R ≃ R') (b : B ≃ B') (c : C ≃ C')
    {D' : Format E B'} (fit : FitTape D D' b)
    (h : ∀ i j k, Y.mat (r i, b j) (c k) = X.mat (i,j) k)
    (e : ∀ k, Y.score (c k) = X.score k) :
    rwy.priced p D X l = rwy.priced p D' Y l := by
  suffices p.score (rwy.fmt l D) X.entries X.scores = p.score (rwy.fmt l D') Y.entries Y.scores by
    rw [Runway.priced, Runway.priced, this]
  let g := Equiv.prodCongr r (Equiv.prodCongr b c)
  refine S.pad g ?_ (rwy.scores_local ..) (rwy.scores_local ..) (fun i _ ↦ (e i.2.2).symm)
  refine ⟨?_, fun i ↦ h .., fun y hy ↦ False.elim (hy (g.surjective y))⟩
  intro x a d
  simp [Runway.fmt, g, fit x]

variable {J K : Type} [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]

/-- Transpose after a permutation per row. -/
private def tr {M : Type} (π : J → Equiv.Perm K) :
    (J → K → M) ≃ (K → J → M) where
  toFun c k j := c j (π j k)
  invFun b j k := b ((π j).symm k) j
  left_inv _ := by ext; simp
  right_inv _ := by ext; simp

include V S hX

private theorem tr_price (g : (J → C) → ℝ) (π : J → Equiv.Perm K) :
    rwy.priced p (.pi fun _ ↦ .pi fun _ ↦ D)
      (((X.pow K).pow J).bump (fun c ↦ ∑ k, g (tr π c k))) l =
      Fintype.card K * rwy.priced p (.pi fun _ ↦ D) ((X.pow J).bump g) l := by
  rw [← V.priced_pow _ ((hX.pow _).bump _)]
  apply equate _ S l (tr π) (tr π) (tr π)
  · intro x a c
    simp only [tr, Format.pi_eqAt, Equiv.coe_fn_mk]
    constructor
    · intro h j k
      simpa using h ((π j).symm k) j
    · intro h k j
      exact h j _
  · intro i b c
    simp only [bump, pow, Matrix.of_apply]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun j _ ↦ Equiv.prod_comp (π j)
      (fun r ↦ X.mat (i j r,b j r) (c j r))
  · intro c
    simp only [bump, pow, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Equiv.sum_comp (π j) (fun r ↦ X.score (c j r))

/-- Price inequality comparing the two axes of a power rectangle.
K = horizontal (we will approximate price there); J = vertical.
`f` : penalty on a K-row. `g` : bonus on a J-column. -/
public theorem compare {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (f : (K → C) → ℝ) (g : (J → C) → ℝ) (d : ℝ)
    (π : Ω → J → Equiv.Perm K)
    (h : ∀ c : J → K → C, (∑ j, f (c j)) + d ≤
      𝔼 ω, ∑ k, g (fun j ↦ c j (π ω j k))) :
    Fintype.card J * rwy.priced p (.pi fun _ ↦ D) ((X.pow K).bump f) l + d ≤
      Fintype.card K * rwy.priced p (.pi fun _ ↦ D) ((X.pow J).bump g) l := by
  have eq : ((X.pow K).bump f).pow J =
      ((X.pow K).pow J).bump (fun c ↦ ∑ j, f (c j)) := by
    refine Tri.ext rfl ?_
    funext c
    exact Finset.sum_add_distrib
  rw [← V.priced_pow _ ((hX.pow _).bump _), eq]
  apply average _ V S ((hX.pow _).pow _) l _ _ _
      (fun ω c ↦ ∑ k, g (tr (π ω) c k))
  · exact h
  · exact fun _ ↦ tr_price D V S hX l ..

private theorem protected_le (w : K → R × B × C)
    (f : (K → C) → ℝ) (hf : ∀ π : Equiv.Perm K, 0 ≤ f (fun k ↦ (w (π k)).2.2)) :
    p.eval (Format.pi fun _ : K ↦ rwy.fmt l D)
      (((rwy.fmt l D).sector w).indicator fun v ↦ ∏ᶠ k, X.entries (v k)) +
      ↑(∑ᶠ k, X.scores (w k)) ≤ ↑(rwy.priced p (.pi fun _ ↦ D) ((X.pow K).bump f) l) := by
  let T := (X.pow K).bump f
  let e : (K → R × B × C) ≃ ((K → R) × (K → B) × (K → C)) :=
    { toFun v := (fun k ↦ (v k).1, fun k ↦ (v k).2.1, fun k ↦ (v k).2.2)
      invFun z k := (z.1 k, z.2.1 k, z.2.2 k)
      left_inv _ := rfl
      right_inv _ := rfl }
  let A : Format E (K → R × B × C) := Format.pi fun _ : K ↦ rwy.fmt l D
  let t (v : K → R × B × C) := ∏ᶠ k, X.entries (v k)
  let σ v := T.scores (e v)
  have loc : A.LocalSum σ := by
    refine .site rwy.center fun v y h ↦ congrArg T.score (funext fun k ↦ ?_)
    exact (h k).2.2 (Finset.mem_singleton_self _)
  have pad : p.score A t σ = p.score (rwy.fmt l (.pi fun _ ↦ D)) T.entries T.scores := by
    refine S.pad e ?_ loc (rwy.scores_local ..) (fun _ _ ↦ rfl)
    refine ⟨?_, ?_, fun _ h ↦ False.elim (h (e.surjective _))⟩
    · intro x v y
      simp only [Runway.fmt, A, e, Format.prod_eqAt, Format.single_eqAt, Equiv.coe_fn_mk,
        Format.pi_eqAt]
      constructor
      · rintro ⟨a,b,c⟩ k
        exact ⟨fun h ↦ congrFun (a h) k, b k, fun h ↦ congrFun (c h) k⟩
      · intro h
        refine ⟨fun m ↦ funext fun k ↦ (h k).1 m, fun k ↦ (h k).2.1, ?_⟩
        exact fun m ↦ funext fun k ↦ (h k).2.2 m
    · intro v
      exact (finprod_eq_prod_of_fintype _).symm
  rw [← V.score _ ((hX.pow _).bump _), ← pad]
  refine le_trans ?_ (S.mask_le ((rwy.fmt l D).sector_isBox w) t σ)
  rw [← S.const]
  nth_rw 2 [← add_zero (p.score ..)]
  rw [← WithBot.coe_zero]
  refine S.mono loc _ fun v hv ↦ ?_
  have hw : v ∈ (rwy.fmt l D).sector w := by
    by_contra m
    exact hv (Set.indicator_of_notMem m t)
  obtain ⟨π,hπ⟩ := hw rwy.center
  have m : 0 ≤ f (e v).2.2 := by
    convert hf π using 2
    exact funext fun k ↦ (hπ k).2.2 (Finset.mem_singleton_self _)
  rw [add_zero, ← (rwy.scores_local ..).sum_eq hw, finsum_eq_sum_of_fintype]
  exact le_add_of_nonneg_right m

/-- Choose an almost-optimal sector in some (nonempty finite) power.
In particular, penalizing any words outside its center histogram
leaves a high value. -/
public theorem protected_power (b : ℝ) (hb : b < rwy.priced p D X l) :
    ∃ (L : Type) (_ : Fintype L) (_ : DecidableEq L) (_ : Nonempty L) (w : L → C),
      ∀ f : (L → C) → ℝ, (∀ π : Equiv.Perm L, 0 ≤ f (w ∘ π)) →
        Fintype.card L * b ≤ rwy.priced p (.pi fun _ ↦ D) ((X.pow L).bump f) l := by
  have h := S.sector id X.entries (rwy.scores_local l D X) (↑b)
  simp only [Format.map_id, V.score D hX] at h
  have g := h.not.mp (not_le.mpr (WithBot.coe_lt_coe.mpr hb))
  push Not at g
  obtain ⟨L,_,_,w,hg⟩ := g
  let := Fintype.ofFinite L
  classical
  refine ⟨L, inferInstance, inferInstance, inferInstance, fun k ↦ (w k).2.2, ?_⟩
  intro f hf
  have m := hg.le.trans (protected_le D V S hX l w f hf)
  apply WithBot.coe_le_coe.mp
  rwa [WithBot.coe_mul, WithBot.coe_natCast, ← Nat.card_eq_fintype_card]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Rectangle
