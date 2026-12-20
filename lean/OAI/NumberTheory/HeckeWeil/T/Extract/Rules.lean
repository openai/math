module
public import OAI.NumberTheory.HeckeWeil.T.Extract.Ultra
public import OAI.NumberTheory.HeckeWeil.T.Core.Continuous

/-!
# A fair minor obeys the pricing rules
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis (soft)
open Filter
open scoped Classical

lemma IsLocal.induction {K F : Type} [Field K] [Field F] [TopologicalSpace F] [ContinuousMul F]
    (ι : K →+* F) (hd : DenseRange ι) {E X Y : Type} {L : Layout E X} {M : Layout E Y}
    {A : Matrix Y X F} (ha : IsLocal L M A)
    {P : Matrix Y X F → Prop} (hc : IsClosed {B | P B})
    (h : ∀ B : Matrix Y X K, IsLocal L M B → P (B.map ι)) : P A := by
  obtain ⟨s, c, f, hf, he⟩ := ha
  let g (z : F → F) := Matrix.of fun y x => z c * ∏ i ∈ s, z (f i (y, x))
  have hg : Continuous g := by dsimp [g]; fun_prop
  rw [show A = g id by ext y x; exact he (y, x)]
  refine (DenseRange.piMap (fun _ : F => hd)).induction_on (p := fun z => P (g z))
    id (hc.preimage hg) fun a => ?_
  let B := Matrix.of fun y x => a c * ∏ i ∈ s, a (f i (y, x))
  change P (g (ι ∘ a))
  rw [show g (ι ∘ a) = B.map ι by ext; simp [g, B]]
  exact h B ⟨s, a c, fun i => a ∘ f i, fun i _ _ e => congrArg a (hf i _ _ e), fun _ => rfl⟩

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K] [NumberField K]

variable {v : Place K} {t : ℝ} (H : ExactPrice E K) (k : Coeff v) (ht : 0 < t)
local notation "C" => k.tariff ht

lemma Coeff.continuous_scalar : Continuous (C).scalar :=
  (C).continuous_charge.comp continuous_norm

namespace Fair
open scoped OAI.NumberTheory.ExtendedRiemannHypothesis

variable {H k ht} {q : Book E k.F} (h : Fair H k ht q)
include h
variable {X Y : Type} [Finite X] [Finite Y]

lemma iso {L : Layout E X} {M : Layout E Y} {T U} (e : X ≃ Y)
    (r : ∀ a x y, L.rel a x y ↔ M.rel a (e x) (e y))
    (hm : ∀ x, T x = U (e x)) : q.val L T = q.val M U := by
  rw [show T = U ∘ e from funext hm]
  apply le_antisymm
  · exact h.pull (fun _ _ _ => (r ..).mp) e.injective U
  · have f : M.Local L e.symm := fun _ _ _ v => (r ..).mpr (by simpa)
    simpa [Function.comp_def] using h.pull f e.symm.injective (U ∘ e)

lemma bits (hc : ¬(C).arch) {L : Layout E X} {M : Layout E Y} {B}
    (hb : Box (M.prod L).view B) (T) :
    q.val M (fun y => ∑ᶠ x, B.indicator (fun _ => T x) (y, x)) ≤ q.val L T := by
  let A : Matrix Y X K := Matrix.of fun y x => B.indicator (fun _ => 1) (y, x)
  have e : (fun y => ∑ᶠ x, B.indicator (fun _ => T x) (y, x)) = mv (A.map k.emb) T := by
    ext y
    unfold mv
    refine finsum_congr fun x => ?_
    by_cases d : (y, x) ∈ B <;> simp [A, d]
  rw [e]
  refine (h.free (A := A) (box_pure hb) T).trans (add_le_of_nonpos_right ?_)
  refine (C).feeOp_ultra hc fun y x => ?_
  by_cases d : (y, x) ∈ B <;> simp [A, d]

theorem rules (hd : v.IsInf → DenseRange k.emb) {p w} (hw : 0 ≤ w) (hm : Minor p w q) :
    Rules C q where
  val_eq_bot := h.eq_bot hm.unit
  val_tmul := hm.mul
  val_smul := h.val_smul
  move := h.move
  val_mv := by
    intro X Y _ _ L M A ha T
    by_cases hc : (C).arch
    · refine ha.induction k.emb (hd hc)
        (P := fun B => q.val M (mv B T) ≤ q.val L T + (C).feeOp B) ?_ (fun _ e => h.free e T)
      have cs := k.continuous_scalar ht
      have cq : Continuous (q.val M) :=
        continuous_of_sum_rule cs hw (hm.soft M) fun _ _ => (h.val_smul ..).le
      refine isClosed_le (cq.comp ?_) (continuous_const.add (Tariff.continuous_feeOp cs))
      let := Fintype.ofFinite X
      exact continuous_pi fun y => by simp_rw [mv_apply]; fun_prop
    · refine ultra_mv hw ?_ hm.soft h.scalar (h.bits hc) ha T
      refine ⟨h.iso, hm.mul, ?_⟩
      intro X _ _ L
      refine (h.iso (M := Layout.subsingle E Unit) (U := 1)
        (Equiv.equivPUnit X) ?_ (fun _ => rfl)).trans hm.unit
      intro a x y
      rw [Subsingleton.elim x y]
      simp

end Fair

end OAI.NumberTheory.HeckeWeil.T
