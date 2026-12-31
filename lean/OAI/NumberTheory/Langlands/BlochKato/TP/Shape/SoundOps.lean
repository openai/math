module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Sound
public import OAI.NumberTheory.Langlands.BlochKato.TP.Zip
public import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Fill
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Stone.StoneLimit

/-!
# Basic sound shape constructors and compact zipping
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

variable {R U : Type} [CommRing R] [AddCommGroup U] [Lattice U] [Module ℝ U]
variable {S : Type} [AddCommGroup S] [Lattice S] [Module ℝ S]
variable [IsOrderedAddMonoid U] [PosSMulMono ℝ U] [IsOrderedAddMonoid S] [PosSMulMono ℝ S]
variable {B : Budget R U} {E : Point} [Module E.R R]

namespace Shape

section Reparam

variable {T : Type} [AddCommGroup T] [Lattice T] [Module ℝ T]
variable [IsOrderedAddMonoid T] [PosSMulMono ℝ T]

theorem Rate.nsmul_pos {f : S → T} (h : Rate f) (s : S) (n : ℕ) :
    f (n • s)⁺ = n • f s⁺ := by
  simpa only [Nat.cast_smul_eq_nsmul] using h.scale_pos (Nat.cast_nonneg (α := ℝ) n) s

variable {X : Shape B S}

theorem Sound.change (h : X.Sound E) {f : T → S} (hf : Rate f) :
    (X.change f).Sound E where
  toRegular := h.toRegular.change hf
  compact _ _ _ := h.compact ..
  calibrated hi p t n hn := by
    rw [change_level, change_level, hf.nsmul_pos]
    exact h.calibrated hi p _ n hn

theorem Sound.pay (h : X.Sound E) {f : S → U} (hf : Rate f) :
    (X.pay f).Sound E where
  toRegular := h.toRegular.pay hf
  compact _ _ _ := h.compact ..
  calibrated hi p t n hn := by
    rw [pay_level, pay_level, hf.nsmul_pos, ← smul_sub]
    exact h.calibrated hi _ _ n hn

end Reparam

variable [B.FiniteLength E]

theorem flat_sound (hr : B.Radial E) : (flat B S).Sound E where
  toRegular := flat_regular hr.closed
  compact _ _ _ := B.wire_compact E ..
  calibrated hi p _ n hn := hr.calibrated hi p n hn

theorem unary_sound (hr : B.Radial E) {a : U} (ha : 0 ≤ a) : (unary B a).Sound E :=
  (flat_sound hr).pay (rate_smul ha)

theorem sharp_sound (hr : B.Radial E) : (sharp B).Sound E where
  toRegular := sharp_regular hr.closed
  compact I p t := by
    simp only [sharp]
    split
    · exact B.wire_compact E ..
    · rw [AddSubgroup.coe_bot]
      exact Point.compact_singleton (fun _ => smul_zero _)
  calibrated hi p t n hn := by
    have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
    have ht : (n:ℝ) * t ≤ 0 ↔ t ≤ 0 := by
      have e : _ ↔ t ≤ 0 := mul_le_mul_iff_right₀ hn'
      rwa [mul_zero] at e
    simp only [sharp, nsmul_eq_mul, ht]
    split
    · exact hr.calibrated hi p n hn
    · rfl

omit [B.FiniteLength E] in
theorem Regular.onPos {X : Shape B S} (h : X.Regular) : X.OnPos where
  zero _ _ := h.zero ..
  pos _ _ _ := h.pos ..
  mono _ := h.mono le_rfl
  slice_mem _ _ := h.slice_mem _
  closed _ := h.closed
  mul hi hj := h.mul (.inl hi) (.inl hj)
  mul_wire hi hx hy := by
    rw [← h.zero] at hy
    simpa only [add_zero] using h.mul (.inl hi) (.inr le_rfl) hx hy

variable [B.toSpectrum.Resonates E]

theorem OnPos.fill_sound (hc : B.Closed) {X : Shape B S} (h : X.OnPos)
    (hk : ∀ {I : Band}, I.Pos → ∀ p t, E.Compact (X.level I p t : Set R))
    (hl : ∀ {I : Band}, I.Pos → ∀ p t n hn,
      E.size (X.level (I.stretch n hn) (n • p) (n • t)) = E.size (X.level I p t)) :
    X.fill.Sound E where
  toRegular := h.fill_regular hc
  calibrated hi p t n hn := by
    rw [h.fill_level hi, h.fill_level (hi.stretch n hn)]
    exact hl hi p t n hn
  compact I p t := by
    change E.Compact {x | x ∈ X.fill.level I p t}
    simp only [mem_fill, Set.ofPred_and, Set.ofPred_forall]
    have k := B.stone E
    exact k.inter (B.wire_compact E ..)
      (k.iInter fun J => k.iInter fun hj => k.preimage k (B.equiv_slice E J) (hk hj p t))

theorem Sound.fill {X : Shape B S} (h : X.Sound E) (hc : B.Closed) : X.fill.Sound E :=
  h.onPos.fill_sound hc (fun _ => h.compact _) h.calibrated

theorem Sound.zip {X Y : Shape B S} (h : X.Sound E) (k : Y.Sound E) : Zip X Y := by
  intro I C v w d a b x hd ha hb hx
  refine (B.stone E).sup_limit
    (fun ε => X.family I (fun r => C r + ε.val • d) (fun r => v r - ε.val • a))
    (fun ε => Y.family I (fun r => C r + ε.val • d) (fun r => w r - ε.val • b))
    ?_ ?_ (fun _ => h.compact_family ..) (fun _ => k.compact_family ..)
    (fun hm => h.family_closed hd ha (fun ε hε => hm ⟨ε,hε⟩))
    (fun hm => k.family_closed hd hb (fun ε hε => hm ⟨ε,hε⟩))
    (fun ε => hx ε ε.prop)
  · exact fun _ _ he => h.family_mono le_rfl
      (fun _ _ => add_le_add le_rfl (smul_le_smul_of_nonneg_right he hd))
      (fun _ _ => sub_le_sub le_rfl (smul_le_smul_of_nonneg_right he ha))
  · exact fun _ _ he => k.family_mono le_rfl
      (fun _ _ => add_le_add le_rfl (smul_le_smul_of_nonneg_right he hd))
      (fun _ _ => sub_le_sub le_rfl (smul_le_smul_of_nonneg_right he hb))

end Shape
end OAI.NumberTheory.Langlands.BlochKato.TP
