module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Chamber

/-!
# Effective coordinates, almost-everywhere invariance and absorption

Here effective is relative to just the single common profile. To vary it around
a base profile Q, absorb Q as one of the rim constraints.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cen

open ArithmeticIntersections Arith TimeGroup Filter Topology
open scoped Ac

variable {R : Arith} [Ambient R]
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {p : PrimePlaces R} {s : Sample p G}

open _root_.MeasureTheory

def Same (P Q : LProfile G) : Prop :=
  (P : TimeGroup G → ℝ) =ᵐ[kappa G] Q

variable {T : Room R} {P Q : LProfile G}

namespace Same

omit [Ambient R]

lemma zero (hm : P.moment = 0) : Same P 0 := by
  have h : ∀ᵐ z ∂kappa G, scale z * P z = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun z => mul_nonneg (scale_pos z).le (P.nonneg z))
      P.integrable_weight).mp hm
  exact h.mono fun z hz => (mul_eq_zero.mp hz).resolve_left (scale_pos z).ne'

variable (h : Same P Q)
include h

lemma mass : P.mass = Q.mass := integral_congr_ae h

lemma moment : P.moment = Q.moment :=
  integral_congr_ae (h.mono fun _ hx => congrArg (_ * ·) hx)

lemma add (D : LProfile G) : Same (P+D) (Q+D) :=
  h.mono fun z hz => congrArg (· + D z) hz

-- both kernels equal kernel for pointwise max, by rank
lemma sup : Same (P ⊔ Q) Q :=
  h.mono fun _ hz => max_eq_right hz.le

end Same

variable [T2Space G] [SecondCountableTopology G] [KernelAPI]

lemma Same.kernel (h : Same P Q) (x : Slot s) : x.kernel P = x.kernel Q := by
  have ha : x.kernel (P ⊔ Q) = x.kernel P := by
    refine eq_of_le_of_rk_ge (x.kernel_anti le_sup_left) ?_
    rw [x.rk_kernel, x.rk_kernel, h.mass, h.sup.mass]
  rw [← ha]
  refine eq_of_le_of_rk_ge (x.kernel_anti le_sup_right) ?_
  rw [x.rk_kernel, x.rk_kernel, h.sup.mass]

lemma Same.bond (h : Same P Q) (g k : Guest s T) :
    Cen.bond g k P = Cen.bond g k Q := by
  unfold Cen.bond; simp only [diag, h.kernel]

namespace Chamber

variable (C : Chamber s T) (M : Source s) (a b : ℝ)

/-- Effective coordinates for the common profile only. -/
abbrev eff (P : LProfile G) :=
  C.val M (a + P.moment) (b + P.mass) P

lemma eff_same (h : Same P Q) : C.eff M a b P = C.eff M a b Q := by
  rw [eff, eff, h.mass, h.moment]
  simp only [val, cut, eval, rimCut, h.bond, (h.add _).bond]

open Classical in
def absorb (P : LProfile G) : Chamber s T :=
  ⟨C.y, C.x, insert ⟨P,Trace.nil _⟩ (C.E.image fun q => ⟨P + q.Q,q.mask⟩)⟩

lemma eval_absorb (P Q : LProfile G) {U : Room R} (i : T.Emb U) (g h : Guest s U) :
    (C.absorb P).eval i g h Q = C.eval i g h (P+Q) := by
  have hd : bond g h (Q+P) ≤ bond g h Q :=
    bond_anti g h (fun z => le_add_of_nonneg_right (P.nonneg z))
  rw [add_comm P Q]
  simp only [absorb, eval, rimCut, Finset.inf_insert, Finset.inf_image, Function.comp_def,
    Trace.nil, cyl_bot, sup_bot_eq, add_assoc]
  rw [← inf_assoc (bond g h Q), inf_eq_right.mpr hd]

lemma val_absorb (P Q : LProfile G) :
    (C.absorb P).val M a b Q = C.val M a b (P+Q) := by
  simp only [val, cut, eval_absorb]

lemma eff_absorb (P Q : LProfile G) :
    (C.absorb P).eff M (a+P.moment) (b+P.mass) Q = C.eff M a b (P+Q) := by
  simp [eff, val_absorb, add_assoc]

variable [HighAPI]

lemma eff_mono (hn : T.Neutral) (P : LProfile G)
    {a a' b b' : ℝ} (ha : a ≤ a') (hb : b ≤ b') :
    C.eff M a b P ≤ C.eff M a' b' P := by
  apply le_trans (b := C.eff M a' b P)
  · exact le_of_tendsto_of_tendsto' (C.query hn M _ _ _) (C.query hn M _ _ _)
      fun z => cap_monotone _ _ _ (add_le_add ha le_rfl)
  · exact le_of_tendsto_of_tendsto' (C.back hn M _ _ _) (C.back hn M _ _ _)
      fun z => cap_monotone _ _ _ (add_le_add hb le_rfl)

end Chamber

end OAI.NumberTheory.Langlands.FundamentalCurve.Cen
