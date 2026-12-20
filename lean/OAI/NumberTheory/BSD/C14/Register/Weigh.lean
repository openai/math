module

public import OAI.NumberTheory.BSD.C14.Register.API
import OAI.NumberTheory.ShaFiniteness.Flags.Push

/-!
# Extension of prices to the bank

Compatible Lipschitz prices on finite registers extend to a single
Lipschitz function on the bank, invariant under renaming and gates.
Uses joint enlargement to compare prices, then inf formula.
-/

public section
noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD.C14.Frames

variable {A : AC} [A.Tensor] {w : Word A} {F : Frames w}
  {X Y : A.Bundle} {S T : Sites A}

/-! ## One frame as spectator extension of another -/

namespace Frame

@[expose] def pad (f : F.Frame X S) (h : S ⊆ T) :
    F.Frame (X ⊗ᵦ (w.base (T \ S))) T :=
  (f.tens (F.frame (T \ S)) Finset.disjoint_sdiff).cast (Finset.union_sdiff_of_subset h)

theorem pad_send (f : F.Frame X S) (h : S ⊆ T) (U) :
    (f.pad h).send (U ⊗ᵈ ⊤) = f.send U := by
  rw [pad, cast_send, tens_send_left]

/-- Isomorphism after padding by the missing registers. -/
@[expose] def expand (f : F.Frame X S) (g : F.Frame Y T) (h : S ⊆ T) :
    (X ⊗ᵦ (w.base (T \ S))) ≅ᵦ Y :=
  (f.pad h).iso g

theorem send_expand (f : F.Frame X S) (g : F.Frame Y T) (h : S ⊆ T) (U) :
    g.send ((f.expand g h).fiber.hom.dcomap (U ⊗ᵈ ⊤)) = f.send U := by
  rw [expand, send_iso, pad_send]

end Frame

/-! ## Compatible prices -/

/-- Hypotheses on prices normalized by ambient rank. -/
structure Price (price : ∀ X : A.Bundle, X.DCut → ℝ) : Prop where
  nonneg (X : A.Bundle) (hx : X.Neutral) (px : 0 < X.rank) (U) :
    0 ≤ price X U
  lip (X : A.Bundle) (hx : X.Neutral) (px : 0 < X.rank) (U V) :
    |price X U - price X V| ≤ X.rank⁻¹ * dist U V
  clear (X : A.Bundle) (hx : X.Neutral) (px : 0 < X.rank)
    (U) (h : X.DClear U) : price X U = 0
  iso {X Y : A.Bundle} (hx : X.Neutral) (px : 0 < X.rank)
    (hy : Y.Neutral) (py : 0 < Y.rank) (e : X ≅ᵦ Y) (U) :
    price Y (e.fiber.hom.dcomap U) = price X U
  tens (X Y : A.Bundle) (hx : X.Neutral) (px : 0 < X.rank)
    (hy : Y.Neutral) (py : 0 < Y.rank) (U) :
    price (X ⊗ᵦ Y) (U ⊗ᵈ ⊤) = price X U

variable (F) (price : ∀ X : A.Bundle, X.DCut → ℝ)

private def offers (z : F.B.L) : Set ℝ :=
  {a | ∃ X S, ∃ f : F.Frame X S, ∃ U, price X U + dist (f.send U) z = a}

/-- Extension by the Lipschitz inf formula. -/
def weigh (z : F.B.L) : ℝ := sInf (F.offers price z)

namespace Price

variable {price} (p : Price price)

private theorem le_weigh (z : F.B.L) (a : ℝ)
    (h : ∀ X S (f : F.Frame X S) U, a ≤ price X U + dist (f.send U) z) :
    a ≤ F.weigh price z := by
  refine le_csInf ⟨_, _, _, F.empty, ⊥, rfl⟩ ?_
  rintro _ ⟨X, S, f, U, rfl⟩
  exact h X S f U

include p

theorem weigh_nonneg (z) : 0 ≤ F.weigh price z :=
  le_weigh F z 0 (fun _ _ f _ => add_nonneg (p.nonneg _ f.neutral f.pos _) dist_nonneg)

private theorem weigh_le (f : F.Frame X S) (U z) :
    F.weigh price z ≤ price X U + dist (f.send U) z := by
  refine csInf_le ⟨0, ?_⟩ ⟨_, _, f, U, rfl⟩
  rintro _ ⟨Y, T, g, V, rfl⟩
  exact add_nonneg (p.nonneg _ g.neutral g.pos _) dist_nonneg

theorem weigh_lip (z z') : |F.weigh price z - F.weigh price z'| ≤ dist z z' := by
  have h (a b) : F.weigh price a - F.weigh price b ≤ dist a b := by
    rw [sub_le_comm]
    refine le_weigh F _ _ (fun _ _ f U => ?_)
    rw [sub_le_iff_le_add, add_assoc, dist_comm a]
    exact (p.weigh_le F f U a).trans (by gcongr; exact dist_triangle _ b _)
  exact abs_sub_le_iff.mpr ⟨h z z', by rw [dist_comm]; exact h z' z⟩

theorem continuous_weigh : Continuous (F.weigh price) :=
  LipschitzWith.continuous (K := 1) (.of_dist_le_mul fun z z' => by
    rw [Real.dist_eq, NNReal.coe_one, one_mul]
    exact p.weigh_lip F ..)

private theorem enlarge (f : F.Frame X S) (g : F.Frame Y T) (h : S ⊆ T) (U) :
    ∃ V, g.send V = f.send U ∧ price Y V = price X U := by
  refine ⟨_, f.send_expand g h U, ?_⟩
  rw [p.iso (f.pad h).neutral (f.pad h).pos g.neutral g.pos]
  exact p.tens _ _ f.neutral f.pos (F.frame _).neutral (F.frame _).pos _

theorem weigh_send (f : F.Frame X S) (U) :
    F.weigh price (f.send U) = price X U := by
  refine le_antisymm ?_ (le_weigh F _ _ ?_)
  · simpa only [dist_self, add_zero] using p.weigh_le F f U (f.send U)
  · intro Y T g V
    let k := F.frame (S ∪ T)
    obtain ⟨U', hu, pu⟩ := p.enlarge F f k Finset.subset_union_left U
    obtain ⟨V', hv, pv⟩ := p.enlarge F g k Finset.subset_union_right V
    rw [← pu, ← pv, ← hu, ← hv, dist_comm, k.dist_send, ← sub_le_iff_le_add']
    exact (le_abs_self _).trans (p.lip _ k.neutral k.pos U' V')

theorem weigh_neutral {z : F.B.L} (hz : z ∈ F.B.neutral) : F.weigh price z = 0 := by
  refine closure_minimal ?_ (isClosed_eq (p.continuous_weigh F) continuous_const)
    (F.neutral_dense hz)
  rintro x ⟨hx, S, hs⟩
  let f := F.frame S
  obtain ⟨U, rfl⟩ := f.exists_send hs
  exact (p.weigh_send F f U).trans
    (p.clear _ f.neutral f.pos U ((f.send_neutral _).mp hx))

theorem weigh_rename (r) (z) : F.weigh price (F.B.rename r z) = F.weigh price z := by
  have hc := p.continuous_weigh F
  refine closure_minimal ?_ (isClosed_eq (hc.comp (F.B.rename r).toPush.continuous) hc)
    (F.dense_fin z)
  rintro x ⟨S, hs⟩
  let f := F.frame S
  obtain ⟨U, rfl⟩ := f.exists_send hs
  change F.weigh price (F.B.rename r (f.send U)) = _
  rw [← f.rename_send, p.weigh_send F, p.weigh_send F]

theorem weigh_gate (g : Gate) (z) : F.weigh price (F.B.gate g z) = F.weigh price z := by
  obtain ⟨s, hs⟩ := g.finite
  have hc := p.continuous_weigh F
  refine closure_minimal ?_ (isClosed_eq (hc.comp (F.B.gate g).toPush.continuous) hc)
    (F.dense_fin z)
  rintro x ⟨S, hx⟩
  let f := F.frame (S ∪ bits s)
  obtain ⟨U, rfl⟩ := f.exists_send (hx.mono Finset.subset_union_left)
  obtain ⟨e, he⟩ := f.exists_handles hs Finset.subset_union_right
  change F.weigh price (F.B.gate g (f.send U)) = _
  rw [← he.send, p.weigh_send F, p.weigh_send F]
  exact p.iso f.neutral f.pos f.neutral f.pos e U

end Price
end OAI.NumberTheory.BSD.C14.Frames
