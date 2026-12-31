module

public import OAI.Geometry.Langlands.EF.Tile.Setup.Spokes

/-!
# Padded currency factors
-/


@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Tile.Setup

open Currency.Param

variable (c : Setup)

abbrev HubPins (f : c.Fam) := Bool × c.PathTok f × c.PathJob f × c.Parcels f
abbrev NodePins (f : c.Fam) := Bool × c.PathTok f × c.PathJob f × (c.Port × c.Port) × c.Msg

def hub (f : c.Fam) : c.HubPins f → ℤ :=
  fun (en,t,j,m) => if en then (c.path f).hub t j m else iv ((j,m) = 0)

def node (f : c.Fam) (i : c.Col f) : c.NodePins f → ℤ :=
  fun (en,t,j,x,m) => if en then (c.path f).node i t j x m else iv (m = 0)

lemma of_iv_ne {p : Prop} (h : iv p ≠ 0) : p := by
  by_contra hn; exact h (by simp [hn])

lemma hub_used {f en t j m}
    (h : c.hub f (en,t,j,m) ≠ 0) : ∀ i, Active j i (m i) := by
  cases en with
  | true => exact (c.path f).hub_zero h
  | false =>
    have hp : (j,m) = 0 := of_iv_ne h
    have hm : m = 0 := congrArg Prod.snd hp
    rw [hm]
    exact fun _ _ _ => rfl

lemma node_used {f i en t j x m}
    (h : c.node f i (en,t,j,x,m) ≠ 0) : Active j i m := by
  cases en with
  | true => exact (c.path f).node_zero h
  | false =>
    have hm : m = 0 := of_iv_ne h
    rw [hm]
    exact fun _ _ => rfl


lemma piece_blocks (σ τ z j x) :
    c.piece σ τ z j x =
      ∑ᶠ m, c.hub z.1 (c.live τ z, c.arcTokens σ τ z, j, m) *
        ∏ᶠ i, c.node z.1 i (c.live τ z, c.arcTokens σ τ z, j, nodePorts x i, m i) := by
  unfold piece
  cases c.live τ z with
  | true => rfl
  | false =>
    rw [finsum_eq_single _ 0]
    · simp [hub, node, Prod.ext_iff]
    · intro m h
      simp [hub, Prod.ext_iff, h]

def hubPins (τ : c.Tokens) (J : c.Jobs) (M : c.Cargo) (S : c.Stamps)
    (z : c.Key) : c.HubPins z.1 :=
  (c.live τ z, (S z.1 0 z.2).2.1, J z, M z)

def nodePins (x : c.Pins) (τ : c.Tokens) (w : c.Aux)
    (z : c.Key) (i : c.Col z.1) : c.NodePins z.1 :=
  let s := w.2.1 z.1 i z.2
  (c.live τ z, s.2.1, s.2.2, c.columnPins x τ w.1 z.1 i z.2, w.2.2 z i)

def blocks (x : c.Pins) (τ : c.Tokens) (J : c.Jobs) (M : c.Cargo) (w : c.Aux) : ℤ :=
  (∏ᶠ z : c.Key, c.hub z.1 (c.hubPins τ J M w.2.1 z)) *
    ∏ᶠ z : c.Key, ∏ᶠ i, c.node z.1 i (c.nodePins x τ w z i)


lemma blocks_used {x τ J M w} (h : c.blocks x τ J M w ≠ 0) :
    c.Used J w.2.1 M w.2.2 := by
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp h
  exact ⟨fun z => c.hub_used (FS.ne_of_prod_ne h₁ z),
    fun f r i => c.node_used (FS.ne_of_prod_ne (FS.ne_of_prod_ne h₂ (f,r)) i)⟩

lemma standard_nodePins (x σ τ J M f a i) :
    c.nodePins x τ (c.standard σ τ J M) (f,c.rowAt σ τ f i a) i =
      (c.live τ (f,a), c.arcTokens σ τ (f,a), J (f,a),
       nodePorts (c.pathPins σ τ x (f,a)) i, M (f,a) i) := by
  dsimp only [nodePins, standard]
  rw [prediction_rowAt, distribute_rowAt, columnPins_rowAt, live_rowAt]

lemma term_blocks (σ τ J x) :
    c.term σ τ J x = ∑ᶠ M, c.blocks x τ J M (c.standard σ τ J M) := by
  simp only [term, piece_blocks]
  rw [FS.prod_sum]
  apply finsum_congr
  intro M
  rw [FS.prod_mul]
  unfold blocks
  refine congrArg₂ (·*·) rfl ?_
  conv_lhs => rw [FS.prod_prod_type]
  conv_rhs => rw [FS.prod_prod_type]
  apply finprod_congr; intro f
  dsimp only
  conv_lhs => rw [FS.prod_comm]
  conv_rhs => rw [FS.prod_comm]
  apply finprod_congr; intro i
  apply FS.prod_equiv (c.rowAt σ τ f i)
  intro a
  rw [standard_nodePins]

end OAI.Geometry.Langlands.EF.Tile.Setup
