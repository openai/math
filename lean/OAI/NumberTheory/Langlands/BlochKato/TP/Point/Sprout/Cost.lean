module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout.Price

/-!
# Cost of arbitrary conditions on endomorphisms
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout

open Set
open scoped ENNReal

variable {W : Field} {α β : Type}

def hit (x : Tu W α) (Y : Set (Tu W α)) : Set (Endo W) := {m | m • x ∈ Y}

structure Token (S : Set (Endo W)) where
  α : Type
  [small : Countable α]
  x : Tu W α
  Y : Set (Tu W α)
  kpt : Kpt Y
  solve : hit x Y ⊆ S

attribute [instance] Token.small

def cost (S : Set (Endo W)) :=
  ⨅ t : Token S, price (orb t.x) t.Y

variable {Y : Set (Tu W α)}

theorem orb_ne (x : Tu W α) : (orb x).Nonempty := ⟨x,self_orb x⟩

theorem k_empty : Kpt (∅ : Set (Tu W α)) := .inl rfl

theorem Kpt.orb_sub (a : Kpt Y) {x} (hx : x ∈ Y) : orb x ⊆ Y := by
  rcases a with rfl|⟨y,rfl⟩
  · exact hx.elim
  obtain ⟨m,rfl⟩ := hx
  rintro _ ⟨n,rfl⟩
  exact ⟨n*m,mul_smul ..⟩

variable [Countable α] [Countable β]

theorem k_univ : Kpt (univ : Set (Tu W α)) :=
  .of_separated fun _ _ => trivial

theorem pay (x : Tu W α) (a : Kpt Y) {S} (le : hit x Y ⊆ S) :
    cost S ≤ price (orb x) Y :=
  iInf_le _ (⟨_,x,Y,a,le⟩ : Token S)

theorem cost_anti : Antitone (cost (W := W)) :=
  fun _ _ le => le_iInf fun t => pay _ t.kpt (t.solve.trans le)

theorem cost_hit (x : Tu W α) (a : Kpt Y) :
    cost (hit x Y) = price (orb x) Y := by
  refine le_antisymm (pay x a Subset.rfl) (le_iInf fun t => ?_)
  let z := Sum.elim x t.x
  apply Eq.trans_le (price_restr z a _ Sum.inl_injective).symm
  refine le_trans ?_ (price_restr z t.kpt _ Sum.inr_injective).le
  refine price_local (k_orb _) (t.kpt.sub _) ?_
  rintro _ ⟨⟨m,rfl⟩,h⟩
  exact t.solve (show m ∈ hit t.x t.Y from h)

theorem cost_empty : cost (∅ : Set (Endo W)) = ⊤ :=
  (cost_hit (W := W) Empty.elim k_empty).trans (price_empty (orb_ne _))

theorem cost_univ : cost (univ : Set (Endo W)) = 0 :=
  (cost_hit (W := W) Empty.elim k_univ).trans (price_zero (subset_univ _))

theorem residual (p : Endo W) (S) :
    cost {m | m*p ∈ S} ≤ cost S :=
  le_iInf fun t =>
    (pay (p • t.x) t.kpt (S := {m | m*p ∈ S}) (fun m h => show m*p ∈ S from t.solve h)).trans
      (price_mono ((k_orb _).orb_sub ⟨p,rfl⟩) _)

/-- Readback from an arbitrary token: a compact set of outcomes,
attainable for at most this payment. -/
theorem Token.outcomes {S : Set (Endo W)} (t : Token S) (y : Tu W α) :
    ∃ Y, Kpt Y ∧ price (orb y) Y ≤ price (orb t.x) t.Y ∧
      ∀ z ∈ Y, ∃ m ∈ hit t.x t.Y, m • y = z := by
  let z := Sum.elim y t.x
  have c := (k_orb z).inter (t.kpt.sub Sum.inr)
  have p := (c.net.project _ Sum.inl_injective).kpt
  refine ⟨_,p,?_,?_⟩
  · rw [← cost_hit _ p]
    exact pay _ t.kpt (fun m h => ⟨_,⟨⟨m,rfl⟩,h⟩,rfl⟩)
  · rintro _ ⟨_,⟨⟨m,rfl⟩,h⟩,rfl⟩
    exact ⟨m,h,rfl⟩

theorem h_le_price (Z) (a : Kpt Y) (b : Kpt Z) :
    Pre.h (cost (W := W)) Z Y ≤ price Z Y :=
  iSup₂_le fun x hx => (cost_hit x a).trans_le (price_mono (b.orb_sub hx) _)

theorem h_price (Z) (a : Kpt Y) (b : Kpt Z) :
    Pre.h (cost (W := W)) Z Y = price Z Y := by
  refine le_antisymm (h_le_price Z a b) ?_
  rcases b with rfl|⟨z,rfl⟩
  · rw [price_zero (empty_subset _)]; exact zero_le
  rw [← cost_hit z a]
  exact le_iSup₂_of_le z (self_orb z) le_rfl

end OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout
