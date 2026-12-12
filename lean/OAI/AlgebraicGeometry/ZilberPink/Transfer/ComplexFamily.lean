module

public import OAI.AlgebraicGeometry.ZilberPink.Transfer.TotalCost
public import OAI.AlgebraicGeometry.ZilberPink.Transfer.Family

/-!
# Complex coefficients
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink
open AG Set

open OAI.NumberTheory.Transcendence.Groups (FI)

namespace Family

open Tile

lemma Layout.room_iff (F : Layout) {r : ℕ} (u : F.Ambient r) :
    u ∈ F.room r ↔ ∀ i, F.get i u ∈ F.T.space 1 F.J :=
  ⟨fun h i _ => h i,fun h i => h i 0⟩

variable (T : Tile) (J : FI)

abbrev layout (d : ℕ) : Layout := ⟨T,J,FI.of (Param (T.iext 1 J) d)⟩
def family (d : ℕ) (b : (layout T J d).Base) : Set (T.Ext 1 J) :=
  T.space 1 J ∩ universal (d := d) b

def cost (d : ℕ) : ℕ :=
  let e := (d+1)^(Fintype.card (T.iext 1 J))
  let t := e * e
  d + e + (t+1) + (t+1) * Fintype.card J

lemma c_cost : Computable (cost T J) := by
  have he := c_pow (c_add .id (.const 1)) (.const (Fintype.card (T.iext 1 J)))
  have ht := c_add (c_mul he he) (.const 1)
  exact c_add (c_add (c_add .id he) ht) (c_mul ht (.const _))

lemma layout_size (d r : ℕ) (hr : r ≤ (layout T J d).t + 1) :
    r ≤ cost T J d ∧ Fintype.card ((layout T J d).extra r) ≤ cost T J d := by
  let e := (d+1)^(Fintype.card (T.iext 1 J))
  have h : (layout T J d).t ≤ e*e := by
    change Fintype.card (_ × _) ≤ _
    rw [Fintype.card_prod]
    exact Nat.mul_le_mul (exponent_card_le ..) (exponent_card_le ..)
  have h' := Nat.mul_le_mul_right (Fintype.card J) (show r ≤ e*e+1 by omega)
  rw [show cost T J d = d + e + (e*e+1) + (e*e+1)*Fintype.card J from rfl]
  constructor
  · omega
  · change Fintype.card ((layout T J d).B ⊕ (Fin r × J)) ≤ _
    rw [Fintype.card_sum]
    change (layout T J d).t + Fintype.card (Fin r × J) ≤ _
    rw [Fintype.card_prod,Fintype.card_fin]
    omega

lemma rel_input (d r : ℕ) :
    let F := layout T J d
    F.T.IntInput (cost T J d) (F.rel (family T J d) r) := by
  intro F
  have hd : d+1 ≤ cost T J d := by dsimp [cost]; omega
  have he : Fintype.card (Exponent (T.iext 1 J) d) ≤ cost T J d := by
    dsimp [cost]
    exact (exponent_card_le ..).trans (by omega)
  choose P hp eq using fun i : Fin r => universal_cheap
    (ι := T.iext 1 J) (F.atV i) F.parV hd he
  refine ⟨⋃ i, P i, ?_, ?_⟩
  · intro p h; obtain ⟨i,h⟩ := mem_iUnion.mp h; exact hp i p h
  · ext u
    change (∀ i, F.get i u ∈ T.space 1 J ∩ universal (d := d) (F.par u)) ↔
      u ∈ F.room r ∧ u ∈ zeros _
    simp only [mem_inter_iff,forall_and,F.room_iff]
    apply and_congr Iff.rfl
    calc _ ↔ ∀ i, u ∈ zeros (P i) := by simp_rw [eq]; rfl
         _ ↔ _ := by simp [zeros]; exact forall_comm

lemma fiber_eq {X : Set (T.Ext 1 J)} {d : ℕ} (h : Cut X d) (sub : X ⊆ T.space 1 J) :
    ∃ b, family T J d b = X := by
  obtain ⟨P,hp,rfl⟩ := h
  obtain ⟨b,eq⟩ := universal_covers P hp
  exact ⟨b,by rw [family,eq,inter_eq_self_of_subset_right sub]⟩

theorem complex_bound [DegreeEstimates] (hs : T.Spec) (hb : T.Bounded) :
    ∃ f : ℕ → ℕ, Computable f ∧
      ∀ (d : ℕ) (X : Set (T.Ext 1 J)), Cut X d → X ⊆ T.space 1 J →
        WeightBound deg (T.Opt X) (f d) := by
  obtain ⟨g,hg,h⟩ := integer_bound hs hb
  refine ⟨_,hg.comp (c_cost T J),?_⟩
  intro d X hx sub
  obtain ⟨b,rfl⟩ := fiber_eq T J hx sub
  refine (layout T J d).bound_family (family T J d) b hs hx.zc _ ?_
  intro r pos hr
  have ⟨hr',size⟩ := layout_size T J d r hr
  have inp := rel_input T J d r
  exact ⟨inp.zc hs,inp.subset,h _ r _ pos hr' size _ inp⟩
