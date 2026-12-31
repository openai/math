module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Grant.Fees
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Chorus

/-!
# Radius and raw-state envelope
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal
open _root_.Filter EN Lab Grant

variable {A B : ℕ → Lab finiteKit} {g : Ground}

/-- Ambient light; in addition linear radius. -/
structure Trimly (g : Ground) (x : ∀ k, State (g.G k) (A k)) : Prop where
  lit : g.Lit x
  size : (linear home).Pays (fun k => dist (x k) 0)

namespace Trimly
variable {x : ∀ k, State (g.G k) (A k)} {y : ∀ k, State (g.G k) (B k)}

lemma zero : Trimly g (fun k => (0 : State _ (A k))) where
  lit := .zero
  size := by simp only [dist_self]; exact .zero

lemma push (hx : Trimly g x) (e : ∀ k, Gate (A k) (B k)) :
    Trimly g (fun k => push (e k) (x k)) where
  lit := hx.lit.push e
  size := hx.size.congr (.of_forall fun k => by beta_reduce; rw [←push_zero _ (e k),dist_push])

lemma tens (hx : Trimly g x) (hy : Trimly g y) :
    Trimly g (fun k => x k ⊗ₑ y k) where
  lit := hx.lit.tens hy.lit
  size := (hx.size.add hy.size).pay (.of_forall fun _ => by
    rw [←zero_tens_zero]; exact dist_tens_le ..)

end Trimly

variable {X Y : ℕ → Type} [∀ k, Finite (X k)] [∀ k, Finite (Y k)]
    [∀ k, AddCommGroup (X k)] [∀ k, AddCommGroup (Y k)]

structure Envelope (g : Ground) (u : ℕ → ℝ) (x : ∀ k, Node (g.G k) (X k)) : Prop
    extends Trimly g x where
  cap : ∃ a, (tiny home).Pays a ∧ ∀ᶠ k in home.f, Bracket (x k) (u k) (a k)

namespace Envelope
variable {u : ℕ → ℝ} {x : ∀ k, Node (g.G k) (X k)} {y : ∀ k, Node (g.G k) (Y k)}

lemma tandem (hx : Envelope g u x) (hy : Envelope g u y) :
    Envelope g u (fun k => tandem (x k) (y k)) where
  toTrimly := hx.toTrimly.tens hy.toTrimly
  cap := by
    obtain ⟨_,a,h⟩ := hx.cap
    obtain ⟨_,b,e⟩ := hy.cap
    exact ⟨_,a.add b,(h.and e).mono fun _ t => t.1.pair t.2⟩

lemma send (hx : Envelope g u x) (e : ∀ k, X k ≃ Y k) (he : ∀ k s t, e k (s+t) = e k s + e k t) :
    Envelope g u (fun k => sendBy (e k) (x k)) where
  toTrimly := hx.toTrimly.push (fun k => regate (e k))
  cap :=
    let ⟨_,a,h⟩ := hx.cap
    ⟨_,a,h.mono fun k b => b.send _ (he k)⟩

lemma zero (h : ∀ᶠ k in home.f, 0 ≤ u k) :
    Envelope g u (fun k => (0 : Node _ (X k))) where
  toTrimly := .zero
  cap := by
    refine ⟨_,.zero,?_⟩
    filter_upwards [h] with k h
    have hz : (0 : Node (g.G k) (X k)) = temp _ _ 0 := (anchor_zero ..).symm
    rw [hz]
    exact ⟨fun _ => (Fog.feed_temp _ le_rfl _).le,fun _ => (Fog.feed_temp _ h _).le⟩

variable {I C : Type} [Finite I] [Finite C] {W : ℕ → Type}
    [∀ k, Finite (W k)] [∀ k, AddCommGroup (W k)]

lemma once {p : ∀ k, Node (g.G k) (Pairline (W k) I)} {z : ∀ k, Node (g.G k) (Ribbon (W k) C)}
    (hp : Envelope g u p) (hz : Envelope g u z) (s : I ↪ C) :
    Envelope g u (fun k => once s (p k) (z k)) :=
  (hp.tandem hz).send _ fun _ => echoMap_add _

variable {κ : Type} {E : κ → Type} [∀ a, Nonempty (E a)] [∀ a, Finite (E a)]

lemma stack (h : ∀ᶠ k in home.f, 0 ≤ u k)
    (p : ∀ k a, Node (g.G k) (Pairline (W k) (E a))) (hp : ∀ a, Envelope g u (fun k => p k a))
    (S : Stack E I) : Envelope g u (fun k => chorus (p k) S) := by
  refine Stack.build (fun _ _ S => Envelope g u (fun k => chorus (p k) S))
    ?_ ?_ ?_ ?_ I S
  · intro J _ _ S
    simp_rw [fun k => chorus_eq (choir_nil (p k) S)]
    exact zero h
  · intro a
    simp_rw [chorus_single]
    exact hp a
  · intro _ _ _ _ _ _ hx hy
    simp_rw [chorus_sum]
    refine (hx.tandem hy).send _ ?_
    intro k s t
    apply Prod.ext <;> funext i <;> cases i <;> rfl
  · intro _ _ _ _ _ _ hx
    simp_rw [chorus_reindex]
    exact hx.send _ fun _ _ _ => rfl
end Envelope

end OAI.NumberTheory.Langlands.BlochKato.Cal
