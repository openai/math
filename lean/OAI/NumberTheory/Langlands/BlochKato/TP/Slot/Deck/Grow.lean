module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Slot.Deck.Garden
public import OAI.NumberTheory.Langlands.BlochKato.TP.Aspect
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Chart.Twins

/-!
# Applying pin rigidity on a plate
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Slot.Deck

open Pad Fusion

variable {L P Δ V : Type} [CompleteLattice L] [AddCommGroup P] [Lattice P] [Module ℝ P]
variable (l : Length L) {A : Chart P} (v : Aspect A) (g : Turn V) (h : V → ℝ)

/-- Rectangle conditions throughout the plate, with base Z.
Premium lengths through width range specified separately. -/
structure Grows (d : Cost P → Deck L Δ) : Prop where
  valid : v.Valid
  twin : A.Twins
  meet (p q) : (d (p ⊓ q)).W = (d p).W ⊓ (d q).W
  wall (p q η t) : (d (p ⊓ q)).wall η t = (d p).wall η t ⊓ (d q).wall η t
  link (p) {e : Bool → P} : 0 ≤ e → (d p).Link l (d (p + seat g.activePair e))

theorem pair_add (k : v.Valid) (p : Cost P) (e : Bool → P) :
    v.rim g h (p + seat g.activePair e) =
      (v.rim g h p).add (A.width (e false)) (A.width (e true)) := by
  have he : e = Pi.single false (e false) + Pi.single true (e true) := by
    funext b
    cases b <;> simp
  conv => lhs; rw [he]
  rw [map_add, seat_single, seat_single, ← add_assoc]
  change v.rim g h (p + poi g.x _ + poi g.y _) = _
  rw [k.rim_add_y, k.rim_add_x]
  rfl

variable {v g l}
variable {d : Cost P → Deck L Δ} [IsOrderedAddMonoid P] (k : Grows l v g d)

include k in
theorem Grows.square (p : Cost P) {e f : Bool → P} (h : e ⊓ f = 0) :
    Square l (d p) (d (p + seat g.activePair e)) (d (p + seat g.activePair f))
      (d (p + seat g.activePair (e+f))) := by
  have he := h.ge.trans inf_le_left
  have hf := h.ge.trans inf_le_right
  refine ⟨k.link p he, k.link p hf, ?_, ?_, ?_, ?_⟩
  · rw [map_add, ← add_assoc]
    exact k.link _ hf
  · rw [add_comm e, map_add, ← add_assoc]
    exact k.link _ he
  · rw [← k.meet, ← add_inf, ← seat_inf, h, map_zero, add_zero]
  · intro η t
    rw [← k.wall, ← add_inf, ← seat_inf, h, map_zero, add_zero]

omit [IsOrderedAddMonoid P] in
private theorem twins (twin : A.Twins) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∃ e f : Bool → P, e ⊓ f = 0 ∧ A.width (e false) = x ∧ A.width (f false) = x ∧
      A.width (e true) = y ∧ A.width (f true) = y := by
  obtain ⟨a,b,hab,ha,hb⟩ := twin x hx
  obtain ⟨c,d,hcd,hc,hd⟩ := twin y hy
  exact ⟨fun i => cond i c a, fun i => cond i d b, funext fun
    | false => hab | true => hcd, ha,hb,hc,hd⟩

/- Having premium through a growth range suffices to mark at a pin. -/
include k in
theorem Grows.mark [Nontrivial Δ] {h : V → ℝ} (ρ : Rate)
    (p : Cost P) {s : P} (hs : 0 ≤ s)
    (wide : ((v.rim g h p).after (A.width s)).Wide ρ.τ)
    (premium : ∀ q : Cost P, (v.rim g h q).Wide ρ.τ →
      (h g.v = 0 → (v.rim g h q).y = (v.rim g h p).y) →
      (d q).Premium l (v.rim g h q) ρ) :
    Marked l.d (d p).W ((d (p - poi g.x s)).W ⊔ (d p).Z) (d p).wall
      (v.rim g h p) (A.width s * ρ.ν)
      (((v.rim g h p).after (A.width s)).Admits ρ.τ) := by
  let OK (r : Rim) := r.Wide ρ.τ ∧ (h g.v = 0 → r.y = (v.rim g h p).y)
  let S (r : Rim) (a b : Deck L Δ) := OK r ∧
    ∃ q, r = v.rim g h q ∧ a = d q ∧ b = d (q + poi g.x s)
  suffices Garden l ρ (A.width s) S by
    apply this.marked
    exact ⟨⟨wide, fun _ => rfl⟩,_,(k.valid.rim_sub_x ..).symm,rfl,by rw [sub_add_cancel]⟩
  have ok {r x y} (ho : OK r) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : h g.v = 0 → y=0) :
      OK (r.add x y) := by
    exact ⟨ho.1.add hx hy, fun he => (by simp [Rim.add, hz he, ho.2 he])⟩
  have pr {q r} (ho : OK r) (e : r = v.rim g h q) : (d q).Premium l r ρ := by
    subst r
    exact premium q ho.1 ho.2
  have hw : 0 ≤ A.width s := by simpa using A.mono hs
  refine ⟨hw,?_,?_,?_,?_⟩
  · rintro _ _ _ ⟨ho,q,e,rfl,_⟩
    exact pr ho e
  · rintro _ _ _ ⟨ho,q,rfl,_,rfl⟩
    apply pr (ok ho hw le_rfl (fun _ => rfl))
    simp [k.valid.rim_add_x, Rim.add]
  · rintro _ _ _ ⟨_,q,_,rfl,rfl⟩
    have hp : (0 : Bool → P) ≤ Pi.single false s := by rintro (_|_) <;> simp [hs]
    have hl := k.link q hp
    rw [seat_single] at hl
    exact hl
  rintro _ _ _ ⟨ho,q,rfl,rfl,rfl⟩ x y hx hy _ hz
  obtain ⟨e,f,hef,a,b,c,t⟩ := twins k.twin hx hy
  refine ⟨_,_,_,_,_,⟨ok ho hx hy hz,_,?_,rfl,rfl⟩, ⟨ok ho hx hy hz,_,?_,rfl,rfl⟩,
    k.square q hef, ?_, ?_, ?_⟩
  · rw [pair_add _ _ _ k.valid, a, c]
  · rw [pair_add _ _ _ k.valid, b, t]
  · apply pr (ok ho (add_nonneg hx hx) (add_nonneg hy hy)
      (fun h => by rw [hz h, add_zero]))
    rw [pair_add _ _ _ k.valid]
    simp [a,b,c,t]
  · rw [add_right_comm q (seat _ _)]
    exact (k.link _ (hef.ge.trans inf_le_left)).toSub
  · rw [add_right_comm q (seat _ _)]
    exact (k.link _ (hef.ge.trans inf_le_right)).toSub

end OAI.NumberTheory.Langlands.BlochKato.TP.Slot.Deck
