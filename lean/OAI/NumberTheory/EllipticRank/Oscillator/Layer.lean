module
public import OAI.NumberTheory.EllipticRank.Oscillator.Benes
public import OAI.NumberTheory.EllipticRank.Oscillator.Spool

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Butterfly
open Square Station.Scope NSA Growth HX HX.Obj HX.Swatch Dice
set_option synthInstance.maxSize 4096

open scoped Classical
variable {z : Station} {p : z.Scope} {n : ℕˢ}

theorem follow_image {G : Scale} {kx : Sig G} {C : HX G kx} {X : C.Obj} {m : ℕˢ}
    (hm : G.Mod m) (A : ℕˢ → X.Aut) (V : ℕˢ → X.Sub)
    (zero : A 0 = 1)
    (step : ∀ j < m, ∃ g : X.Aut, A (j+1) = g * A j ∧ g.image (V j) ≤ V (j+1))
    (l : Legal A := by legal) (r : Legal V := by legal) :
    (A m).image (V 0) ≤ V m := by
  have e := Legal.descend (f:=fun j => ((A j).image (V 0)).leak (V j)) (by legal) hm fun j h => by
    obtain ⟨g,a,b⟩ := step j h
    rw [a,Iso.image_mul]
    exact (Sub.leak_anti_right _ b).trans_eq (g.leak_image ..)
  rw [zero,Iso.image_one,Sub.leak_self] at e
  exact Sub.leak_eq_zero.mp (le_antisymm e (Sub.leak_nonneg ..))

namespace Wing

/-- Impressions, legally in the seed. -/
structure Press (w : Wing p n) where
  cut : Seed p n → p.tape.Sub
  legal_cut : Legal cut
  win A : w.Win A (cut A)

attribute [legal] Press.legal_cut

def arrange (A : Seed p n) (β : HPerm (Dice n)) : Seed p n :=
  ⟨⟨fun x => A.val.val (β⁻¹ x),by legal⟩,fun _ => A.property _⟩

@[legal] theorem legal_arrange : Legal (arrange (p:=p) (n:=n)) := by unfold arrange; legal

@[simp] theorem arrange_one (A : Seed p n) : arrange A 1 = A :=
  Subtype.ext (Swatch.ext fun _ => by simp [arrange])

variable (w : Wing p n) [Testable (Dice n)]

private theorem segment {A B : Seed p n} {U V}
    (a : w.Win A U) (b : w.Win B V)
    (β : HPerm (Dice n)) (e : ∀ y, A.val.val y ≤ B.val.val (β y))
    (x : Dice n) (t : IPred z.coords)
    (pat : ∀ i, i ∈ t → β (w.key i) = turn x (w.key i)) :
    (w.belt β).image ((p.shade t).image U) ≤ V := by
  rw [belt,w.solid.slice _ (w.hoist (tumbler x)) t (fun i g r =>
    w.key_local _ _ _ r (by rw [pat i g,tumbler_apply]))]
  let T := w.belt (tumbler x)
  have tt : T * T = 1 := by
    change w.rig.xorLane x * w.rig.xorLane x = _
    rw [← w.rig.xor_mul,turn_self,Rig.xor_blank]
  have c : w.Win ⟨B.val.roll (turn x),fun _ => B.property _⟩ (T.image V) :=
    Rig.Impression.turn_roll b x
  have d := w.shade_rel a c t fun i g _ => by
    change _ ≤ B.val.val (turn x (w.key i))
    rw [← pat i g]
    exact e _
  calc
    _ ≤ T.image (T.image V) := T.hom.image_mono d
    _ = V := by rw [← Iso.image_mul,tt,Iso.image_one]

private theorem layer {A B : Seed p n} {U V} (a : w.Win A U) (b : w.Win B V)
    (β : HPerm (Dice n)) (e : ∀ y, A.val.val y ≤ B.val.val (β y))
    (x : Dice n) (pat : ∀ y, β y = y ∨ β y = turn x y) :
    (w.belt β).image U ≤ V := by
  let t : IPred z.coords := ★[K := w.key](fun i => β (K i) = K i)
  have q (i) : i ∈ t ↔ β (w.key i) = w.key i := by standardize; rfl
  refine split_test t (w.segment a b β e blank t fun i g => by rw [turn_blank]; exact (q i).mp g)
    (w.segment a b β e x _ fun i g => (pat _).resolve_left (by rwa [other_mem,q] at g))

namespace Press
variable {w} (P : Press w)

theorem route_le (A : Seed p n) (β : HPerm (Dice n)) :
    (w.belt β).image (P.cut A) ≤ P.cut (arrange A β) := by
  obtain ⟨s,a,b,h⟩ : ∃ s : ℕˢ ⟶ᵢ HPerm (Dice n), s 0 = 1 ∧ s (2*n) = β ∧
      ∀ j < 2*n, ∃ γ : HPerm (Dice n), (∃ x, ∀ y, γ y = y ∨ γ y = turn x y) ∧ s (j+1) = γ * s j := by
    standardize
    exact Benes.path n le_rfl β (fun _ i g => (i.isLt.not_ge g).elim)
  have g := follow_image (m:=2*n) (by
      rw [show ((2*n : ℕˢ) : ℝˢ) = 2 * n by standardize; simp]
      trop [w.short])
    (fun j => w.belt (s j)) (fun j => P.cut (arrange A (s j)))
    (by rw [a,belt_one]) fun j l => by
      obtain ⟨γ,⟨x,t⟩,r⟩ := h j l
      refine ⟨w.belt γ,by rw [r,belt_mul],w.layer (P.win _) (P.win _) γ (fun y => ?_) x t⟩
      rw [r]; simp [arrange]
  rwa [a,arrange_one,b] at g

theorem transport {A B : Seed p n} (β : HPerm (Dice n))
    (e : ∀ y, A.val.val y = B.val.val (β y)) :
    (w.belt β).image (P.cut A) = P.cut B := by
  have g := P.route_le A β
  have r := P.route_le B β⁻¹
  rw [show arrange A β = B from Subtype.ext (Swatch.ext fun i => by simp [arrange,e])] at g
  rw [show arrange B β⁻¹ = A from Subtype.ext (Swatch.ext fun i => by simp [arrange,e])] at r
  have v := (w.belt β).hom.image_mono r
  rw [← Iso.image_mul,← belt_mul,mul_inv_cancel,belt_one,Iso.image_one] at v
  exact le_antisymm g v

end Press
end Wing
end OAI.NumberTheory.RankCircuits.Butterfly
