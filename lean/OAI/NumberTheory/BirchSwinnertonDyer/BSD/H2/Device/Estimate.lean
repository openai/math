module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Calculus

/-!
# Translation control (EA)

If arbitrary table space is available (all label sequences allowed),
any coherent family satisfies EA. As in H, use a commutator with dirty
table. Simpler here since we control only translations:

* Paying twice for shear by `f : A → B` lets us read
  `table(b + f(a))` (adds to separate target).
* Conjugating by a permutation adding `i ↦ g(i-b)` to the table
  gives another read.
* Difference of reads gives `g(f(a))`, so displacement at most
  four times that of the starting shear.

EA thus also holds on the restriction to finite-rate labels.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory MonoidalCategory

namespace BSD.H2.Device
open Label (Map)

private theorem lookup {X : Device (Label none)} {c : X.Family}
    (h : Coherent c)
    {A B C T : Label none} (table : ∀ n, T n ≃+ (B n → C n))
    (f : Map A B) (g : Map B C) (x : X.pt A) :
    displacement x (fun n => g n ∘ f n) (c C) ≤
      4 * displacement x f (c B) := by
  let z := x ⊗ₛ c (B ⊗ T)
  let read : Map (B ⊗ T) C := fun n p => table n p.2 p.1
  let w : Map (A ⊗ B ⊗ T) C :=
    fun n p => table n p.2.2 (p.2.1 + f n p.1)
  have read0 : Emit (c (B ⊗ T)) read (c C) := by
    unfold Emit
    rw [← h.tensor]
    exact h.act _

  let opcode : Map A (B ⊗ T) := fun n a => (f n a,0)
  have cost : displacement z w (c C) ≤ 2 * displacement x f (c B) := by
    let e := Label.S opcode
    let r : Map (A ⊗ B ⊗ T) C := fun n p => read n p.2
    have hw : w = fun n => r n ∘ e.hom n := by
      funext n p
      change _ = table n (p.2.2 + 0) (p.2.1 + f n p.1)
      rw [add_zero]
    rw [hw]
    refine (displacement.pre_le z e r _).trans ?_
    rw [show displacement z r (c C) = 0 from (read0.snd x).disp_zero, zero_add]
    change 2 * displacement x opcode (c (B ⊗ T)) ≤ _
    rw [h.tensor, displacement.inl x f]
  let add : Map B T := fun n b => (table n).symm (fun i => g n (i - b))
  let e := A ◁ᵢ Label.S add
  have ez : e ◃ z = z := by
    unfold e z
    rw [act_whiskerLeft, h.act]
  let read' : Map (A ⊗ B ⊗ T) C := fun n => w n ∘ e.hom n
  have hr : displacement z read' (c C) = displacement z w (c C) := by
    unfold read'
    rw [← displacement.act_src, ez]

  rw [← displacement.fst x (c (B ⊗ T)) (fun n => g n ∘ f n)]
  have hdiff : read' - w = fun n p => g n (f n p.1) := by
    funext n p
    let b := p.2.1
    let t := p.2.2
    let u := f n p.1
    change table n (t + add n b) (b + u) - table n t (b + u) = g n u
    rw [map_add, Pi.add_apply, add_sub_cancel_left]
    unfold add
    rw [(table n).apply_symm_apply]
    simp
  change displacement z (fun n p => g n (f n p.1)) (c C) ≤ _
  rw [← hdiff]
  refine (displacement.sub_le ..).trans ?_
  rw [hr]
  linarith

theorem Coherent.ea {X : Device (Label none)} {c : X.Family} (h : Coherent c) :
    EA c := by
  intro A B C f g x
  let T : Label none := ⟨fun n => Letter.of (B n → C n),trivial⟩
  exact lookup h (T := T) (fun n => (Letter.equiv (B n → C n)).symm) f g x

variable {X : Device (Label none)} {c d : X.Family}
variable {σ : Option BSD.P2.Count.Scale}

open Label (includeAll)

theorem includeAll_ten {A B : Label σ}
    (x : X.pt ((includeAll σ).obj A)) (y : X.pt ((includeAll σ).obj B)) :
    (X.pull (includeAll σ)).ten x y = X.ten x y :=
  X.act_refl (X.ten x y)

theorem Control.include (σ : Option BSD.P2.Count.Scale) (h : Control c d) :
    Control (c.pull (includeAll σ)) (d.pull (includeAll σ)) := by
  intro A B g
  rw [includeAll_ten]
  exact h (A := (includeAll σ).obj A) (B := (includeAll σ).obj B) g

theorem displacement_include {A B : Label σ} (f : Map A B)
    (x : X.pt ((includeAll σ).obj A)) (y : X.pt ((includeAll σ).obj B)) :
    displacement (X := X.pull (includeAll σ)) x f y = displacement x f y := by
  rw [displacement, includeAll_ten]; rfl

theorem Coherent.ea_include (σ : Option BSD.P2.Count.Scale) (h : Coherent c) :
    EA (c.pull (includeAll σ)) := by
  intro A B C f g x
  rw [displacement_include, displacement_include]
  exact h.ea (A := (includeAll σ).obj A) (B := (includeAll σ).obj B)
    (C := (includeAll σ).obj C) f g x

theorem Coil.include (σ : Option BSD.P2.Count.Scale)
    {S : Set ℝ} {c : ℝ → X.Family} (h : Coil S c) :
    Coil S (fun t => (c t).pull (includeAll σ)) where
  coherent t ht := (h.coherent t ht).pull _
  control hs ht hle := (h.control hs ht hle).include σ
  ea t ht := (h.coherent t ht).ea_include σ

end BSD.H2.Device

end OAI.NumberTheory.BirchSwinnertonDyer
