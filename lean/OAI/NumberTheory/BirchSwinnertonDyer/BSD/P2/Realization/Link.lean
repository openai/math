module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RealizationBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Calibration
public import OAI.NumberTheory.BirchSwinnertonDyer.OnRect
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Index
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Twist
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesBasic

/-!
## Linking a realization to a joint wire

`R.Link W j` calibrates the sensors on each finite window. The field at
any rectangle is `R.rect` and the field at any jet level is `R.jet`. There
is compatibility under inclusions of rectangles in a window.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P2.Realization
open SharedCat

variable (R : Realization) {C : Type*} [Category* C] [Abelian C]
  [MonoidalCategory C] [SymmetricCategory C] [TensorExact C]
  [Length C] [Length.Complete C] [Length.Multiplicative C]
variable (W : Wire C) (j : ∀ p, JetIndex → Score (Subobject (W.obj p)))

structure Link where
  standard : W.Standard
  restricts : W.Restricts j
  field {ι : Type} [Finite ι] (k : ι ↪ ℝ) (p : ι → Pole) :
    Subobject (tensorPi (fun i => W.obj (p i))) → R.B.Privacy
  calibrated {ι : Type} [Finite ι] (k : ι ↪ ℝ) (p : ι → Pole) :
    Calibrated (W.onRect j p) R.q (field k p) ((R.b ^ Nat.card ι)⁻¹)
  top {ι : Type} [Finite ι] (k : ι ↪ ℝ) (p : ι → Pole) :
    field k p ⊤ = R.rect (Box.window R.ref k p)
  jet {ι : Type} [Finite ι] (k : ι ↪ ℝ) (p : ι → Pole) (i : ι) (x : JetIndex) (t : ℝ) :
    field k p ((W.onRect j p (i, .inr x)).level t) =
      R.jet (Box.window R.ref k p) (k i) x.1.P x.1.tag x.1.a x.2 t
  push {ι : Type} [Finite ι] (k : ι ↪ ℝ) {p p' : ι → Pole} (h : p ≤ p')
      {s} (hs : IsSensor (W.onRect j p) s) :
    field k p' (s.push (tensorPi.map (fun i => W.incl (h i)))) = field k p s
  equiv {ι : Type} [Finite ι] (g : R.Γ) (k : ι ↪ ℝ) {p : ι → Pole}
      {s} (hs : IsSensor (W.onRect j p) s) :
    (R.symm g).Maps (field k p s) (field (k.trans (g none).toEmbedding) p s)

namespace Link

variable {R W j} (L : R.Link W j)
variable {ι : Type} [Finite ι] (k : ι ↪ ℝ) (p : ι → Pole)

theorem mono : Monotone (L.field k p) := (L.calibrated k p).mono

theorem le (s) : R.q ≤ L.field k p s := (L.calibrated k p).le _

theorem le_rect (s) : L.field k p s ≤ R.rect (Box.window R.ref k p) :=
  L.top k p ▸ L.mono k p le_top

theorem bot : L.field k p ⊥ = R.q := (L.calibrated k p).bot

theorem tensorAll_cut {q : ι → Pole} (h : q ≤ p) :
    L.field k p (Subobject.tensorAll fun i => W.cut (h i)) =
      R.rect (Box.window R.ref k q) := by
  have H := L.push k h (IsSensor.top _)
  simp only [Subobject.push_top, L.top] at H
  simp only [Sheet.cut_eq_image, Subobject.tensorAll_image]
  exact H

theorem cylinder_cut (i : ι) {q : Pole} (h : q ≤ p i) :
    L.field k p (Subobject.cylinder (fun i => W.obj (p i)) i (W.cut h)) =
      R.rect ((Box.window R.ref k p).update (k i) q) := by
  classical
  have h' : Function.update p i q ≤ p := by
    intro z; by_cases hz : z = i <;> simp [hz,h]
  rw [← Box.window_update, ← L.tensorAll_cut k p h']
  congr 1
  apply Subobject.cylinder_eq
  · apply W.cut_congr; simp
  · intro z hz
    exact (W.cut_congr _ (le_refl _) (by simp [hz])).trans (W.cut_refl _)

theorem depth (i : ι) {d : Pole} (hd : 0 < d) (t : ℝ) :
    L.field k p (Subobject.cylinder (fun i => W.obj (p i)) i
      ((W.depth (p i) d).level t)) =
      R.rect ((Box.window R.ref k p).update (k i) (p i - t⁺ • d)) := by
  rw [(L.standard.below (p i)).depth_level hd, L.cylinder_cut]

theorem cell (i : ι) (c : Cell) (t : ℝ) :
    L.field k p ((W.onRect j p (i, .inl c)).level t) =
      R.rect ((Box.window R.ref k p).update (k i) (p i - t⁺ • c.pole)) :=
  L.depth k p i c.pole_pos t

attribute [local instance 2000] Preorder.smallCategory in
theorem cut {q : ι → Pole} (h : q ≤ p) :
    L.field k p ((W.rect ι).cut h) = R.rect (Box.window R.ref k q) :=
  (congrArg (L.field k p) (W.rect_cut h)).trans (L.tensorAll_cut k p h)

variable {p} {s s' : Subobject (tensorPi (fun i => W.obj (p i)))}

theorem width (hs : IsSensor (W.onRect j p) s) :
    (L.field k p s).Width R.q (size s / R.b ^ Nat.card ι) := by
  rw [div_eq_inv_mul]
  exact (L.calibrated k p).width hs

theorem inf (hs : IsSensor (W.onRect j p) s) (hs' : IsSensor (W.onRect j p) s') :
    L.field k p (s ⊓ s') = L.field k p s ⊓ L.field k p s' :=
  (L.calibrated k p).inf hs hs'

theorem le_iff (hs : IsSensor (W.onRect j p) s) (hs' : IsSensor (W.onRect j p) s') :
    L.field k p s ≤ L.field k p s' ↔ s ≤ s' :=
  (L.calibrated k p).le_iff (inv_ne_zero (pow_ne_zero _ R.b_pos.ne')) hs hs'

include L in
theorem maps_jet (D : R.Rect) (g : R.Γ) (i : ℝ) (x : JetIndex) (t : ℝ) :
    (R.symm g).Maps
      (R.jet D i x.1.P x.1.tag x.1.a x.2 t)
      (R.jet (Box.reindex (g none) D) (g none i) x.1.P x.1.tag x.1.a x.2 t) := by
  let S := insert i D.live
  have : Finite S := (D.finite_live.insert i).to_subtype
  let k : S ↪ ℝ := Function.Embedding.subtype _
  let i₀ : S := ⟨i, Set.mem_insert ..⟩
  let p (a : S) := D (k a)
  have h : Box.window R.ref k p = D :=
    Box.window_self _ _ fun _ ha => ⟨⟨_, Set.mem_insert_of_mem _ ha⟩, rfl⟩
  have h' : Box.window R.ref (k.trans (g none).toEmbedding) p =
      Box.reindex (g none) D := by
    apply Box.ext
    intro y
    obtain ⟨y,rfl⟩ := (g none).surjective y
    rw [Box.reindex_apply, Equiv.symm_apply_apply]
    by_cases hy : y ∈ S
    · exact Box.window_hit (r := R.ref) (k.trans (g none).toEmbedding) p ⟨y,hy⟩
    · rw [Box.window_miss]
      · exact (not_ne_iff.mp fun h => hy (.inr h)).symm
      · rintro ⟨z, hz⟩
        have : z.val = y := (g none).injective hz
        exact hy (this ▸ z.property)
  have h0 := L.equiv g k (IsSensor.atom (W.onRect j p) (i₀, .inr x) t)
  rw [L.jet, L.jet, h, h'] at h0
  exact h0

end Link
end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
