module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Profiles
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Algebra.Order.Group.PosPart
public import Mathlib.Algebra.Order.Monoid.Prod

/-!
# Shapes for RAD

TP Paper 9, additive depth tests with a vector lattice of depth stamps.
`level I p t` means attaining depth `t` in the budget wire on spectral band
`I` with pole `p`. Depth is *positive*: depth zero gives whole wire.

We separate data from laws (`Regular`, and later `Sound`) for modularity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

variable {R U : Type} [CommRing R] [AddCommGroup U] [Lattice U]

/-- A system of depth cuts. -/
@[ext] structure Shape (B : Budget R U) (S : Type) where
  level : Band → U → S → AddSubgroup R

namespace Shape

variable {S : Type} {B : Budget R U} (X : Shape B S)

/-- Either band is strictly positive, or depth request is nonpositive. -/
def Live [Zero S] [LE S] (I : Band) (t : S) : Prop := I.Pos ∨ t ≤ 0

variable [Module ℝ U] [AddCommGroup S] [Lattice S] [Module ℝ S]

/-- Basic axioms for shapes (no entropy).
The convolution product rule is needed only for `Live` levels. -/
structure Regular [IsOrderedAddMonoid U] [PosSMulMono ℝ U]
    [IsOrderedAddMonoid S] [PosSMulMono ℝ S] : Prop where
  zero (I : Band) (p : U) : X.level I p 0 = B.wire I p
  pos (I : Band) (p : U) (t : S) : X.level I p t⁺ = X.level I p t
  mono {I J : Band} {p q : U} {s t : S} :
    I ≤ J → p ≤ q → t ≤ s → X.level I p s ≤ X.level J q t
  slice_mem {I : Band} {p : U} {t : S} {x : R} (J : Band) :
    x ∈ X.level I p t → B.slice J x ∈ X.level J p t
  closed {I : Band} {p d : U} {t : S} {x : R} {e : S} :
    0 ≤ d → 0 ≤ e →
    (∀ ε : ℝ, 0 < ε → x ∈ X.level I (p + ε • d) (t - ε • e)) →
      x ∈ X.level I p t
  mul {I J : Band} {p q : U} {s t : S} {x y : R} :
    Live I s → Live J t →
    x ∈ X.level I p s → y ∈ X.level J q t →
    x * y ∈ X.level (I + J) (p + q) (s + t)

/-- Variable profiles by outer tests (at positive-part depths). -/
def family (I : Band) (C : ℝ → U) (v : ℝ → S) : AddSubgroup R where
  carrier := {x | x ∈ B.part I ∧ ∀ J ≤ I, ∀ p t, (∀ r ∈ J.range, C r ≤ p) →
    (∀ r ∈ J.range, t ≤ (v r)⁺) → B.slice J x ∈ X.level J p t}
  zero_mem' := ⟨(B.part I).zero_mem, fun J _ p t _ _ => by
    rw [map_zero]
    exact (X.level J p t).zero_mem⟩
  add_mem' := fun hx hy => ⟨(B.part I).add_mem hx.1 hy.1, fun J h p t hp ht => by
    rw [map_add]
    exact (X.level J p t).add_mem (hx.2 J h p t hp ht) (hy.2 J h p t hp ht)⟩
  neg_mem' := fun hx => ⟨(B.part I).neg_mem hx.1, fun J h p t hp ht => by
    rw [map_neg]
    exact (X.level J p t).neg_mem (hx.2 J h p t hp ht)⟩

/-- Affine profiles, each given by slope then intercept. -/
abbrev strip (I : Band) (a b : U) (s t : S) : AddSubgroup R :=
  X.family I (fun r => r • a + b) (fun r => r • s + t)

/-- Homogeneous profiles. -/
abbrev cone (I : Band) (a : U) (s : S) : AddSubgroup R :=
  X.family I (fun r => r • a) (fun r => r • s)

variable {I J : Band} {x : R} {s t : S} {p q : U}
variable {C D : ℝ → U} {v w : ℝ → S}

omit [Module ℝ U] [Module ℝ S] in
theorem mem_family : x ∈ X.family I C v ↔ x ∈ B.part I ∧
    ∀ J ≤ I, ∀ p t, (∀ r ∈ J.range, C r ≤ p) →
      (∀ r ∈ J.range, t ≤ (v r)⁺) → B.slice J x ∈ X.level J p t :=
  Iff.rfl

theorem strip_zero (I : Band) (a : U) (s : S) :
    X.strip I a 0 s 0 = X.cone I a s := by simp only [strip, add_zero, cone]

omit [Module ℝ S] in
theorem Live.pos {I : Band} {t : S} (h : Live I t) : Live I t⁺ :=
  h.imp_right fun ht => (posPart_of_nonpos ht).le

namespace Regular

variable [IsOrderedAddMonoid U] [PosSMulMono ℝ U] [IsOrderedAddMonoid S] [PosSMulMono ℝ S]
variable {X} (h : X.Regular)

include h

theorem le_wire (I : Band) (p : U) (t : S) : X.level I p t ≤ B.wire I p := by
  rw [← h.zero, ← h.pos I p t]
  exact h.mono le_rfl le_rfl (posPart_nonneg _)

theorem le_part (I : Band) (p : U) (t : S) : X.level I p t ≤ B.part I :=
  (h.le_wire ..).trans (B.wire_le_part ..)

theorem nonpos (ht : t ≤ 0) (I : Band) (p : U) : X.level I p t = B.wire I p := by
  rw [← h.pos, posPart_of_nonpos ht, h.zero]

theorem mono' (hi : I ≤ J) (hp : p ≤ q) (ht : t ≤ s⁺) :
    X.level I p s ≤ X.level J q t := by
  rw [← h.pos I p s]
  exact h.mono hi hp ht

/-- A regular shape gives a layer (with depth sign reversed). -/
def layer (hX : X.Regular) : Layer B.toSpectrum (U × S) where
  level I d := X.level I d.1 (-d.2)
  le_part _ _ := hX.le_part ..
  mono hi hd := hX.mono hi hd.1 (neg_le_neg hd.2)
  slice_mem := by intro _ _ _; exact hX.slice_mem

theorem layer_level (I : Band) (p : U) (t : S) :
    h.layer.level I (p, -t) = X.level I p t := by
  simp only [layer, neg_neg]

theorem layer_closed : h.layer.Closed := by
  intro I d e x he hx
  refine h.closed he.1 he.2 (fun ε hε => ?_)
  have := hx ε hε
  change x ∈ X.level I _ (-(d.2 + ε • e.2)) at this
  rwa [neg_add, ← sub_eq_add_neg] at this

theorem to_layer (I : Band) (C : ℝ → U) (v : ℝ → S) :
    X.family I C v = h.layer.family I (fun r => (C r, -(v r)⁺)) := by
  apply le_antisymm
  · intro x hx
    exact ⟨hx.1, fun J hJ d hd =>
      hx.2 J hJ _ _ (fun r hr => (hd r hr).1) (fun r hr => neg_le.mp (hd r hr).2)⟩
  · intro x hx
    refine ⟨hx.1, fun J hJ p t hp ht => ?_⟩
    rw [← h.layer_level]
    exact hx.2 J hJ _ (fun r hr => ⟨hp r hr, neg_le_neg (ht r hr)⟩)

theorem split {K : Band} (hs : I.Split J K) (p : U) (t : S) :
    X.level I p t = X.level J p t ⊔ X.level K p t := by
  simp only [← h.layer_level]; exact h.layer.split hs _

theorem family_split {K : Band} (hs : I.Split J K) (C : ℝ → U) (v : ℝ → S) :
    X.family I C v = X.family J C v ⊔ X.family K C v := by
  simp only [h.to_layer]; exact h.layer.family_split hs _

theorem family_mono' (hi : I ≤ J) (hp : ∀ r ∈ I.range, C r ≤ D r)
    (ht : ∀ r ∈ I.range, w r ≤ (v r)⁺) :
    X.family I C v ≤ X.family J D w := by
  rw [h.to_layer, h.to_layer]
  exact h.layer.family_mono hi (fun r hr =>
    ⟨hp r hr, neg_le_neg (show (w r)⁺ ≤ (v r)⁺ from sup_le (ht r hr) (posPart_nonneg _))⟩)

theorem family_mono (hi : I ≤ J) (hp : ∀ r ∈ I.range, C r ≤ D r)
    (ht : ∀ r ∈ I.range, w r ≤ v r) :
    X.family I C v ≤ X.family J D w :=
  h.family_mono' hi hp (fun r hr => (ht r hr).trans (le_posPart _))

theorem slice_mem_family (J : Band) (hx : x ∈ X.family I C v) :
    B.slice J x ∈ X.family J C v := by
  rw [h.to_layer] at *
  exact h.layer.slice_mem_family _ hx

theorem cut_mem_family (a : ℝ) (hx : x ∈ X.family I C v) :
    B.cut a x ∈ X.family I C v := by
  rw [h.to_layer] at *
  exact h.layer.cut_mem_family _ hx

theorem family_le (I : Band) (C : ℝ → U) (v : ℝ → S) :
    X.family I C v ≤ B.family I C :=
  fun _ hx => ⟨hx.1, fun J hJ p hp => h.le_wire J p 0
    (hx.2 J hJ p 0 hp (fun _ _ => posPart_nonneg _))⟩

theorem family_nonpos (ht : ∀ r ∈ I.range, v r ≤ 0) (C : ℝ → U) :
    X.family I C v = B.family I C := by
  refine le_antisymm (h.family_le ..) ?_
  intro x hx
  refine ⟨hx.1, fun J hJ p t hp ht' => ?_⟩
  have h0 := posPart_of_nonpos (ht _ (Band.range_mono hJ J.lo_mem))
  rw [h.nonpos ((ht' _ J.lo_mem).trans h0.le)]
  exact hx.2 J hJ p hp

theorem family_const (I : Band) (p : U) (t : S) :
    X.family I (fun _ => p) (fun _ => t) = X.level I p t := by
  rw [h.to_layer, Layer.family_const, layer_level, h.pos]

theorem family_le_level (hp : ∀ r ∈ I.range, C r ≤ p)
    (ht : ∀ r ∈ I.range, t ≤ (v r)⁺) :
    X.family I C v ≤ X.level I p t := by
  rw [← h.family_const]
  exact h.family_mono' le_rfl hp ht

theorem level_le_family (hp : ∀ r ∈ I.range, p ≤ C r)
    (ht : ∀ r ∈ I.range, v r ≤ t⁺) :
    X.level I p t ≤ X.family I C v := by
  rw [← h.family_const]
  exact h.family_mono' le_rfl hp ht

end Regular

omit [Module ℝ S] in
theorem pos_sub_le [IsOrderedAddMonoid S] (ht : 0 ≤ t) (s : S) :
    s⁺ - t ≤ (s - t)⁺ := by
  rw [posPart_def, sub_eq_add_neg, sup_add, zero_add, ← sub_eq_add_neg]
  exact sup_le (le_posPart _) ((neg_nonpos.mpr ht).trans (posPart_nonneg _))

namespace Regular

variable [IsOrderedAddMonoid U] [PosSMulMono ℝ U] [IsOrderedAddMonoid S] [PosSMulMono ℝ S]
variable {X} (h : X.Regular)
include h

theorem family_closed {d : U} {e : S} (hd : 0 ≤ d) (he : 0 ≤ e)
    (hx : ∀ ε : ℝ, 0 < ε → x ∈ X.family I (fun r => C r + ε • d) (fun r => v r - ε • e)) :
    x ∈ X.family I C v :=
  ⟨(hx 1 one_pos).1, fun J hJ _ _ hp ht =>
    h.closed hd he fun ε hε => (hx ε hε).2 J hJ _ _
      (fun r hr => add_le_add (hp r hr) le_rfl)
      (fun r hr => (sub_le_sub_right (ht r hr) _).trans (pos_sub_le (smul_nonneg hε.le he) _))⟩

end Regular
end Shape
end OAI.NumberTheory.Langlands.BlochKato.TP
