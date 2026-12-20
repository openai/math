module
public import OAI.NumberTheory.BSD.RADCOM.C03.Casting.Mass

/-!
# Forks

Partition into two, for direct sums.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C03.Casting
open OAI.NumberTheory.HeckeWeil AR G C02

variable {ι κ τ υ : Type}

structure Fork (l : ι → τ) (r : κ → τ) : Prop where
  left : Function.Injective l
  right : Function.Injective r
  ne (i j) : l i ≠ r j
  cover (k) : (∃ i, l i = k) ∨ (∃ j, r j = k)

namespace Fork
variable {l : ι → τ} {r : κ → τ} (h : Fork l r)

lemma sum : Fork (Sum.inl : ι → ι ⊕ κ) Sum.inr :=
  ⟨fun _ _ e => Sum.inl.inj e, fun _ _ e => Sum.inr.inj e,
    by simp, by rintro (i|j) <;> simp⟩

/-- Left and right types. -/
def side (ι κ : Type) : Bool → Type
  | false => ι
  | true => κ

def both {M : Bool → Sort*} (x : M false) (y : M true) (b) : M b :=
  Bool.rec x y b

instance [Fintype ι] [Fintype κ] : ∀ b, Fintype (side ι κ b) :=
  both (inferInstanceAs (Fintype ι)) (inferInstanceAs (Fintype κ))

def ends (l : ι → τ) (r : κ → τ) : ∀ b, side ι κ b → τ := both l r

include h
lemma swap : Fork r l :=
  ⟨h.right,h.left,fun _ _ => (h.ne _ _).symm,fun k => (h.cover k).symm⟩

lemma divides : Divides (ends l r) where
  inj := both h.left h.right
  eq := by
    rintro (_|_) (_|_) i j e
    · rfl
    · exact (h.ne i j e).elim
    · exact (h.ne j i e.symm).elim
    · rfl
  cover k := (h.cover k).elim (fun e => ⟨false,e⟩) (fun e => ⟨true,e⟩)

lemma exists_stitch (X : Type*) (p : ι → X) (q : κ → X) :
    ∃ g : τ → X, (∀ i, g (l i) = p i) ∧ (∀ j, g (r j) = q j) := by
  obtain ⟨g,hg⟩ := h.divides.exists_stitch X (both p q)
  exact ⟨g,hg false,hg true⟩

lemma exists_equiv {ι' κ' τ' : Type} {l' : ι' → τ'} {r' : κ' → τ'}
    (k : Fork l' r') (e : ι ≃ ι') (f : κ ≃ κ') :
    ∃ g : τ ≃ τ', (∀ i, g (l i) = l' (e i)) ∧ (∀ j, g (r j) = r' (f j)) := by
  obtain ⟨g,hg⟩ := h.divides.exists_equiv k.divides (both e f)
  exact ⟨g,hg false,hg true⟩

open Wire
variable {F : Frame} {A : F} [Fintype τ]

lemma ext_col {x y : Wire A τ υ} (hl : x * fwd A l = y * fwd A l)
    (hr : x * fwd A r = y * fwd A r) : x = y :=
  eq_of_cover h.divides x y (both hl hr)

lemma ll [DecidableEq ι] : back A l * fwd A l = 1 := back_fwd _ h.left
lemma rr [DecidableEq κ] : back A r * fwd A r = 1 := back_fwd _ h.right
lemma lr : back A l * fwd A r = 0 := back_fwd_disjoint _ _ h.ne
lemma rl : back A r * fwd A l = 0 := h.swap.lr

lemma split [Fintype ι] [Fintype κ] [DecidableEq τ] :
    fwd A l * back A l + fwd A r * back A r = 1 := by
  classical
  apply h.ext_col
  · rw [Matrix.add_mul, Matrix.mul_assoc, h.ll, Matrix.mul_assoc, h.rl]
    simp
  · rw [Matrix.add_mul, Matrix.mul_assoc, h.lr, Matrix.mul_assoc, h.rr]
    simp

end Fork

open Fork
variable {P : Type} {ν : P → ℝ} {S : Stage ν} {A : S.F}
variable [Fintype ι] [Fintype κ] [Fintype τ]
  {l : ι → τ} {r : κ → τ} (h : Fork l r)

namespace Dye

def sides (a : Dye S A ι) (b : Dye S A κ) : ∀ i, Dye S A (side ι κ i) :=
  both a b

variable [∀ v, Polished (S.Y v)]

def pair (h : Fork l r) (a : Dye S A ι) (b : Dye S A κ) : Dye S A τ :=
  pack h.divides (sides a b)

lemma pair_left (a : Dye S A ι) (b : Dye S A κ) :
    Part l a (pair h a b) := part_pack h.divides (sides a b) false

lemma pair_right (a : Dye S A ι) (b : Dye S A κ) :
    Part r b (pair h a b) := part_pack h.divides (sides a b) true

lemma eq_pair {a : Dye S A ι} {b : Dye S A κ} {z}
    (p : Part l a z) (q : Part r b z) : z = pair h a b := by
  apply test_eq
  intro k
  rcases h.cover k with e|e
  · exact ⟨_,_,l,a,e,p,pair_left h a b⟩
  · exact ⟨_,_,r,b,e,q,pair_right h a b⟩

@[simp] lemma pair_zero : pair h 0 0 = (0 : Dye S A τ) :=
  (eq_pair h (part_zero _ h.left) (part_zero _ h.right)).symm

lemma pair_mono {a a' : Dye S A ι} {b b' : Dye S A κ} (ha : a ≤ a') (hb : b ≤ b') :
    pair h a b ≤ pair h a' b' := by
  apply test
  intro k
  rcases h.cover k with e|e
  · exact ⟨_,_,l,_,_,e,pair_left h a b,pair_left h a' b',ha⟩
  · exact ⟨_,_,r,_,_,e,pair_right h a b,pair_right h a' b',hb⟩

lemma pair_hue {a a' : Dye S A ι} {b b' : Dye S A κ} {v}
    (ha : a.hue v = a'.hue v) (hb : b.hue v = b'.hue v) :
    (pair h a b).hue v = (pair h a' b').hue v := by
  apply Tile.test_eq
  intro k
  rcases h.cover k with e|e
  · exact ⟨_,_,l,_,e,pair_left h a b v,ha.symm ▸ pair_left h a' b' v⟩
  · exact ⟨_,_,r,_,e,pair_right h a b v,hb.symm ▸ pair_right h a' b' v⟩

end Dye
namespace Chip
open Wire

def sides (x : Chip S A ι) (y : Chip S A κ) : ∀ i, Chip S A (side ι κ i) :=
  both x y

variable [Polished S.X] [Cell.ExactTheory]

lemma pack_finite {D : Type*} [Fintype D] {I : D → Type} [∀ p, Fintype (I p)]
    {e : ∀ p, I p → κ} (he : Divides e) (x : ∀ p, Chip S A (I p)) :
    pack he x = Finset.univ.sup (fun p => map (fwd A (e p)) (x p)) := by
  unfold pack
  apply le_antisymm
  · exact Finset.sup_mono (Finset.subset_univ _)
  apply Finset.sup_le
  intro p _
  cases isEmpty_or_nonempty (I p) with
  | inl _ =>
    rw [Subsingleton.elim (x p) ⊥, (gc _).l_bot]
    exact bot_le
  | inr hp =>
    exact Finset.le_sup (f := fun p => map (fwd A (e p)) (x p))
      ((he.mem_live p).mpr hp)

def pair (h : Fork l r) (x : Chip S A ι) (y : Chip S A κ) : Chip S A τ :=
  pack h.divides (sides x y)

lemma part_pair (x : Chip S A ι) (y : Chip S A κ) (b) :
    Part (ends l r b) (sides x y b) (pair h x y) :=
  part_pack h.divides (sides x y) b

lemma pair_left (x : Chip S A ι) (y : Chip S A κ) :
    Part l x (pair h x y) := part_pair h x y false

lemma pair_right (x : Chip S A ι) (y : Chip S A κ) :
    Part r y (pair h x y) := part_pair h x y true

lemma pair_eq (x : Chip S A ι) (y : Chip S A κ) :
    pair h x y = map (fwd A l) x ⊔ map (fwd A r) y := by
  rw [pair, pack_finite, show Finset.univ = {false,true} by decide, Finset.sup_insert,
    Finset.sup_singleton]
  rfl

lemma pair_bot (x : Chip S A ι) : pair h x ⊥ = map (fwd A l) x := by
  rw [pair_eq,(gc _).l_bot,sup_bot_eq]

lemma mass_pair (x : Chip S A ι) (y : Chip S A κ) :
    (pair h x y).mass = x.mass + y.mass := by
  rw [mass_pack h.divides (sides x y) _ (part_pair h x y),
    finsum_eq_sum_of_fintype, Fintype.sum_bool, add_comm]
  rfl

include h in
lemma mass_axis (x : Chip S A ι) : (map (fwd A l) x).mass = x.mass := by
  rw [← pair_bot h, mass_pair, mass_bot, add_zero]

lemma reg_pair (x : Chip S A ι) (y : Chip S A κ) :
    (pair h x y).Reg ↔ x.Reg ∧ y.Reg :=
  (reg_pack h.divides (sides x y) _ (part_pair h x y)).trans Bool.forall_bool

lemma deg_pair [∀ v, Polished (S.Y v)] (a : Dye S A ι) (b : Dye S A κ)
    {x : Chip S A ι} {y : Chip S A κ} (hx : x.Reg) (hy : y.Reg) :
    deg (Dye.pair h a b) (pair h x y) = deg a x + deg b y := by
  rw [deg_pack h.divides (sides x y) _ (part_pair h x y) (Dye.sides a b) (Dye.pair h a b)
    (Dye.part_pack h.divides (Dye.sides a b)) ((reg_pair h x y).mpr ⟨hx,hy⟩),
    finsum_eq_sum_of_fintype, Fintype.sum_bool, add_comm]
  rfl

end Chip
end OAI.NumberTheory.BSD.RADCOM.C03.Casting
