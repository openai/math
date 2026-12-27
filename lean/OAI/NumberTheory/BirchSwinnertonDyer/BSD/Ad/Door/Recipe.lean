module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Jump
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Rig

/-!
# Recipes

Abstract words for loop and arc gates with a shear target to approximate
(in the loop case). The words can be chosen before the scales.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
open Cal Common.TruncPath Matrix Filter _root_.Topology Topology

variable {B : Latch} {t : Tip B.U} {a : Arc t.base B.one}
  (b : Batch B t a)

abbrev Desk := b.J → Pier B t
abbrev Pennon := Matrix b.I b.I ℤ

@[expose] def deskLoop (γ : b.J → Loop t.base) : Desk b :=
  fun j => .city (γ j • Post.aux a)

@[expose] def home : Desk b := fun _ => .city (Post.aux a)
@[expose] def away (q : b.J → Quill) : Desk b := fun j => .cusp (q j)

/-- An integral matrix whose columns are auxiliary-flag members fixed by
the auxiliary action near identity. -/
structure Rune (f : Pennon b) : Prop where
  flag (j : b.I) : (fun i => (f i j : ℂ)) ∈ b.F (Cal.aux b) 0
  fixed : ∀ᶠ g in 𝓝 (1:B.G),
    b.auxGal g * f.map (Int.castRingHom ℤ_[2]) = f.map (Int.castRingHom ℤ_[2])

/-- A recipe. Cold words (`true`) use the first kind of jump (between
post vertices), and auxiliary shears; their target ideal action is
the shear by the final matrix index. Hot words (`false`) use the
second kind of jump and aim instead to be invertible. -/
inductive Recipe : Bool → Desk b → Desk b → Pennon b → Prop
| one (c x) : Recipe c x x 0
| jump {c x y} (j : b.J) (h : Jump c (x j) (y j)) (eq : ∀ i, i ≠ j → x i = y i) :
    Recipe c x y 0
| write (γ f) (hf : Rune b f) :
    Recipe true (deskLoop b γ) (deskLoop b γ) (b.M γ * f)
| trans {c x y z f g} (h : Recipe c x y f) (h' : Recipe c y z g) :
    Recipe c x z (g+f)

namespace Recipe
variable {b}

private lemma independently {c} {x y : Desk b}
    (step : ∀ j : b.J, ∀ u v : Desk b, u j = x j → v j = y j →
      (∀ i, i ≠ j → u i = v i) → Recipe b c u v 0) :
    Recipe b c x y 0 := by
  let z (s : Finset b.J) i := if i ∈ s then y i else x i
  suffices ∀ s, Recipe b c x (z s) 0 by simpa [z] using this Finset.univ
  intro s
  induction s using Finset.induction with
  | empty =>
    rw [show z ∅ = x from funext (by simp [z])]
    apply one
  | @insert j s hj ih =>
    rw [← zero_add (0 : Pennon b)]
    exact ih.trans (step j _ _ (by simp [z,hj]) (by simp [z])
      (fun i h => by simp [z,h]))

private lemma walk (x y : b.J → Post B t) :
    Recipe b true (Pier.city ∘ x) (Pier.city ∘ y) 0 := by
  apply independently
  intro j u v hu hv h
  let z p := Function.update u j (Pier.city p)
  have hx : z (x j) = u := by ext i; by_cases e : i = j <;> simp [z,e,hu]
  have hy : z (y j) = v := by
    ext i; by_cases e : i = j
    · simp [z,e,hv]
    · simp [z,e,h i e]
  rw [← hy]
  refine nibble_to (p := x j) (P := fun p => Recipe b true u (z p) 0)
    (by rw [hx]; apply one) (fun p q h hp => ?_) _
  rw [← zero_add (0 : Pennon b)]
  exact hp.trans (.jump j (by simpa [z] using Jump.town h)
    (fun i e => by simp [z,e]))

private lemma take (γ) {f} (hf : Rune b f) :
    Recipe b true (home b) (home b) (b.M γ * f) := by
  have h : Recipe b true (home b) (deskLoop b γ) 0 :=
    walk (fun _ => Post.aux a) (fun j => γ j • Post.aux a)
  have h' : Recipe b true (deskLoop b γ) (home b) 0 :=
    walk (fun j => γ j • Post.aux a) (fun _ => Post.aux a)
  simpa using (h.trans (.write γ _ hf)).trans h'

variable (b)

theorem hot (q) : Recipe b false (home b) (away b q) 0 :=
  independently (fun j u v hu hv h => .jump j (by rw [hu,hv]; exact .arc ..) h)

-- Cold loop targets form an additive subgroup. To produce a multiple of
-- the identity, invert positive integers. That rational span contains
-- each matrix with a single nonzero column supported in a single block
-- (`dot`), by generation in that block and the deck-conjugated shear.
private lemma neg {x y c f} (h : Recipe b c x y f) : Recipe b c x y (-f) := by
  induction h with
  | one => rw [neg_zero]; apply one
  | jump j h e => rw [neg_zero]; exact .jump j h e
  | write γ f hf =>
    rw [← mul_neg]
    refine .write _ _ ⟨fun j => ?_, hf.fixed.mono fun g h => ?_⟩
    · simp only [Matrix.neg_apply, Int.cast_neg]; exact neg_mem (hf.flag j)
    · rw [Matrix.map_neg _ (map_neg _), mul_neg,h]
  | trans _ _ i j => simpa only [neg_add] using i.trans j

private def dyes : AddSubgroup (Pennon b) where
  carrier := _root_.Set.ofPred (Recipe b true (home b) (home b))
  zero_mem' := one ..
  add_mem' h k := trans k h
  neg_mem' h := neg b h

private def wash : Submodule ℚ (Matrix b.I b.I ℚ) where
  carrier := {m | ∃ n : ℕ+, (n:ℕ) • m ∈ (dyes b).map (Int.castRingHom ℚ).mapMatrix.toAddMonoidHom}
  zero_mem' := ⟨1,by simp⟩
  add_mem' := by
    rintro m m' ⟨n,h⟩ ⟨k,j⟩
    refine ⟨k*n,?_⟩
    rw [PNat.mul_coe,smul_add,mul_smul, mul_comm (k:ℕ),mul_smul]
    exact add_mem (nsmul_mem h _) (nsmul_mem j _)
  smul_mem' := by
    rintro c m ⟨n,h⟩
    let d : ℕ+ := ⟨c.den,c.den_pos⟩
    refine ⟨d*n,?_⟩
    rw [PNat.mul_coe, mul_smul, smul_comm (n:ℕ) c, show (d:ℕ) = c.den from rfl,
      ← Nat.cast_smul_eq_nsmul ℚ c.den,
      ← mul_smul, Rat.den_mul_eq_num, Int.cast_smul_eq_zsmul]
    exact zsmul_mem h _

private def dot {R : Type} [CommRing R] (s : b.J) (j : b.I) :
    (b.ι s → R) →ₗ[R] Matrix b.I b.I R where
  toFun v := of fun i k =>
    if h : i.1 = s then (if k = j then v (h ▸ i.2) else 0) else 0
  map_add' := by
    intros
    ext; simp
    split_ifs <;> simp
  map_smul' := by
    intros
    ext; simp

private lemma dot_cast {R : Type} [CommRing R] (s : b.J) (j) (v : b.ι s → ℤ) :
    (dot b s j v).map (Int.castRingHom R) = dot b s j (fun i => (v i : R)) := by
  ext; simp [dot]; split_ifs <;> simp

private lemma mul_dot {R : Type} [CommRing R] (s : b.J) (j)
    (f : ∀ i, Matrix (b.ι i) (b.ι i) R) (v : b.ι s → R) :
    blockDiagonal' f * dot b s j v = dot b s j (f s *ᵥ v) := by
  ext ⟨i,a⟩ k
  change (blockDiagonal' f *ᵥ fun t => dot b s j v t k) ⟨i,a⟩ = _
  rw [block_vec]
  by_cases h : i = s
  · subst i
    by_cases e : k = j <;> simp [dot,e]
    exact congrFun (mulVec_zero _) a
  · simp [dot,h]
    exact congrFun (mulVec_zero _) a

private lemma dot_mem (s : b.J) (j) (w : b.ι s → ℚ) :
    dot b s j w ∈ wash b := by
  obtain ⟨v,hv,hg,hs⟩ := b.generates s
  have hf : Rune b (dot b s j v) := by
    constructor
    · intro k i
      by_cases h : i = s
      · subst i
        by_cases e : k = j
        · simpa [dot,e] using! hv
        · simp [dot,e]; exact zero_mem _
      · simp [dot,h]; exact zero_mem _
    · filter_upwards [hg] with g hg
      rw [dot_cast]
      exact (mul_dot b s j (fun i => (b.seed i).auxGal g) _).trans
        (congrArg (dot b s j) hg)
  change w ∈ (wash b).comap (dot b s j)
  apply (show (⊤ : Submodule ℚ (b.ι s → ℚ)) ≤ _ from ?_) (Submodule.mem_top)
  rw [← hs,Submodule.span_le]
  rintro _ ⟨γ,rfl⟩
  refine ⟨1,_,take (fun _ => γ) hf,?_⟩
  rw [b.M_apply,mul_dot,PNat.one_coe,one_smul]
  exact dot_cast b s j _

private lemma one_mem_wash : (1 : Matrix b.I b.I ℚ) ∈ wash b := by
  let m (j : b.I) := dot b j.1 j (fun i => if i = j.2 then (1:ℚ) else 0)
  suffices ∑ j, m j = 1 from this ▸ Submodule.sum_mem _ (fun _ _ => dot_mem ..)
  ext ⟨s,i⟩ ⟨t,k⟩
  rw [Matrix.sum_apply, Finset.sum_eq_single_of_mem (⟨t,k⟩:b.I) (Finset.mem_univ _)]
  · by_cases e : s = t
    · subst t; simp [m,dot,one_apply]
    · simp [m,dot,e,one_apply]
  · intro j _ hj; simp [m,dot,Ne.symm hj]

theorem cold : ∃ n : ℕ+, Recipe b true (home b) (home b) ((n:ℕ) • 1) := by
  obtain ⟨n,f,hf,e⟩ := one_mem_wash b
  refine ⟨n, ?_⟩
  have eq : f = (n:ℕ) • (1 : Pennon b) := by
    change ((Int.castRingHom ℚ).mapMatrix f) = _ at e
    rw [← map_one (Int.castRingHom ℚ).mapMatrix, ← map_nsmul] at e
    ext i j
    apply Int.cast_injective (α:=ℚ)
    exact (congrArg (fun m => m i j) e :)
  rw [← eq]
  exact hf

end Recipe
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
