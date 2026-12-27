module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Press.Stylus

/-!
# Masking

Our tests allow unknown free coordinates when accessing a book Z.
Can we force the values in free coordinates to be zero? Yes, by a
sign trick. We have to change the book; e.g., when aiming for a
lower bound by a column test,

* replace Z by its join with a sign turn;
* averaging the two columns (sign change on free coordinates) gives
  a column into the new book;
* provided that join is preserved by restriction, the band rank on
  labels vanishing on the free coordinates is unchanged.

The last is because on such label subgroups the sign acts trivially,
and taking subgroup residue preserves joins.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Press
open Ad Macro Obj _root_.Filter Filter _root_.Matrix Matrix Rank

variable {p : Press} {ι : Type} [DecidableEq ι]

section
variable (A : Finset ι)

def signs (R : Type*) [Ring R] : Matrix ι ι R :=
  diagonal (fun i => if i ∈ A then -1 else 1)

variable [Fintype ι]

lemma signs_mul (R : Type*) [Ring R] : signs A R * signs A R = 1 := by
  simp [signs,diagonal_mul_diagonal, ← diagonal_one]
  intro; split_ifs <;> simp

omit [Fintype ι] in
lemma signs_int (R : Type*) [Ring R] :
    (signs A ℤ).map (Int.castRingHom R) = signs A R := by
  ext i j; simp [signs,diagonal_apply,apply_ite Int.cast]

lemma signs_unit (R : Type*) [Ring R] : IsUnit (signs A R) :=
  ⟨⟨_,_,signs_mul A R,signs_mul A R⟩,rfl⟩


lemma signs_inv (R : Type*) [CommRing R] : (signs A R)⁻¹ = signs A R :=
  inv_eq_left_inv (signs_mul A R)

lemma signs_reader (σ : Side) : σ.reader (signs A ℂ) = signs A ℂ := by
  cases σ
  · exact signs_inv ..
  · simp [Side.reader,signs]

def reflect (Z : p.Book ι) : p.Book ι :=
  Z.turn (fun _ => signs A ℂ)

def tint (p : Press) : Wire (p.Letters (ι × Fin 2)) (p.Letters (ι × Fin 2)) :=
  fun i => Cal.send (p.depth i.1) (signs A ℤ_[2])

lemma tint_apply (l) (z : p.Letters (ι × Fin 2) l) (i : ι) (j : Fin 2) :
    tint A p l z (i,j) = if i ∈ A then -z (i,j) else z (i,j) := by
  simp [tint, Cal.send_apply, signs,diagonal_apply,apply_ite (PadicInt.toZModPow _)]

lemma tint_iso (Z : p.Book ι) : (banded Z).Iso (tint A p) (banded (reflect A Z)) := by
  have h := iso_turn Z (signs A ℤ) (signs_unit ..)
  rw [signs_int,signs_int,signs_inv] at h
  exact h

end

variable [Fintype ι]

/-- Book masked on A. For a lower bound, uses a join. -/
def mask (σ : Side) (A : Finset ι) (Z : p.Book ι) : p.Book ι :=
  merge σ Z (reflect A Z)


/-- Mask trick for passing from a lift in the access test to the
actual target. -/
lemma Access.fix {A : Finset ι} {σ : Side} {Z : p.Book ι} {Y : p.Sheet} {x y}
    (h : Access σ Z y Y)
    (hy : ∀ᶠ n in p.e.filter, Faces A (x n) (y n))
    (hx : ∀ n, Split.Off A (x n)) :
    Access σ (mask σ A Z) x Y := by
  have k : Access σ (reflect A Z) (fun n => signs A ℂ *ᵥ y n) Y := by
    rw [reflect, Access.turn (Eventually.of_forall fun _ => signs_unit ..)]
    simp only [signs_reader, mulVec_mulVec, signs_mul, one_mulVec]
    exact h
  apply (h.mean k).congr
  filter_upwards [hy] with n hn
  ext i
  by_cases hi : i ∈ A
  · simp [hx n hi,signs,hi,mulVec_diagonal]
  · simp [hn hi,signs,hi,mulVec_diagonal]
    ring

/-- Can use masks: band sees the lattice operations. -/
structure Maskable (Z : p.Book ι) : Prop where
  lower A : banded (mask .lower A Z) = banded Z ⊔ banded (reflect A Z)
  upper A : banded (mask .upper A Z) = banded Z ⊓ banded (reflect A Z)


namespace Maskable

variable {Z : p.Book ι}

lemma of_interval {X Y : p.Book ι} (held : Held X Y)
    (h : Z.full ∈ Set.Icc X.full Y.full)
    (k : ∀ A, (reflect A Z).full ∈ Set.Icc X.full Y.full) :
    Maskable Z where
  lower A := by
    rw [banded_eq,mask,merge,Roll.full_high, (p.lens _).sup held h (k A),banded_eq,banded_eq]
  upper A := by
    rw [banded_eq,mask,merge,Roll.full_low, (p.lens _).inf held h (k A),banded_eq,banded_eq]

lemma sub (hz : Maskable Z) (A : Finset ι) (H : p.Test (ι × Fin 2))
    (off : ∀ l z, z ∈ H l → ∀ i ∈ A, ∀ j, z (i,j) = 0) :
    bite (mask .lower A Z) H = bite Z H := by
  have ins : (banded Z).ins H.inc = (banded (reflect A Z)).ins H.inc := by
    apply Iso.of_id
    apply (tint_iso A Z).ins H.ses.inj H.ses.inj p.e.full.bij_id
    refine Eventually.of_forall fun l => AddMonoidHom.ext fun z => ?_
    change tint A p l z.val = z.val
    ext ⟨i,j⟩
    rw [tint_apply]
    split
    · rw [off l z z.2 _ ‹_›,neg_zero]
    · rfl
  rw [bite,hz.lower,Obj.rank,ins_sup _ _ H.ses.inj,← ins,sup_idem]
  rfl


lemma quot (hz : Maskable Z) (A : Finset ι) (H : p.Test (ι × Fin 2))
    (all : ∀ l z, (∀ i ∉ A, ∀ j, z (i,j) = 0) → z ∈ H l) :
    (banded (mask .upper A Z)).out H.quo = (banded Z).out H.quo := by
  have out : (banded Z).out H.quo = (banded (reflect A Z)).out H.quo := by
    apply Iso.of_id
    apply (tint_iso A Z).out H.ses.surj H.ses.surj p.e.full.bij_id
    refine Eventually.of_forall fun l => AddMonoidHom.ext fun z => ?_
    change (↑(tint A p l z) : _ ⧸ H l) = ↑z
    exact QuotientAddGroup.eq.mpr (all _ _ fun i hi j => by simp [tint_apply,hi])
  rw [hz.upper,out_inf _ _ H.ses.surj,← out,inf_idem]

lemma score_lower (hz : Maskable Z) (t : Split ι) :
    score t (mask .lower t.K Z) = score t Z := by
  have e H := hz.sub t.K (p.packed t H)
    (fun _ _ h => ((mem_pack_iff _ _).mp h).1)
  funext H
  rw [score,score,e,e]

lemma score_upper (hz : Maskable Z) (t : Split ι) :
    score t (mask .upper t.Lᶜ Z) = score t Z := by
  have e H := hz.quot t.Lᶜ (p.packed t H) (by
    intro l z h
    exact pack_mono _ _ bot_le ((mem_pack_bot _ _).mpr (by simpa using h)))
  funext H
  have b (Y : p.Book ι) :
      p.d (2 * score t Y H) = bite Y (p.packed t H) - bite Y (p.packed t ⊥) := by
    rw [bite_score,score_bot,sub_zero]
  have eq : p.d (2 * score t (mask .upper t.Lᶜ Z) H) = p.d (2 * score t Z H) := by
    rw [b,b]
    unfold bite
    simp only [rank_quot,e]
    abel
  dlinarith [eq]


lemma score_extra (hz : Maskable Z) (t : Split ι) (j : t.V) :
    score t (mask .lower (t.extras j) Z) (ray (fun _ => Pi.single j 1) 0)
      = score t Z (ray (fun _ => Pi.single j 1) 0) := by
  rw [score,score,hz.sub,hz.sub]
  · intro l z h i hi
    exact (mem_pack_bot _ _).mp h i (t.extra_right j hi)
  · intro l z h i hi
    exact (mem_pack_single _ _ j).mp h i (t.extra_right j hi) (Finset.mem_erase.mp hi).1

end Maskable

/-! ## Masked access endpoints -/

variable {Z : p.Book ι} {Y : p.Sheet} {t : Split ι}
    {x : ℕ → t.V → ℤ} {m : ℕ} {δ : ℝ}

omit [Fintype ι] in
lemma off_lower (t : Split ι) (x) : ∀ n : ℕ, Split.Off t.K ((t.target ∘ x) n) :=
  fun _ => t.off_K_embed _

lemma off_upper (t : Split ι) (x) : ∀ n : ℕ, Split.Off t.Lᶜ ((t.target ∘ x) n) :=
  fun _ _ h => t.on_L_embed _ (Finset.mem_compl.mp h)

omit [Fintype ι] in
lemma off_extra (t : Split ι) (j : t.V) :
    ∀ n : ℕ, Split.Off (t.extras j) ((t.target ∘ (fun _ => Pi.single j 1)) n) := by
  intro _ i hi
  simp only [Function.comp_apply,Split.target,Split.embed_apply]
  split
  · rename_i h
    have ne : (⟨i,h⟩ : t.V) ≠ j :=
      fun e => (Finset.mem_erase.mp hi).1 (congrArg Subtype.val e)
    simp [ne]
  · rfl


lemma Maskable.hot (hz : Maskable Z)
    (a : Access .lower (mask .lower t.K Z) (t.target ∘ x) Y)
    (lit : Lit Y m δ) :
    Hot p.s p.breadth (score t Z) (fun n i => (x n i : ℤ_[2])) m δ := by
  rw [← hz.score_lower]
  exact score_hot _ _ a.probe lit

lemma Maskable.cold (hz : Maskable Z)
    (a : Access .upper (mask .upper t.Lᶜ Z) (t.target ∘ x) Y)
    (dim : Dimmed Y m δ) :
    Cold p.s (score t Z) (fun n i => (x n i : ℤ_[2])) m δ := by
  rw [← hz.score_upper]
  exact score_cold _ _ a.draw dim

lemma Maskable.extra (hz : Maskable Z)
    {j : t.V}
    (a : Access .lower (mask .lower (t.extras j) Z)
      (t.target ∘ fun _ => Pi.single j 1) Y)
    (rank : p.d (2 * δ) ≤ bite Y ⊤) :
    δ ≤ score t Z (ray (fun _ => Pi.single j 1) 0) := by
  have q := a.probe
  rw [atTwo_single] at q
  rw [← hz.score_extra]
  dlinarith [rank,score_one _ _ q]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Press
