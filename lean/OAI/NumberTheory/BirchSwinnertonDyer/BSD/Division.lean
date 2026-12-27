module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BoxOps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VPBatch

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

/-!
# Unary divisions

If mass of one pole is exactly `n` times the mass (> 0) of a second,
a box using the former on one axis decomposes into the sum of `n`
copies of the box using the latter. This strengthens the retract
construction in `Column`: in this situation, each piece has full
allowed width, and we may transfer to it along projections with
common complement.

Here we express this also for growing n and VP. The two directions
are given entrywise by evaluations of single projections, with left
width precisely the smaller width. This does *not* require upper bounds
on the top widths involved.
-/

namespace BSD.P2.Box

variable {I P : Type*} [AddCommGroup P] [Lattice P] [Mass P ℝ] {p q r : P}
variable {C : Type*} [Category C] [Preadditive C]

/-- A division of p into copies of q, by single-step projections. -/
structure Division (p q : P) (n : ℕ) where
  piece : Finset (Fin n) → P
  le (S) : piece S ≤ p
  empty : mass (piece ∅) ≤ (0 : ℝ)
  full : piece Finset.univ = p
  peel (S) (k) (hk : k ∉ S) : UnarySplit (piece (insert k S)) (piece {k}) (piece S)
  width (k) : mass (piece {k}) = (mass q : ℝ)
  rest : Fin n → P
  pieceSplit (k) : UnarySplit (p ⊔ q) (piece {k}) (rest k)
  copySplit (k) : UnarySplit (p ⊔ q) q (rest k)
  cross (j k) : j ≠ k → piece {j} ≤ rest k

variable {n : ℕ}
theorem exists_division [IsOrderedAddMonoid P] [Fresh P] (hq : (0 : ℝ) < mass q)
    (h : (mass p : ℝ) = n * mass q) : Nonempty (Division p q n) := by
  have : count q p = n := by simp [count,h,hq.ne']
  subst n
  let : Positive q := ⟨hq⟩
  let w := pieces q p
  have bound (S : Finset (Fin (count q p))) :
      (mass (w.piece S) : ℝ) ≤ ∑ k ∈ S, mass (w.piece {k}) := by
    induction S using Finset.induction_on with
    | empty => simpa using w.empty
    | @insert k S hk ih =>
      rw [Finset.sum_insert hk, (w.peel S k hk).mass_eq]
      exact add_le_add le_rfl ih
  have eq (k) : mass (w.piece {k}) = (mass q : ℝ) := by
    apply (w.width k).eq_of_not_lt
    intro hlt
    specialize bound Finset.univ
    rw [w.full, h] at bound
    apply (not_lt_of_ge bound)
    simpa using Finset.sum_lt_sum (fun j _ => w.width j) ⟨k,Finset.mem_univ k,hlt⟩
  refine ⟨⟨_, w.le, w.empty, w.full, w.peel, eq, _, w.fromRef, ?_, w.cross⟩⟩
  intro k
  apply Geometry.split
  · exact le_antisymm (sup_le le_sup_right (w.fromRef k).right)
      ((w.toRef k).sup_eq.ge.trans (sup_le_sup_left (w.smaller k) _))
  · exact (congrArg (· + mass (w.d k)) (eq k).symm).trans (w.fromRef k).mass_eq.symm

variable (V : Box I r ⥤ C) [Binary V]

@[reassoc]
lemma Split.reset {i j} {T X Y Z : Box I r} (h : Split i T X Z) (h' : Split j T Y Z) :
    h.proj V ≫ inc V h.left ≫ h'.proj V = h'.proj V := by
  refine h.ext V ?_ ?_
  · rw [h.left_proj_assoc V]
  · rw [h.right_proj_assoc V, zero_comp, h'.right_proj V]

namespace Division

abbrev toPiece (d : Division p q n) (k : Fin n) : Node P := ⟨_,_,_, d.pieceSplit k⟩
abbrev toCopy (d : Division p q n) (k : Fin n) : Node P := ⟨_,_,_, d.copySplit k⟩

variable {D : Box I r} {i : I} (d : Division (D i) q n)

lemma toBox (k) : (step i (d.toPiece k)).Valid (D.update i q) D :=
  (valid_step D i _).mono (update_le_update_iff.mpr le_sup_right)
    (update_le_self.mpr (d.le _))

lemma fromBox (k) : (step i (d.toCopy k)).Valid D (D.update i q) :=
  (valid_step D i _).mono (le_update_self.mpr le_sup_left) le_rfl

private lemma eval_toBox (k) :
    (d.toBox k).eval V = inc V (update_le_update_iff.mpr le_sup_right) ≫
      ((d.pieceSplit k).update D i).proj V ≫ inc V (update_le_self.mpr (d.le _)) := by
  rw [← Valid.eval_step V D i (d.toPiece k), Valid.eval_inc, Valid.inc_eval]

private lemma eval_fromBox (k) :
    (d.fromBox k).eval V = inc V (le_update_self.mpr le_sup_left) ≫
      ((d.copySplit k).update D i).proj V := by
  rw [← Valid.eval_step V D i (d.toCopy k), Valid.inc_eval]

lemma both (k) : (d.toBox k).eval V ≫ (d.fromBox k).eval V = 𝟙 _ := by
  rw [eval_toBox, eval_fromBox, Category.assoc, Category.assoc, inc_trans_assoc,
    Split.reset V ((d.pieceSplit k).update D i), ((d.copySplit k).update D i).left_proj V]

private lemma other (j k) (h : j ≠ k) :
    inc V (update_le_self.mpr (d.le {j})) ≫ (d.fromBox k).eval V = 0 := by
  rw [eval_fromBox, inc_trans_assoc,
    ← inc_trans_assoc V (update_le_update_iff.mpr (d.cross j k h)) ((d.copySplit k).update D i).right,
    ((d.copySplit k).update D i).right_proj V, comp_zero]

lemma both_ne (j k) (h : j ≠ k) :
    (d.toBox j).eval V ≫ (d.fromBox k).eval V = 0 := by
  rw [eval_toBox, Category.assoc, Category.assoc, d.other V j k h, comp_zero, comp_zero]

lemma recovery : ∑ k, (d.fromBox k).eval V ≫ (d.toBox k).eval V = 𝟙 _ := by
  let f := ∑ k, (d.fromBox k).eval V ≫ (d.toBox k).eval V
  have ok (S) (w : D.update i (d.piece S) ≤ D) : inc V w ≫ f = inc V w := by
    induction S using Finset.induction_on with
    | empty =>
      exact (Binary.vanishes _ i (by simpa using d.empty)).eq_of_src ..
    | @insert j S hj ih =>
      refine ((d.peel S j hj).update D i).ext V ?_ ?_ <;> rw [inc_trans_assoc, inc_trans]
      · unfold f
        rw [Preadditive.comp_sum, Finset.sum_eq_single j]
        · rw [eval_toBox, eval_fromBox, Category.assoc,
            Split.reset_assoc V ((d.copySplit j).update D i), inc_trans_assoc,
            ((d.pieceSplit j).update D i).left_proj_assoc V]
        · exact fun k _ h => by rw [← Category.assoc, d.other V j k (Ne.symm h), zero_comp]
        · simp
      · exact ih _
  specialize ok Finset.univ
  rw [d.full, update_eq_self] at ok
  simpa using ok le_rfl

end Division
end BSD.P2.Box

namespace BSD.Log.VP

variable {ι : Type} {R : Type*} [Ring R] {L : Plot R} {b : Budget ι} {S T : ι → Subring R}
variable {β : ι → Type} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]

/-- Exhibit the total via injections and projections. -/
def totalPresentation (h : b.Batch β) {X : Batched L b S β} {Y : VP L b S}
    (f : X ⟶ (fan β).obj Y) (g : (fan β).obj Y ⟶ X)
    (fg : ∀ i j, f.raw ⟨i,j⟩ ≫ g.raw ⟨i,j⟩ = 𝟙 _)
    (fg' : ∀ i j k, j ≠ k →
      (f.raw ⟨i,j⟩ : _ ⟶ Y.raw i) ≫ g.raw ⟨i,k⟩ = 0)
    (gf : ∀ i, ∑ j : β i, (g.raw ⟨i,j⟩ ≫ f.raw ⟨i,j⟩ : Y.raw i ⟶ Y.raw i) = 𝟙 _) :
    (total h).obj X ≅ Y where
  hom := batchDesc h f
  inv := batchLift h g
  hom_inv_id := Hom.ext fun i => by
    rw [Hom.raw_comp, Hom.raw_id]
    change Raw.sumDesc (V := Y.raw i) (fun j => f.raw ⟨i,j⟩) ≫
      Raw.sumLift (fun j => g.raw ⟨i,j⟩) = 𝟙 _
    refine Raw.sumIncl_ext fun j => Raw.sumProj_ext fun k => ?_
    rw [Category.comp_id, Raw.sumIncl_desc_assoc, Category.assoc, Raw.lift_sumProj]
    by_cases hj : j = k
    · subst j
      rw [Raw.sumIncl_proj]; exact fg i k
    · rw [Raw.sumIncl_proj_ne hj]; exact fg' i j k hj
  inv_hom_id := Hom.ext fun i => by
    rw [Hom.raw_comp]
    exact (Raw.sumLift_sumDesc (A := Y.raw i) (B := Y.raw i)
      (fun j => g.raw ⟨i,j⟩) (fun j => f.raw ⟨i,j⟩)).trans (gf i)

/-- Concretely, batch repetition corresponds to a free external factor. -/
def freeTensorTotal (x : ∀ i, Cross (T i) (S i) (S i))
    (h : b.Batch β) {Y : VP L b S} (hy : Y.IsConcrete) :
    tensorObj x (free L T (fun i => Shape.of (β i)) h) Y ≅
      (total h).obj ((fan β).obj Y) :=
  viaLabels ((free_isConcrete ..).tensor x hy)
    (.total _ (Y.license_pull hy Sigma.fst .rfl)) fun i =>
    ⟨fun _ => (Equiv.sigmaEquivProd ..).symm, by
      rintro _ ⟨j,a⟩ ⟨k,c⟩
      change (Matrix.blockDiagonal' (fun _ : β i => (Y.raw i).proj)) ⟨j,a⟩ ⟨k,c⟩ =
        (1 : Matrix (β i) (β i) R) j k * (Y.raw i).proj a c
      by_cases hj : j = k
      · subst j
        rw [Matrix.blockDiagonal'_apply_eq, Matrix.one_apply_eq, one_mul]
      · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hj, Matrix.one_apply_ne hj, zero_mul]⟩

end BSD.Log.VP

namespace BSD.P2.Box

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log
variable {I ι : Type} {P : Type*} [AddCommGroup P] [Lattice P] [Mass P ℝ] {r : P}
variable {b : Budget ι} {Ω : ι → Set I} {D : ι → Box I r}
variable {a : ι → I}
variable {q : ι → P}

lemma step_live {a : I} {Ω : Set I} (ha : a ∈ Ω) (s : Node P) :
    (step a s).live ⊆ Ω := by
  intro x hx
  by_cases e : x = a
  · exact e ▸ ha
  · exact (hx (step_of_ne e s)).elim

variable [IsOrderedAddMonoid P] [Fresh P] [Positive r]
variable {C : Type*} [Category C] [Preadditive C] {V : Box I r ⥤ C} [Binary V]
variable {A : Type*} [Ring A] {ρ : Rep V A} {L : Plot A} {M : Support I A}

namespace Rep.Cert
variable (c : ρ.Cert L M)
variable {n : ι → ℕ}

/-- The VP decomposition isomorphism using given divisions. -/
def divideTotal (ha : ∀ i, a i ∈ Ω i)
    (hD : Fits b Ω D)
    (hq : Fits b Ω (fun i => (D i).update (a i) (q i)))
    (h : b.Batch (fun i => Fin (n i)))
    (d : ∀ i, Division (D i (a i)) (q i) (n i)) :
    (VP.total h).obj ((VP.fan _).obj (c.obj hq)) ≅ c.obj hD :=
  VP.totalPresentation h
    (c.eval (hq.comp Sigma.fst) (hD.comp Sigma.fst)
      (fun x : Σ i, Fin (n i) => (d x.1).toBox x.2)
      (Short.step _ (by
        obtain ⟨f,hf,hf'⟩ := hq.fast.width
        refine ⟨_, hf.comp Sigma.fst, fun x => ?_⟩
        simpa [Division.toPiece, (d x.1).width] using hf' x.1 (a x.1)))
      (fun x => step_live (ha x.1) _))
    (c.eval (hD.comp Sigma.fst) (hq.comp Sigma.fst)
      (fun x : Σ i, Fin (n i) => (d x.1).fromBox x.2)
      (Short.step _ (by
        obtain ⟨f,hf,hf'⟩ := hq.fast.width
        refine ⟨_, hf.comp Sigma.fst, fun x => ?_⟩
        simpa [Division.toCopy] using hf' x.1 (a x.1)))
      (fun x => step_live (ha x.1) _))
    (fun i j => (d i).both ρ.rect j)
    (fun i j k => (d i).both_ne ρ.rect j k)
    (fun i => (d i).recovery ρ.rect)

/-- A free tensor factor of variable scaled-moderate size n.
Even the support of this factor is flexible, commonly empty-palette. -/
def divideIso {T : ι → Subring A} (x : ∀ i, Cross (T i) (M (Ω i)) (M (Ω i)))
    (ha : ∀ i, a i ∈ Ω i)
    (hD : Fits b Ω D)
    (hq : Fits b Ω (fun i => (D i).update (a i) (q i)))
    (h : b.Fits (fun i => Shape.of (Fin (n i))))
    (pos : ∀ i, (0 : ℝ) < mass (q i))
    (eq : ∀ i, mass (D i (a i)) = (n i : ℝ) * mass (q i)) :
    VP.tensorObj x (VP.free L T _ h) (c.obj hq) ≅ c.obj hD :=
  VP.freeTensorTotal x h (c.concrete hq) ≪≫
    c.divideTotal ha hD hq h (fun i => (exists_division (pos i) (eq i)).some)

/-- A unary width dividing the reference width. -/
def divideUnit {T : ι → Subring A} (x : ∀ i, Cross (T i) (M (Ω i)) (M (Ω i)))
    (ha : ∀ i, a i ∈ Ω i)
    (hq : Fits b Ω (fun i => (single (a i) (q i) : Box I r)))
    (h : b.Fits (fun i => Shape.of (Fin (n i))))
    (eq : ∀ i, mass r = (n i : ℝ) * mass (q i)) :
    VP.tensorObj x (VP.free L T _ h) (c.obj hq) ≅
      VP.free L _ 1 (.one b) :=
  c.divideIso (q := q) x ha (.base _ _) hq h
    (fun i => pos_of_mul_pos_right ((eq i) ▸ ref_pos r) (Nat.cast_nonneg _)) eq ≪≫
    (c.oneIso b Ω).symm

end Rep.Cert
end BSD.P2.Box

end OAI.NumberTheory.BirchSwinnertonDyer
