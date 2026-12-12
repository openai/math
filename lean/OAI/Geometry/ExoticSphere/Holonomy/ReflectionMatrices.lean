import OAI.Geometry.ExoticSphere.Holonomy.SignedDisks

/-!
Tensor products of the individual reflection matrices change from the actual signs of placed words
to the normalized signs.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy.DiskComparison

open Skein.EnhancedSewing AnnularWords SignedDisks OAI.RepresentationTheory.Algebraic

set_option backward.isDefEq.respectTransparency false

namespace MatrixCorrection

variable {h : PhaseMode}
variable (P : RepresentationTheory.MixedTensor.Contractions.TensorAutomorphism) (hP : P.Involutive)

abbrev WordMatrix (w : Signs) :=
  Matrix (Fin w.n → BasisIndex) (Fin w.n → BasisIndex) ℂ

def reflectionMatrix (w : Signs) (d : Bool) : WordMatrix w :=
  if e : w.weight = 0 then
    if d then P.intertwiner ⟨w, fun _ => e⟩ else 1
  else 1

lemma reflectionMatrix_direct (w : Signs) : reflectionMatrix P w false = 1 := by
  unfold reflectionMatrix; split <;> rfl

lemma reflectionMatrix_on (w : Word .lifted) :
    reflectionMatrix P w.toSigns true = P.intertwiner w := by
  rw [reflectionMatrix, dite_eq_left (w.balanced rfl)]
  rfl

include hP in
lemma reflectionMatrix_sq (w : Signs) (d : Bool) :
    reflectionMatrix P w d * reflectionMatrix P w d = 1 := by
  unfold reflectionMatrix
  split
  · split
    · exact P.intertwiner_sq hP _
    · exact Matrix.one_mul _
  · exact Matrix.one_mul _

abbrev signedWord (w : Word h) (d : Bool) : Word h :=
  ⟨⟨w.n, if d then (dual w).sign else w.sign⟩, by
    cases d
    · exact w.balanced
    · exact (dual w).balanced⟩

lemma signedWord_bit (w : Word h) (d : Bool) (a) :
    (signedWord w d).sign a = (d ^^ w.sign a) := by
  cases d
  · exact (Bool.false_xor _).symm
  · exact (Bool.true_xor _).symm

lemma reflectionMatrix_mem (w : Word h) (d : Bool) :
    Intertwines (signedWord w d) (signedWord w (if w.weight = 0 then false else d))
      (reflectionMatrix P w.toSigns d) := by
  intro g
  by_cases e : w.weight = 0
  · rw [ite_eq_left e]
    cases d
    · rw [reflectionMatrix_direct, Matrix.one_mul, Matrix.mul_one]
    · rw [reflectionMatrix, dite_eq_left e]
      exact P.intertwiner_equivariant ⟨w.toSigns, fun _ => e⟩ g
  rw [ite_eq_right e, reflectionMatrix, dite_eq_right e, Matrix.one_mul, Matrix.mul_one]

include hP in
lemma reflectionMatrix_cross (w : Word .lifted) (d : Bool) :
    reflectionMatrix P w.toSigns d * P.intertwiner (signedWord w d) = reflectionMatrix P w.toSigns
      (!d) := by
  cases d
  · rw [reflectionMatrix_direct, Matrix.one_mul, Bool.not_false, reflectionMatrix_on]
    rfl
  rw [reflectionMatrix_on, Bool.not_true, reflectionMatrix_direct]
  change P.intertwiner w * (show RepHom w w from P.intertwiner (dual w)) = _
  rw [P.intertwiner_dual, P.intertwiner_sq hP]

abbrev ColumnIndex (s : DiskWords h) := Fin s.width → BasisIndex

abbrev MatrixFamily (s : DiskWords h) := ∀ i, WordMatrix (s.w i).toSigns

def splitColumnIndex (s : DiskWords h) :
    ColumnIndex s ≃ (∀ i, (s.w i).cols) where
  toFun r i := r ∘ s.orderedBlocks.index i
  invFun := s.orderedBlocks.fill
  right_inv f := funext fun i => funext fun a => s.orderedBlocks.fill_pin f i a
  left_inv r := funext fun k => by
    obtain ⟨i, a, rfl⟩ := s.orderedBlocks.covers k
    exact s.orderedBlocks.fill_pin (fun j => r ∘ s.orderedBlocks.index j) i a

def tensorMatrix (s : DiskWords h) (f : MatrixFamily s) :
    Matrix (ColumnIndex s) (ColumnIndex s) ℂ :=
  (kron f).submatrix (splitColumnIndex s) (splitColumnIndex s)

lemma tensorMatrix_apply (s : DiskWords h) (f : MatrixFamily s) (r t) :
    MatrixCorrection.tensorMatrix s f r t = ∏ i, f i (r ∘ s.orderedBlocks.index i)
      (t ∘ s.orderedBlocks.index i) := rfl

lemma tensorMatrix_congr {s : DiskWords h} {f g : MatrixFamily s} (e : ∀ i, f i = g i) :
    MatrixCorrection.tensorMatrix s f = MatrixCorrection.tensorMatrix s g :=
  congrArg _ (funext e)

lemma tensorMatrix_one (s : DiskWords h) :
    MatrixCorrection.tensorMatrix s (fun _ => 1) = 1 := by
  rw [MatrixCorrection.tensorMatrix, kron_one, Matrix.submatrix_one_equiv]

lemma tensorMatrix_mul (s : DiskWords h) (f g : MatrixFamily s) :
    MatrixCorrection.tensorMatrix s f * MatrixCorrection.tensorMatrix s g =
      MatrixCorrection.tensorMatrix s (fun i => f i * g i) := by
  rw [MatrixCorrection.tensorMatrix, MatrixCorrection.tensorMatrix, MatrixCorrection.tensorMatrix,
      Matrix.submatrix_mul_equiv, kron_mul]

lemma tensorMatrix_scaling (s : DiskWords h) (c : s.Pos → ℂ) (f : MatrixFamily s) :
    (∏ i, c i) • MatrixCorrection.tensorMatrix s f = MatrixCorrection.tensorMatrix s
      (fun i => c i • f i) := by
  ext r t
  rw [Matrix.smul_apply, tensorMatrix_apply, tensorMatrix_apply, smul_eq_mul,
      ← Finset.prod_mul_distrib]
  rfl

lemma read_bit (s : DiskWords h) (d : s.Tag) (i a) :
    (s.text d).sign (s.orderedBlocks.index i a) = (signedWord (s.w i) (d i)).sign a :=
  ((s.wordPattern d).signs i a).trans (signedWord_bit _ _ _).symm

lemma orderedBlocks_prod (s : DiskWords h) (f : Fin s.width → ℂ) :
    ∏ k, f k = ∏ i, ∏ a, f (s.orderedBlocks.index i a) := by
  rw [← s.orderedBlocks.decode.prod_comp f, Fintype.prod_sigma]
  rfl

lemma read_act (s : DiskWords h) (d : s.Tag) (g : GL₂) :
    act (s.text d) g =
      MatrixCorrection.tensorMatrix s (fun i => act (signedWord (s.w i) (d i)) g) := by
  ext r t
  rw [act_eq_kron, kron_apply, orderedBlocks_prod s, tensorMatrix_apply]
  apply Finset.prod_congr rfl
  intro i _
  rw [act_eq_kron, kron_apply]
  apply Finset.prod_congr rfl
  intro a _
  rw [read_bit]
  rfl

lemma diskWords_width (s : DiskWords h) :
    s.width = ∑ i, s.shape i := by
  change Fintype.card (Σ i, Fin (s.shape i)) = _
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]

lemma read_tint (s : DiskWords .lifted) (d : s.Tag) :
    P.lengthFactor (s.text d) = ∏ i, P.lengthFactor (signedWord (s.w i) (d i)) := by
  change P.capScalar ^ (s.width / 2) = ∏ i, P.capScalar ^ (s.shape i / 2)
  rw [Finset.prod_pow_eq_pow_sum]
  have e : 2 * (∑ i, s.shape i / 2) = s.width := by
    rw [diskWords_width, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hi := (s.w i).parity
    rw [(s.w i).balanced rfl] at hi
    unfold DiskWords.shape
    omega
  rw [← e]
  congr 1
  omega

lemma read_eps (s : DiskWords .lifted) (d : s.Tag) :
    P.intertwiner (s.text d) =
      MatrixCorrection.tensorMatrix s (fun i => P.intertwiner (signedWord (s.w i) (d i))) := by
  unfold RepresentationTheory.MixedTensor.Contractions.TensorAutomorphism.intertwiner
  rw [read_tint, read_act, tensorMatrix_scaling]

def tensorReflection (x : SignedDisks h) : x.arr x :=
  MatrixCorrection.tensorMatrix x.words (fun i => reflectionMatrix P (x.words.w i).toSigns
      (x.signs i))

include hP in
lemma tensorReflection_sq (x : SignedDisks h) :
    tensorReflection P x * tensorReflection P x = 1 := by
  rw [tensorReflection, tensorMatrix_mul, ← tensorMatrix_one x.words]
  apply tensorMatrix_congr
  exact fun _ => reflectionMatrix_sq P hP _ _

lemma tensorReflection_direct (x : SignedDisks h) (e : x.signs = x.words.direct) :
    tensorReflection P x = 1 := by
  rw [tensorReflection, ← tensorMatrix_one x.words]
  apply tensorMatrix_congr
  intro i
  rw [e]
  exact reflectionMatrix_direct P _

lemma tensorReflection_mem (x : SignedDisks h) :
    Intertwines x.actual x.nominalWord (tensorReflection P x) := by
  intro g
  unfold tensorReflection SignedDisks.actual SignedDisks.nominalWord
  rw [read_act, read_act, tensorMatrix_mul, tensorMatrix_mul]
  apply tensorMatrix_congr
  exact fun _ => reflectionMatrix_mem P _ _ g

include hP in
lemma tensorReflection_cross (x : SignedDisks .lifted) :
    tensorReflection P x * P.intertwiner x.actual = tensorReflection P x.neg := by
  unfold SignedDisks.actual tensorReflection
  rw [read_eps, tensorMatrix_mul]
  apply tensorMatrix_congr
  exact fun _ => reflectionMatrix_cross P hP _ _

def conjugateMatrix (x y : SignedDisks h) (u : x.arr y) : x.arr y :=
  tensorReflection P y * u * tensorReflection P x

include hP in
lemma conjugateMatrix_invol (x y : SignedDisks h) :
    Function.Involutive (conjugateMatrix P x y) := by
  intro u
  unfold conjugateMatrix
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, tensorReflection_sq P hP, Matrix.one_mul,
    Matrix.mul_assoc, tensorReflection_sq P hP, Matrix.mul_one]

include hP in
lemma conjugateMatrix_mul (x y z : SignedDisks h) (v : y.arr z) (u : x.arr y) :
    conjugateMatrix P x z (v * u) = conjugateMatrix P y z v * conjugateMatrix P x y u := by
  unfold conjugateMatrix
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (tensorReflection P y), tensorReflection_sq P hP, Matrix.one_mul]

include hP in
lemma conjugateMatrix_act (x : SignedDisks h) (g : GL₂) :
    conjugateMatrix P x x (act x.actual g) = act x.nominalWord g := by
  rw [conjugateMatrix, tensorReflection_mem, Matrix.mul_assoc, tensorReflection_sq P hP,
      Matrix.mul_one]

include hP in
lemma conjugateMatrix_mem (x y : SignedDisks h) (u : x.arr y) :
    Intertwines x.nominalWord y.nominalWord (conjugateMatrix P x y u) ↔
      Intertwines x.actual y.actual u := by
  unfold Intertwines
  apply forall_congr'
  intro g
  rw [← conjugateMatrix_act P hP x, ← conjugateMatrix_act P hP y, ← conjugateMatrix_mul P hP,
    ← conjugateMatrix_mul P hP, (conjugateMatrix_invol P hP x y).injective.eq_iff]

include hP in
lemma cross_back (x : SignedDisks .lifted) :
    P.intertwiner x.actual * tensorReflection P x.neg = tensorReflection P x := by
  have e := congrArg (fun m : x.arr x => tensorReflection P x * (m * tensorReflection P x.neg))
    (tensorReflection_cross P hP x)
  rw [tensorReflection_sq P hP, Matrix.mul_one, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, tensorReflection_sq P hP, Matrix.one_mul] at e
  exact e

include hP in
lemma conjugateMatrix_motionCompatible (x y : SignedDisks .lifted) (u : x.arr y)
    (hu : Intertwines x.actual y.actual u) :
    conjugateMatrix P x.neg y.neg (P.transform (x := x.actual) (y := y.actual) u hu) =
      conjugateMatrix P x y u := by
  unfold conjugateMatrix
  rw [← tensorReflection_cross P hP y, Matrix.mul_assoc (tensorReflection P y),
    P.natural (x := x.actual) (y := y.actual)]
  simp only [Matrix.mul_assoc]
  rw [cross_back P hP]

include hP in
def changeBasis (x y : SignedDisks h) : x.arr y ≃ₗ[ℂ] x.arr y where
  toFun := conjugateMatrix P x y
  invFun := conjugateMatrix P x y
  left_inv := conjugateMatrix_invol P hP _ _
  right_inv := conjugateMatrix_invol P hP _ _
  map_add' := by
    intro u v
    unfold conjugateMatrix
    rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' := by
    intro c u
    unfold conjugateMatrix
    rw [Matrix.mul_smul, Matrix.smul_mul]
    rfl

variable {x l r y a b z l' r' : SignedDisks h}

def cut (c : Partition x l r) : x.cols ≃ l.cols × r.cols :=
  (Equiv.arrowCongr (c.fork.index l.words.orderedBlocks r.words.orderedBlocks
        x.words.orderedBlocks).symm
    (Equiv.refl BasisIndex)).trans
    (Fin.appendEquiv l.words.width r.words.width).symm

lemma cut_apply (c : Partition x l r) (i : x.cols) :
    cut c i = ⟨c.left i, c.right i⟩ := by
  apply Prod.ext
  · funext k; exact congrArg i (c.fork.index_left l.words.orderedBlocks r.words.orderedBlocks x.words.orderedBlocks k)
  · funext k; exact congrArg i (c.fork.index_right l.words.orderedBlocks r.words.orderedBlocks x.words.orderedBlocks k)

lemma paired_iff (c : Partition x l r) (d : Partition y a b)
    (u : x.arr y) (v : l.arr a) (w : r.arr b) :
    c.Paired d u v w ↔ u = reindexedKron (cut d).symm (cut c).symm v w := by
  simp only [Partition.Paired, Matrix.ext_iff, reindexedKron,
    Equiv.symm_symm, cut_apply]
  rfl

lemma paired_mul {c : Partition x l r} {d : Partition y a b} {e : Partition z l' r'}
    {u : x.arr y} {v : l.arr a} {w : r.arr b}
    {u' : y.arr z} {v' : a.arr l'} {w' : b.arr r'}
    (h' : d.Paired e u' v' w') (hu : c.Paired d u v w) :
    c.Paired e (u' * u) (v' * v) (w' * w) := by
  rw [paired_iff] at h' hu ⊢
  rw [h', hu, reindexedKron_mul]

section Fork
variable {s t u : DiskWords h} {p : DiskWords.Subsequence s t} {q : DiskWords.Subsequence s u}

lemma fork_bij (f : DiskWords.Partition p q) :
    Function.Bijective (Sum.elim p.index q.index) := by
  have diff (i j) : p.index i ≠ q.index j := by
    have hj := Set.mem_range_self (f := q.index) j
    rw [f.compl] at hj
    exact fun e => hj ⟨i, e⟩
  constructor
  · rintro (i|i) (j|j) e
    · rw [p.mono.injective e]
    · exact (diff _ _ e).elim
    · exact (diff _ _ e.symm).elim
    · rw [q.mono.injective e]
  · intro i
    by_cases hi : i ∈ Set.range p.index
    · obtain ⟨j, rfl⟩ := hi
      exact ⟨Sum.inl j, rfl⟩
    · obtain ⟨j,rfl⟩ : i ∈ Set.range q.index := by rw [f.compl]; exact hi
      exact ⟨Sum.inr j, rfl⟩

lemma fork_prod (f : DiskWords.Partition p q) (g : s.Pos → ℂ) :
    ∏ i, g i = (∏ i, g (p.index i)) * ∏ i, g (q.index i) := by
  rw [← (Equiv.ofBijective _ (fork_bij f)).prod_comp g, Fintype.prod_sum_type]
  rfl

lemma reflectionMatrix_cast {w v : Word h} (e : w = v) (d : Bool)
    (i j : w.cols) (i' j' : v.cols)
    (hi : ∀ a, i (Fin.cast (congrArg (fun w : Word h => w.n) e.symm) a) = i' a)
    (hj : ∀ a, j (Fin.cast (congrArg (fun w : Word h => w.n) e.symm) a) = j' a) :
    reflectionMatrix P w.toSigns d i j = reflectionMatrix P v.toSigns d i' j' := by
  cases e
  cases show i = i' from funext hi
  cases show j = j' from funext hj
  rfl

lemma reflectionMatrix_thin (p : DiskWords.Subsequence x.words l.words)
    (d : ∀ k, x.signs (p.index k) = l.signs k)
    (i j : x.cols) (k) :
    reflectionMatrix P (x.words.w (p.index k)).toSigns (x.signs (p.index k))
        (i ∘ x.words.orderedBlocks.index (p.index k)) (j ∘ x.words.orderedBlocks.index
            (p.index k)) =
      reflectionMatrix P (l.words.w k).toSigns (l.signs k)
        ((i ∘ p.column x.words.orderedBlocks l.words.orderedBlocks) ∘ l.words.orderedBlocks.index k)
        ((j ∘ p.column x.words.orderedBlocks l.words.orderedBlocks) ∘
            l.words.orderedBlocks.index k) := by
  rw [d]
  apply reflectionMatrix_cast P (p.word k)
  · exact fun a => congrArg i (p.column_pin _ _ k a).symm
  · exact fun a => congrArg j (p.column_pin _ _ k a).symm

end Fork

lemma tensorReflection_paired (c : Partition x l r) :
    c.Paired c (tensorReflection P x) (tensorReflection P l) (tensorReflection P r) := by
  intro i j
  unfold tensorReflection
  rw [tensorMatrix_apply, fork_prod c.fork, tensorMatrix_apply, tensorMatrix_apply]
  exact congrArg₂ (· * ·)
    (Finset.prod_congr rfl (fun k _ => reflectionMatrix_thin P (x := x) (l := l) c.p c.lp i j k))
    (Finset.prod_congr rfl (fun k _ => reflectionMatrix_thin P (x := x) (l := r) c.q c.rq i j k))

end MatrixCorrection

open MatrixCorrection

def reflectionCorrection {P : RepresentationTheory.MixedTensor.Contractions.TensorAutomorphism}
    (hP : P.Involutive) :
    Correction P where
  send := changeBasis P hP
  one x := by
    change MatrixCorrection.conjugateMatrix P x x 1 = 1
    rw [MatrixCorrection.conjugateMatrix, Matrix.mul_one, tensorReflection_sq P hP]
  mul := conjugateMatrix_mul P hP
  iff_mem := conjugateMatrix_mem P hP
  direct x y u ex ey := by
    change MatrixCorrection.conjugateMatrix P x y u = u
    rw [MatrixCorrection.conjugateMatrix, tensorReflection_direct P x ex,
        tensorReflection_direct P y ey,
      Matrix.mul_one, Matrix.one_mul]
  erase _ _ _ := rfl
  motionCompatible := conjugateMatrix_motionCompatible P hP
  paired := fun {h x l r y a b c d _ _ _} hu =>
    paired_mul (paired_mul (tensorReflection_paired P d) hu) (tensorReflection_paired P c)

end Holonomy.DiskComparison

end

end OAI.Geometry.ExoticSphere
