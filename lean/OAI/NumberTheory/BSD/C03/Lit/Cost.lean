module

public import OAI.NumberTheory.BSD.C03.Lit.Bounds

/-! # API for global and local costs -/

@[expose] public section

noncomputable section

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness Filter
open scoped Classical Topology Kronecker

namespace OAI.NumberTheory.BSD.Lit.Space.Mat

variable {Ω Ω' F E : Amb} {p q : Option Nat.Primes}

variable {X Y Z W U V : Space}

variable {A B : X.Mat Y}
variable {d e : Budget Ω} {r s : ℝ}

namespace Cost

theorem «over» (h : A.Cost d) : A.Over Ω := by
  obtain ⟨_,hF,-,h'⟩ := h.over_nf
  exact h'.mono hF

theorem common_nf (h : A.Cost d) :
    ∃ F ≤ Ω, NumberField F ∧ A.Over F ∧ OnField F d := by
  obtain ⟨F,hF,i,h'⟩ := h.over_nf
  obtain ⟨E,hE,j,h''⟩ := d.over_nf
  exact ⟨F ⊔ E,sup_le hF hE,inferInstance,h'.mono le_sup_left,h''.mono le_sup_right⟩

theorem pair_over_nf {B : Z.Mat W} (h : A.Cost d) (h' : B.Cost e) :
    ∃ F ≤ Ω, NumberField F ∧ A.Over F ∧ B.Over F := by
  obtain ⟨F,hF,i,hA⟩ := h.over_nf
  obtain ⟨E,hE,j,hB⟩ := h'.over_nf
  exact ⟨F ⊔ E,sup_le hF hE,inferInstance,hA.mono le_sup_left,hB.mono le_sup_right⟩

theorem of_bound [NumberField F] (hb : A.Bound d) (hA : A.Over F) (h : F ≤ Ω) :
    A.Cost d :=
  ⟨⟨F,h,inferInstance,hA⟩,hb⟩

theorem iff_of_nf [NumberField Ω] :
    A.Cost d ↔ A.Over Ω ∧ A.Bound d :=
  ⟨fun h => ⟨h.over,h.bound⟩,fun h => of_bound h.2 h.1 le_rfl⟩

theorem extend (h : A.Cost d) (h' : Ω ≤ Ω') :
    A.Cost (d.extend h') := by
  obtain ⟨F,hF,i,hA⟩ := h.over_nf
  exact of_bound h.bound hA (hF.trans h')

theorem restrict [NumberField F] (h : A.Cost d) (hd : OnField F d) (hA : A.Over F) :
    A.Cost (d.restrict hd) :=
  of_bound h.bound hA le_rfl

theorem mono (h : A.Cost d) (h' : d ≤ e) : A.Cost e :=
  ⟨h.over_nf,h.bound.mono h'⟩

theorem of_entries (h : A.Cost d) {B : Z.Mat W} (h' : B.Uses A) :
    B.Cost d := by
  obtain ⟨F,hF,i,hA⟩ := h.over_nf
  exact of_bound (h.bound.of_entries h') (hA.of_entries h') hF

theorem zero : (0 : X.Mat Y).Cost d :=
  of_bound Bound.zero Over.zero bot_le

theorem one : (1 : X.Mat X).Cost (0 : Budget Ω) :=
  of_bound Bound.one Over.one bot_le

theorem inf (h : A.Cost d) (h' : A.Cost e) :
    A.Cost (d ⊓ e) :=
  ⟨h.over_nf,h.bound.inf h'.bound⟩

theorem neg (h : A.Cost d) : (-A).Cost d := by
  obtain ⟨F,hF,i,hA⟩ := h.over_nf
  exact of_bound h.bound.neg hA.neg hF

theorem add (h : A.Cost d) (h' : B.Cost d) :
    (A+B).Cost d := by
  obtain ⟨F,hF,i,hA,hB⟩ := h.pair_over_nf h'
  exact of_bound (h.bound.add h'.bound) (hA.add hB) hF

theorem mul {A : Y.Mat Z} (h : A.Cost d) (h' : B.Cost e) :
    (A*B).Cost (d+e) := by
  obtain ⟨F,hF,i,hA,hB⟩ := h.pair_over_nf h'
  exact of_bound (h.bound.mul h'.bound) (hA.mul hB) hF

theorem tens {B : Z.Mat W} (h : A.Cost d) (h' : B.Cost e) :
    (A.tens B).Cost (d+e) := by
  obtain ⟨F,hF,i,hA,hB⟩ := h.pair_over_nf h'
  exact of_bound (h.bound.tens h'.bound) (hA.tens hB) hF

theorem good (h : A.Cost d) (hg : X.grade = Y.grade) : A.Good Ω :=
  ⟨hg,d,h⟩

end Cost

namespace localCost

variable [NumberField F] {v : Spot F p}

theorem «over» (h : A.localCost v r) : A.Over F := h.1

theorem bound (h : A.localCost v r) : A.localBound v.extAbs r := h.2

theorem mono (h : A.localCost v r) (h' : r ≤ s) :
    A.localCost v s :=
  ⟨h.over,h.bound.mono h'⟩

theorem of_entries (h : A.localCost v r) {B : Z.Mat W} (h' : B.Uses A) :
    B.localCost v r :=
  ⟨h.over.of_entries h',h.bound.of_entries h'⟩

theorem zero : (0 : X.Mat Y).localCost v r :=
  ⟨Over.zero,localBound.zero⟩

theorem one : (1 : X.Mat X).localCost v 0 :=
  ⟨Over.one,localBound.one⟩

theorem neg (h : A.localCost v r) :
    (-A).localCost v r :=
  ⟨h.over.neg,h.bound.neg⟩

theorem add (h : A.localCost v r) (h' : B.localCost v r) :
    (A+B).localCost v r :=
  ⟨h.over.add h'.over,h.bound.add h'.bound⟩

theorem mul {A : Y.Mat Z} (h : A.localCost v r) (h' : B.localCost v s) :
    (A*B).localCost v (r+s) :=
  ⟨h.over.mul h'.over,h.bound.mul h'.bound⟩

theorem tens {B : Z.Mat W} (h : A.localCost v r) (h' : B.localCost v s) :
    (A.tens B).localCost v (r+s) :=
  ⟨h.over.tens h'.over,h.bound.tens h'.bound⟩

theorem iff_of_abs_eq (h : A.Over F) {u : AbsoluteValue ℂ ℝ}
    (h' : ∀ x : F, u x = v.abs x) :
    A.localCost v r ↔ A.localBound u r := by
  rw [Mat.localCost,and_iff_right h]
  refine forall_congr' fun ε => forall_congr' fun _ =>
    eventually_congr (Eventually.mono h fun D hD => ?_)
  refine forall_congr' fun i => forall_congr' fun j => ?_
  have hx := (v.extAbs_coe ⟨_,hD i j⟩).trans (h' _).symm
  rw [show v.extAbs (A D i j) = _ from hx]

theorem restrict_iff [NumberField E] (h : F ≤ E) (w : Spot E p) (hA : A.Over F) :
    A.localCost (w.restrict h) r ↔ A.localCost w r := by
  rw [iff_of_abs_eq hA (u:=w.extAbs)]
  · exact (and_iff_right (hA.mono h)).symm
  · intro x
    rw [Spot.restrict_abs, ← Spot.extAbs_coe]
    rfl

theorem extend [NumberField E] (hv : A.localCost v r) (h : F ≤ E)
    (w : Spot E p) (hw : w.restrict h = v) :
    A.localCost w r :=
  (restrict_iff h w hv.over).mp (by rwa [hw])

theorem scalar_unit_iff (x : ℕ+ → ℂ) :
    (Mat.scalar unit x).localCost v r ↔
      (∀ᶠ D in dlarge, x D ∈ F) ∧
      ∀ ε > 0, ∀ᶠ D in dlarge, v.extAbs (x D) ≤ radius D (r+ε) :=
  and_congr (Over.scalar_unit_iff x) (localBound.scalar_unit_iff x)

end localCost

namespace Cost

theorem congr (h : A.Cost d) (h' : ∀ᶠ D in dlarge, A D = B D) :
    B.Cost d :=
  h.of_entries (Uses.of_eventuallyEq h')

theorem sub (h : A.Cost d) (h' : B.Cost d) :
    (A-B).Cost d := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg

theorem transpose (h : A.Cost d) : A.transpose.Cost d :=
  h.of_entries Uses.transpose

theorem ofFn (f : ∀ D, X.idx D → Y.idx D) :
    (Mat.ofFn f).Cost (0 : Budget Ω) :=
  one.of_entries (Uses.ofFn f)

theorem reindex (f : ∀ D, X.idx D ≃ Y.idx D) :
    (Mat.reindex f).Cost (0 : Budget Ω) :=
  ofFn fun D => f D

theorem inl : (Mat.inl X Y).Cost (0 : Budget Ω) := by
  rw [inl_eq_ofFn]; exact ofFn _

theorem inr : (Mat.inr X Y).Cost (0 : Budget Ω) := by
  rw [inr_eq_ofFn]; exact ofFn _

theorem fst : (Mat.fst X Y).Cost (0 : Budget Ω) := by
  rw [← transpose_inl]; exact inl.transpose

theorem snd : (Mat.snd X Y).Cost (0 : Budget Ω) := by
  rw [← transpose_inr]; exact inr.transpose

theorem scalar {x : ℕ+ → ℂ} (h : (Mat.scalar unit x).Cost d) :
    (Mat.scalar X x).Cost d :=
  h.of_entries (Uses.scalar x)

theorem smul (h : A.Cost d) {x : ℕ+ → ℂ}
    (hx : (Mat.scalar unit x).Cost e) :
    (x • A).Cost (e+d) := by
  rw [← scalar_mul]
  exact hx.scalar.mul h

theorem submatrix (h : A.Cost d)
    (a : ∀ D, W.idx D → Y.idx D) (b' : ∀ D, Z.idx D → X.idx D) :
    (A.submatrix a b').Cost d :=
  h.of_entries (Uses.submatrix ..)

theorem sum {ι : Type*} {t : Finset ι} {f : ι → X.Mat Y}
    (h : ∀ i ∈ t, (f i).Cost d) :
    (∑ i ∈ t, f i).Cost d :=
  Finset.sum_induction f (fun C => C.Cost d) (fun _ _ => add) zero h

theorem nsmul (h : A.Cost d) (n : ℕ) : (n • A).Cost d := by
  induction n with
  | zero => rw [zero_smul]; exact zero
  | succ n ih => rw [succ_nsmul]; exact ih.add h

theorem zsmul (h : A.Cost d) (n : ℤ) : (n • A).Cost d := by
  cases n with
  | ofNat n => simpa using h.nsmul n
  | negSucc n => rw [negSucc_zsmul]; exact (h.nsmul _).neg

theorem mul_zero_left {A : Y.Mat Z} (h : A.Cost (0 : Budget Ω)) (h' : B.Cost d) :
    (A*B).Cost d := by
  simpa only [zero_add] using h.mul h'

theorem mul_zero_right {A : Y.Mat Z} (h : A.Cost d) (h' : B.Cost (0 : Budget Ω)) :
    (A*B).Cost d := by
  simpa only [add_zero] using h.mul h'

theorem tens_zero_left {B : Z.Mat W} (h : A.Cost (0 : Budget Ω)) (h' : B.Cost d) :
    (A.tens B).Cost d := by
  simpa only [zero_add] using h.tens h'

theorem tens_zero_right {B : Z.Mat W} (h : A.Cost d) (h' : B.Cost (0 : Budget Ω)) :
    (A.tens B).Cost d := by
  simpa only [add_zero] using h.tens h'

theorem add_sup (h : A.Cost d) (h' : B.Cost e) :
    (A+B).Cost (d ⊔ e) :=
  (h.mono le_sup_left).add (h'.mono le_sup_right)

theorem fromCols {B : Z.Mat Y} (h : A.Cost d) (h' : B.Cost d) :
    (A.fromCols B).Cost d := by
  rw [fromCols_eq]
  exact (h.mul_zero_right fst).add (h'.mul_zero_right snd)

theorem fromRows {B : X.Mat Z} (h : A.Cost d) (h' : B.Cost d) :
    (A.fromRows B).Cost d := by
  rw [fromRows_eq]
  exact (inl.mul_zero_left h).add (inr.mul_zero_left h')

end Cost

namespace localCost
variable [NumberField F] {v : Spot F p}

theorem congr (h : A.localCost v r) (h' : ∀ᶠ D in dlarge, A D = B D) :
    B.localCost v r :=
  h.of_entries (Uses.of_eventuallyEq h')

theorem sub (h : A.localCost v r) (h' : B.localCost v r) :
    (A-B).localCost v r := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg

theorem transpose (h : A.localCost v r) : A.transpose.localCost v r :=
  h.of_entries Uses.transpose

theorem ofFn (f : ∀ D, X.idx D → Y.idx D) :
    (Mat.ofFn f).localCost v 0 :=
  one.of_entries (Uses.ofFn f)

theorem reindex (f : ∀ D, X.idx D ≃ Y.idx D) :
    (Mat.reindex f).localCost v 0 :=
  ofFn fun D => f D

theorem inl : (Mat.inl X Y).localCost v 0 := by
  rw [inl_eq_ofFn]; exact ofFn _

theorem inr : (Mat.inr X Y).localCost v 0 := by
  rw [inr_eq_ofFn]; exact ofFn _

theorem fst : (Mat.fst X Y).localCost v 0 := by
  rw [← transpose_inl]; exact inl.transpose

theorem snd : (Mat.snd X Y).localCost v 0 := by
  rw [← transpose_inr]; exact inr.transpose

theorem scalar {x : ℕ+ → ℂ} (h : (Mat.scalar unit x).localCost v r) :
    (Mat.scalar X x).localCost v r :=
  h.of_entries (Uses.scalar x)

theorem smul (h : A.localCost v r) {x : ℕ+ → ℂ}
    (hx : (Mat.scalar unit x).localCost v s) :
    (x • A).localCost v (s+r) := by
  rw [← scalar_mul]
  exact hx.scalar.mul h

theorem submatrix (h : A.localCost v r)
    (a : ∀ D, W.idx D → Y.idx D) (b' : ∀ D, Z.idx D → X.idx D) :
    (A.submatrix a b').localCost v r :=
  h.of_entries (Uses.submatrix ..)

theorem sum {ι : Type*} {t : Finset ι} {f : ι → X.Mat Y}
    (h : ∀ i ∈ t, (f i).localCost v r) :
    (∑ i ∈ t, f i).localCost v r :=
  Finset.sum_induction f (fun C => C.localCost v r) (fun _ _ => add) zero h

theorem nsmul (h : A.localCost v r) (n : ℕ) : (n • A).localCost v r := by
  induction n with
  | zero => rw [zero_smul]; exact zero
  | succ n ih => rw [succ_nsmul]; exact ih.add h

theorem zsmul (h : A.localCost v r) (n : ℤ) : (n • A).localCost v r := by
  cases n with
  | ofNat n => simpa using h.nsmul n
  | negSucc n => rw [negSucc_zsmul]; exact (h.nsmul _).neg

theorem mul_zero_left {A : Y.Mat Z} (h : A.localCost v 0) (h' : B.localCost v r) :
    (A*B).localCost v r := by
  simpa only [zero_add] using h.mul h'

theorem mul_zero_right {A : Y.Mat Z} (h : A.localCost v r) (h' : B.localCost v 0) :
    (A*B).localCost v r := by
  simpa only [add_zero] using h.mul h'

theorem tens_zero_left {B : Z.Mat W} (h : A.localCost v 0) (h' : B.localCost v r) :
    (A.tens B).localCost v r := by
  simpa only [zero_add] using h.tens h'

theorem tens_zero_right {B : Z.Mat W} (h : A.localCost v r) (h' : B.localCost v 0) :
    (A.tens B).localCost v r := by
  simpa only [add_zero] using h.tens h'

theorem add_sup (h : A.localCost v r) (h' : B.localCost v s) :
    (A+B).localCost v (r ⊔ s) :=
  (h.mono le_sup_left).add (h'.mono le_sup_right)

theorem fromCols {B : Z.Mat Y} (h : A.localCost v r) (h' : B.localCost v r) :
    (A.fromCols B).localCost v r := by
  rw [fromCols_eq]
  exact (h.mul_zero_right fst).add (h'.mul_zero_right snd)

theorem fromRows {B : X.Mat Z} (h : A.localCost v r) (h' : B.localCost v r) :
    (A.fromRows B).localCost v r := by
  rw [fromRows_eq]
  exact (inl.mul_zero_left h).add (inr.mul_zero_left h')

end localCost

namespace Good

theorem grade (h : A.Good Ω) : X.grade = Y.grade := h.1

theorem exists_cost (h : A.Good Ω) : ∃ d : Budget Ω, A.Cost d := h.2

theorem «over» (h : A.Good Ω) : A.Over Ω := by
  obtain ⟨_,hd⟩ := h.2
  exact hd.over

theorem mono (h : A.Good Ω) (h' : Ω ≤ Ω') : A.Good Ω' := by
  obtain ⟨_,hd⟩ := h.2
  exact (hd.extend h').good h.grade

theorem over_nf (h : A.Good Ω) :
    ∃ F ≤ Ω, NumberField F ∧ A.Good F := by
  obtain ⟨_,hd⟩ := h.2
  obtain ⟨F,hF,i,hA,h'⟩ := hd.common_nf
  exact ⟨F,hF,i,(hd.restrict h' hA).good h.grade⟩

theorem of_entries (h : A.Good Ω) {B : Z.Mat W} (h' : B.Uses A) (hg : Z.grade = W.grade) :
    B.Good Ω := by
  obtain ⟨_,hd⟩ := h.2
  exact (hd.of_entries h').good hg

theorem congr (h : A.Good Ω) (h' : ∀ᶠ D in dlarge, A D = B D) :
    B.Good Ω :=
  h.of_entries (Uses.of_eventuallyEq h') h.grade

theorem zero (hg : X.grade = Y.grade) : (0 : X.Mat Y).Good Ω :=
  ⟨hg,0,Cost.zero⟩

theorem one : (1 : X.Mat X).Good Ω :=
  Cost.one.good rfl

theorem neg (h : A.Good Ω) : (-A).Good Ω := by
  obtain ⟨_,hd⟩ := h.2
  exact hd.neg.good h.grade

theorem add (h : A.Good Ω) (h' : B.Good Ω) : (A+B).Good Ω := by
  obtain ⟨_,hd⟩ := h.2
  obtain ⟨_,he⟩ := h'.2
  exact (hd.add_sup he).good h.grade

theorem sub (h : A.Good Ω) (h' : B.Good Ω) : (A-B).Good Ω := by
  rw [sub_eq_add_neg]; exact h.add h'.neg

theorem mul {A : Y.Mat Z} (h : A.Good Ω) (h' : B.Good Ω) :
    (A*B).Good Ω := by
  obtain ⟨_,hd⟩ := h.2
  obtain ⟨_,he⟩ := h'.2
  exact (hd.mul he).good (h'.grade.trans h.grade)

theorem tens {B : Z.Mat W} (h : A.Good Ω) (h' : B.Good Ω) :
    (A.tens B).Good Ω := by
  obtain ⟨_,hd⟩ := h.2
  obtain ⟨_,he⟩ := h'.2
  exact (hd.tens he).good (by simp [h.grade,h'.grade])

theorem transpose (h : A.Good Ω) : A.transpose.Good Ω :=
  h.of_entries Uses.transpose h.grade.symm

theorem ofFn (f : ∀ D, X.idx D → Y.idx D) (hg : X.grade = Y.grade) :
    (Mat.ofFn f).Good Ω :=
  (Cost.ofFn f).good hg

theorem reindex (f : ∀ D, X.idx D ≃ Y.idx D) (hg : X.grade = Y.grade) :
    (Mat.reindex f).Good Ω :=
  (Cost.reindex f).good hg

theorem unitLeft : (Mat.unitLeft X).Good Ω :=
  reindex _ (by simp)
theorem unitRight : (Mat.unitRight X).Good Ω :=
  reindex _ (by simp)
theorem braid : (Mat.braid X Y).Good Ω :=
  reindex _ (by simp [add_comm])
theorem assoc : (Mat.assoc X Y Z).Good Ω :=
  reindex _ (by simp [add_assoc])

theorem scalar {x : ℕ+ → ℂ} (h : (Mat.scalar unit x).Good Ω) :
    (Mat.scalar X x).Good Ω :=
  h.of_entries (Uses.scalar x) rfl

theorem smul (h : A.Good Ω) {x : ℕ+ → ℂ} (hx : (Mat.scalar unit x).Good Ω) :
    (x • A).Good Ω := by
  rw [← scalar_mul]
  exact hx.scalar.mul h

theorem sum {ι : Type*} {t : Finset ι} {f : ι → X.Mat Y}
    (hg : X.grade = Y.grade) (h : ∀ i ∈ t, (f i).Good Ω) :
    (∑ i ∈ t, f i).Good Ω :=
  Finset.sum_induction f (fun C => C.Good Ω) (fun _ _ => add) (zero hg) h

theorem nsmul (h : A.Good Ω) (n : ℕ) : (n • A).Good Ω := by
  obtain ⟨_,hd⟩ := h.2; exact (hd.nsmul n).good h.grade

theorem zsmul (h : A.Good Ω) (n : ℤ) : (n • A).Good Ω := by
  obtain ⟨_,hd⟩ := h.2; exact (hd.zsmul n).good h.grade

theorem inl (hg : X.grade = Y.grade) : (Mat.inl X Y).Good Ω :=
  Cost.inl.good (by simp [hg])

theorem inr (hg : X.grade = Y.grade) : (Mat.inr X Y).Good Ω :=
  Cost.inr.good (by simp [hg])

theorem fst (hg : X.grade = Y.grade) : (Mat.fst X Y).Good Ω :=
  Cost.fst.good (by simp [hg])

theorem snd (hg : X.grade = Y.grade) : (Mat.snd X Y).Good Ω :=
  Cost.snd.good (by simp [hg])

theorem fromCols {B : Z.Mat Y} (h : A.Good Ω) (h' : B.Good Ω) :
    (A.fromCols B).Good Ω := by
  rw [fromCols_eq]
  have e := h.grade.trans h'.grade.symm
  exact (h.mul (fst e)).add (h'.mul (snd e))

theorem fromRows {B : X.Mat Z} (h : A.Good Ω) (h' : B.Good Ω) :
    (A.fromRows B).Good Ω := by
  rw [fromRows_eq]
  have e := h.grade.symm.trans h'.grade
  exact ((inl e).mul h).add ((inr e).mul h')

end Good

end OAI.NumberTheory.BSD.Lit.Space.Mat

end
end
