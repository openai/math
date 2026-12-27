module
public import Mathlib.Algebra.Order.Monoid.Prod
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Diagonalize
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wire.Marker
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesWidth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthBasic

/-!
## Using the diagonalized panel

* Elementary consequences of the length and total vanishing rules,
* using clean with corresponding pin depths or marker labels.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open _root_.CategoryTheory CategoryTheory Limits SharedCat

variable {ι : Type}
variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
variable {P : ι → Pencil}
variable {M X Y : Rectangle ι}

attribute [local instance 2000] Preorder.smallCategory

namespace Rectangle

lemma Positive.mono (hx : X.Positive) (h : X ≤ Y) : Y.Positive :=
  ⟨hx.1.trans_le (Pole.width_le_width h.1), fun i => (hx.2 i).trans_le (h.2 i)⟩

lemma Positive.add (hx : X.Positive) (hy : Y.Positive) : (X+Y).Positive := by
  refine ⟨?_, fun i => add_pos (hx.2 i) (hy.2 i)⟩
  rw [Prod.fst_add, Pole.width_add]
  exact add_pos hx.1 hy.1

lemma Master.positive (hm : M.Master) : M.Positive := by
  obtain ⟨A,hA,h⟩ := hm.2.2
  exact ⟨Pole.width_pos (Pole.H_pos.trans_le hm.1), h ▸ fun _ => hA⟩

lemma Master.nonneg (hm : M.Master) : 0 ≤ M :=
  ⟨Pole.H_nonneg.trans hm.1, fun i => (hm.positive.2 i).le⟩

lemma exists_master [Finite ι] (X : Rectangle ι) : ∃ M, X ≤ M ∧ M.Master := by
  let p := X.1 ⊔ Pole.H
  obtain ⟨n,hn⟩ := exists_nat_gt p.width
  let q := p + ((n:ℝ) - p.width) • Pole.H
  have h : p ≤ q := le_add_of_nonneg_right (smul_nonneg (sub_nonneg.mpr hn.le) Pole.H_nonneg)
  obtain ⟨A,hA⟩ := (Set.finite_range X.2).bddAbove
  refine ⟨(q, fun _ => max 1 A), ⟨le_sup_left.trans h,
      fun i => (hA ⟨i,rfl⟩).trans (le_max_right ..)⟩,
    le_sup_right.trans h, ⟨n,?_⟩, max 1 A, by simp, rfl⟩
  simp [q, Pole.width_add, Pole.width_smul, Pole.width_H]

variable [Fintype ι]

lemma factor_mono {a b : ι → ℚ} (h : a ≤ b) : factor a ≤ factor b :=
  Finset.prod_le_prod₀ (fun _ _ => posPart_nonneg _) fun i _ =>
    posPart_mono (Rat.cast_le.mpr (h i))

lemma vol_mono (h : X ≤ Y) : X.vol ≤ Y.vol :=
  mul_le_mul (factor_mono h.2) (posPart_mono (Pole.width_le_width h.1))
    (posPart_nonneg _) (factor_nonneg _)

lemma vol_eq_zero : X.vol = 0 ↔ ¬X.Positive := by
  rw [← vol_pos, not_lt]
  exact ⟨le_of_eq, fun h => le_antisymm h (vol_nonneg _)⟩

end Rectangle

namespace Wire.Total
variable {W : Wire C} {a : ι → ℚ} {J : W.Jets P}

lemma one (h : Total J a) (p i x) : (J p i x).level (a i) = ⊥ := by
  simpa using h p i {x} (fun _ => (a i : ℝ)) (by simp)

lemma upper (h : Total J a) (p i x) : J p i x ≤ Score.const (a i) := by
  rw [Score.le_const_iff]
  exact bot_unique (((J p i x).strict_le_level _).trans (h.one ..).le)

end Wire.Total

namespace Panel
variable (T : Panel P C)

/-- Depth score on a rectangle. -/
abbrev depth (X : Rectangle ι) (d : Pole) : Score (Subobject (T.W.obj X)) :=
  (T.wire X.2).depth X.1 d

lemma depth_bounded (X d) : (T.depth X d).Bounded :=
  Wire.depth_bounded ..

abbrev mark (X : Rectangle ι) : Marker P → Score (Subobject (T.W.obj X)) :=
  (T.wire X.2).mark P X.1 (T.jet X)

/-- Jets bundled in Sigma form. -/
abbrev sigJet (X : Rectangle ι) (a : Σ i, (P i).Point) := T.jet X a.1 a.2

variable {T} [Fintype ι]

namespace Laws
variable (h : T.Laws)
include h

lemma size_cut (e : X ≤ Y) : size (T.W.cut e) = X.vol := by
  rw [Sheet.size_cut, h.len]

lemma cut_bot (e : X ≤ Y) (hx : ¬X.Positive) : T.W.cut e = ⊥ := by
  rw [← size_eq_zero, h.size_cut]
  exact Rectangle.vol_eq_zero.mpr hx

lemma zero (hx : ¬X.Positive) : IsZero (T.W.obj X) := by
  rw [← SharedCat.len_eq_zero, h.len]
  exact Rectangle.vol_eq_zero.mpr hx

lemma jet_nonneg (X i x) : 0 ≤ T.jet X i x := by
  rw [Score.zero_eq, Score.const_le_iff]
  exact h.jet_zero ..

lemma depth_nonneg (X d) : 0 ≤ T.depth X d :=
  Wire.depth_nonneg ((h.wire_lengths _).below _) _

lemma depth_level (X : Rectangle ι) {d} (hd : 0 < d) (t) :
    (T.depth X d).level t = T.W.cut (show (X.1 - t⁺ • d, X.2) ≤ X from
      ⟨Wire.depth_index_le _ hd.le _, le_rfl⟩) :=
  Wire.depth_level ((h.wire_lengths _).below _) hd t

end Laws

variable [MonoidalCategory C]

namespace Diagonalized
variable (h : T.Diagonalized)
include h

lemma jet_full (X i x) : (T.jet X i x).level (X.2 i) = ⊥ :=
  (h.total _).one ..

lemma jet_upper (X i x) : T.jet X i x ≤ Score.const (X.2 i) :=
  (h.total _).upper X.1 i x

lemma jet_bounded (X i x) : (T.jet X i x).Bounded :=
  ⟨0, _, h.laws.jet_nonneg _ _ _, h.jet_upper _ _ _⟩

lemma mark_bounded (X m) : (T.mark X m).Bounded :=
  Wire.mark_bounded _ _ _ _ (h.jet_bounded X) m

lemma sig_restricts (a) : (T.wire a).Restricts (fun p => T.sigJet (p,a)) where
  bounded _ _ := h.jet_bounded ..
  pull e _ := h.laws.restricts a e _ _

end Diagonalized

namespace Clean

variable [TensorExact C] {p : Sampling (T.W.obj M)} (h : T.Clean p)
  (l : T.Laws) (x : X ≤ M) (y : Y ≤ M) (z : X+Y ≤ M)
include h

omit [Fintype ι] in
lemma const (a b) :
    p.OkScore (T.W.incl x) (T.W.incl y) (T.W.incl z)
      (.const a) (.const b) (.const (a+b)) := by
  apply Sampling.OkScore.const
  rw [Subobject.push_top, Subobject.push_top, Subobject.push_top]
  exact h.base ..

omit [Fintype ι] in
lemma zero :
    p.OkScore (T.W.incl x) (T.W.incl y) (T.W.incl z) 0 0 0 := by
  simpa only [add_zero, Score.zero_eq] using h.const x y z 0 0

include l

lemma depth (d) :
    p.OkScore (T.W.incl x) (T.W.incl y) (T.W.incl z)
      (T.depth X d) (T.depth Y d) (T.depth (X+Y) d) := by
  by_cases hd : 0 < d; swap
  · simp only [Panel.depth, Wire.depth_of_not_pos _ _ hd]
    exact h.zero x y z
  intro a b
  rw [l.depth_level _ hd, l.depth_level _ hd, l.depth_level _ hd,
    Sheet.push_cut, Sheet.push_cut, Sheet.push_cut]
  let X' : Rectangle ι := (X.1 - a⁺ • d, X.2)
  let Y' : Rectangle ι := (Y.1 - b⁺ • d, Y.2)
  have hx : X' ≤ X := ⟨Wire.depth_index_le _ hd.le _, le_rfl⟩
  have hy : Y' ≤ Y := ⟨Wire.depth_index_le _ hd.le _, le_rfl⟩
  refine (h.base (hx.trans x) (hy.trans y) ((add_le_add hx hy).trans z)).mono
    le_rfl le_rfl (T.W.cut_mono ?_ _)
  refine ⟨?_,le_rfl⟩
  simp only [X', Y', Prod.fst_add, sub_add_sub_comm, ← add_smul]
  exact sub_le_sub_left (smul_le_smul_of_nonneg_right (sup_le
    (add_le_add (le_posPart _) (le_posPart _))
    (add_nonneg (posPart_nonneg _) (posPart_nonneg _))) hd.le) _

lemma mark (m) :
    p.OkScore (T.W.incl x) (T.W.incl y) (T.W.incl z)
      (T.mark X m) (T.mark Y m) (T.mark (X+Y) m) := by
  cases m with
  | jet i b => exact h.jet x y z i b
  | pin d =>
    simp only [Panel.mark, Wire.mark]
    split
    · exact h.depth l x y z d
    · exact h.zero x y z

end Clean
end Panel
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
