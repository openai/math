module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Read.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic

/-!
# Basic properties of row/column weights and section predicates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Bound CategoryTheory

namespace BSD.Depth.Read

universe w v u₀

variable {C : Type u₀} [Category.{v} C]

section Point
variable {X : DSeq C} {Y Z : C} {x y z : Col Y X} {n m : ℤ}

theorem Through.refl (n : ℤ) (x : Col Y X) : Through n x x :=
  fun _ _ => rfl

theorem Through.symm (h : Through n x y) : Through n y x :=
  fun i hi => (h i hi).symm

theorem Through.trans (h : Through n x y) (h' : Through n y z) :
    Through n x z :=
  fun i hi => (h i hi).trans (h' i hi)

theorem Through.mono (h : Through n x y) (hm : m ≤ n) : Through m x y :=
  fun i hi => h i (hi.trans_le hm)

theorem Through.pre (g : Z ⟶ Y) (h : Through n x y) :
    Through n (pre g x) (pre g y) :=
  fun i hi => congrArg (g ≫ ·) (h i hi)

variable [Preadditive C]

theorem Through.sub_zero (h : Through n x y) : Through n (x - y) 0 :=
  fun i hi => sub_eq_zero.mpr (h i hi)

theorem through_basis (X : DSeq C) (i : X.ι) :
    Through (X.d i) (basis X i) 0 :=
  fun _ hj => basis_ne (mt (congrArg X.d) hj.ne)

variable [∀ U V : C, TopologicalSpace (U ⟶ V)]

theorem pairing_basis (f : Row X Z) (i : X.ι) : Pairing (basis X i) f (f i) := by
  convert hasSum_single (f := fun j => basis X i j ≫ f j) i _ using 1
  · simp
  intro j hj; simp [hj]

variable [IsTopCat C]
variable {f : Row X Z} {a b : Y ⟶ Z}

theorem Pairing.pre {W : C} (g : W ⟶ Y) (h : Pairing x f a) :
    Pairing (pre g x) f (g ≫ a) := by
  simpa only [Pairing, Read.pre, Category.assoc] using HasSum.pre g h

theorem Pairing.sub_col (h : Pairing x f a) (h' : Pairing y f b) :
    Pairing (x - y) f (a - b) := by
  simpa only [Pairing, Pi.sub_apply, Preadditive.sub_comp] using HasSum.sub h h'

omit [IsTopCat C] in
/-- If a column starts at nonnegative depth, only the nonnegative
entries of a row contribute. -/
theorem Pairing.positive (h : Pairing x f a) (h0 : Through 0 x 0) :
    Pairing x (positive f) a := by
  refine HasSum.congr_fun h fun i => ?_
  by_cases hi : 0 ≤ X.d i
  · simp [Read.positive, hi]
  · simp [h0 i (not_le.mp hi)]

end Point

variable {S : WSys.{w} C Unit} [Preadditive C]
variable {A I : Type w} {u r K : A → ℝ} {v : I → ℝ}
variable {X : A → DSeq C} {Y Z : A → C}

variable {B : ∀ a, Book (X a)} {F : ∀ a, Reading (B a) (Y a)}

theorem Rich.reindex (h : Rich S u B) (e : I → A)
    (he : Poly v (fun i => u (e i))) :
    Rich S v (fun i => B (e i)) where
  format := h.format.reindex e he
  lower i := h.lower (e i)
  col p hp := h.col (fun j => e (p j)) (hp.trans (he.comp p))
  lift p hp := h.lift (fun j => e (p j)) (hp.trans (he.comp p))

theorem Coherent.reindex (h : Coherent S u r K B F) (e : I → A)
    (he : Poly v (fun i => u (e i))) :
    Coherent S v (fun i => r (e i)) (fun i => K (e i))
      (fun i => B (e i)) (fun i => F (e i)) :=
  fun p hp => h (fun j => e (p j)) (hp.trans (he.comp p))

variable [∀ U V : C, TopologicalSpace (U ⟶ V)] [S.Law]
variable {f : ∀ a, Row (X a) (Y a)}
variable {x y : ∀ a, Col (Z a) (X a)}

theorem ColWt.entry (hx : ColWt S u x) (e : I → A)
    (he : Poly v (fun i => u (e i))) (j : ∀ i, (X (e i)).ι)
    (hj : Moderate v (fun i => (X (e i)).d (j i))) :
    S.Good v (fun _ => ()) (fun _ => 0) (fun i => x (e i) (j i)) :=
  (WSys.Good.reindex hx (fun i => ⟨e i, j i⟩)).mono (he.abs.add hj.ell)

theorem RowWt.entry (hf : RowWt S u r K f) (e : I → A)
    (he : Poly v (fun i => u (e i))) (j : ∀ i, (X (e i)).ι)
    (hj : Moderate v (fun i => (X (e i)).d (j i))) :
    S.Good v (fun _ => ())
      (fun i => decay (r (e i)) (K (e i)) ((X (e i)).d (j i)))
      (fun i => f (e i) (j i)) :=
  (WSys.Good.reindex hf (fun i => ⟨e i, j i⟩)).mono (he.abs.add hj.ell)

theorem ColWt.reindex (hx : ColWt S u x) (e : I → A)
    (he : Poly v (fun i => u (e i))) :
    ColWt S v (fun i => x (e i)) := by
  unfold ColWt
  refine hx.entry (fun p : Σ i, (X (e i)).ι => e p.1) ?_ (fun p => p.2) ?_ <;> growth_bound

theorem RowWt.reindex (hf : RowWt S u r K f) (e : I → A)
    (he : Poly v (fun i => u (e i))) :
    RowWt S v (fun i => r (e i)) (fun i => K (e i)) (fun i => f (e i)) := by
  unfold RowWt
  refine hf.entry (fun p : Σ i, (X (e i)).ι => e p.1) ?_ (fun p => p.2) ?_ <;> growth_bound

theorem ColWt.basis (i : ∀ a, (X a).ι) :
    ColWt S u (fun a => basis (X a) (i a)) := by
  apply WSys.Good.of_partial_id
  rintro ⟨a,j⟩
  by_cases h : j = i a
  · subst j
    exact Or.inr ⟨⟨rfl, basis_self _⟩, le_rfl, le_rfl⟩
  · exact Or.inl (basis_ne h)

theorem ColWt.sub (hx : ColWt S u x) (hy : ColWt S u y) :
    ColWt S u (fun a => x a - y a) :=
  WSys.Good.sub hx hy

theorem ColWt.pre (hx : ColWt S u x) {g : ∀ a, Y a ⟶ Z a}
    (hg : S.Good u (fun _ => ()) (fun _ => 0) g) :
    ColWt S u (fun a => pre (g a) (x a)) := by
  refine (((hg.reindex Sigma.fst).mono ?_).comp hx).of_le (fun _ => (zero_add _).le)
  growth_bound

theorem RowWt.positive (hf : RowWt S u r K f) :
    RowWt S u r K (fun a => positive (f a)) := by
  refine WSys.Good.glue (fun p => 0 ≤ (X p.1).d p.2) ?_ ?_
  · exact (WSys.Good.reindex hf Subtype.val).congr (fun p => (_root_.ite_eq_left p.property).symm)
  · exact WSys.Good.zero.congr (fun p => (_root_.ite_eq_right p.property).symm)

theorem RowWt.decays (hf : RowWt S u r K f) (a : A) (ha : 0 < K a) :
    Decays S (f a) :=
  ⟨r a, K a, ha, hf.positive.reindex (fun _ => a) (Poly.const ..)⟩

/-- Density for families implies detection at each base point. -/
theorem Rich.detects (h : Rich S u B) (a : A) : Detects S (B a) := by
  intro i
  let J := PUnit.{w+1} × ℕ
  let v : J → ℝ := fun p => ell p.2
  let m : J → ℕ := fun p => max ((X a).d i).natAbs p.2
  have hm : Moderate v (fun p => m p) := by
    unfold v m; push_cast; growth_bound
  obtain ⟨s,g,hs,hg,lift⟩ := h.lift (fun _ => a) (Poly.const ..) m hm
  let j (p : J) : (X a).Ball (m p) := ⟨i, le_max_left ..⟩
  refine ⟨fun n => s (⟨⟩, n), fun n => g (⟨⟩, n) (j (⟨⟩, n)), ?_, ?_⟩
  · intro n
    exact (lift _ (j (⟨⟩, n))).mono (by dsimp [m]; omega)
  · exact (h.col (fun _ => a) (Poly.const ..) s hs).pre
      (hg.reindex (fun p => ⟨p, j p⟩))

/-- In particular, if the column of a section vanishes through
some depth, then the reading has the corresponding decay. -/
theorem Coherent.one (h : Coherent S u r K B F)
    (e : I → A) (he : Poly v (fun i => u (e i)))
    (n : I → ℤ) (hn : Moderate v (fun i => n i))
    (s : ∀ i, (B (e i)).Sec) (hs : Poly v (fun i => (B (e i)).ht (s i)))
    {W : I → C} (g : ∀ i, W i ⟶ (B (e i)).dom (s i))
    (hg : S.Good v (fun _ => ()) (fun _ => 0) g)
    (h0 : ∀ i, Through (n i) (pre (g i) ((B (e i)).col (s i))) 0) :
    S.Good v (fun _ => ()) (fun i => decay (r (e i)) (K (e i)) (n i))
      (fun i => g i ≫ F (e i) (s i)) := by
  simpa using h e he n hn s s hs hs g (fun _ => 0) hg WSys.Good.zero (by
    intro i j hj
    simp [h0 i j hj, pre])

end BSD.Depth.Read

end OAI.NumberTheory.BirchSwinnertonDyer
