module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box.Column
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

/-!
# Presentation by the base box

Each box is a retract of a finite direct sum of the base box,
using multi-axis columns and rows.
-/

namespace BSD.P2.Box

variable {I P : Type*} [AddCommGroup P] [Lattice P] [Mass P ℝ] {r : P}

open scoped Classical

/-- Coordinate set of the presentation. -/
@[ext]
structure Index (D : Box I r) where
  atAxis : (i : I) → Fin (count r (D i))

variable {D E F : Box I r}

instance : CoeFun D.Index (fun _ => (i : I) → Fin (count r (D i))) := ⟨Index.atAxis⟩

namespace Index

lemma ext_val {k k' : D.Index} (h : ∀ i, (k i).val = (k' i).val) : k = k' :=
  Index.ext (funext fun i => Fin.ext (h i))

variable [Positive r]

lemma zero_of_ref (k : D.Index) {i} (hi : D i = r) : (k i).val = 0 :=
  Nat.lt_one_iff.mp ((k i).isLt.trans_le (by simp [hi]))

def equivPi (D : Box I r) (S : Set I) (hS : D.live ⊆ S) :
    D.Index ≃ ((i : S) → Fin (count r (D i))) where
  toFun k i := k i
  invFun c := ⟨fun i => if hi : i ∈ S then c ⟨i,hi⟩ else
    ⟨0, by simp [show D i = r from by_contradiction fun h => hi (hS h)]⟩⟩
  right_inv c := by ext i; simp [i.property]
  left_inv k := ext_val fun i => by
    dsimp
    split
    · rfl
    · rename_i hi
      exact (k.zero_of_ref (by_contradiction fun h => hi (hS h))).symm

instance (D : Box I r) : Fintype D.Index :=
  have := D.finite_live.fintype
  Fintype.ofEquiv _ (equivPi D D.live le_rfl).symm

lemma card (D : Box I r) (S : Finset I) (hS : D.live ⊆ (S : Set I)) :
    Fintype.card D.Index = ∏ i ∈ S, count r (D i) := by
  rw [Fintype.card_congr (equivPi D S hS), Fintype.card_pi]
  simp
  exact Finset.prod_attach _ (fun i => count r (D i))

instance : Unique (Index (base : Box I r)) where
  default := ⟨fun _ => ⟨0, by simp⟩⟩
  uniq k := ext_val fun _ => k.zero_of_ref rfl

end Index

variable [IsOrderedAddMonoid P] [Fresh P] [Positive r]

/-- Column route for a coordinate of D. -/
def cpath (D : Box I r) (k : D.Index) : Route I P :=
  ⟨fun i => col r (D i) (k i),
    D.finite.subset (fun _ hi e => hi (by unfold col; rw [_root_.ite_eq_left e]))⟩

/-- Row route for a coordinate of D. -/
def dpath (D : Box I r) (k : D.Index) : Route I P :=
  ⟨fun i => row r (D i) (k i),
    D.finite.subset (fun _ hi e => hi (by unfold row; rw [_root_.ite_eq_left e]))⟩

lemma valid_c (D : Box I r) (k) : (cpath D k).Valid D base := fun _ => col_through _ _ _
lemma valid_d (D : Box I r) (k) : (dpath D k).Valid base D := fun _ => row_through _ _ _

@[simp] lemma cpath_apply (D : Box I r) (k i) : cpath D k i = col r (D i) (k i) := rfl
@[simp] lemma dpath_apply (D : Box I r) (k i) : dpath D k i = row r (D i) (k i) := rfl

@[simp] lemma cpath_base (k : (base : Box I r).Index) : cpath base k = base := by
  ext1; exact col_ref r _
@[simp] lemma dpath_base (k : (base : Box I r).Index) : dpath base k = base := by
  ext1; exact row_ref r _

lemma col_nil {p : P} (h : p = r) (k) : col r p k = [] := by subst p; simp

lemma cpath_live (D : Box I r) (k) : (cpath D k).live ⊆ D.live :=
  fun _ hi e => hi (col_nil e _)

lemma col_congr {p q : P} (hp : p = q) {k : Fin (count r p)} {k' : Fin (count r q)}
    (hk : k.val = k'.val) : col r p k = col r q k' := by subst p; rw [Fin.ext hk]

lemma row_nil {p : P} (h : p = r) (k) : row r p k = [] := by subst p; simp

lemma dpath_live (D : Box I r) (k) : (dpath D k).live ⊆ D.live :=
  fun _ hi e => hi (row_nil e _)

lemma row_congr {p q : P} (hp : p = q) {k : Fin (count r p)} {k' : Fin (count r q)}
    (hk : k.val = k'.val) : row r p k = row r q k' := by subst p; rw [Fin.ext hk]

variable {C : Type*} [Category C] [Preadditive C] (V : Box I r ⥤ C) [Binary V]

/-- Column map to the base. -/
def c (D : Box I r) (k : D.Index) : V.obj D ⟶ V.obj base := (valid_c D k).eval V

/-- Row map from the base. -/
def d (D : Box I r) (k : D.Index) : V.obj base ⟶ V.obj D := (valid_d D k).eval V

@[simp] lemma c_base (k) : c V base k = 𝟙 _ := by
  rw [← inc_id V base, ← Valid.eval_base V (valid_base.mpr le_rfl)]
  exact Valid.eval_congr V _ _ (cpath_base _)

@[simp] lemma d_base (k) : d V base k = 𝟙 _ := by
  rw [← inc_id V base, ← Valid.eval_base V (valid_base.mpr le_rfl)]
  exact Valid.eval_congr V _ _ (dpath_base _)

private def peel (f : I → Type*) {S : Finset I} {i} (hi : i ∉ S) :
    ((j : ↥(insert i S)) → f j) ≃ f i × ((j : S) → f j) where
  toFun z := (z ⟨i, by simp⟩, fun j => z ⟨j, Finset.mem_insert_of_mem j.2⟩)
  invFun p j :=
    if e : j.val = i then e.symm ▸ p.1 else p.2 ⟨j,(Finset.mem_insert.mp j.2).resolve_left e⟩
  left_inv z := by
    funext j; rcases j with ⟨j,hj⟩
    by_cases h : j = i
    · subst j; simp
    · simp [h]
  right_inv p := by
    apply Prod.ext
    · simp
    · funext j; have h : j.val ≠ i := fun e => hi (e ▸ j.2)
      simp [h]

variable (D)

private abbrev Idx (S : Finset I) := (i : S) → Fin (count r (D i))

private def round (S : Finset I) (k : Idx D S) : Route I P :=
  ⟨fun i => if hi : i ∈ S then col r _ (k ⟨i,hi⟩) ++ row r _ (k ⟨i,hi⟩) else [],
    S.finite_toSet.subset (fun i hi => by by_contra e; exact hi (_root_.dite_eq_right e))⟩

private lemma round_valid (S : Finset I) (k) : (round D S k).Valid D D := by
  intro i
  unfold round
  simp only
  split
  · exact (col_through r (D i) _).append (row_through r (D i) _)
  · exact le_rfl

open Preadditive

private lemma round_recover (S : Finset I) :
    ∑ k, (round_valid D S k).eval V = 𝟙 _ := by
  induction S using Finset.induction_on with
  | empty =>
    have : IsEmpty (↥(∅ : Finset I)) := ⟨fun j => Finset.notMem_empty _ j.2⟩
    rw [Fintype.sum_unique, ← inc_id V D, ← Valid.eval_base V (valid_base.mpr le_rfl)]
  | @insert i S hi ih =>
    trans ∑ z : Fin (count r (D i)) × Idx D S,
      (round_trip D i z.1).eval V ≫ (round_valid D S z.2).eval V
    · refine Fintype.sum_equiv (peel (fun j => Fin (count r (D j))) hi) _ _ fun k => ?_
      rw [Valid.eval_eval]
      apply Valid.eval_congr
      ext1 j
      by_cases e : j = i
      · subst j; simp [round, hi, peel]
      by_cases hj : j ∈ S
      · simp [round,e,hj,peel]
      · simp [round,e,hj]
    · rw [Fintype.sum_prod_type]
      simp only
      refine Eq.trans ?_ (unary_recovery V D i)
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← comp_sum _ ((round_trip D i k).eval V) (fun z => (round_valid D S z).eval V), ih, Category.comp_id]

theorem recovery (D : Box I r) : ∑ k, c V D k ≫ d V D k = 𝟙 _ := by
  let S := D.finite_live.toFinset
  rw [← round_recover D V S]
  refine Fintype.sum_equiv (Index.equivPi D S (by simp [S])) _ _ fun k => ?_
  rw [c, d, Valid.eval_eval]
  apply Valid.eval_congr
  ext1 i
  by_cases hi : i ∈ S
  · simp [round, hi, Index.equivPi]
  · have e : D i = r := by simpa [S] using hi
    simp [round,hi,col_nil e,row_nil e]


variable {D}

lemma sum_cd {X Y : C} (f : X ⟶ V.obj D) (g : V.obj D ⟶ Y) :
    ∑ k, f ≫ c V D k ≫ d V D k ≫ g = f ≫ g := by
  simpa only [sum_comp, comp_sum, Category.assoc, Category.id_comp] using
    congrArg (fun h => f ≫ h ≫ g) (recovery V D)

lemma ext_c {X : C} {f g : X ⟶ V.obj D} (h : ∀ k, f ≫ c V D k = g ≫ c V D k) :
    f = g := by
  rw [← Category.comp_id f, ← Category.comp_id g, ← recovery V D]
  simp only [comp_sum, ← Category.assoc, h]

lemma ext_d {X : C} {f g : V.obj D ⟶ X} (h : ∀ k, d V D k ≫ f = d V D k ≫ g) :
    f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← recovery V D]
  simp only [sum_comp, Category.assoc, h]

lemma empty_zero [IsEmpty D.Index] : IsZero (V.obj D) := by
  rw [Limits.IsZero.iff_id_eq_zero, ← recovery V D]
  simp

variable {V} {W : Box I r ⥤ C} [Binary W]

@[reassoc]
lemma c_natural (f : V ⟶ W) (D k) : c V D k ≫ f.app base = f.app D ≫ c W D k :=
  (valid_c D k).natural f

@[reassoc]
lemma d_natural (f : V ⟶ W) (D k) : d V D k ≫ f.app D = f.app base ≫ d W D k :=
  (valid_d D k).natural f

lemma ext_base {f g : V ⟶ W} (h : f.app base = g.app base) : f = g := by
  ext D
  exact ext_d V fun _ => by rw [d_natural, d_natural, h]

/-- Route from the base to itself. -/
abbrev IsLoop (r : P) (u : Route I P) : Prop := u.Valid (base (r := r)) base

/-- Every intertwiner at the base gives a natural transformation. -/
lemma exists_nat (f : V.obj base ⟶ W.obj base)
    (hf : ∀ {u} (h : IsLoop r u), h.eval V ≫ f = f ≫ h.eval W) :
    ∃ g : V ⟶ W, g.app base = f := by
  let α (D) := ∑ k, c V D k ≫ f ≫ d W D k
  have comp {D u} (h : Valid u (base (r:=r) (I:=I)) D) :
      h.eval V ≫ α D = f ≫ h.eval W := by
    rw [← Category.comp_id (h.eval W), ← recovery W D]
    dsimp only [α]
    simp only [comp_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [c, Valid.eval_eval_assoc, ← Category.assoc, hf,
      c, Category.assoc, Valid.eval_eval_assoc]
  refine ⟨⟨α, ?_⟩, ?_⟩
  · intro D E i
    change inc V i.le ≫ _ = _ ≫ inc W i.le
    refine ext_d V fun k => ?_
    rw [d, Valid.eval_inc_assoc, comp, ← Category.assoc, comp, Category.assoc, Valid.eval_inc]
  · change α base = f
    simp [α]

lemma exists_natIso (e : V.obj base ≅ W.obj base)
    (he : ∀ {u} (h : IsLoop r u), h.eval V ≫ e.hom = e.hom ≫ h.eval W) :
    ∃ g : V ≅ W, g.hom.app base = e.hom := by
  obtain ⟨f, hf⟩ := exists_nat e.hom he
  obtain ⟨g, hg⟩ := exists_nat e.inv (fun h => by
    rw [← cancel_epi e.hom, e.hom_inv_id_assoc, ← Category.assoc, ← he,
      Category.assoc, e.hom_inv_id, Category.comp_id])
  exact ⟨⟨f, g, ext_base (by simp [hf,hg]), ext_base (by simp [hf,hg])⟩, hf⟩

end BSD.P2.Box

end OAI.NumberTheory.BirchSwinnertonDyer
