module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Layout
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Mobile.Shutter
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Desk

/-!
# Exposure from a box ledger

Given our ledger data, form the thickness filtration for
the absolute diagram: radial clique-kernel sums on the roll
for the given sectors. Here still in the starting value category.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Set _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Absolute
open P2 SharedCat
open scoped Cut Classical
universe v u
variable {I : Type} {p : Nat.Primes}

open scoped FastTower FastRoll
open Mobile

variable {C : Type u} [Category.{v} C] [HasCountableLimits C] [HasFilteredColimitsOfSize.{0,0} C]
variable [Abelian C] [SubobjectComplete C] [LengthInf C]

structure Negative (J : Finset ℝ) (I : Type) [Fintype I] (p : Nat.Primes) (τ : Prop) (A : C)
    extends Layout J I p where
  B : Ledger I p (Stop p) C
  price : ℝ
  sound : Sound B price
  base : Nominal I p
  unit : A ≅ (B.roll τ).obj blankRow base.D

namespace Negative
variable [Fintype I]
variable {J : Finset ℝ} {A : C} {τ : Prop} {W V : Coloring}
variable (N : Negative J I p τ A)
variable {P Q R : Runs I p} {s t : Faces J} {a b : ℝ → Tile p W}
variable {i j : ℝ} {d e : Wind I}

abbrev roll := N.B.roll τ
abbrev D := N.base.D
abbrev X (P) := N.roll.obj P N.D
abbrev r (h : P ≤ Q) : N.X P ⟶ N.X Q := N.roll.res h N.D

def entry (P : Runs I p) : A ⟶ N.X P :=
  N.unit.hom ≫ N.r (blank_le P)

@[reassoc] lemma entry_r (h : P ≤ Q) : N.entry P ≫ N.r h = N.entry Q := by
  rw [entry,entry,Category.assoc,Ledger.tr_comp]

lemma entry_iso (h : P.active = ∅) : IsIso (N.entry P) := by
  have : P ≤ blankRow := by constructor <;> simp [h]
  have : IsIso (N.r (blank_le P)) := N.roll.tr_iso _ _ this le_rfl
  unfold entry
  infer_instance

/-- Hypotheses for the cohomology estimate. -/
structure Ok : Prop where
  away (P : Runs I p) : IsIso (p.1 • 𝟙 ((N.B.roll True).obj P N.D))
  size : 7 ≤ J.card

/-! ## Thickness -/

abbrev line (s) (a : ℝ → Tile p W) (i j : ℝ) (h : ℝ) : Subobject (N.X (N.atRow s a)) :=
  N.B.dust τ (N.atRow s a) N.D (N.axis i) (N.axis j) (a i) (a j) h

lemma line_mono {g h : ℝ} (k : g ≤ h) :
    N.line s a i j h ≤ N.line s a i j g :=
  N.B.dust_mono k

def width (a : ℝ → Tile p W) (d : Wind I) (k : I) :=
  (N.base.band k (a (N.name k))).width + d k

lemma val_lt (a : ℝ → Tile p W) (d k) : (d k : ℝ) < N.width a d k :=
  lt_add_of_pos_left _ (N.base.band k _).pos

lemma width_pos (a : ℝ → Tile p W) (d k) : 0 < N.width a d k :=
  (Nat.cast_nonneg _).trans_lt (N.val_lt ..)

def sum (a : ℝ → Tile p W) (d : Wind I) (i j) :=
  N.width a d (N.axis i) + N.width a d (N.axis j)

lemma lt_sum (a : ℝ → Tile p W) (d : Wind I) (i j) :
    (d (N.axis i) : ℝ) < N.sum a d i j :=
  (N.val_lt ..).trans (lt_add_of_pos_right _ (N.width_pos ..))

def lock (s : Faces J) (a : ℝ → Tile p W) (d : Wind I) :=
  ⨆ i ∈ s.val, ⨆ j ∈ s.val, ⨆ (_ : i ≠ j), N.line s a i j (N.sum a d i j)

variable {U : Subobject (N.X (N.atRow s a))}

lemma lock_le :
    N.lock s a d ≤ U ↔ ∀ i ∈ s.val, ∀ j ∈ s.val, i ≠ j → N.line s a i j (N.sum a d i j) ≤ U := by
  simp only [lock,iSup_le_iff]

lemma line_lock (hi : i ∈ s.val) (hj : j ∈ s.val) (n : i ≠ j) :
    N.line s a i j (N.sum a d i j) ≤ N.lock s a d :=
  N.lock_le.mp le_rfl i hi j hj n

lemma lock_anti (h : ∀ i ∈ s.val, d (N.axis i) ≤ e (N.axis i)) :
    N.lock s a e ≤ N.lock s a d :=
  N.lock_le.mpr fun _ hi _ hj n =>
    (N.line_mono (show N.sum a d _ _ ≤ _ from add_le_add
        (add_le_add le_rfl (Nat.cast_le.mpr (h _ hi)))
        (add_le_add le_rfl (Nat.cast_le.mpr (h _ hj))))).trans (N.line_lock hi hj n)

/-- The pro thickness system. -/
abbrev shutter (s : Faces J) (a : ℝ → Tile p W) : Shutter I (N.X (N.atRow s a)) :=
  ⟨N.lock s a,fun _ _ h => N.lock_anti (fun _ _ => Wind.le_def.mp h _)⟩

lemma deep (h : ∀ i ∈ s.val, ∀ j ∈ s.val, i ≠ j → ∃ k, N.line s a i j k ≤ U) :
    ∃ d, N.lock s a d ≤ U := by
  have nat (i j) : ∃ k : ℕ, i ∈ s.val → j ∈ s.val → i ≠ j → N.line s a i j k ≤ U := by
    by_cases g : i ∈ s.val ∧ j ∈ s.val ∧ i ≠ j
    · obtain ⟨k,v⟩ := h i g.1 j g.2.1 g.2.2
      obtain ⟨l,w⟩ := exists_nat_gt k
      exact ⟨l, fun _ _ _ => (N.line_mono w.le).trans v⟩
    · exact ⟨0, fun u v n => (g ⟨u,v,n⟩).elim⟩
  choose k v using nat
  let d : Wind I := Wind.ofFn fun _ => s.val.sup fun i => s.val.sup (k i)
  refine ⟨d,N.lock_le.mpr fun i hi j hj n => ?_⟩
  have lk : k i j ≤ d (N.axis i) :=
    le_trans (Finset.le_sup (f := k i) hj) (Finset.le_sup (f := fun i => s.val.sup (k i)) hi)
  exact (N.line_mono ((Nat.cast_le.mpr lk).trans (N.lt_sum a d i j).le)).trans
    (v i j hi hj n)

lemma fits_of {c : ℝ → Tile p V}
    (f : N.X (N.atRow s a) ⟶ N.X (N.atRow t c))
    (u : s ≤ t)
    (h : ∀ i ∈ s.val, ∀ j ∈ s.val, i ≠ j → ∀ g, ∃ k,
      (N.line s a i j k).push f ≤ N.line t c i j g) :
    (N.shutter s a).Fits (N.shutter t c) f := by
  intro d
  simp only [Subobject.push_le_iff_le_pull]
  refine N.deep (fun i hi j hj n => ?_)
  obtain ⟨k,l⟩ := h i hi j hj n (N.sum c d i j)
  exact ⟨k,Subobject.push_le_iff_le_pull.mp (l.trans (N.line_lock (u hi) (u hj) n))⟩

lemma stable (u : s ≤ t) (h : Same s a b) (d : Wind I) :
    (N.lock s a d).push (N.r (N.same u h)) ≤ N.lock t b d := by
  rw [Subobject.push_le_iff_le_pull,N.lock_le]
  intro i hi j hj n
  rw [← Subobject.push_le_iff_le_pull]
  refine (N.B.dust_forward _ _ (N.here hi) (N.here hj)).trans ?_
  have eq : N.sum a d i j = N.sum b d i j := by
    simp only [sum,width,N.name_at hi,N.name_at hj,h i hi,h j hj]
  rw [h i hi,h j hj,eq]
  exact N.line_lock (u hi) (u hj) n

end Negative
end BSD.P3.Absolute

end OAI.NumberTheory.BirchSwinnertonDyer
