module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.SightLaw

/-!
# Tiling and activating finite rectangles

A small API for the finite geometry of subdivision. We don't require
gridded partitions; instead we can work inductively on a tree of binary
cuts, specified by a stopping predicate `P` on the resulting pieces.
The split exactness property of the `cell` vertices then gives an assembly
lemma; in particular we obtain canonical extension by zero from a
subplate (on the same face). It restricts well, even under activation,
on the other coordinates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open CategoryTheory Limits
open P3.Stars

namespace Plate
variable {A B : Plate}

private theorem replace_le {i I J} (ab : A ≤ B) (le : I ≤ J) :
    A.replace i I ≤ B.replace i J := by
  refine ⟨ab.1, fun j hj ↦ ?_⟩
  obtain rfl | e := eq_or_ne j i
  · simpa
  · rw [replace_slab_ne _ e, replace_slab_ne _ e]
    exact ab.2 j hj

theorem left_le_left (ab : A ≤ B) {i} (hi : i ∈ A.face) (c) :
    A.left i c ≤ B.left i c :=
  let h := ab.2 i hi
  replace_le ab ⟨h.1, min_le_min h.2 le_rfl⟩

theorem right_le_right (ab : A ≤ B) {i} (hi : i ∈ A.face) (c) :
    A.right i c ≤ B.right i c :=
  let h := ab.2 i hi
  replace_le ab ⟨max_le_max h.1 le_rfl, h.2⟩

theorem le_of_set (sub : A.face ⊆ B.face) (live : B.Live) (le : B.set ⊆ A.set) :
    A ≤ B := by
  refine ⟨sub, fun i hi ↦ ?_⟩
  suffices inc : (B.slab i).set ⊆ (A.slab i).set by
    have hlo := (inc (show (B.slab i).lo ∈ _ from ⟨le_rfl, live i (sub hi)⟩))
    refine ⟨hlo.1, le_of_not_gt fun bad ↦ ?_⟩
    exact lt_irrefl _ (inc (show (A.slab i).hi ∈ _ from ⟨hlo.2.le, bad⟩)).2
  obtain ⟨x, hx⟩ := B.set_nonempty.mpr live
  intro y hy
  have h : Function.update x i y ∈ B.set := by
    intro j hj
    by_cases e : j = i
    · subst j; simpa
    rw [Function.update_of_ne e]
    exact hx j hj
  simpa using le h i hi

/-- The plate cut on the left uses a strict upper endpoint. -/
theorem left_set (A : Plate) {i} (hi : i ∈ A.face) (c) :
    (A.left i c).set = A.set ∩ {u | u i < c} := by
  ext x
  constructor
  · intro h
    have h' := h i hi
    rw [left, replace_slab_same] at h'
    exact ⟨set_anti (A.le_left i c) h, h'.2.trans_le (min_le_right ..)⟩
  · rintro ⟨h,h'⟩ j hj
    rw [left]
    by_cases e : j = i
    · subst j; rw [replace_slab_same]
      exact ⟨(h i hi).1, lt_min (h i hi).2 h'⟩
    rw [replace_slab_ne _ e]; exact h j hj

theorem right_set (A : Plate) {i} (hi : i ∈ A.face) (c) :
    (A.right i c).set = A.set ∩ {u | c ≤ u i} := by
  ext x
  constructor
  · intro h
    have h' := h i hi
    rw [right, replace_slab_same] at h'
    exact ⟨set_anti (A.le_right i c) h, (le_max_right ..).trans h'.1⟩
  · rintro ⟨h,h'⟩ j hj
    rw [right]
    by_cases e : j = i
    · subst j; rw [replace_slab_same]
      exact ⟨max_le (h i hi).1 h', (h i hi).2⟩
    rw [replace_slab_ne _ e]; exact h j hj

/-- May be subdivided down to pieces satisfying `P`. -/
inductive Tiled (P : Plate → Prop) : Plate → Prop
  | dead {A : Plate} (h : ¬ A.Live) : Tiled P A
  | leaf {A : Plate} (h : P A) : Tiled P A
  | cut {A : Plate} {i : ℝ} (hi : i ∈ A.face) (c) :
      Tiled P (A.left i c) → Tiled P (A.right i c) → Tiled P A

namespace Tiled

variable {P Q : Plate → Prop}

theorem bind (t : Tiled P A)
    (q : ∀ (B), A ≤ B → A.face = B.face → B.Live → P B → Tiled Q B) :
    Tiled Q A := by
  induction t with
  | dead h => exact .dead h
  | @leaf A h =>
    by_cases l : A.Live
    · exact q A le_rfl rfl l h
    exact .dead l
  | @cut A i hi c _ _ ihl ihr =>
    refine .cut hi c (ihl ?_) (ihr ?_)
    · exact fun B le e ↦ q B ((A.le_left i c).trans le) e
    · exact fun B le e ↦ q B ((A.le_right i c).trans le) e

theorem of_le (t : Tiled P A) (pq : P ≤ Q) : Tiled Q A :=
  t.bind fun _ _ _ _ h ↦ .leaf (pq _ h)

/-- Combine finitely many stopping criteria, stable on narrowing, on the
given face. -/
theorem finite {ι : Type*} (s : Finset ι) (r : ι → Plate → Prop)
    (down : ∀ i ∈ s, ∀ {B B' : Plate},
      A.face = B.face → r i B → B ≤ B' → B.face = B'.face → r i B')
    (t : ∀ i ∈ s, ∀ B, A.face = B.face → Tiled (r i) B) :
    Tiled (fun B ↦ ∀ i ∈ s, r i B) A := by
  classical
  induction s using Finset.induction_on with
  | empty => exact .leaf (by simp)
  | @insert i s _ ih =>
    refine (ih (fun j hj ↦ down j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ t j (Finset.mem_insert_of_mem hj))).bind ?_
    intro B _ e _ h
    refine (t i (Finset.mem_insert_self ..) B e).bind ?_
    intro B' le e' _ hi
    refine .leaf (fun j hj ↦ ?_)
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · exact hi
    · exact down j hj e (h j hj') le e'

private theorem small_one {i} (hi : i ∈ A.face) {d : ℝ} (pos : 0 < d) :
    Tiled (fun B ↦ (B.slab i).hi - (B.slab i).lo ≤ d) A := by
  obtain ⟨n, hn⟩ := exists_nat_gt (((A.slab i).hi - (A.slab i).lo) / d)
  rw [div_lt_iff₀ pos] at hn
  induction n generalizing A with
  | zero => exact .leaf (hn.le.trans (by simpa using pos.le))
  | succ n ih =>
    let c := (A.slab i).lo + d
    refine .cut hi c (.leaf ?_) (ih hi ?_)
    · rw [left, replace_slab_same]
      exact sub_le_iff_le_add'.mpr (min_le_right ..)
    · rw [right, replace_slab_same]
      change (A.slab i).hi - max _ _ < _
      refine lt_of_le_of_lt (sub_le_sub le_rfl (le_max_right _ c)) ?_
      push_cast at hn
      dsimp [c]; linarith

theorem small (A : Plate) {d : ℝ} (pos : 0 < d) : Tiled (·.Small d) A := by
  refine (finite (A := A) A.face (fun i B ↦ (B.slab i).hi - (B.slab i).lo ≤ d)
    ?_ ?_).bind ?_
  · intro i hi B B' e h le _
    have l := le.2 i (e ▸ hi)
    exact (sub_le_sub l.2 l.1).trans h
  · exact fun i hi B e ↦ small_one (e ▸ hi) pos
  · exact fun B _ e _ h ↦ .leaf (fun i hi ↦ h i (e.symm ▸ hi))

private def Decide (S : Set (ℝ → ℝ)) (B : Plate) : Prop :=
  B.set ⊆ S ∨ Disjoint B.set S

private theorem Decide.mono {S} (h : Decide S A) (ab : A ≤ B) : Decide S B :=
  h.imp ((set_anti ab).trans ·) (·.mono_left (set_anti ab))

private theorem decide_one {i} (hi : i ∈ A.face) (I : Slab) :
    Tiled (Decide {u | u i ∈ I.set}) A := by
  refine .cut hi I.lo (.leaf (.inr ?_)) (.cut hi I.hi (.leaf (.inl ?_)) (.leaf (.inr ?_)))
  · rw [left_set _ hi]
    exact Set.disjoint_left.mpr fun _ hu h ↦ (not_lt_of_ge h.1) hu.2
  · rw [left_set _ (show i ∈ (A.right i I.lo).face from hi), right_set _ hi]
    exact fun _ hu ↦ ⟨hu.1.2, hu.2⟩
  · rw [right_set _ (show i ∈ (A.right i I.lo).face from hi)]
    exact Set.disjoint_left.mpr fun _ hu h ↦ (not_lt_of_ge hu.2) h.2

theorem boundary (sub : B.face ⊆ A.face) :
    Tiled (fun D ↦ B ≤ D ∨ Disjoint B.set D.set) A := by
  refine (finite (A := A) B.face (fun i ↦ Decide {u | u i ∈ (B.slab i).set}) ?_ ?_).bind ?_
  · intro _ _ _ _ _ h le _; exact h.mono le
  · exact fun i hi C e ↦ decide_one (e ▸ sub hi) _
  · intro D _ e live h
    refine .leaf ?_
    by_cases dis : Disjoint B.set D.set
    · exact .inr dis
    refine .inl (le_of_set (e ▸ sub) live (fun _ hu i hi ↦ ?_))
    rcases h i hi with yi | ni
    · exact yi hu
    · exact (dis (ni.symm.mono_left (fun _ hx ↦ hx i hi))).elim

end Tiled
end Plate

universe v u
namespace SightLaw

variable {p : Cfg} {C : Type u} [Category.{v} C] {X : Sight p C}
  (h : SightLaw X) {Z : C} {A B : Plate} {P : Plate → Prop}

include h

/-- Test maps after tiling. The only restrictions needed are to live
subplates satisfying the stopping predicate. -/
theorem joint (t : Plate.Tiled P A) {x y : Z ⟶ X.cell A}
    (eq : ∀ B (ab : A ≤ B), A.face = B.face → B.Live → P B →
      x ≫ X.act ab = y ≫ X.act ab) : x = y := by
  induction t with
  | dead g => exact (h.cell_empty _ g).eq_of_tgt _ _
  | @leaf A g =>
    by_cases live : A.Live
    · simpa only [h.act_id, Category.comp_id] using eq A le_rfl rfl live g
    exact (h.cell_empty _ live).eq_of_tgt _ _
  | cut hi c _ _ ihl ihr =>
    refine (h.cell_split _ _ hi c).joint (ihl ?_) (ihr ?_)
    all_goals
      intro B le
      rw [Category.assoc, Category.assoc, h.act_act]
      exact eq B _

/-- Assemble a map from compatible maps into the subplates satisfying `P`. -/
theorem assemble (t : Plate.Tiled P A) (S : Finset ℝ → Prop) (ea : S A.face)
    (down : ∀ {B D}, P B → B ≤ D → B.face = D.face → P D)
    (g : ∀ B, A ≤ B → S B.face → P B → (Z ⟶ X.cell B))
    (nat : ∀ {B D} ab eb pb (bd : B ≤ D) ed pd,
       g B ab eb pb ≫ X.act bd = g D (ab.trans bd) ed pd) :
    ∃ x : Z ⟶ X.cell A, ∀ B ab eb pb, x ≫ X.act ab = g B ab eb pb := by
  induction t with
  | dead e =>
    refine ⟨(h.cell_empty _ e).from_ _, fun B ab _ _ ↦ ?_⟩
    exact (h.cell_empty B (fun l ↦ e (l.of_le ab))).eq_of_tgt _ _
  | leaf e => exact ⟨g _ le_rfl ea e, fun _ ab eb pb ↦ nat le_rfl ea e ab eb pb⟩
  | @cut A i hi c _ _ ihl ihr =>
    obtain ⟨l,hl⟩ := ihl ea (fun B le ↦ g B ((A.le_left i c).trans le))
      (fun _ eb pb bd ed pd ↦ nat _ eb pb bd ed pd)
    obtain ⟨r,hr⟩ := ihr ea (fun B le ↦ g B ((A.le_right i c).trans le))
      (fun _ eb pb bd ed pd ↦ nat _ eb pb bd ed pd)
    obtain ⟨x,xl,xr⟩ := (h.cell_split A i hi c).pair l r
    refine ⟨x, fun B ab eb pb ↦ ?_⟩
    apply (h.cell_split B i (ab.1 hi) c).joint
    · let bd := B.le_left i c
      rw [nat ab eb pb bd eb (down pb bd rfl), Category.assoc, h.act_act,
        ← h.act_act (A.le_left i c) (Plate.left_le_left ab hi c), ← Category.assoc, xl]
      exact hl (B.left _ _) _ eb (down pb bd rfl)
    · let bd := B.le_right i c
      rw [nat ab eb pb bd eb (down pb bd rfl), Category.assoc, h.act_act,
        ← h.act_act (A.le_right i c) (Plate.right_le_right ab hi c), ← Category.assoc, xr]
      exact hr (B.right _ _) _ eb (down pb bd rfl)

variable [HasZeroMorphisms C]

theorem exists_inset (ab : A ≤ B) (e : A.face = B.face) :
    ∃ x : X.cell B ⟶ X.cell A, x ≫ X.act ab = 𝟙 _ ∧
      ∀ {D} (ad : A ≤ D), Disjoint B.set D.set → x ≫ X.act ad = 0 := by
  classical
  let f (D) : X.cell B ⟶ X.cell D := if bd : B ≤ D then X.act bd else 0
  have zero {D} (d : Disjoint B.set D.set) : f D = 0 := by
    by_cases k : B ≤ D
    · refine (h.cell_empty D ?_).eq_of_tgt _ _
      intro live
      obtain ⟨u,hu⟩ := D.set_nonempty.mpr live
      exact Set.disjoint_left.mp d (Plate.set_anti k hu) hu
    simp [f,k]
  have down {D E : Plate} (d : B ≤ D ∨ Disjoint B.set D.set) (le : D ≤ E) :
      B ≤ E ∨ Disjoint B.set E.set :=
    d.imp (·.trans le) (·.mono_right (Plate.set_anti le))
  obtain ⟨x,hx⟩ := h.assemble (.boundary e.ge) (fun _ ↦ True) trivial
    (fun d le _ ↦ down d le) (fun D _ _ _ ↦ f D)
    (by
      intro D E _ _ d de _ _
      rcases d with bd | d
      · simpa only [f, _root_.dite_eq_left bd, _root_.dite_eq_left (bd.trans de)] using h.act_act bd de
      · rw [zero d, zero (d.mono_right (Plate.set_anti de)), zero_comp])
  refine ⟨x, ?_, fun ad d ↦ (hx _ ad trivial (.inr d)).trans (zero d)⟩
  simpa only [f, _root_.dite_eq_left (le_refl B), h.act_id] using hx B ab trivial (.inl le_rfl)

/-- Inclusion of a subplate (extension by zero). -/
def inset (ab : A ≤ B) (e : A.face = B.face) : X.cell B ⟶ X.cell A :=
  (h.exists_inset ab e).choose

@[reassoc] theorem inset_act (ab : A ≤ B) (e : A.face = B.face) :
    h.inset ab e ≫ X.act ab = 𝟙 _ :=
  (h.exists_inset ab e).choose_spec.1

variable {D E : Plate}

@[reassoc] theorem inset_act_off (ab : A ≤ B) (e : A.face = B.face)
    (ad : A ≤ D) (dis : Disjoint B.set D.set) :
    h.inset ab e ≫ X.act ad = 0 :=
  (h.exists_inset ab e).choose_spec.2 _ dis

@[reassoc] theorem inset_act_on (ab : A ≤ B) (e : A.face = B.face)
    (ad : A ≤ D) (bd : B ≤ D) :
    h.inset ab e ≫ X.act ad = X.act bd := by
  rw [← h.act_act ab bd, h.inset_act_assoc]

theorem inset_id (A : Plate) : h.inset (le_refl A) rfl = 𝟙 _ := by
  have := h.inset_act (le_refl A) rfl
  rwa [h.act_id, Category.comp_id] at this

/-- Extend from `B` by zero to `A`, then activate (or just restrict) to
`D`. Equivalently activate to their intersection `E` on `D`'s face, then
extend by zero. -/
@[reassoc] theorem inset_act_inter (ab : A ≤ B) (e : A.face = B.face)
    (ad : A ≤ D) (de : D ≤ E) (e' : D.face = E.face) (be : B ≤ E)
    (inter : E.set = B.set ∩ D.set) :
    h.inset ab e ≫ X.act ad = X.act be ≫ h.inset de e' := by
  apply h.joint (.boundary (show B.face ⊆ D.face from e ▸ ad.1))
  intro F df _ live d
  rw [Category.assoc, Category.assoc, h.act_act]
  rcases d with bf | dis
  · have ef : E ≤ F := Plate.le_of_set (e' ▸ df.1) live (by
      rw [inter]; exact Set.subset_inter (Plate.set_anti bf) (Plate.set_anti df))
    rw [h.inset_act_on ab e _ bf, h.inset_act_on _ _ _ ef, h.act_act]
  · rw [h.inset_act_off _ _ _ dis, h.inset_act_off _ _ _
      (dis.mono_left (Plate.set_anti be)), comp_zero]

omit [HasZeroMorphisms C] in
theorem joint_boundary {x y : Z ⟶ X.cell A} (ab : A ≤ B) (e : A.face = B.face)
    (on : x ≫ X.act ab = y ≫ X.act ab)
    (off : ∀ D (ad : A ≤ D), A.face = D.face → Disjoint B.set D.set →
      x ≫ X.act ad = y ≫ X.act ad) : x = y := by
  apply h.joint (.boundary e.ge)
  intro D ad ed _ d
  rcases d with bd | dis
  · rw [← h.act_act ab bd, ← Category.assoc, ← Category.assoc, on]
  exact off D ad ed dis

@[reassoc] theorem inset_inset (bd : B ≤ D) (ab : A ≤ B)
    (e : A.face = B.face) (e' : B.face = D.face) :
    h.inset bd e' ≫ h.inset ab e = h.inset (ab.trans bd) (e.trans e') := by
  apply h.joint_boundary ab e
  · rw [Category.assoc, h.inset_act,
      h.inset_act_inter _ _ _ bd e' le_rfl
        (Set.inter_eq_self_of_subset_left (Plate.set_anti bd)).symm,
      h.act_id, Category.comp_id, Category.id_comp]
  · intro E ae _ dis
    rw [Category.assoc, h.inset_act_off _ _ _ dis, comp_zero,
      h.inset_act_off _ _ _ (dis.mono_left (Plate.set_anti bd))]

@[reassoc] theorem inset_app {Y : Sight p C} (g : SightLaw Y) (α : X ⟶ Y)
    (ab : A ≤ B) (e : A.face = B.face) :
    h.inset ab e ≫ α.app (.cell A) = α.app (.cell B) ≫ g.inset ab e := by
  apply g.joint_boundary ab e
  · rw [Category.assoc, Category.assoc, ← α.nat_act, h.inset_act_assoc, g.inset_act,
      Category.comp_id]
  · intro D ad _ dis
    rw [Category.assoc, Category.assoc, ← α.nat_act, h.inset_act_off_assoc _ _ _ dis,
      g.inset_act_off _ _ _ dis, zero_comp, comp_zero]

end SightLaw
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
