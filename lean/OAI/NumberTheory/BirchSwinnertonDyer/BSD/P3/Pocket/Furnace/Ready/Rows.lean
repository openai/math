module
public import OAI.NumberTheory.BirchSwinnertonDyer.Lens

/-!
# Pocket: the row diagrams

Fix a state. Form X and Y (cell row, overlap row; `row false`, `row true`)
as face diagrams using outside maps. Here the diagonal readings from
the ambient term on a face are available even with marker required;
we extend the rows by zero off their domain. Corresponding relative row
`L`. These are the first categorical objects built from the compatible
data; we realize them with their specified readings (`view`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Furnace.Ready
open _root_.CategoryTheory CategoryTheory Limits SharedCat SharedCat.FM

variable {C : Type*} [Category* C] [Abelian C] [PartialLength C]
  {I P κ : Type*} [LinearOrder I] [Preorder P] [LinearOrder κ]
  {V : Finset ℝ} {E : Faces V ⥤ C}
  {S : Type*} [AddCommGroup S] [Module (R C) S]
  {k : Kit I P} {r : Rack I P κ}
  {F : Furnace E S k r} (h : F.Ready) {m : Finset ℝ}

section Support

variable (F m)

def On (a : I) (s : Faces V) : Prop := m ⊆ s.val ∧ F.pack a ⊆ s.val

open Classical in
def edge (a : I) {s t : Faces V} (f : s ⟶ t) :
    El (E.obj s) →ₗ[R C] El (E.obj t) :=
  if On F m a s then ap (E.map f) else 0

end Support

section Grade

variable (p : k.Stage m) (a : I)
include h

lemma grades : F.Grade m p a := h.grade _ _ p.prop a

lemma labels_sub (o) : F.labels m p a o ⊆ r.keys m p a := by
  cases o
  · exact Finset.Subset.refl _
  · exact (h.grades p a).inner_subset

lemma on_label {o z} (hz : z ∈ F.labels m p a o) {s : Faces V}
    (l : ((F.tape m p a s).tooth z).live) : On F m a s := by
  have hz := h.labels_sub p a o hz
  obtain ⟨-,m',pack⟩ := (h.grades p a).mandatory z hz
  have sub := ((h.grades p a).live z hz s).mp l
  exact ⟨m'.trans sub,pack.trans sub⟩

lemma tapes (s o) : (F.tape m p a s).Ready (F.labels m p a o) :=
  fun z hz l => (h.grades p a).ready s (h.on_label p a hz l).1 o z hz l

lemma growth {s t} (f : s ⟶ t) (o) :
    (F.tape m p a s).Rises (F.labels m p a o) (F.tape m p a t)
      (edge F m a f) (F.grow m p a f) := by
  unfold edge
  split
  · rename_i onS
    exact (h.grades p a).grows f onS.1 onS.2 o
  · rename_i off
    intro z hz _
    exact ⟨fun _ _ _ => map_zero _,fun l => (off (h.on_label p a hz l)).elim⟩

lemma projects (o) :
    ∃ R : Screen C (fun s => El (E.obj s)),
      (∀ s x, R.read s x = 0 ↔ (F.tape m p a s).Blank (F.labels m p a o) x) ∧
      R.Acts (fun f => edge F m a f) := by
  refine Screen.descend _ (fun s => (h.tapes p a s o).lens) (edge F m a)
    (fun f _ => (h.growth p a f o).blank) ?_ ?_
  · intro s x z hz l
    simp [edge,h.on_label p a hz l]
  · intro s t w f g x
    by_cases onS : On F m a s
    · have sub : s.val ⊆ t.val := f.le
      have onT : On F m a t := ⟨onS.1.trans sub,onS.2.trans sub⟩
      simp [edge,onS,onT]
    · simp [edge,onS]

end Grade

section Row

variable (p : k.Stage m) (a : I)

/-- The cell and overlap row presentations. -/
def pane (o : Bool) : Screen C (fun s => El (E.obj s)) := (h.projects p a o).choose

/-- The cell and overlap rows. -/
abbrev row (o) := (h.pane p a o).D

/-- Their readings. -/
abbrev view (o) := (h.pane p a o).read

lemma view_onto (o) (s) : Function.Surjective (h.view p a o s) :=
  (h.pane p a o).onto s

lemma view_test (o) (s) (x) :
    h.view p a o s x = 0 ↔ (F.tape m p a s).Blank (F.labels m p a o) x :=
  (h.projects p a o).choose_spec.1 ..

lemma view_acts (o) : (h.pane p a o).Acts (fun f => edge F m a f) :=
  (h.projects p a o).choose_spec.2

lemma view_zero (o) (s) (x) :
    h.view p a o s x = 0 ↔ (m ⊆ s.val → x ∈ F.veil p a s o) := by
  rw [view_test]
  exact ⟨fun hx hm => ((h.grades p a).blank s hm o x).mp hx,
    fun hx z hz l =>
      let hm := (h.on_label p a hz l).1
      ((h.grades p a).blank s hm o x).mpr (hx hm) z hz l⟩

lemma row_off (o) (s) (hs : ¬On F m a s) : IsZero ((h.row p a o).obj s) := by
  rw [FM.isZero_iff]
  exact (h.view_onto p a o s).forall.mpr fun x =>
    (h.view_test p a o s x).mpr fun _ hz l => (hs (h.on_label p a hz l)).elim

lemma view_edge (o) {s t} (f : s ⟶ t) (hs : On F m a s) (x) :
    ap ((h.row p a o).map f) (h.view p a o s x) =
      h.view p a o t (ap (E.map f) x) := by
  rw [← show edge F m a f = ap (E.map f) from _root_.ite_eq_left hs]
  exact h.view_acts p a o f x

lemma has_trim :
    ∃ g : h.row p a false ⟶ h.row p a true,
      Epi g ∧ ∀ s x, ap (g.app s) (h.view p a false s x) = h.view p a true s x :=
  Screen.Acts.quot (h.view_acts p a false) (h.view_acts p a true) fun s x hx =>
    (h.view_test p a true s x).mpr fun z hz =>
      (h.view_test p a false s x).mp hx z ((h.grades p a).inner_subset hz)

/-- Restriction from cell to overlap. -/
def trim := (h.has_trim p a).choose

lemma view_trim (s) (x) :
    ap ((h.trim p a).app s) (h.view p a false s x) = h.view p a true s x :=
  (h.has_trim p a).choose_spec.2 ..

/-- Relative row. -/
def L : Faces V ⥤ C := kernel (h.trim p a)

def inc : h.L p a ⟶ h.row p a false := kernel.ι _

lemma row_ses : IsSES (h.inc p a) (h.trim p a) := by
  have : Epi (h.trim p a) := (h.has_trim p a).choose_spec.1
  exact IsSES.kernel (h.trim p a)

instance : Mono (h.inc p a) := (h.row_ses p a).mono

end Row

section Drop

variable {p q t : k.Stage m}

include h in
lemma moves (le : p ≤ q) (s) (hs : m ⊆ s.val) : F.Move p q s :=
  h.move m _ _ p.prop q.prop le s hs

lemma has_rowDrop (le : p ≤ q) (a) (o) :
    ∃ g : h.row q a o ⟶ h.row p a o,
      Epi g ∧ ∀ s x, ap (g.app s) (h.view q a o s x) = h.view p a o s x := by
  refine Screen.Acts.quot (h.view_acts q a o) (h.view_acts p a o) ?_
  change ∀ s x, h.view q a o s x = 0 → h.view p a o s x = 0
  simp only [view_zero]
  exact fun s _ hx hs => (h.moves le s hs).veil_le a o (hx hs)

/-- Drop for cell or overlap row. -/
def rowDrop (le : p ≤ q) (a) (o) := (h.has_rowDrop le a o).choose

instance (le : p ≤ q) (a) (o) : Epi (h.rowDrop le a o) :=
  (h.has_rowDrop le a o).choose_spec.1

lemma view_drop (le : p ≤ q) (a) (o) (s) (x) :
    ap ((h.rowDrop le a o).app s) (h.view q a o s x) = h.view p a o s x :=
  (h.has_rowDrop le a o).choose_spec.2 ..

lemma row_ext {a o D} {f g : h.row p a o ⟶ D}
    (he : ∀ s x, ap (f.app s) (h.view p a o s x) = ap (g.app s) (h.view p a o s x)) :
    f = g :=
  (h.pane p a o).ext he

lemma rowDrop_self (a o) : h.rowDrop (le_refl p) a o = 𝟙 _ :=
  h.row_ext (by simp [view_drop])

lemma rowDrop_trans (l : p ≤ q) (l' : q ≤ t) (a o) :
    h.rowDrop (l.trans l') a o = h.rowDrop l' a o ≫ h.rowDrop l a o :=
  h.row_ext (by simp [view_drop])

lemma rowDrop_trim (le : p ≤ q) (a) :
    h.rowDrop le a false ≫ h.trim p a = h.trim q a ≫ h.rowDrop le a true :=
  h.row_ext (by simp [view_drop,view_trim])

/-- Drop for relative row. -/
def Ldrop (le : p ≤ q) (a) : h.L q a ⟶ h.L p a :=
  (h.row_ses p a).lift (h.inc q a ≫ h.rowDrop le a false) (by
    rw [Category.assoc, rowDrop_trim, (h.row_ses q a).zero_assoc,zero_comp])

lemma Ldrop_inc (le : p ≤ q) (a) :
    h.Ldrop le a ≫ h.inc p a = h.inc q a ≫ h.rowDrop le a false :=
  (h.row_ses p a).lift_f ..

end Drop

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Furnace.Ready
