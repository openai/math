module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Stack.GermRows
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Node.Gauge

/-!
# Strict mesh on stack-labelled rows

At level i use the atom at label s(i) for a stack atom at s.
Rectify dm via Gauge. The biproduct comparison uses a representative
gate of the stack link on the right summand.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Node

open Meters.Stack LabelCat Filter
open scoped Ac SG

section

variable {C : Ac.{0}} [Tensor C] {G : SG.{0,0}} (K : LabelCat C G) [K.Law]
variable (A B : C) (s t : G)

/-- Biproduct reidentification along a label gate. -/
def diag (g : GA t s) : Mor (bip (K.atom A s) (K.atom B t)) (K.atom (bip A B) s) :=
  bip.desc
    (K.single (K.pure_atom A s) (K.pure_atom (bip A B) s) (.id s) bip.inl)
    (K.single (K.pure_atom B t) (K.pure_atom (bip A B) s) g bip.inr)

lemma diag_iso (g : GA t s) : (diag K A B s t g).IsIso := by
  let a := K.pure_atom A s
  let b := K.pure_atom B s
  let z := K.pure_atom (bip A B) s
  let f := K.singleIso (K.pure_atom B t) b g (.refl _)
  let e := K.singleIso (a.sum b rfl) z (.id s) (.refl _)
  suffices diag K A B s t g = bip.map (aid _) f.hom ≫ₐ e.hom by
    rw [this]
    exact (bip.iso (.refl _) f).hom_isIso.seq e.hom_isIso
  apply bip.ext_out
  · rw [diag, bip.inl_desc, bip.inl_map_seq, Mor.aid_seq]
    erw [inl_eq a b rfl, single_seq _ _ _]
    apply single_congr <;> symm
    · exact GA.id_seq _
    · exact Mor.seq_aid _
  · rw [diag, bip.inr_desc, bip.inr_map_seq]
    erw [inr_eq a b rfl, single_seq, single_seq]
    apply single_congr <;> symm
    · erw [GA.link_refl, GA.id_seq, GA.seq_id]
    · erw [Mor.seq_aid, Mor.aid_seq]

end

variable {I : Type} {U : UFrame I} {C : Ac.{0}} [Tensor C] {G : I → SG.{0,0}}
variable (K : ∀ i, LabelCat C (G i)) [∀ i, (K i).Law]
variable (L : LabelCat C (sg U G)) [L.Law]

@[instance_reducible] def stackAtoms : Assignment L (fun i => (K i).cat) :=
  fun i A s => (K i).atom A (s i)

open Classical in
@[instance_reducible] def stackGauge : Gauge L (fun i => (K i).cat) where
  k := stackAtoms K L
  unit i := (K i).singleIso (K i).pure_unit ((K i).pure_atom ..) (.id _) (.refl _)
  mul _ _ i := (K i).singleIso (((K i).pure_atom ..).mul ((K i).pure_atom ..))
    ((K i).pure_atom ..) (.id _) (.refl _)
  sum X Y i :=
    if h : SG.cl (L.lab Y) = SG.cl (L.lab X) then
      (Ticket.run (GA.link h) i).elim 0 (diag (K i) _ _ _ _)
    else 0

omit [L.Law] in
lemma stack_diag (X Y : L.cat) (h : SG.cl (L.lab Y) = SG.cl (L.lab X)) {i g}
    (hg : Shows i (GA.link h) g) :
    (stackGauge K L).sum X Y i = diag (K i) (L.base X) (L.base Y) _ _ g := by
  unfold stackGauge
  dsimp only
  rw [dite_eq_left h, hg]
  rfl

omit [L.Law] in
lemma stack_beta (X : L.cat) (hx : L.Pure X) :
    ∀ᶠ i in U.f, ((stackGauge K L).beta X i).IsIso := by
  refine (stackGauge K L).beta_iso ?_ X hx
  intro A B h
  have t : SG.cl (L.lab A) = SG.cl (L.lab B) := h.2.2
  filter_upwards [show_some (GA.link t.symm)] with i hi
  obtain ⟨g, hg⟩ := hi
  rw [stack_diag K L A B _ hg]
  exact diag_iso ..

omit [L.Law] [∀ i, (K i).Law] in
lemma eval_label (X : L.cat) (i : I) :
    (K i).lab ((stackAtoms K L).eval X i) = L.lab X i := by
  cases X with
  | mk _ _ a =>
    induction a with
    | zero | one | atom => rfl
    | sum _ _ h => exact h
    | mul _ _ h k => exact congrArg₂ (· ⋄₉ ·) h k

omit [L.Law] [∀ i, (K i).Law] in
lemma eval_base (X : L.cat) (i : I) :
    (K i).base ((stackAtoms K L).eval X i) = L.base X := by
  cases X with
  | mk _ _ a =>
    induction a with
    | zero | one | atom => rfl
    | sum _ _ h k => exact congrArg₂ bip h k
    | mul _ _ h k => exact congrArg₂ tObj h k

omit [L.Law] [∀ i, (K i).Law] in
lemma eval_pure (X : L.cat) (hx : L.Pure X) :
    ∀ᶠ i in U.f, (K i).Pure ((stackAtoms K L).eval X i) := by
  cases X with
  | mk _ _ a =>
    induction a with
    | zero => exact hx.elim
    | one | atom => exact .of_forall fun _ => trivial
    | sum a b h k =>
      filter_upwards [h hx.1, k hx.2.1, cl_iff.mp hx.2.2] with i hi ki e
      refine hi.sum ki ?_
      exact (congrArg SG.cl (eval_label K L ⟨_,_,a⟩ i)).trans
        (e.trans (congrArg SG.cl (eval_label K L ⟨_,_,b⟩ i)).symm)
    | mul _ _ h k => exact ((h hx.1).and (k hx.2)).mono fun _ p => p.1.mul p.2

variable [Rows C]

@[instance_reducible] def stackMesh : Mesh L (fun i => (K i).cat) where
  atom := stackAtoms K L
  grade A i := (down K A i).grade
  map A B i := ((stackGauge K L).pull A.obj B.obj i).comp (dm K A B i)

lemma stack_active (A : Row L.cat) :
    ∀ᶠ i in U.f,
      Rows.Active ((stackMesh K L).grade A i) ((stackAtoms K L).eval A.obj i) ∧
      Rows.dim ((stackMesh K L).grade A i) ((stackAtoms K L).eval A.obj i) = A.dim := by
  filter_upwards [eval_pure K L _ A.pure] with i h
  refine ⟨⟨h, ?_, ?_⟩, ?_⟩
  · rw [eval_base]; exact A.lBase.active
  · rw [eval_label]; rfl
  · change Rows.dim _ ((K i).base _) = _
    rw [eval_base]
    rfl

lemma dm_inl {A B : Row L.cat} (h : A.Same B) :
    ∀ᶠ i in U.f,
      dm K A h.sum i bip.inl = bip.inl ≫ₐ (stackGauge K L).sum A.obj B.obj i := by
  filter_upwards [show_some (GA.link h.lLab.symm), showid A.lLab] with i hi he
  obtain ⟨_, hg⟩ := hi
  erw [inl_eq A.pure B.pure h.lLab, dm_single K A h.sum he,
    stack_diag K L _ _ h.lLab.symm hg, diag, bip.inl_desc]
  rfl

lemma dm_inr {A B : Row L.cat} (h : A.Same B) :
    ∀ᶠ i in U.f,
      dm K B h.sum i bip.inr = bip.inr ≫ₐ (stackGauge K L).sum A.obj B.obj i := by
  filter_upwards [show_some (GA.link h.lLab.symm)] with i hi
  obtain ⟨_, hg⟩ := hi
  erw [inr_eq A.pure B.pure h.lLab, dm_single K B h.sum hg,
    stack_diag K L _ _ h.lLab.symm hg, diag, bip.inr_desc]

lemma stack_strict : (stackMesh K L).Strict U.ultra := by
  let g := stackGauge K L
  have b (A : Row L.cat) : ∀ᶠ i in U.f, (g.beta A.obj i).IsIso := stack_beta K L _ A.pure
  refine
    { active_dim := stack_active K L
      same := fun h => Meters.Stack.same K h
      one := .of_forall fun _ => rfl
      mul := fun _ _ => .of_forall fun _ => rfl
      sum := fun _ => .of_forall fun _ => rfl
      id := ?_
      seq := ?_
      tensor := ?_
      inl := ?_
      inr := ?_
      assoc := ?_
      braid := ?_
      lunit := ?_
      runit := ?_ }
  · intro A
    filter_upwards [b A, dm_aid K A] with i h e
    exact (congrArg (g.pull _ _ i) e).trans (g.pull_id _ i h)
  · intro A B E f f'
    filter_upwards [b B, b E, dm_seq K A B E f f'] with i h k e
    exact (congrArg (g.pull _ _ i) e).trans (g.pull_seq _ _ _ i h k _ _)
  · intro A B E H f f'
    filter_upwards [b B, b H, b (B * H), dm_tensor K A B E H f f'] with i h k l e
    exact g.pull_tensor A.obj E.obj B.obj i H.obj h k l e
  · intro A B h
    filter_upwards [b h.sum, dm_inl K L h] with i k e
    exact (congrArg (g.pull _ _ i) e).trans (g.pull_inl _ _ i k)
  · intro A B h
    filter_upwards [b h.sum, dm_inr K L h] with i k e
    exact (congrArg (g.pull _ _ i) e).trans (g.pull_inr _ _ i k)
  · intro A B E
    filter_upwards [b (A * (B * E)), dm_assoc K A B E] with i h e
    exact g.pull_assoc A.obj B.obj E.obj i h e
  · intro A B
    filter_upwards [b (B * A), dm_braid K A B] with i h e
    exact g.pull_braid A.obj B.obj i h e
  · intro A
    filter_upwards [b A, dm_lunit K A] with i h e
    exact g.pull_lunit A.obj i h e
  · intro A
    filter_upwards [b A, dm_runit K A] with i h e
    exact g.pull_runit A.obj i h e

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Node
