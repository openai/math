module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.View
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Cubes
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spoke.SpokeOps

/-!
# Scalar star systems and their cube tests
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw

open _root_.CategoryTheory CategoryTheory Limits
open Common P4 Stars SharedCat

variable {C : Context}
variable {t t' : Spokes → Prop} {p : Panel}

/-- Predicate on which a panel gives a star system. -/
structure Paths (D : Sheet C) (p : Panel) (t : Spokes → Prop) : Prop where
  valid : t ≤ Valid C
  ready : ∀ {a b}, t a → t b → a ≤ b → ∀ M, p.Ready (D.shift D a b M)

namespace Paths

variable {D : Sheet C}

lemma weaken (h : Paths D p t) (k : t' ≤ t) : Paths D p t' :=
  ⟨k.trans h.valid, fun ha hb => h.ready (k _ ha) (k _ hb)⟩

lemma pass (h : Paths D p t) {a b : Subtype t} (e : a ≤ b) :
    Pass D D a.val b.val :=
  ⟨le_rfl,e,h.valid _ a.property,h.valid _ b.property⟩

lemma node (D : Sheet C) (n : Node) :
    Paths D n.panel (n.Ok C.model.axes) :=
  ⟨fun _ => Node.Ok.sound,
    fun ha hb e => Pass.nodeReady ⟨le_rfl,e,ha.sound,hb.sound⟩ _⟩

lemma principal (D : Sheet C) (S) :
    Paths D (.prin S) ((Node.glob S).Ok C.model.axes) :=
  ⟨fun _ => Node.Ok.sound,
    fun ha hb e => Pass.prinReady ⟨le_rfl,e,ha.sound,hb.sound⟩ S⟩

lemma fixed (D : Sheet C) (p : Panel) (r : ℝ) :
    Paths D p (fun a => Valid C a ∧ a.root = r) :=
  ⟨fun _ => And.left, fun ha hb e => Pass.rootReady ⟨le_rfl,e,ha.1,hb.1⟩
      (ha.2.trans hb.2.symm) p⟩

/-- Star system on a panel. -/
def system (h : Paths D p t) (M : FAb) : Subtype t ⥤ Curr C where
  obj a := (D.view p a.val).obj M
  map {a b} f := p.map _ (h.ready a.property b.property (leOfHom f) M)
  map_id a := by
    rw [Panel.congr_map (D.shift_refl (h.valid _ a.property) M), Panel.map_id]
  map_comp f g := by
    rw [Panel.map_map,
      Panel.congr_map ((h.pass (leOfHom f)).shift_shift (h.pass (leOfHom g)) M)]

end Paths

namespace Sheet
variable (D : Sheet C)

/-- Untwisted V system. -/
abbrev systemV (n) (M) := (Paths.node D n).system M

/-- Untwisted principal system. -/
abbrev systemY (S) (M) := (Paths.principal D S).system M

lemma systemV_map {n} {a b : Wheel C n} (f : a ⟶ b) (M) :
    (D.systemV n M).map f =
    (move (a:=a) (b:=b) (le_refl D) (le_refl n) (leOfHom f)).app M :=
  (move_app ..).symm

lemma systemY_map {S} {a b : Wheel C (.glob S)} (f : a ⟶ b) (M) :
    (D.systemY S M).map f =
    (moveY (a:=a) (b:=b) (le_refl D) (leOfHom f)).app M := rfl

/-- Insertion cube for a panel; depth-preserving as all roots agree. -/
def insertions {J} (p : Panel) (e : Insertion (Valid C) J) (M : FAb) :
    Subsets J ⥤ Curr C :=
  let e' : Insertion (fun a => Valid C a ∧ a.root = e.base.root) J :=
    { e with good := fun s h => ⟨e.good s h,rfl⟩ }
  e'.diagram ((Paths.fixed D p _).system M)

end Sheet

variable {A : Type*} [Category* A] [Abelian A]

/-- Mass criterion on an insertion test. -/
def Plump {J} (bw : ℝ → ℝ) (e : Insertion t J) : Prop :=
  ∀ i ∈ J, bw i < Spoke.mass (e.w i)

/-- Strengthening the insertion property: for plump insertions. -/
def PlumpTest (X : Subtype t ⥤ A) (bw : ℝ → ℝ) : Prop :=
  ∀ ⦃J⦄ (e : Insertion t J), Plump bw e → ∀ n : ℤ, n < J.card →
    ((cubeFr J).cochain (e.diagram X)).ExactAt n

lemma PlumpTest.restrict {X : Subtype t ⥤ A} {bw : ℝ → ℝ}
    (h : PlumpTest X bw) (k : t' ≤ t) :
    PlumpTest ((Stars.restrict k).obj X) bw :=
  fun _ e => h (e.relax k)


lemma Plump.of_Large {J bw} {e : Insertion t J} {ℓ} (h : e.Large ℓ bw) :
    Plump bw e := by
  intro i hi
  have v : Spoke.Valid (e.w i) := by
    rw [show e.w i = fun _ => e.w i 1 from funext (fun g => (h i hi).2 g 1)]
    exact .const _
  exact v.mass_large (h i hi).1

lemma PlumpTest.insert {X : Subtype t ⥤ A} {bw : ℝ → ℝ}
    (h : PlumpTest X bw) (ℓ : ℝ) :
    AcyclicInsert X ℓ bw :=
  fun _ e he => h e (.of_Large he)


/-- Adding single supercritical leaf; unused window data irrelevant. -/
structure Planted (bw : ℝ → ℝ) (i : ℝ) (a b : Spokes) : Prop where
  new : i ∉ a.face
  face : b.face = insert i a.face
  root : a.root = b.root
  old : ∀ j, a.Leaf j → a.wind j = b.wind j
  lt : bw i < (b.spoke i).mass

lemma Planted.le {bw i} {a b} (h : Planted bw i a b) : a ≤ b :=
  Aster.le_root (h.face ▸ Finset.subset_insert _ _) h.root
    (fun j hj => le_of_eq (h.old j hj).symm)

variable {D E : Sheet C} {a : Spokes}

/-- Increase in sheets on a panel. -/
abbrev widen (p : Panel) (d : D ≤ E) (ha : Valid C a) :
    D.view p a ⟶ E.view p a :=
  have h : Pass D E a a := ⟨d,le_rfl,ha,ha⟩
  h.change p (h.rootReady rfl p)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
