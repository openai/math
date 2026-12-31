module

public import OAI.NumberTheory.Langlands.DG.Shape.Hom.TensorMap
public import OAI.NumberTheory.Langlands.DG.QuiverHom

/-!
# The tensor unit shape

One vertex, no arrows. Maps to `K` correspond to vertices. We construct
the left unitor as inverse to the canonical slice.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.Shape

abbrev oneGraph : Graph := ⟨Unit, fun _ _ => Empty⟩

/-- Tensor unit. -/
abbrev one : Shape := oneGraph.shape

namespace one

abbrev v : one.Obj := ()

variable {K L : Shape}

@[instance_reducible]
def atVertex (i : K.Obj) : one.Hom K :=
  ⟨oneGraph.raw (fun _ => i) (fun e => e.elim) (fun e => e.elim), fun _ h => h.elim⟩

theorem hom_ext {x y : one.Hom K} (h : x.obj v = y.obj v) : x = y :=
  Hom.raw_injective (oneGraph.raw_ext (funext fun _ => h) (fun e => e.elim))

theorem comp_atVertex (r : K.Hom L) (i : K.Obj) :
    r.comp (atVertex i) = atVertex (r.obj i) :=
  hom_ext rfl

theorem cell_eq {i j} (c : oneGraph.Cell i j) : c = (@Graph.Cell.pt oneGraph v) := by
  cases c with
  | pt => rfl
  | edge e => cases e

theorem expand (x : one.edge v v) : one.eps x • one.point v = x :=
  oneGraph.agree (one.eps.smulRight (one.point v)) .id (by
    intro c
    rw [cell_eq c]
    change one.eps (one.point v) • one.point v = one.point v
    rw [one.eps_point, one_smul]) x

@[instance_reducible]
def inc (K : Shape) : K.Hom (one.tensor K) :=
  K.inr v

def project {i j : K.Obj} :
    (one.tensor K).edge (v,i) (v,j) →ₗ[ℚ] K.edge i j :=
  Gr.combine (one.eps.smulRight (LinearMap.id (M := K.edge i j)))

variable {i j : K.Obj}

theorem project_pair (x : one.edge v v) (y : K.edge i j) :
    project (Box.pair one K x y) = one.eps x • y :=
  Gr.combine_pair (one.eps.smulRight (LinearMap.id (M := K.edge i j))) x y

theorem project_inc (y : K.edge i j) :
    project ((inc K).map y) = y :=
  (project_pair _ _).trans (by rw [one.eps_point, one_smul])

theorem inc_project (x : (one.tensor K).edge (v,i) (v,j)) :
    (inc K).map (project x) = x := by
  induction x using Gr.tensor_induction with
  | add _ _ p q => rw [map_add, map_add, p, q]
  | pair _ a _ _ y _ =>
    erw [project_pair a y, map_smul]
    change one.eps a • Box.pair one K (one.point v) y = Box.pair one K a y
    rw [← LinearMap.smul_apply, ← map_smul, expand]


private theorem from_deg {A B : Ch} (f : Chain A B) (hf : Function.Injective f)
    {x : A} {n} (h : Deg n (f x)) : Deg n x := by
  have hf' : OfDeg 0 f.val := by intro _ _ hx; rw [zero_add]; exact f.deg hx
  apply hf
  rw [map_smul, ← h, ofDeg_iff.mp hf', Int.cast_zero, zero_smul, zero_add]

theorem inc_injective : Function.Injective ((inc K).map (i := i) (j := j)) :=
  Function.LeftInverse.injective project_inc

@[instance_reducible]
def projData (K : Shape) :
    PreShape.HomData (one.tensor K).toPreShape K.toPreShape where
  obj i := i.2
  map := {
    val := project
    deg := by
      intro n x hx
      apply from_deg _ inc_injective
      exact (inc_project x).symm ▸ hx
    d := by
      intro x
      apply inc_injective
      erw [← Chain.d, inc_project x, inc_project ((one.tensor K).edge _ _ |>.d x)]
      rfl
  }

theorem data_inc (x : K.edge i j) : (projData K).map ((inc K).map x) = x :=
  project_inc x

theorem duo_inc (x : K.duo i j) :
    (projData K).duoMap ((inc K).duoMap x) = x := by
  induction x using Gr.duo_induction with
  | zero => rw [map_zero, map_zero]
  | add _ _ h k => rw [map_add, map_add, h, k]
  | join =>
    erw [PreShape.HomData.duoMap_join, PreShape.HomData.duoMap_join,
      data_inc, data_inc]
    rfl

theorem lift (x : (one.tensor K).edge (v,i) (v,j)) :
    ∃ y : K.edge i j, x = (inc K).map y :=
  ⟨_, (inc_project x).symm⟩

@[instance_reducible]
def projRaw (K : Shape) : (one.tensor K).RawHom K where
  toHomData := projData K
  map_point := by
    rintro ⟨⟨⟩,i⟩
    exact data_inc (K.point i)
  map_eps := by
    rintro ⟨⟨⟩,i⟩ ⟨⟨⟩,j⟩ x
    obtain ⟨y,rfl⟩ := lift x
    erw [data_inc]
    exact ((inc K).map_eps y).symm
  map_delta := by
    rintro ⟨⟨⟩,i⟩ ⟨⟨⟩,j⟩ x
    obtain ⟨y,rfl⟩ := lift x
    erw [data_inc, (inc K).map_delta, duo_inc]

end one

/-- Left unitor. -/
@[instance_reducible]
def lunit (K : Shape) : (one.tensor K).Hom K :=
  .ofMarked (one.projRaw K) (by
    intro i j x h
    cases h with
    | left _ h => cases h
    | @right _ _ y _ h =>
      change K.marked ((one.projData K).map ((one.inc K).map y))
      erw [one.data_inc y]
      exact h)

variable {K L : Shape}

theorem lunit_pair {i i' : one.Obj} {j j' : K.Obj} (x : one.edge i i') (y : K.edge j j') :
    (lunit K).map (Box.pair one K x y) = one.eps x • y :=
  one.project_pair _ _

theorem lunit_inc (K : Shape) :
    (lunit K).comp (one.inc K) = .id K :=
  Hom.ext (fun _ => rfl) fun x => heq_of_eq (one.project_inc x)

theorem inc_lunit (K : Shape) :
    (one.inc K).comp (lunit K) = .id _ :=
  Hom.ext (fun _ => rfl) fun x => heq_of_eq (one.inc_project x)

theorem inc_cancel {x y : (one.tensor K).Hom L}
    (h : x.comp (one.inc K) = y.comp (one.inc K)) : x = y := by
  have e : x.comp ((one.inc K).comp (lunit K)) = y.comp ((one.inc K).comp (lunit K)) :=
    congrArg (fun z => Hom.comp z (lunit K)) h
  rw [inc_lunit] at e
  exact e

theorem lunit_nat (r : K.Hom L) :
    (lunit L).comp ((Hom.id one).tensor r) = r.comp (lunit K) := by
  apply inc_cancel
  change (lunit L).comp (((Hom.id one).tensor r).comp (K.inr one.v)) =
    r.comp ((lunit K).comp (one.inc K))
  rw [Hom.tensor_inr]
  change ((lunit L).comp (one.inc L)).comp r = _
  rw [lunit_inc, lunit_inc]
  rfl

end OAI.NumberTheory.Langlands.DG.Shape
