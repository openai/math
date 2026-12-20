module
public import OAI.NumberTheory.BSD.RADCOM.C13.Vertical.Defs
public import OAI.NumberTheory.BSD.RADCOM.C07.PrSlot.Task
public import OAI.NumberTheory.BSD.RADCOM.C07.E.Kernel
import OAI.NumberTheory.BSD.RADCOM.Pencil.Tens
import OAI.NumberTheory.BSD.RADCOM.Pencil.Diag.Basic
import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Generic
import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Map

/-!
# Input bundle for the vertical renewal construction

We package the inputs, record basic properties, and analyze the two
sides for the generic comparison: old vertical and neutral pencils.
Here we also analyze the right-side and construct the left-side action of the joint pencil we're
constructing.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C13.Vertical

open Sheet

/-- Packaged data and hypotheses for vertical renewal. -/
structure Input (T : Tower) (W D : Coh) [W.Coords] [D.Coords]
    (P : GoodSet) [W.RRegular P] [D.RRegular P] (G : QGroup) where
  i : W.Strong D
  [coord : i.Coords]
  old : PhaseRF W P G → Prop
  new : PhaseRF D P G → Prop
  v : PhaseV T W P G
  o : Renew.Output W D P G T
  y : Finset ℕ
  x : ℕ
  disj : Disjoint y {x}
  actions : v.Actions y
  masks : v.Masks y
  ok ⦃A : HMat ℕ⦄ : A.DP y → old (v.phase A)
  isRF ⦃F⦄ : new F → F.fam.IsRF P
  valid : o.Valid i.toMap old new x

namespace Input

attribute [instance] coord

variable {T : Tower} {W D : Coh} [W.Coords] [D.Coords]
  {P : GoodSet} [W.RRegular P] [D.RRegular P] {G : QGroup}
variable (I : Input T W D P G)
variable {A A' u u' : HMat ℕ} {s r : T.A}

abbrev left := Pen.dpDom I.y
abbrev right := Pen.all {I.x}
abbrev phase := I.v.phase
abbrev newF (A u : HMat ℕ) : D.C.RF := (I.o.renew u (I.phase A)).fam
/-- Shift. -/
def t (u : HMat ℕ) : ℝ := u.diagonal I.x
abbrev J := I.o.J

/-- Old vertical generic. -/
abbrev V₀ (B : Box) (w : ℝ) : Pen T D.G := (I.v.vertical B w).gen.push I.i.g

lemma pd_V₀ (B : Box) (w : ℝ) : (I.V₀ B w).PD I.y where
  toEx := (((I.actions.pd.ex.pushT _).pushT _).pushT _)
  toLinear := (((I.actions.pd.linear.pushT _).pushT _).pushT _)
  supp := I.actions.pd.supp
  dom := I.actions.pd.dom

lemma V₀_obj (ha : A ∈ I.left) (B w) :
    (I.V₀ B w).obj A = I.i.g.ob (W.η.ob ((I.phase A).fam.S B w)) := by
  change I.i.g.ob (W.η.ob ((W.rf (I.v.V.obj A)).S B w)) = _
  rw [I.actions.obj ha]; rfl

/-- Original marker map at all vertices. -/
def oldMap (A A' : HMat ℕ) (s : T.A) : SlotV → W.C.Arr :=
  (W.rack P).raw (I.v.V.map A A' s)

lemma oldHom (ha : A ∈ I.left) (ha' : A' ∈ I.left) (hs : s ∈ T.H (A'-A)) :
    (I.phase A).IsHom (I.phase A') (I.oldMap A A' s) where
  fam := by
    have h := (W.rack P).isHom_raw (I.v.V.map A A' s)
    rw [Pen.src_map, Pen.tgt_map, I.actions.obj ha, I.actions.obj ha'] at h
    exact h
  proj B w _ hm := I.masks.proj_map ha ha' hs B w hm

lemma V₀_map (A A' : HMat ℕ) (s : T.A) (B w) :
    (I.V₀ B w).map A A' s =
      I.i.g.arr (W.η.arr (I.oldMap A A' s (.slot B w))) :=
  rfl

lemma J_ex : I.J.gen.Ex :=
  I.valid.neutral.toEx.pushT _

lemma J_linear : I.J.gen.Linear :=
  I.valid.neutral.toLinear.pushT _

lemma new_isRF (ha : A ∈ I.left) (hu : u ∈ I.right) :
    (I.newF A u).IsRF P :=
  I.isRF ((I.valid.event hu).ready (I.ok ha))

lemma protect (ha : A ∈ I.left) (hu : u ∈ I.right) :
    Renew.Protect I.i.toMap (I.J.obj u) (I.t u) (I.phase A) (I.o.renew u (I.phase A)) :=
  (I.valid.event hu).protect (I.ok ha)

lemma new_generic (ha : A ∈ I.left) (hu : u ∈ I.right) (B w) :
    D.η.ob ((I.newF A u).S B (w + I.t u)) =
      (I.V₀ B w).obj A * I.J.gen.obj u := by
  rw [I.V₀_obj ha]
  exact (I.protect ha hu).obj B w

/-- Right slices: box pencils in the renewed variable. -/
abbrev Y (B : Box) (w : ℝ) (A : HMat ℕ) : Pen T D.C :=
  I.o.pen (I.phase A) B B.profile w

section
variable [PhaseRF.KernelTheory]

lemma Y_layer (ha : A ∈ I.left) (B w) :
    Renew.OnLayer I.i.toMap I.x I.J (I.phase A)
      (fun u => I.o.renew u (I.phase A)) B B.profile w (I.Y B w A) :=
  I.valid.pen (I.ok ha) ((I.masks.phase ha).k.test_box B) le_rfl w

lemma Y_unary (ha : A ∈ I.left) (B w) : Renew.Unary I.x (I.Y B w A) :=
  (I.Y_layer ha B w).unary

lemma Y_obj (ha : A ∈ I.left) (hu : u ∈ I.right) (B w) :
    (I.Y B w A).obj u = (I.newF A u).S B (w + I.t u) :=
  ((I.Y_layer ha B w).layer hu).box rfl

lemma Y_map [PhaseRF.PrSlotTheory] (ha : A ∈ I.left) (hu : u ∈ I.right)
    (hu' : u' ∈ I.right) (hr : r ∈ T.H (u'-u)) (B w) :
    D.η.arr ((I.Y B w A).map u u' r) =
      ((I.V₀ B w).obj A).id * I.J.gen.map u u' r := by
  rw [(I.Y_layer ha B w).map hu hu' hr, (I.masks.phase ha).ps.PS_box, I.V₀_obj ha]
  rfl

end

/-! ## Lifting the marker actions -/

def Lift (u A A' : HMat ℕ) (s : T.A) (g : SlotV → D.C.Arr) : Prop :=
  (I.newF A u).IsHom (I.newF A' u) g ∧
    ∀ B w, D.η.arr (g (.slot B (w + I.t u))) =
      (I.V₀ B w).map A A' s * (I.J.gen.obj u).id

/-- Integral lift given by renewal. -/
def lift (u A A' : HMat ℕ) (s : T.A) : SlotV → D.C.Arr :=
  let : Nonempty D.C.Arr := ⟨(0 : D.C.Ob).id⟩
  Classical.epsilon (I.Lift u A A' s)

lemma lift_spec (ha : A ∈ I.left) (ha' : A' ∈ I.left)
    (hu : u ∈ I.right) (hs : s ∈ T.H (A'-A)) :
    I.Lift u A A' s (I.lift u A A' s) := by
  obtain ⟨g,hg,he⟩ := (I.valid.event hu).lift (I.ok ha) (I.ok ha') (I.oldHom ha ha' hs)
  exact Classical.epsilon_spec (show ∃ m, I.Lift u A A' s m from ⟨g, hg.fam, he⟩)

/-- Renewed vertical pencil in markers. On the positive diagonal grid,
valued in the RF category. -/
def M (u : HMat ℕ) : Pen T (D.R P) where
  supp := I.y
  dom := I.left
  obj A := (D.rack P).liftOb (I.newF A u)
  map A A' s := (D.rack P).liftArr
    ((D.rack P).liftOb (I.newF A u))
    ((D.rack P).liftOb (I.newF A' u))
    (I.lift u A A' s)
  map_on _ _ _ := (D.rack P).on_liftArr ..

lemma M_table (ha : A ∈ I.left) (hu : u ∈ I.right) :
    (D.rack P).table ((I.M u).obj A) = I.newF A u :=
  (D.rack P).table_liftOb (I.new_isRF ha hu)

/-- Left slices. -/
abbrev X (B : Box) (w : ℝ) (u : HMat ℕ) : Pen T D.C :=
  (I.M u).push (D.vertex P (.slot B (w + I.t u)))

lemma X_obj (ha : A ∈ I.left) (hu : u ∈ I.right) (B w) :
    (I.X B w u).obj A = (I.newF A u).S B (w + I.t u) := by
  rw [← I.M_table ha hu]; rfl

lemma X_map (ha : A ∈ I.left) (ha' : A' ∈ I.left)
    (hu : u ∈ I.right) (hs : s ∈ T.H (A'-A)) (B w) :
    D.η.arr ((I.X B w u).map A A' s) =
      (I.V₀ B w).map A A' s * (I.J.gen.obj u).id := by
  obtain ⟨h,e⟩ := I.lift_spec ha ha' hu hs
  rw [← I.M_table ha hu, ← I.M_table ha' hu] at h
  rw [← e B w, ← (D.rack P).arr_liftArr h]
  rfl

variable [T.Laws]

/-- Reflect linearity and strict exactness from one positive-mass generic slot.
First identify on-grid with the (pushed and tensored) original marker pencil,
which proves both linearity and exactness after this slot realization. -/
lemma M_good (hu : u ∈ I.right) :
    (I.M u).Linear ∧ (I.M u).RawEx := by
  let B : Box := ⟨default,1,zero_le_one⟩
  let w : ℝ := 0
  let k : SlotV := .slot B (w + I.t u)
  have : (D.gv P k).Reflects := D.reflects_gv P (B.mass_pos.mpr zero_lt_one)
  let F := (I.M u).push (D.gv P k)
  let H := (I.V₀ B w).tensR (I.J.gen.obj u)
  have e : F.EqOn H F.dom :=
    { obj := by
        intro A ha
        change D.η.ob ((I.X B w u).obj A) = _
        rw [I.X_obj ha hu]
        exact I.new_generic ha hu B w
      map := fun ha ha' hs => I.X_map ha ha' hu hs B w }
  have hp := I.pd_V₀ B w
  have hd : F.dom ⊆ H.dom := fun _ ha => hp.mem (Pen.mem_dpDom.mp ha).toPD
  constructor
  · exact (Pen.push_linear (D.gv P k) (Pen.all_dom ..)).mp
      (e.linear (hp.linear.tensR _) hd)
  · exact (Pen.push_rawEx (D.gv P k) (Pen.all_dom ..)).mp
      (e.rawEx ((hp.ex.tensR (Ob.flat _)).rawEx)
        (le_of_eq hp.supp.symm) hd (Pen.dp_grid I.y))

lemma X_linear (hu : u ∈ I.right) (B w) : (I.X B w u).Linear :=
  (I.M_good hu).1.pushT _

lemma X_rawEx (hu : u ∈ I.right) (B w) : (I.X B w u).RawEx :=
  (I.M_good hu).2.pushT _

end Input

end OAI.NumberTheory.BSD.RADCOM.C13.Vertical
