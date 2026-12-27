module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route.Global

/-!
# Tide

Adjacent-depth compatibility in global views, including the oriented negative data.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route

open CategoryTheory BSD.Bound BSD.P3.Vol

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C] [CostCat C] [CostLinear ℝ C]
variable {W : C}


open Motion Log

lemma berth (i : Place) :
    Reindex (sea W).ctrl (fun D => (i,D)) (point W).ctrl :=
  ((sea W).rePull (fun D => (i,D))).trans
    (PMBase.weaken _ _ ((Poly.const (point W).u |Place.cost i|).add (Poly.refl _))
      (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl))

lemma tide :
    Reindex (sea W).ctrl (Prod.map id Nat.succ) (sea W).ctrl :=
  (⊤ : Region W).stage.adj.re

variable {s : Region W}

lemma view_up {X Y : (s.pm false).Cat} (f : X ⟶ Y) :
    view (s.up.map f) = (view f).pull tide := by
  unfold view
  erw [← QMat.pull_ambient (b := s.pm false) (b' := s.pm false) s.stage.adj.re f,
    QMat.pull_pull]

section
variable {I : Type*} {b : PMBase W I} {X Y Z U : QShape b}

lemma QMat.Comm.select (f : ∀ i, Y.sh i → X.sh i) (g : QMat Z U) :
    (QMat.select f).Comm g := by
  refine ⟨_,_,.select f,g.represents_mat,fun i x y z u => ?_⟩
  rw [MF.select_apply]
  split
  · exact Commute.one_left _
  · exact Commute.zero_left _

lemma QMat.Comm.rev {f : QMat Y Z} {g : QMat X Y} (h : f.Comm g) :
    f.rev g = f*g := by
  obtain ⟨a,c,ha,hc,e⟩ := h
  refine (ha.rev hc).eq (ha.mul hc) (MF.ext ?_)
  intro i; funext x y
  simp [MF.mul_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl (fun _ _ => (e ..).symm.eq)

end

variable (X : PCat s.stage)

abbrev high : Deck W := (slot X).pull tide

abbrev raise (i) : (slot X).sh i → (high X).sh i :=
  (X.l i.1).cutMap (Nat.le_succ _)

def ebb : QMat (high X) (slot X) := .select (raise X)
def flow : QMat (slot X) (high X) := .push (raise X)

lemma flow_t : (flow X).t = ebb X := QMat.push_t _

lemma ebb_comm {Y Z : Deck W} (f : QMat Y Z) : (ebb X).Comm f :=
  .select _ _

lemma ebb_support : (ebb X).Supported s.S :=
  .select _

lemma flow_support : (flow X).Supported s.S :=
  .push _

lemma ebb_berth (i) : (ebb X).pull (berth i) = drop W (X.l i) :=
  QMat.pull_select ..

lemma ebb_rep : (ebb X).Represents (MF.select _ (raise X)) := .select _
lemma flow_rep : (flow X).Represents (MF.insert _ (raise X)) := .push _

lemma raise_inj (i) : Function.Injective (raise X i) :=
  ((X.l i.1).cutMap _).injective

lemma raise_far (i) (x : (slot X).sh i) (y : (high X).sh i)
    (h : y ∉ Set.range (raise X i)) :
    (X.l i.1).d x.val ≠ (X.l i.1).d y.val :=
  fun e => h ⟨⟨y.val,e ▸ x.prop⟩,rfl⟩

lemma rep_π :
    (view (s.π X)).Represents (fun i x y => X.e.const i.1 x.val y.val) := by
  have h : s.π X = _ :=
    (s.stage.Pos.cut_id (s.stage.toD.obj X) s.stage.nextDepth s.stage.depth).symm
  rw [h]
  exact view_rep (s := s) (s.stage.Pos.cutRep _ _ _ _)

lemma rep_ι :
    (view (s.ι X)).Represents (fun i x y => X.e.const i.1 x.val y.val) := by
  have h : s.ι X = _ :=
    (s.stage.Pos.cut_id (s.stage.toD.obj X) s.stage.depth s.stage.nextDepth).symm
  rw [h]
  exact view_rep (s := s) (s.stage.Pos.cutRep _ _ _ _)

lemma rep_neap :
    (view (𝟙 (s.soft X))).Represents (fun i x y => X.e.const i.1 x.val y.val) :=
  view_identity _

lemma rep_high :
    (view (𝟙 (s.up.obj (s.soft X)))).Represents (fun i x y => X.e.const i.1 x.val y.val) :=
  view_identity _

lemma post_π : ebb X * view (𝟙 (s.up.obj (s.soft X))) = view (s.π X) := by
  refine ((ebb_rep X).mul (rep_high X)).eq (rep_π X) ?_
  funext i x y
  exact MF.select_mul_apply ..

lemma pre_ι : view (𝟙 (s.up.obj (s.soft X))) * flow X = view (s.ι X) := by
  refine ((rep_high X).mul (flow_rep X)).eq (rep_ι X) ?_
  funext i x y
  exact MF.mul_insert_apply ..

lemma pre_π : view (𝟙 (s.soft X)) * ebb X = view (s.π X) := by
  refine ((rep_neap X).mul (ebb_rep X)).eq (rep_π X) ?_
  funext i x y
  classical
  erw [MF.mul_apply, Matrix.mul_apply]
  by_cases h : y ∈ Set.range (raise X i)
  · obtain ⟨z,rfl⟩ := h
    simp [MF.select_apply, mul_ite, (raise_inj X i).eq_iff]
  · have e : ∀ z, raise X i z ≠ y := fun z e => h ⟨z,e⟩
    simp only [MF.select_apply, e,
      PMatrix.const_apply, X.depth _ _ _ (raise_far X i x y h), map_zero, _root_.ite_false, mul_zero, Finset.sum_const_zero]

lemma post_ι : flow X * view (𝟙 (s.soft X)) = view (s.ι X) := by
  refine ((flow_rep X).mul (rep_neap X)).eq (rep_ι X) ?_
  funext i x y
  classical
  erw [MF.mul_apply, Matrix.mul_apply]
  by_cases h : x ∈ Set.range (raise X i)
  · obtain ⟨z,rfl⟩ := h
    simp [MF.insert_apply, ite_mul, (raise_inj X i).eq_iff]
  · have e : ∀ z, raise X i z ≠ x := fun z e => h ⟨z,e⟩
    simp only [MF.insert_apply, e, PMatrix.const_apply, X.depth _ _ _ (raise_far X i y x h).symm,
      map_zero, _root_.ite_false, zero_mul, Finset.sum_const_zero]

variable {t : Region W} (Y : PCat t.stage)

/-- Global adjacent compatibility on ambient slots. -/
def Moored (f : QMat (slot X) (slot Y)) : Prop :=
  ebb Y * f.pull tide = f * ebb X

variable {X Y}

lemma Moored.compatible {f : QMat (slot X) (slot Y)} (h : Moored X Y f) (i : Place) :
    Compatible (X := X.l i) (Y := Y.l i) (f.pull (berth i)) := by
  have e := congrArg (QMat.pull (berth i)) h
  rw [QMat.pull_mul,QMat.pull_mul,ebb_berth,ebb_berth,QMat.pull_pull] at e
  unfold Compatible
  erw [QMat.pull_pull]
  exact e

lemma moored_transpose {Y : PCat s.stage} (f : s.soft Y ⟶ s.soft X)
    (h : s.ι Y ≫ s.up.map f = f ≫ s.ι X) :
    Moored X Y (view f).t := by
  have e := congrArg view h
  rw [view_comp, view_comp, ← pre_ι Y, ← post_ι X] at e
  erw [← QMat.mul_assoc, view_id_right, QMat.mul_assoc, view_id_left, view_up] at e
  let a := (view f).t
  have t : (ebb Y).rev (a.pull tide) = a.rev (ebb X) := by
    dsimp only [a]
    rw [QMat.pull_t, QMat.rev, QMat.rev, QMat.t_t, QMat.t_t, ← flow_t, ← flow_t,
      QMat.t_t, QMat.t_t]
    exact congrArg QMat.t e
  rw [(ebb_comm Y _).rev,(ebb_comm X _).symm.rev] at t
  exact t

variable {u : Region W} (j : s.Joint t u) {V : u.Vacuum Place.cost}

lemma view_upCo (f : V.softD ⟶ j.k.obj (s.soft X) (t.soft Y)) :
    view (j.upCo f) = (view f).pull tide :=
  view_up f

lemma view_upEv (f : j.k.obj (s.soft X) (t.soft Y) ⟶ V.softD) :
    view (j.upEv f) = (view f).pull tide :=
  view_up f

lemma moored_column (f : V.softD ⟶ j.k.obj (s.soft X) (t.soft Y))
    {a : QMat (slot Y) (slot X)} (ha : view f = a.column)
    (h : j.upCo f ≫ j.k.map (s.π X) (𝟙 _) = f ≫ j.k.map (𝟙 _) (t.ι Y)) :
    Moored Y X a := by
  have e := congrArg view h
  rw [view_post_first' j (j.upCo f) (s.π X) (post_π X),
    view_post_second' j f (t.ι Y) (flow_support Y) (post_ι Y),
    view_upCo j f,ha] at e
  erw [QMat.pull_column, QMat.first_column, QMat.second_column,flow_t,
    (ebb_comm Y _).symm.rev] at e
  exact QMat.column_injective e

lemma moored_row (f : j.k.obj (s.soft X) (t.soft Y) ⟶ V.softD)
    {a : QMat (slot Y) (slot X)} (ha : view f = a.row)
    (h : j.k.map (s.ι X) (𝟙 _) ≫ j.upEv f = j.k.map (𝟙 _) (t.π Y) ≫ f) :
    Moored Y X a := by
  have e := congrArg view h
  rw [view_pre_first' j (j.upEv f) (s.ι X) (flow_support X) (pre_ι X),
    view_pre_second' j f (t.π Y) (pre_π Y), view_upEv j f, ha] at e
  erw [QMat.pull_row, QMat.row_first, QMat.row_second, flow_t,
    (ebb_comm X _).rev] at e
  exact QMat.row_injective e

namespace Tie

variable {b l c bl lc : Region W}
  {h : b.Joint l bl} {j : l.Joint c lc}
  {V : bl.Vacuum Place.cost} {U : lc.Vacuum Place.cost}
  {B : CX b} {F : CX c} {g : Going B} {d : Going F}
  (T : Tie h j V U g d)

lemma moored_D (n) : Moored _ _ (T.liftD n) :=
  moored_transpose (T.back n) (T.adj_back n)

lemma moored_η (n) : Moored _ _ (T.liftη n) :=
  moored_column h (T.η n) (T.view_η n) (T.adj_η n)

lemma moored_E (n) : Moored _ _ (T.liftE n) :=
  moored_row j (T.e n) (T.view_e n) (T.adj_e n)

end Tie
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route
