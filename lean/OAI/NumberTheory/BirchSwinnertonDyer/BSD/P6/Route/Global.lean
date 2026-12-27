module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route.Trade
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route.Input
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route.QMat.Canvas

/-!
# The global auxiliary matrices
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route

open CategoryTheory BSD.Bound BSD.P3.Vol

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C] [CostCat C] [CostLinear ℝ C]
variable {W : C}

open Motion Log

/-- Global finite matrices live here. -/
abbrev sea (W : C) := (⊤ : Region W).pm false

abbrev Deck (W : C) := QShape (sea W)

variable {s : Region W}

abbrev across (s : Region W) :
    Reindex (s.pm false).ctrl (fun i => i) (sea W).ctrl :=
  Region.reindex false le_top

abbrev frame {s : Region W} (X : (s.pm false).Cat) : Deck W :=
  (QShape.ambient X).pull (across s)

abbrev slot (X : PCat s.stage) := frame (s.soft X)

section

variable {X Y Z : (s.pm false).Cat}

def view (f : X ⟶ Y) : QMat (frame X) (frame Y) :=
  (QMat.ambient f).pull (across s)

lemma view_support (f : X ⟶ Y) : (view f).Supported s.S :=
  (QMat.Supported.of_base (fun _ => le_rfl)).pull _

lemma view_rep (f : Proj.Rep X Y) :
    (view f.arrow).Represents f.mat := by
  rw [view,QMat.ambient_rep]
  exact (QMat.represents_mk ..).pull _

lemma view_mat (f : X ⟶ Y) :
    (view f).Represents f.mat :=
  (QMat.ambient_represents f).pull _

lemma view_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    view (f ≫ g) = view g * view f := by
  rw [view,QMat.ambient_comp,QMat.pull_mul]; rfl

lemma view_add (f g : X ⟶ Y) :
    view (f + g) = view f + view g := by
  rw [view,QMat.ambient_add,QMat.pull_add]; rfl

lemma view_sub (f g : X ⟶ Y) :
    view (f - g) = view f - view g := by
  rw [view,QMat.ambient_sub,QMat.pull_sub]; rfl

lemma view_id_left (f : X ⟶ Y) :
    view (𝟙 Y) * view f = view f := by
  rw [← view_comp,Category.comp_id]

lemma view_id_right (f : X ⟶ Y) :
    view f * view (𝟙 X) = view f := by
  rw [← view_comp,Category.id_comp]

end

section
variable {s t u : Region W}
variable (h : s.Joint t u)
  {X X' : (s.pm false).Cat} {Y Y' : (t.pm false).Cat}

lemma view_tensor (f : X ⟶ X') (g : Y ⟶ Y') :
    view (h.k.map f g) = (view f).tensor (view g) := by
  induction f using Proj.Hom.induction with
  | _ a =>
    induction g using Proj.Hom.induction with
    | _ b =>
      rw [Kronecker.map_arrow]
      exact (view_rep _).unique ((view_rep a).tensor (view_rep b))

lemma view_tensor_id :
    view (𝟙 (h.k.obj X Y)) = (view (𝟙 X)).tensor (view (𝟙 Y)) := by
  rw [←view_tensor h,Kronecker.map_id]

end

section

variable {X Y Z : (s.pm false).Cat}

lemma view_identity (X : (s.pm false).Cat) :
    (view (𝟙 X)).Represents X.e :=
  view_rep (Proj.Rep.id X)

abbrev link (r : Proj.Relabel X Y) : QMat (frame X) (frame Y) :=
  QMat.push (fun i => r.e i)

lemma link_rep (r : Proj.Relabel X Y) : (link r).Represents r.perm :=
  .push _

lemma view_pre (r : Proj.Relabel X Y) (f : Y ⟶ Z) :
    view (r.hom ≫ f) = view f * link r := by
  have e : view r.hom = view (𝟙 Y) * link r :=
    (view_rep r.rep).eq ((view_identity _).mul (link_rep _)) r.mat_eq₁
  rw [view_comp,e,← QMat.mul_assoc,view_id_right]

lemma view_post (f : X ⟶ Y) (r : Proj.Relabel Y Z) :
    view (f ≫ r.hom) = link r * view f := by
  have e : view r.hom = link r * view (𝟙 Y) :=
    (view_rep r.rep).eq ((link_rep _).mul (view_identity _)) r.mat_eq₂
  rw [view_comp,e,QMat.mul_assoc,view_id_left]

lemma view_pre_inv (r : Proj.Relabel Y X) (f : Y ⟶ Z) :
    view (r.iso.inv ≫ f) = view f * link r.symm :=
  view_pre ..

lemma view_post_inv (f : X ⟶ Y) (r : Proj.Relabel Z Y) :
    view (f ≫ r.iso.inv) = link r.symm * view f :=
  view_post ..

end

namespace Tie

variable {b l c bl lc : Region W}
  {h : b.Joint l bl} {j : l.Joint c lc}
  {V : bl.Vacuum Place.cost} {U : lc.Vacuum Place.cost}
  {B : CX b} {F : CX c} {g : Going B} {d : Going F}
  (T : Tie h j V U g d)

def liftη (n) : QMat (slot (T.L n)) (slot (B.X n)) :=
  QMat.ofColumn (view (T.η n))

def liftE (n) : QMat (slot (F.X n)) (slot (T.L n)) :=
  QMat.ofRow (view (T.e n))

def liftD (n) : QMat (slot (T.L n)) (slot (T.L (n+1))) :=
  (view (T.back n)).t

lemma view_η (n) : view (T.η n) = (T.liftη n).column :=
  (QMat.column_ofColumn (X := slot (T.L n)) (Y := slot (B.X n)) (view (T.η n))).symm

lemma view_e (n) : view (T.e n) = (T.liftE n).row :=
  (QMat.row_ofRow (X := slot (F.X n)) (Y := slot (T.L n)) (view (T.e n))).symm

lemma view_back (n) : view (T.back n) = (T.liftD n).t :=
  (QMat.t_t _).symm

lemma liftη_support (n) : (T.liftη n).Supported bl.S :=
  (view_support (T.η n)).arrange ..

lemma liftE_support (n) : (T.liftE n).Supported lc.S :=
  (view_support (T.e n)).t.arrange ..

lemma liftD_support (n) : (T.liftD n).Supported l.S :=
  (view_support _).t

end Tie

namespace Chamber.Fleet

variable {D : Chamber W Place.cost} {k : ℤ} (F : D.Fleet k) (T : ∀ j, F.Link j)

@[instance_reducible] def hull : Hull (sea W) where
  pos q n := slot (s := D.region (homeF q)) ((F.A q).X n)
  L i n := slot ((T i).L n)

@[instance_reducible] def trade : Trade (F.hull T) where
  post q r n := view (F.sendPost q r n)
  η i n := (T i).liftη n
  e i n := (T i).liftE n

/-- Global finite matrix of transitions, representative fixed. -/
def chart (m : ℤ) :
    PMMF W ((F.hull T).deck m).sh ((F.hull T).deck m).sh :=
  ((F.trade T).sail m).mat

/-- Global finite column. -/
def start (m : ℤ) : PMMF W ((F.hull T).deck m).sh 1 :=
  ((F.trade T).column m).mat

/-- Clip the chosen representatives. -/
abbrev chartCorner :=
  berthClip (fun i => D.p aux i.1) (F.chart T k)

abbrev startCorner :=
  berthClip (fun i => D.p aux i.1) (F.start T k)

lemma chart_rep (m : ℤ) :
    ((F.trade T).sail m).Represents (F.chart T m) :=
  QMat.represents_mat _

lemma start_rep (m : ℤ) :
    ((F.trade T).column m).Represents (F.start T m) :=
  QMat.represents_mat _

end Chamber.Fleet


/-! Acting on one tensor factor; absorb the spectator idempotent. -/

section
variable {s t u : Region W}
variable (h : s.Joint t u)
  {X X' : (s.pm false).Cat} {Y Y' : (t.pm false).Cat}
  {Z : (u.pm false).Cat}

lemma view_post_first' (g : Z ⟶ h.k.obj X Y) (f : X ⟶ X')
    {F : QMat (frame X) (frame X')} (hf : F * view (𝟙 X) = view f) :
    view (g ≫ h.k.map f (𝟙 Y)) = F.first (frame Y) * view g := by
  rw [view_comp,view_tensor h,← hf,←QMat.first_tensor,←view_tensor_id h,
    QMat.mul_assoc,view_id_left]

lemma view_post_first (g : Z ⟶ h.k.obj X Y) (f : X ⟶ X') :
    view (g ≫ h.k.map f (𝟙 Y)) = (view f).first (frame Y) * view g :=
  view_post_first' h g f (view_id_right f)

lemma view_post_second' (g : Z ⟶ h.k.obj X Y) (f : Y ⟶ Y')
    {F : QMat (frame Y) (frame Y')} (hs : F.Supported t.S)
    (hf : F * view (𝟙 Y) = view f) :
    view (g ≫ h.k.map (𝟙 X) f) = F.second (frame X) * view g := by
  rw [view_comp,view_tensor h,← hf,
    ← ((view_support _).comm hs h.comm).second_tensor,←view_tensor_id h,
    QMat.mul_assoc,view_id_left]

lemma view_post_second (g : Z ⟶ h.k.obj X Y) (f : Y ⟶ Y') :
    view (g ≫ h.k.map (𝟙 X) f) = (view f).second (frame X) * view g :=
  view_post_second' h g f (view_support _) (view_id_right f)

lemma view_pre_first' (g : h.k.obj X' Y ⟶ Z) (f : X ⟶ X')
    {F : QMat (frame X) (frame X')} (hs : F.Supported s.S)
    (hf : view (𝟙 X') * F = view f) :
    view (h.k.map f (𝟙 Y) ≫ g) = view g * F.first (frame Y) := by
  rw [view_comp,view_tensor h,← hf,
    ← (hs.comm (view_support _) h.comm).tensor_first,←view_tensor_id h,
    ← QMat.mul_assoc,view_id_right]

lemma view_pre_first (g : h.k.obj X' Y ⟶ Z) (f : X ⟶ X') :
    view (h.k.map f (𝟙 Y) ≫ g) = view g * (view f).first (frame Y) :=
  view_pre_first' h g f (view_support _) (view_id_left f)

lemma view_pre_second' (g : h.k.obj X Y' ⟶ Z) (f : Y ⟶ Y')
    {F : QMat (frame Y) (frame Y')} (hf : view (𝟙 Y') * F = view f) :
    view (h.k.map (𝟙 X) f ≫ g) = view g * F.second (frame X) := by
  rw [view_comp,view_tensor h,← hf, ← QMat.tensor_second,←view_tensor_id h,
    ← QMat.mul_assoc,view_id_right]

lemma view_pre_second (g : h.k.obj X Y' ⟶ Z) (f : Y ⟶ Y') :
    view (h.k.map (𝟙 X) f ≫ g) = view g * (view f).second (frame X) :=
  view_pre_second' h g f (view_id_left f)

end

namespace Tie

variable {b l c bl lc z : Region W}
  {h : b.Joint l bl} {j : l.Joint c lc}
  {V : bl.Vacuum Place.cost} {U : lc.Vacuum Place.cost}
  {B : CX b} {F : CX c} {g : Going B} {d : Going F}
  (T : Tie h j V U g d)

lemma projects_η (n) : view (𝟙 (b.soft (B.X n))) * T.liftη n = T.liftη n := by
  apply QMat.column_injective
  rw [←QMat.first_column, ←T.view_η]
  erw [← view_post_first h (T.η n),
    Kronecker.map_id,Category.comp_id]

lemma projects_e (n) : T.liftE n * view (𝟙 (c.soft (F.X n))) = T.liftE n := by
  apply QMat.row_injective
  rw [←QMat.row_second, ←T.view_e]
  erw [← view_pre_second j (T.e n),
    Kronecker.map_id,Category.id_comp]

/-- Ambient formula for the projective snake with projected spectators. -/
lemma view_snake {p p' : Place → End W}
    (r : c.Adds V z p) (s : b.Adds U z p') (n) :
    view (T.snake r s n) = (T.liftη n).rev (T.liftE n) := by
  rw [snake,view_pre_inv,view_post,cross,view_comp,view_pre,
    view_tensor r.joint.swap,view_tensor s.joint,T.view_η,T.view_e,
    ← QMat.mul_assoc, ← QMat.mul_assoc]
  rw [QMat.mul_assoc]
  exact QMat.turn_filtered
    ((view_support _).comm (T.liftE_support n) s.joint.comm)
    ((T.liftη_support n).comm (view_support _) r.joint.swap.comm)
    (T.projects_η n) (T.projects_e n)

lemma liftη_chain (n) :
    view (b.read (g n (n+1))) * T.liftη n = (T.liftη (n+1)).rev (T.liftD n) := by
  have e := congrArg view (T.chain_η n)
  rw [view_post_first h,view_post_second h,T.view_η,T.view_η] at e
  erw [QMat.first_column,QMat.second_column] at e
  exact QMat.column_injective e

lemma liftE_chain (n) :
    T.liftE (n+1) * view (c.read (d n (n+1))) = (T.liftD n).rev (T.liftE n) := by
  have e := congrArg view (T.chain_e n)
  rw [view_pre_second j,view_pre_first j,T.view_e,T.view_e] at e
  erw [QMat.row_second,QMat.row_first] at e
  exact QMat.row_injective e

end Tie
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route
