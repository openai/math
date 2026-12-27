module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Slot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.TensorChange
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb

/-!
# External products in arch slots

Arch realizations match external products on limbs. We mainly need
to render rational comparisons after pushing to arch, and then precision.
As for steps, vectors transport as well.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open _root_.CategoryTheory CategoryTheory

/-! ## Composition of product comparisons -/
namespace SharedCat.BiAdd.Compare

variable {A B C D E F G H I : Type*}
  [Category* A] [Category* B] [Category* C]
  [Category* D] [Category* E] [Category* F]
  [Category* G] [Category* H] [Category* I]
  [Preadditive A] [Preadditive B] [Preadditive C]
  [Preadditive D] [Preadditive E] [Preadditive F]
  [Preadditive G] [Preadditive H] [Preadditive I]

variable {μ : BiAdd A B C} {ν : BiAdd D E F} {ξ : BiAdd G H I}
  {P : A ⥤ D} {Q : B ⥤ E} {R : C ⥤ F}
  {P' : D ⥤ G} {Q' : E ⥤ H} {R' : F ⥤ I}
  (s : μ.Compare ν P Q R)
  (t : ν.Compare ξ P' Q' R')

def followApp (x y) :=
  t.app (P.obj x) (Q.obj y) ≪≫ R'.mapIso (s.app x y)

theorem follow_naturality {x x' y y'} (p : P.obj x ⟶ P.obj x') (q : Q.obj y ⟶ Q.obj y')
    {r : R.obj (μ.obj x y) ⟶ R.obj (μ.obj x' y')}
    (h : ν.map p q ≫ (s.app _ _).hom = (s.app _ _).hom ≫ r) :
    ξ.map (P'.map p) (Q'.map q) ≫ (s.followApp t _ _).hom =
      (s.followApp t _ _).hom ≫ R'.map r := by
  simp only [followApp, Iso.trans_hom, Functor.mapIso_hom]
  rw [t.naturality_assoc, ← R'.map_comp, h, R'.map_comp, Category.assoc]

def follow : μ.Compare ξ (P ⋙ P') (Q ⋙ Q') (R ⋙ R') where
  app := s.followApp t
  naturality := fun f g => s.follow_naturality t _ _ (s.naturality f g)

variable [HasVectors A] [HasVectors B] [HasVectors C]
  [HasVectors D] [HasVectors E] [HasVectors F]
  [HasVectors G] [HasVectors H] [HasVectors I]
  [Vec.Push P] [Vec.Push Q] [Vec.Push R]
  [Vec.Push P'] [Vec.Push Q'] [Vec.Push R']
  [Vec.Prod μ] [Vec.Prod ν] [Vec.Prod ξ]

theorem follow_vec {x : A} {y : B} {a : Vec x} {b : Vec y}
    (hs : (Vec.prod ν (Vec.push P a) (Vec.push Q b)).ap (s.app _ _).hom =
      Vec.push R (Vec.prod μ a b))
    (ht : (Vec.prod ξ (Vec.push P' (Vec.push P a)) (Vec.push Q' (Vec.push Q b))).ap
      (t.app _ _).hom = Vec.push R' (Vec.prod ν (Vec.push P a) (Vec.push Q b))) :
    (Vec.prod ξ (Vec.push P' (Vec.push P a)) (Vec.push Q' (Vec.push Q b))).ap
      ((s.follow t).app _ _).hom = Vec.push R' (Vec.push R (Vec.prod μ a b)) := by
  simp only [follow, followApp, Iso.trans_hom, Functor.mapIso_hom]
  erw [Vec.ap_comp, ht, Vec.push_ap, hs]

end SharedCat.BiAdd.Compare

namespace P4.WX.Limb.Apart
open SharedCat P3.Vol P2 Log

variable {C : Context} {W : WX C} {L M : W.Limb}
  (h : L.Apart M)

include h

lemma archPair : W.arch.Pair L.wx.arch.S M.wx.arch.S :=
  h.cross (.real _)

lemma precPair (N) : (W.arch.atPrec N).Pair L.wx.arch.S M.wx.arch.S :=
  h.archPair

abbrev tensorArch : BiAdd L.wx.arch.Cat M.wx.arch.Cat W.arch.Cat :=
  h.archPair.p

abbrev tensorPrec (N) :
    BiAdd (L.wx.arch.atPrec N).Cat (M.wx.arch.atPrec N).Cat (W.arch.atPrec N).Cat :=
  (h.precPair N).p

/-! ## Arch -/

abbrev toRealCompare :
    (h.tensorG (.rat _)).Compare (h.tensorG (.real _))
      L.wx.toReal M.wx.toReal W.toReal :=
  C.R.W.archAQHom.compareTensor _ _ _ _ _

def toArchCompare :
    (h.tensorG (.rat _)).Compare h.tensorArch L.wx.toArch M.wx.toArch W.toArch :=
  h.toRealCompare.follow h.archPair.realizeCompare

lemma toArchCompare_vec {x : L.wx.vpG (.rat _)} {y : M.wx.vpG (.rat _)}
    (a : Vec x) (b : Vec y) :
    (Vec.prod h.tensorArch (Vec.push L.wx.toArch a) (Vec.push M.wx.toArch b)).ap
      (h.toArchCompare.app x y).hom =
      Vec.push W.toArch (Vec.prod (h.tensorG (.rat _)) a b) :=
  h.toRealCompare.follow_vec _ (a := a) (b := b)
    (C.R.W.archAQHom.compareTensor_vec _ _ _ _ _ a b)
    (h.archPair.realizeCompare_vec _ _)

omit h in
lemma rays_left (d : L.wx.T) :
    ((L.joinMap M).left d).Rays M.wx.rays W.rays :=
  LegTwist.joinMap_left_rays _ _ _ _ _

omit h in
lemma rays_right (d : M.wx.T) :
    ((L.joinMap M).right d).Rays L.wx.rays W.rays :=
  LegTwist.joinMap_right_rays _ _ _ _ _

section
variable {X : L.wx.RatSh} {Y : M.wx.RatSh} {Z : W.RatSh}
variable (p : Stack (h.tensorG (.rat _)).day (L.joinMap M) X Y Z)
  (hx : IsPMat L.wx.rays X) (hy : IsPMat M.wx.rays Y) (hz : IsPMat W.rays Z)

abbrev stackArch :
    Stack h.tensorArch.day (L.joinMap M)
      (L.wx.shArch.obj X) (M.wx.shArch.obj Y) (W.shArch.obj Z) :=
  p.render hx hy hz rays_left rays_right h.toArchCompare

lemma stackArch_pt (x : Pt X) (y : Pt Y) :
    (h.stackArch p hx hy hz).pt ((Txn.push _ _).pt x) ((Txn.push _ _).pt y) =
      (Txn.push _ _).pt (p.pt x y) :=
  p.render_pt hx hy hz rays_left rays_right h.toArchCompare (h.toArchCompare_vec _ _) x y

lemma repIso_stackArch {d : L.wx.T} {e : M.wx.T} {x y z}
    (a : RepAt X d x) (b : RepAt Y e y) (c : RepAt Z (L.joinMap M d e) z) :
    (h.stackArch p hx hy hz).repIso (a.viaPush _) (b.viaPush _) (c.viaPush _) =
      h.toArchCompare.app x y ≪≫ W.toArch.mapIso (p.repIso a b c) :=
  p.repIso_render hx hy hz rays_left rays_right h.toArchCompare a b c

end

/-! ## Mist -/

variable (N : W.α → ℝ)

def mistCompare :
    h.tensorArch.Compare (h.tensorPrec N) (L.wx.mist N) (M.wx.mist N) (W.mist N) where
  app _ _ := Iso.refl _
  naturality f g :=
    (Category.comp_id _).trans
      (((h.precPair N).toPrec_map f g).symm.trans (Category.id_comp _).symm)

lemma mistCompare_app (x y) : (h.mistCompare N).app x y = Iso.refl _ := rfl

lemma mistCompare_vec {x : L.wx.arch.Cat} {y : M.wx.arch.Cat}
    (a : Vec x) (b : Vec y) :
    (Vec.prod (h.tensorPrec N) (Vec.push (L.wx.mist N) a) (Vec.push (M.wx.mist N) b)).ap
      ((h.mistCompare N).app x y).hom =
      Vec.push (W.mist N) (Vec.prod h.tensorArch a b) :=
  (Vec.ap_id _).trans ((h.precPair N).vec_toPrec a b).symm

section
variable {X : L.wx.ArchSh} {Y : M.wx.ArchSh} {Z : W.ArchSh}
variable (p : Stack h.tensorArch.day (L.joinMap M) X Y Z)
  (hx : IsPMat L.wx.rays X) (hy : IsPMat M.wx.rays Y) (hz : IsPMat W.rays Z)

abbrev stackMist :
    Stack (h.tensorPrec N).day (L.joinMap M)
      ((L.wx.shMist N).obj X) ((M.wx.shMist N).obj Y) ((W.shMist N).obj Z) :=
  p.render hx hy hz rays_left rays_right (h.mistCompare N)

lemma stackMist_pt (x : Pt X) (y : Pt Y) :
    (h.stackMist N p hx hy hz).pt ((Txn.push _ _).pt x) ((Txn.push _ _).pt y) =
      (Txn.push _ _).pt (p.pt x y) :=
  p.render_pt hx hy hz rays_left rays_right (h.mistCompare N) (h.mistCompare_vec N _ _) x y

lemma repIso_stackMist {d : L.wx.T} {e : M.wx.T} {x y z}
    (a : RepAt X d x) (b : RepAt Y e y) (c : RepAt Z (L.joinMap M d e) z) :
    (h.stackMist N p hx hy hz).repIso (a.viaPush _) (b.viaPush _) (c.viaPush _) =
      (W.mist N).mapIso (p.repIso a b c) :=
  (p.repIso_render hx hy hz rays_left rays_right (h.mistCompare N) a b c).trans (Iso.refl_trans _)

end

/-! ## Precision -/

def toPrecCompare :
    (h.tensorG (.rat _)).Compare (h.tensorPrec N)
      (L.wx.toPrec N) (M.wx.toPrec N) (W.toPrec N) :=
  h.toArchCompare.follow (h.mistCompare N)

lemma toPrecCompare_app (x y) :
    (h.toPrecCompare N).app x y = (W.mist N).mapIso (h.toArchCompare.app x y) :=
  Iso.refl_trans _

section
variable {X : L.wx.RatSh} {Y : M.wx.RatSh} {Z : W.RatSh}
variable (p : Stack (h.tensorG (.rat _)).day (L.joinMap M) X Y Z)
  (hx : IsPMat L.wx.rays X) (hy : IsPMat M.wx.rays Y) (hz : IsPMat W.rays Z)

abbrev stackPrec :
    Stack (h.tensorPrec N).day (L.joinMap M)
      ((L.wx.shPrec N).obj X) ((M.wx.shPrec N).obj Y) ((W.shPrec N).obj Z) :=
  h.stackMist N (h.stackArch p hx hy hz)
    (L.wx.pm_shArch hx) (M.wx.pm_shArch hy) (W.pm_shArch hz)

lemma repIso_stackPrec {d : L.wx.T} {e : M.wx.T} {x y z}
    (a : RepAt X d x) (b : RepAt Y e y) (c : RepAt Z (L.joinMap M d e) z) :
    (h.stackPrec N p hx hy hz).repIso
        ((a.viaPush _).viaPush _) ((b.viaPush _).viaPush _) ((c.viaPush _).viaPush _) =
      (h.toPrecCompare N).app x y ≪≫ (W.toPrec N).mapIso (p.repIso a b c) := by
  unfold stackPrec
  rw [repIso_stackMist, repIso_stackArch, toPrecCompare_app]
  exact (W.mist N).mapIso_trans _ (W.toArch.mapIso _)

end

/-! ## Real arrows -/

variable {x x' : L.wx.vpG (.rat _)} {y y' : M.wx.vpG (.rat _)}
  (f : L.wx.toReal.obj x ⟶ L.wx.toReal.obj x')
  (g : M.wx.toReal.obj y ⟶ M.wx.toReal.obj y')

/-- External product on real arrows. -/
def tensorReal :
    W.toReal.obj ((h.tensorG (.rat _)).obj x y) ⟶
    W.toReal.obj ((h.tensorG (.rat _)).obj x' y') :=
  (h.toRealCompare.app _ _).inv ≫ (h.tensorG (.real _)).map f g ≫
    (h.toRealCompare.app _ _).hom

lemma tensorReal_nat :
    (h.tensorG (.real _)).map f g ≫ (h.toRealCompare.app _ _).hom =
      (h.toRealCompare.app _ _).hom ≫ h.tensorReal f g :=
  (Iso.hom_inv_id_assoc _ _).symm

lemma tensorReal_map (p : x ⟶ x') (q : y ⟶ y') :
    h.tensorReal (L.wx.toReal.map p) (M.wx.toReal.map q) =
      W.toReal.map ((h.tensorG (.rat _)).map p q) := by
  rw [tensorReal, h.toRealCompare.naturality, Iso.inv_hom_id_assoc]

lemma enact_tensor :
    h.tensorArch.map (L.wx.enact f) (M.wx.enact g) ≫ (h.toArchCompare.app _ _).hom =
      (h.toArchCompare.app _ _).hom ≫ W.enact (h.tensorReal f g) :=
  h.toRealCompare.follow_naturality _ _ _ (h.tensorReal_nat f g)

lemma portray_tensor :
    (h.tensorPrec N).map (L.wx.portray N f) (M.wx.portray N g) ≫
        ((h.toPrecCompare N).app _ _).hom =
      ((h.toPrecCompare N).app _ _).hom ≫ W.portray N (h.tensorReal f g) :=
  h.toArchCompare.follow_naturality (h.mistCompare N) _ _ (h.enact_tensor f g)

lemma compare_matrix (x y) (i : W.α) :
    ((h.toRealCompare.app x y).hom.raw i).matrix =
      ((W.toReal.obj ((h.tensorG (.rat _)).obj x y)).raw i).proj :=
  (C.R.W.archAQHom.compareTensor_sent (h.cross (.rat _)) h.archPair
    (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h) x y i).matrix.eq.symm

lemma compare_matrix' (x y) (i : W.α) :
    ((h.toRealCompare.app x y).hom.raw i).matrix =
      (((h.tensorG (.real _)).obj (L.wx.toReal.obj x) (M.wx.toReal.obj y)).raw i).proj :=
  (h.compare_matrix x y i).trans (Matrix.ext fun k l =>
    map_mul C.R.W.archAQ ((x.raw i).proj k.1 l.1) ((y.raw i).proj k.2 l.2))

lemma tensorReal_matrix (i : W.α) :
    ((h.tensorReal f g).raw i).matrix =
      Matrix.kronecker (f.raw i).matrix (g.raw i).matrix := by
  have e := congrArg (fun p => (p.raw i).matrix) (h.tensorReal_nat f g).symm
  simp only [VP.Hom.raw_comp, Proj.Hom.matrix_comp] at e
  erw [h.compare_matrix x y i, h.compare_matrix' x' y' i, Proj.Hom.right_matrix,
    Proj.Hom.left_matrix] at e
  exact e

end P4.WX.Limb.Apart
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
