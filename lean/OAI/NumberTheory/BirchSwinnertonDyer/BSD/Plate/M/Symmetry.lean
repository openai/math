module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.MProducts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.LandAssoc

/-!
# Braid, associativity, projections and external products
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M

open Dia (sg pr₁ pr₂)

variable {X Y Z U V : Obj} {a b : ℤ}

noncomputable abbrev braid (X Y : Obj) :=
  (Dia.braiding X Y).hom.m

noncomputable abbrev alpha (X Y Z : Obj) :=
  (Dia.associator X Y Z).hom.m

lemma braid_braid (X Y) : braid X Y ≫ᵐ braid Y X = id _ :=
  (Dia.Hom.m_post ..).symm.trans (congrArg Dia.Hom.m (Dia.symmetry X Y))

lemma braid_cancel (f : M (X.tensor Y) Z) :
    braid X Y ≫ᵐ braid Y X ≫ᵐ f = f := by
  rw [← assoc,braid_braid,id_comp]

lemma wr_braid (f : M X Y) (Z) :
    f ▷ᵐ Z ≫ᵐ braid Y Z = braid X Z ≫ᵐ Z ◁ᵐ f :=
  Inside.action.braid f Z

lemma wl_eq (Z) (f : M X Y) :
    Z ◁ᵐ f = braid Z X ≫ᵐ f ▷ᵐ Z ≫ᵐ braid Y Z := by
  rw [wr_braid,braid_cancel]

lemma wl_braid (Z) (f : M X Y) :
    Z ◁ᵐ f ≫ᵐ braid Z Y = braid Z X ≫ᵐ f ▷ᵐ Z := by
  rw [wl_eq,assoc,assoc,braid_braid,comp_id]

lemma Deg.tensor_braid {f : M X Y} {g : M U V} (hf : f.Par a) (hg : g.Par b) :
    f ⊠ᵐ g ≫ᵐ braid Y V = sg (a*b) • braid X U ≫ᵐ g ⊠ᵐ f := by
  rw [M.tensor,assoc,wl_braid,after₂ (wr_braid ..),hf.exchange hg,comp_zsmul]

lemma Free.tensor_braid {f : M X Y} {g : M U V} (h : Free f g) :
    f ⊠ᵐ g ≫ᵐ braid Y V = braid X U ≫ᵐ g ⊠ᵐ f := by
  rw [tensor,assoc,wl_braid,after₂ (wr_braid ..),h.exchange]

lemma wr_alpha (f : M X Y) (Z U) :
    f ▷ᵐ Z ▷ᵐ U ≫ᵐ alpha Y Z U = alpha X Z U ≫ᵐ f ▷ᵐ (Z.tensor U) :=
  Inside.action.assoc f Z U

lemma braid_pr₁ (S : QP ℚ) (X) :
    braid (Dia.of S) X ≫ᵐ (pr₁ X S).m = (pr₂ S X).m :=
  (Dia.Hom.m_post ..).symm.trans (congrArg Dia.Hom.m (Dia.braiding_pr₁ S X))

lemma braid_pr₂ (X : Obj) (S : QP ℚ) :
    braid X (Dia.of S) ≫ᵐ (pr₂ S X).m = (pr₁ X S).m := by
  rw [← braid_pr₁,braid_cancel]


lemma wr_pr₁ (f : M X Y) (S : QP ℚ) :
    f ▷ᵐ (Dia.of S) ≫ᵐ (pr₁ Y S).m = (pr₁ X S).m ≫ᵐ f :=
  Inside.action.pr f S

lemma wl_pr₂ (S : QP ℚ) (f : M X Y) :
    (Dia.of S) ◁ᵐ f ≫ᵐ (pr₂ S Y).m = (pr₂ S X).m ≫ᵐ f := by
  rw [← braid_pr₁,after₂ (wl_braid ..),wr_pr₁,after (braid_pr₁ ..)]

lemma unit_pr :
    pr₁ point (QP.trivial ℚ) = pr₂ (QP.trivial ℚ) point := by
  rw [Dia.pr₁_of,Dia.pr₂_of]
  congr 2

lemma braid_unit :
    braid point point ≫ᵐ (pr₂ _ point).m = (pr₂ _ point).m := by
  rw [braid_pr₂,unit_pr]

lemma Deg.wl_against {f : M Y Z} {x : M X point} (hf : f.Par a) (hx : x.Par b) :
    X ◁ᵐ f ≫ᵐ x.against Z = sg (a*b) • x.against Y ≫ᵐ f := by
  rw [M.against,M.against,after (hf.exchange hx),zsmul_comp, M.tensor,
      assoc,wl_pr₂,assoc]

lemma Free.wl_against {f : M Y Z} {x : M X point} (h : Free f x) :
    X ◁ᵐ f ≫ᵐ x.against Z = x.against Y ≫ᵐ f := by
  rw [against,against,after h.exchange,tensor,assoc,wl_pr₂,assoc]

lemma against_wr (x : M X point) (Y Z : Obj) :
    (x.against Y) ▷ᵐ Z = alpha X Y Z ≫ᵐ x.against (Y.tensor Z) := by
  rw [against,comp_wr,← Dia.Hom.m_tensorRight,← Dia.Land.assoc_pr₂,
      Dia.Hom.m_post,after₂ (wr_alpha ..)]
  rfl

lemma cross_eq (x : M X point) (y : M Y point) :
    x.cross y = x ⊠ᵐ y ≫ᵐ (pr₂ _ point).m := by
  rw [cross,against,tensor,assoc,assoc,wl_pr₂]

lemma cross_assoc (x : M X point) (y : M Y point) (z : M Z point) :
    (x.cross y).cross z = alpha X Y Z ≫ᵐ x.cross (y.cross z) := by
  rw [cross,cross,← wr_against,against_wr,assoc,assoc]
  rfl


lemma Deg.cross_comm {x : M X point} {y : M Y point} (hx : x.Par a) (hy : y.Par b) :
    x.cross y = sg (a*b) • braid X Y ≫ᵐ y.cross x := by
  rw [cross_eq, ← braid_unit,after (hx.tensor_braid hy),
      zsmul_comp,assoc, ← cross_eq]

lemma Free.cross_comm {x : M X point} {y : M Y point} (h : Free x y) :
    x.cross y = braid X Y ≫ᵐ y.cross x := by
  rw [cross_eq, ← braid_unit,after₂ h.tensor_braid, ← cross_eq]

lemma cross_top (x : M X point) (S : QP ℚ) :
    x.cross (top S) = (pr₁ X S).m ≫ᵐ x := by
  rw [((pure_top S).par.free' x).cross_comm,top_cross,after (braid_pr₂ ..)]

lemma Deg.tensor_cross {g : M V Y} {x : M X point} (hg : g.Par a) (hx : x.Par b)
    (f : M U X) (y : M Y point) :
    f ⊠ᵐ g ≫ᵐ x.cross y = sg (a*b) • (f ≫ᵐ x).cross (g ≫ᵐ y) := by
  rw [cross_eq,after (hg.tensor_comp hx ..), zsmul_comp, ← cross_eq]

lemma Free.tensor_cross {g : M V Y} {x : M X point} (h : Free g x)
    (f : M U X) (y : M Y point) :
    f ⊠ᵐ g ≫ᵐ x.cross y = (f ≫ᵐ x).cross (g ≫ᵐ y) := by
  rw [cross_eq,after (h.tensor_comp ..), ← cross_eq]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M
