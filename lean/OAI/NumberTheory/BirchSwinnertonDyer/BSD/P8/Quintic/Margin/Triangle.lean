module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Margin.Roots
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Wheel.Hub
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HomDescent

/-!
# Triangle

The 3×3 diagram. A geometric sign-twist induces a sign-twist of
the whole trace sequence. Each pair thus gives a quadratic trace
sequence; these also fit together via restriction of scalars.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Margin

open BSDSpec.Quintic BSDSpec.Quintic.Margins
open Common CategoryTheory Wheel

attribute [local instance] quad field

open BSDSpec.Abelian in
attribute [local instance_reducible] Common.Weil.BC Common.Weil.BC.left Common.Weil.BC.right Common.Weil.BC.map RingPushout.desc
  Points.WR.Tensor Points.WR.left Points.WR.right Points.WR.desc

open GS.NatHom

abbrev geom (D : AV ℚ) := D.toGS.bc (algebraMap ℚ Ω)
abbrev Lamp := L →ₐ[ℚ] Ω

abbrev π (l : Lamp) (σ : GalAbs ℚ) := (Wheel.char key l σ).toAdd
def flip (i : ZMod 2) : ℤ := if i = 0 then 1 else -1
lemma flip_sq (i) : flip i * flip i = 1 := by unfold flip; split <;> decide

abbrev branch (l : Lamp) (D : AV ℚ) := (res D key l).absolute.A

structure Twist (l : Lamp) (D E : AV ℚ) where
  e : geom D ≅ geom E
  gal (σ : GalAbs ℚ) : e.hom.gal σ = flip (π l σ) • e.hom

variable {l : Lamp} {D E F F' : AV ℚ} {n : ℕ} [NeZero n]

def Twist.symm (t : Twist l D E) : Twist l E D where
  e := t.e.symm
  gal σ := by
    have h := comp_gal t.e.inv t.e.hom σ
    rw [Iso.inv_hom_id, id_gal, t.gal, Preadditive.comp_zsmul] at h
    rw [Iso.symm_hom, ← cancel_mono t.e.hom, Preadditive.zsmul_comp,
      Iso.inv_hom_id, h, smul_smul, flip_sq, one_smul]

abbrev emb (W : Wheel D n) : geom W.absolute.A ⟶ geom W.X :=
  W.absolute.i.baseChange Ω

lemma emb_ext (W : Wheel D n) {Y : GS Ω} {u v : Y ⟶ geom W.absolute.A}
    (h : u ≫ emb W = v ≫ emb W) : u = v :=
  GS.hom_ext fun g x => Subtype.ext congr($(h).app g x)

lemma emb_aug (W : Wheel D n) : emb W ≫ W.aug.baseChange Ω = 0 := by
  change W.absolute.i.baseChange Ω ≫ W.absolute.tr.baseChange Ω = _
  rw [← comp_baseChange, W.absolute.i_tr, zero_baseChange]

section

variable (W : Wheel D 2)

lemma pair_sum {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) :
    ∑ j, f j = f 0 + f 1 := by
  rw [show Finset.univ = {0,(1 : ZMod 2)} by decide, Finset.sum_insert (by decide), Finset.sum_singleton]

lemma binary (j : ZMod 2) : j = 0 ∨ j = 1 := by revert j; decide

lemma sides : (emb W ≫ W.proj 1) = -(emb W ≫ W.proj 0) := by
  have := emb_aug W
  rw [W.aug_baseChange, pair_sum, Preadditive.comp_add] at this
  exact eq_neg_of_add_eq_zero_left ((add_comm ..).trans this)

lemma side (j) : (emb W ≫ W.proj j) = flip j • (emb W ≫ W.proj 0) := by
  rcases binary j with rfl|rfl <;> simp [sides,flip]

def drop : geom W.absolute.A ≅ geom D := by
  let v : geom D ⟶ geom W.absolute.A :=
    GS.kerLift (u := W.aug.baseChange Ω) (W.incl 0 - W.incl 1)
      (by rw [Preadditive.sub_comp, incl_aug, incl_aug, sub_self])
  have hv : v ≫ emb W = W.incl 0 - W.incl 1 := rfl
  have h : v ≫ emb W ≫ W.proj 0 = 𝟙 _ := by
    rw [← Category.assoc, hv]
    simp [Preadditive.sub_comp, incl_proj]
  refine ⟨emb W ≫ W.proj 0, v, emb_ext W (W.proj_ext fun j => ?_), h⟩
  rw [Category.id_comp, Category.assoc, side W j, Preadditive.comp_zsmul,
    Category.assoc (emb W ≫ _), h, Category.comp_id]

end

def leaf (l : Lamp) (D : AV ℚ) : Twist l (branch l D) D where
  e := drop (res D key l)
  gal σ := by
    let W := res D key l
    change (emb W ≫ W.proj 0).gal σ = _
    rw [comp_gal, proj_gal, zero_add, emb, baseChange_gal]
    exact side W _

namespace Twist

theorem descend (t : Twist l D E) :
    ∃ f : D.toGS ≅ (branch l E).toGS, f.hom.baseChange Ω ≫ (leaf l E).e.hom = t.e.hom := by
  let b := (leaf l E).symm
  obtain ⟨v,h⟩ := GS.hom_descent (t.e.hom ≫ b.e.hom) (fun σ => by
    rw [comp_gal,t.gal,b.gal,Preadditive.zsmul_comp,Preadditive.comp_zsmul,
      smul_smul,flip_sq,one_smul])
  have : IsIso (v.bc (algebraMap ℚ Ω)) := by
    change IsIso (v.baseChange Ω); rw [h]; infer_instance
  have := GS.isIso_of_bc v (algebraMap ℚ Ω)
  exact ⟨asIso v, by rw [asIso_hom, h, Category.assoc, show b.e.hom = (leaf l E).e.inv from rfl, Iso.inv_hom_id, Category.comp_id]⟩

def lift (t : Twist l D E) := t.descend.choose
def k (t : Twist l D E) : D.Hom (res E key l).X :=
  t.lift.hom ≫ (res E key l).absolute.i

lemma k_proj (t : Twist l D E) (i) :
    t.k.baseChange Ω ≫ (res E key l).proj i = flip i • t.e.hom := by
  rw [k, comp_baseChange, Category.assoc, ← emb, side, Preadditive.comp_zsmul]
  exact congrArg (flip i • ·) t.descend.choose_spec

def col (t : Twist l D E) : Column D.spec E.spec where
  k := t.k.spec
  t := (res E key l).aug.spec
  trace := E.toGS.isTrace L
  kernel _ _ s := by
    let g := GS.isoPt t.lift s
    exact ⟨Subtype.val_injective.comp g.injective, fun x =>
      ⟨fun h => by obtain ⟨y,hy⟩ := g.surjective ⟨x,h⟩; exact ⟨y, congrArg Subtype.val hy⟩,
       by rintro ⟨y,rfl⟩; exact (g y).property⟩⟩

lemma slot {K : IntermediateField ℚ ℂ} [NumberField K] [IsGalois ℚ K]
    (κ : Gal(K/ℚ) ≃* Multiplicative (ZMod n)) (i : K →ₐ[ℚ] Ω) (D : AV ℚ) (j) :
    atSlot D.spec (spoke κ i j) = ((res D κ i).proj j).onBase :=
  D.toGS.spec_resBCoord _ _ (spoke κ i j).comp_algebraMap

lemma sends (t : Twist l D E) (i) (x) :
    t.col.send (spoke key l i) x = flip i • t.e.hom.onBase x := by
  rw [Column.send, slot]
  exact congr($(t.k_proj i).onBase x)

lemma sends_zero (t : Twist l D E) (x) : t.col.send l x = t.e.hom.onBase x := by
  simpa [flip] using t.sends 0 x

abbrev along (l : Lamp) (u : D.Hom E) : (res D key l).X.Hom (res E key l).X :=
  GS.resMap ℚ (u.baseChange L)

lemma along_proj (l : Lamp) (u : D.Hom E) (j) :
    (along l u).baseChange Ω ≫ (res E key l).proj j =
      (res D key l).proj j ≫ u.baseChange Ω :=
  D.toGS.resMap_resBCoord u (spoke key l j).comp_algebraMap

lemma across (t : Twist l D F) (s : Twist l E F') (u : D.Hom E) (v : F.Hom F')
    (h : t.e.hom ≫ v.baseChange Ω = u.baseChange Ω ≫ s.e.hom) :
    Across t.col s.col u.spec v.spec (along l v).spec where
  top := by
    have : u ≫ s.k = t.k ≫ along l v := GS.baseChange_injective (L := Ω)
      ((res F' key l).proj_ext fun j => by
        dsimp only
        rw [comp_baseChange,comp_baseChange,Category.assoc,Category.assoc,along_proj,
          s.k_proj,← Category.assoc _ _ (v.baseChange Ω), t.k_proj,
          Preadditive.comp_zsmul, Preadditive.zsmul_comp, h])
    exact congrArg GS.NatHom.spec this
  bottom := congrArg GS.NatHom.spec (F.toGS.resTrace_naturality (L := L) v).symm
  slots i x := by
    obtain ⟨j,rfl⟩ := (spoke_bijective key l).2 i
    rw [slot,slot]
    exact congr($(along_proj l v j).onBase x)

section Extend

variable (t : Twist l D E) (W : Wheel D n) (Y : Wheel E n)

def grid : geom W.X ⟶ geom Y.X := ∑ j, W.proj j ≫ t.e.hom ≫ Y.incl j

lemma grid_proj (j) : t.grid W Y ≫ Y.proj j = W.proj j ≫ t.e.hom := by
  simp [grid,Preadditive.sum_comp,incl_proj,apply_ite]

lemma grid_symm : t.grid W Y ≫ t.symm.grid Y W = 𝟙 _ := W.proj_ext fun j => by
  rw [Category.assoc,grid_proj,← Category.assoc,grid_proj,Category.assoc,
    show t.symm.e.hom = t.e.inv from rfl, Iso.hom_inv_id, Category.comp_id, Category.id_comp]

def center (h : W.χ = Y.χ) : Twist l W.X Y.X where
  e := ⟨_, _, t.grid_symm W Y, t.symm.grid_symm Y W⟩
  gal σ := by
    refine Y.proj_ext fun j => ?_
    change (t.grid W Y).gal σ ≫ _ = (_ • t.grid W Y) ≫ _
    obtain ⟨j,rfl⟩ : ∃ i, i + (Y.χ σ).toAdd = j := ⟨_,sub_add_cancel _ _⟩
    rw [Preadditive.zsmul_comp,grid_proj,← Y.proj_gal,← comp_gal,grid_proj,
      comp_gal,W.proj_gal,t.gal,h,Preadditive.comp_zsmul]

lemma grid_aug :
    t.grid W Y ≫ Y.aug.baseChange Ω = W.aug.baseChange Ω ≫ t.e.hom := by
  simp_rw [aug_baseChange,Preadditive.comp_sum,Preadditive.sum_comp,grid_proj]

def minor : geom W.absolute.A ⟶ geom Y.absolute.A :=
  GS.kerLift (u := Y.aug.baseChange Ω) (emb W ≫ t.grid W Y) (by
    rw [Category.assoc, grid_aug, ← Category.assoc, emb_aug, Limits.zero_comp])

lemma minor_emb : t.minor W Y ≫ emb Y = emb W ≫ t.grid W Y := rfl

lemma minor_symm : t.minor W Y ≫ t.symm.minor Y W = 𝟙 _ := emb_ext W (by
  rw [Category.assoc,minor_emb,← Category.assoc,minor_emb,Category.assoc,
    grid_symm,Category.comp_id,Category.id_comp])

lemma emb_gal (σ : GalAbs ℚ) : (emb W).gal σ = emb W := baseChange_gal ..

def left (h : W.χ = Y.χ) : Twist l W.absolute.A Y.absolute.A where
  e := ⟨_, _, t.minor_symm W Y, t.symm.minor_symm Y W⟩
  gal σ := by
    apply emb_ext Y
    change (t.minor W Y).gal σ ≫ _ = (_ • t.minor W Y) ≫ _
    have g : (t.grid W Y).gal σ = flip (π l σ) • t.grid W Y := (t.center W Y h).gal σ
    rw [Preadditive.zsmul_comp,minor_emb,← emb_gal Y σ,← comp_gal,minor_emb,
      comp_gal,emb_gal,g,Preadditive.comp_zsmul]

end Extend

variable {K : IntermediateField ℚ ℂ} [NumberField K] [IsGalois ℚ K]
    (t : Twist l D E) (κ : Gal(K/ℚ) ≃* Multiplicative Five) (i : K →ₐ[ℚ] Ω)

local notation "W" => res D κ i
local notation "Y" => res E κ i

@[instance_reducible]
def diagram : Diagram (hub D κ i) (hub E κ i) where
  right := t.col
  center := (t.center W Y rfl).col
  left := (t.left W Y rfl).col
  i := (along l (Y).absolute.i).spec
  t := (along l (Y).aug).spec
  kernel _ _ _ := ⟨Subtype.val_injective,
    fun x => ⟨fun h => ⟨⟨x,h⟩,rfl⟩, by rintro ⟨y,rfl⟩; exact y.property⟩⟩
  across_i := across (t.left W Y rfl) (t.center W Y rfl) (W).absolute.i
    (Y).absolute.i (t.minor_emb W Y)
  across_t := across (t.center W Y rfl) t (W).aug (Y).aug (t.grid_aug W Y)
  entries u v x := by
    obtain ⟨a,rfl⟩ := (spoke_bijective key l).2 u
    obtain ⟨j,rfl⟩ := (spoke_bijective κ i).2 v
    rw [t.sends, slot, slot]
    refine (congrArg ((Y).proj j).onBase ((t.center W Y rfl).sends a x)).trans ?_
    refine (map_zsmul ((Y).proj j).onBase _ _).trans ?_
    exact congrArg (flip a • ·) congr($(t.grid_proj W Y j).onBase x)

end Twist

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Margin
