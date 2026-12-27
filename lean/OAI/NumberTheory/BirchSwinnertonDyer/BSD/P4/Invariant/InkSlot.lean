module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.Ink
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ComplexCost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.WSys.Preserves.EvalLift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.WSys.Preserves.Reflect
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.OpenPortBeacon

/-!
# The supported cost category

Compare FlagBan.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Invariant

open _root_.CategoryTheory CategoryTheory Depth P2 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide Shore OpenPort P3.Vol

/-- The complexified arithmetic projectives with (complex) supported arrows. -/
structure InkCat (C : Context) where
  raw : Raw C.R.A
  over : raw.over (block C)

variable {C : Context}

theorem Dot.sub {X Y : Raw C.R.A} {f g} (hf : Dot C X Y f) (hg : Dot C X Y g) :
    Dot C X Y (f - g) := by
  rw [sub_eq_add_neg]
  refine hf.add ?_
  simpa using hg.smul (-1)

namespace InkCat
open Ban

variable {X Y Z : InkCat C}

abbrev obj (X : InkCat C) := ((page C).obj X.raw).complex

def Allows (X Y : InkCat C) (f : X.obj ⟶ Y.obj) : Prop :=
  Dot C X.raw Y.raw (mre f) ∧ Dot C X.raw Y.raw (mim f)

theorem allows_complex {f} (hf : Dot C X.raw Y.raw f) : X.Allows Y f.complex := by
  rw [Allows,mre_complex,mim_complex]
  exact ⟨hf,.zero⟩

theorem allows_id : X.Allows X (𝟙 _) := by
  have : Dot C X.raw X.raw (𝟙 _) := by
    rw [← (page C).map_id]
    exact .lit X.over
  convert allows_complex this using 1
  exact (CategoryTheory.Functor.map_id (complexify _) _).symm

theorem Allows.comp {f g} (hf : X.Allows Y f) (hg : Y.Allows Z g) :
    X.Allows Z (f ≫ g) := by
  rw [Allows,mre_comp,mim_comp]
  exact ⟨.sub (.comp hf.1 hg.1) (.comp hf.2 hg.2), .add (.comp hf.1 hg.2) (.comp hf.2 hg.1)⟩

def allowed (X Y : InkCat C) : Submodule ℂ (X.obj ⟶ Y.obj) where
  carrier := {f | X.Allows Y f}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, Allows,map_zero]
    exact ⟨.zero,.zero⟩
  add_mem' := by
    simp only [Set.mem_ofPred_eq, Allows,map_add]
    exact fun h k => ⟨.add h.1 k.1, .add h.2 k.2⟩
  smul_mem' := by
    simp only [Set.mem_ofPred_eq, Allows,mre_csmul,mim_csmul]
    exact fun _ _ h => ⟨.sub (h.1.smul _) (h.2.smul _), .add (h.1.smul _) (h.2.smul _)⟩

theorem closed : IsClosed {f | X.Allows Y f} :=
  (Dot.closed.preimage continuous_mre).inter (Dot.closed.preimage continuous_mim)

structure Hom (X Y : InkCat C) where
  hom : X.obj ⟶ Y.obj
  allows : X.Allows Y hom

theorem Hom.inj {f g : Hom X Y} (h : f.hom = g.hom) : f = g := by
  cases f; cases g; cases h; rfl

instance : Category (InkCat C) where
  Hom := Hom
  id _ := ⟨𝟙 _, allows_id⟩
  comp f g := ⟨f.hom ≫ g.hom, f.allows.comp g.allows⟩
  id_comp f := Hom.inj (Category.id_comp f.hom)
  comp_id f := Hom.inj (Category.comp_id f.hom)
  assoc f g h := Hom.inj (Category.assoc f.hom g.hom h.hom)

theorem hom_ext {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g := Hom.inj h

@[instance_reducible]
def homGroup (X Y : InkCat C) : AddCommGroup (X ⟶ Y) :=
  letI : Zero (X ⟶ Y) := ⟨⟨0, (allowed X Y).zero_mem⟩⟩
  letI : Add (X ⟶ Y) := ⟨fun f g => ⟨f.hom + g.hom, (allowed X Y).add_mem f.allows g.allows⟩⟩
  letI : Sub (X ⟶ Y) := ⟨fun f g => ⟨f.hom - g.hom, (allowed X Y).sub_mem f.allows g.allows⟩⟩
  letI : Neg (X ⟶ Y) := ⟨fun f => ⟨-f.hom, (allowed X Y).neg_mem f.allows⟩⟩
  letI : SMul ℕ (X ⟶ Y) := ⟨fun n f => ⟨n • f.hom, (allowed X Y).nsmul_mem f.allows n⟩⟩
  letI : SMul ℤ (X ⟶ Y) :=
    ⟨fun n f => ⟨n • f.hom, (allowed X Y).toAddSubgroup.zsmul_mem f.allows n⟩⟩
  Function.Injective.addCommGroup Hom.hom (@hom_ext _ _ _) rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance : Preadditive (InkCat C) where
  homGroup := homGroup
  add_comp _ _ _ f g h := hom_ext (Preadditive.add_comp _ _ _ f.hom g.hom h.hom)
  comp_add _ _ _ f g h := hom_ext (Preadditive.comp_add _ _ _ f.hom g.hom h.hom)

instance : Linear ℂ (InkCat C) where
  homModule X Y :=
    letI : SMul ℂ (X ⟶ Y) := ⟨fun z f => ⟨z • f.hom, (allowed X Y).smul_mem z f.allows⟩⟩
    Function.Injective.module ℂ ⟨⟨Hom.hom,rfl⟩,fun _ _ => rfl⟩ (@hom_ext _ _ _) (fun _ _ => rfl)
  smul_comp _ _ _ r f g := hom_ext (Linear.smul_comp _ _ _ r f.hom g.hom)
  comp_smul _ _ _ f r g := hom_ext (Linear.comp_smul _ _ _ f.hom r g.hom)

instance : Linear ℝ (InkCat C) := restrictLinear _ (algebraMap ℝ ℂ)

instance : IsScalarTower ℝ ℂ (X ⟶ Y) where
  smul_assoc a b f := by rw [Algebra.smul_def]; exact mul_smul _ b f

instance : IsScalarTower ℝ ℂ (End X) :=
  inferInstanceAs (IsScalarTower ℝ ℂ (X ⟶ X))

instance : CostCat (InkCat C) where
  ocost f := ocost f.hom
  ocost_zero := ocost_zero
  ocost_neg f := ocost_neg f.hom
  ocost_add f g := ocost_add f.hom g.hom
  ocost_comp f g := ocost_comp f.hom g.hom
  ocost_id W := ocost_id W.obj
  ocost_mono f := ocost_mono f.hom
  ocost_sep f h := hom_ext (ocost_sep _ h)
  ocost_tendsto f := ocost_tendsto f.hom
  ocost_series f h := by
    obtain ⟨g,hg⟩ := ocost_series (fun i => (f i).hom) h
    exact ⟨⟨g, closed.mem_of_tendsto (tendsto_iff_ocost.mpr hg)
      (.of_forall fun i => (f i).allows)⟩, hg⟩

instance : CostLinear ℂ (InkCat C) where
  ocost_smul c f := ocost_smul c f.hom

instance : CostLinear ℝ (InkCat C) where
  ocost_smul c f := ocost_smul c f.hom

theorem hom_isometry : Isometry (fun f : X ⟶ Y => f.hom) :=
  fun _ _ => rfl

@[instance_reducible]
def U (C : Context) : InkCat C ⥤ Ban ℂ C.R.P.up where
  obj X := X.obj
  map f := f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (U C).Faithful where
  map_injective := hom_ext

instance : (U C).Additive where
  map_add := by intros; rfl

instance : (U C).Linear ℝ where
  map_smul := by intros; rfl

instance : (U C).Linear ℂ where
  map_smul := by intros; rfl

abbrev rank (X : InkCat C) := X.obj.rank

@[instance_reducible]
def lift {f} (h : X.Allows Y f) : X ⟶ Y := ⟨f,h⟩

@[instance_reducible]
def fromRaw (C : Context) : RawOver (block C) ⥤ InkCat C where
  obj X := ⟨X.raw,X.raw_over⟩
  map f := lift (allows_complex (.lit f.raw_over))
  map_id X := hom_ext ((page C ⋙ complexify _).map_id X.raw)
  map_comp f g := hom_ext ((page C ⋙ complexify _).map_comp f.raw g.raw)

instance : (fromRaw C).Additive where
  map_add {_ _ f g} :=
    hom_ext (CategoryTheory.Functor.map_add (page C ⋙ complexify _) (f := f.raw) (g := g.raw))

end InkCat

end BSD.P4.Invariant

/-!
# The supported cost category at depth level
-/


namespace BSD.P4.Invariant

open _root_.CategoryTheory CategoryTheory Depth P2 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide Shore OpenPort P3.Vol

namespace InkCat

universe w
variable (C : Context)

theorem U_preserves :
    (weightSys.{w} _).Preserves (weightSys _) (U C) id where
  continuous _ _ := hom_isometry.continuous
  good h := h

theorem U_reflects : (U_preserves.{w} C).Reflects where
  good h := h

theorem entU_reflects : (U_preserves.{w} C).pentire.Reflects where
  good h := h

abbrev propU := (U_preserves C).lift
abbrev entU := (U_preserves C).pentire.lift

theorem U_eval {X Y : EntCat (InkCat C)} (z : ℂ) (f : X ⟶ Y) :
    (propU C).map ((EntCat.eval z).map f) = (EntCat.eval z).map ((entU C).map f) :=
  (U_preserves C).pentire_eval z f

variable {C}

@[instance_reducible]
def liftEnt {X Y : EntCat (InkCat C)} {f : (entU C).obj X ⟶ (entU C).obj Y}
    (h : ∀ i j n, Allows (X.seq.base.obj j) (Y.seq.base.obj i) (f.mat i j n)) :
    X ⟶ Y where
  mat := ⟨fun i j n => lift (h i j n)⟩
  good := (entU_reflects C).propagator f.good

variable {X : L C.R}

/-- Slot of a supported arithmetic depth sequence. -/
abbrev slot (h : selvage C X) : EntCat (InkCat C) :=
  DSeq.ent ⟨X.seq.toShape, fun i => ⟨X.seq.obj i, h i⟩⟩

theorem slot_U (h : selvage C X) :
    (entU C).obj (slot h) = (beam _).obj (pagePM C X) := rfl

end InkCat

variable {C : Context} {X Y : L C.R} {f : pagePM C X ⟶ pagePM C Y}

/-- The supported arrow. -/
@[instance_reducible]
def PMInk.lift (h : PMInk C X Y f) (hx : selvage C X) (hy : selvage C Y) :
    InkCat.slot hx ⟶ InkCat.slot hy :=
  InkCat.liftEnt (f := (beam _).map f) (fun i j n => InkCat.allows_complex (h n i j))

theorem PMInk.lift_U (h : PMInk C X Y f) (hx : selvage C X) (hy : selvage C Y) :
    (InkCat.entU C).map (h.lift hx hy) = (beam _).map f := rfl

end BSD.P4.Invariant

end OAI.NumberTheory.BirchSwinnertonDyer
