module
public import OAI.NumberTheory.BSD.C06.Lex.WidthChange
public import OAI.NumberTheory.BSD.C06.Lex.WidthSite
public import OAI.NumberTheory.BSD.C06.Lex.Scalars

/-!
# Linearity via cogeneration

* `LexMod.isLinear_of_cogen`, `.isLinear_of_grid`.
* `.IsLinear.act_smul`, `.act_scalar`, `.change`, etc.
* Linearity of realizations.
* Some analysis of change of width: on any tag, not necessarily valid,
  `F.change c` has the same internal scalar action.
-/

-- For performance of Module Kalg synthesis.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD

open RankCircuits.EC (Geo)
open ShaFiniteness ShaFiniteness.Stage AG

variable {C : Stage}

section

variable {ι : Type*} {K : Type} [CommRing K] {s : C.Scalars K}

namespace SecData

variable {X : Space} [Over K X] {B : ι → VB X}
variable {T T' : SecData B C}

theorem IsLinear.map_scalar (h : T.IsLinear s) (i : ι) (a : K) :
    T.map i i (a • (B i).id) = s.map (T.obj i) a := by
  rw [h.map_smul, map_id]; rfl

theorem isLinear_of_map_scalar
    (h : ∀ i a, T.map i i (a • (B i).id) = s.map (T.obj i) a) :
    T.IsLinear s where
  map_smul i j a f := by
    rw [← LexMod.scalar_comp, map_comp, h]; rfl

theorem Iso.isLinear (e : T.Iso T') (h : T.IsLinear s) :
    T'.IsLinear s := by
  apply isLinear_of_map_scalar
  intro i a
  apply Obj.Hom.ext; intro x
  obtain ⟨y, rfl⟩ := (e.app i).surjective x
  have he := e.naturality i i (a • (B i).id)
  rw [h.map_scalar, s.comm] at he
  exact DFunLike.congr_fun he.symm y

end SecData

namespace LexMod

variable {S : LexChart} [Over K S.X] (U : ι → S.Obj)
variable {F : LexMod S C}

theorem IsLinear.restrict (h : F.IsLinear s) :
    (F.restrict U).IsLinear s :=
  ⟨fun _ _ => h.map_smul _ _⟩

variable [LexCogenAPI]

theorem isLinear_of_cogen (hc : Cogen U)
    (h : ∀ i a, F.map (U i) (U i) (a • (U i).vb.id) = s.map (F.obj (U i)) a) :
    F.IsLinear s :=
  isLinear_iff.mpr (RingHom.ext fun a => Hom.cogen_ext U hc (fun i => h i a))

theorem isLinear_of_restrict (hc : Cogen U) (h : (F.restrict U).IsLinear s) :
    F.IsLinear s :=
  isLinear_of_cogen U hc h.map_scalar

theorem isLinear_of_restrict_iso (hc : Cogen U)
    {T : SecData (fun i => (U i).vb) C}
    (e : (F.restrict U).Iso T) (h : T.IsLinear s) :
    F.IsLinear s :=
  isLinear_of_restrict U hc (e.symm.isLinear h)

end LexMod
end

namespace LexMod

variable {E : Geo} {I J : Scope} {s : C.Scalars Kalg}
variable {F : LexMod (widthChart E J) C}

theorem IsLinear.act_smul (h : F.IsLinear s) (U V : Width) (a : Kalg) (t : MarkVal) :
    F.act U V (a • t) = s.act a (F.act U V t) := by
  rw [act, _root_.map_smul, h.map_smul]; rfl

theorem IsLinear.rawAct_smul (h : F.IsLinear s) (U V : Width) (a : Kalg) (t : MarkVal) :
    F.rawAct U V (a • t) = s.act a (F.rawAct U V t) := by
  rw [rawAct, _root_.map_smul]
  exact h.map_smul (.ofVB _) (.ofVB _) _ _

section
variable [EncodeAPI]

theorem scalarInt_eval (F : LexMod (widthChart E J) C) (a : Kalg) (W : Width) :
    (F.scalarInt Kalg a).eval W = F.act W W (a • 1) := by
  rw [act, map_smul, decodeHom_one]
  rfl

theorem IsLinear.act_scalar (h : F.IsLinear s) (W : Width) (a : Kalg) :
    F.act W W (a • 1) = s.map (F.eval W) a := by
  rw [h.act_smul, act_one]; rfl

theorem IsLinear.rawAct_scalar (h : F.IsLinear s) (W : Width) (a : Kalg) :
    F.rawAct W W (a • 1) = s.map (F.rawEval W) a := by
  rw [h.rawAct_smul, rawAct_one]; rfl

variable [LexCogenAPI]

theorem isLinear_of_probes {ι : Type*} (w : ι → Width)
    (hc : Cogen (fun i => widthTag E J (w i)))
    (h : ∀ i a, F.act (w i) (w i) (a • 1) = s.map (F.eval (w i)) a) :
    F.IsLinear s :=
  isLinear_of_cogen _ hc (fun i a => (F.scalarInt_eval a (w i)).trans (h i a))

variable [stage.GradeAPI] [stage.SetupAPI] {D : Set Width}

theorem isLinear_of_grid (hd : IsGrid J D)
    (h : ∀ W ∈ D, ∀ a, F.act W W (a • 1) = s.map (F.eval W) a) :
    F.IsLinear s :=
  isLinear_of_probes _ (hd.cogen E) fun W => h W W.property

theorem GridData.Realization.isLinear {T : GridData C}
    (r : T.Realization D F) (hd : IsGrid J D)
    (h : ∀ W ∈ D, ∀ a, T.act W W (a • 1) = s.map (T.obj W) a) :
    F.IsLinear s := by
  apply isLinear_of_grid hd
  intro W hw a
  have hm : (a • 1) ∈ marks E (W-W) := by
    rw [← tagMarks_eq E (hd.valid hw) (hd.valid hw)]
    exact (tagMarks E J _ _).smul_mem a (one_mem_tagMarks ..)
  have e := r.naturality hw hw hm
  rw [h W hw, ← s.comm] at e
  exact Obj.Hom.ext fun x => (r.eval W hw).injective (DFunLike.congr_fun e x)

end

variable [stage.GradeAPI]

theorem IsLinear.change (h : F.IsLinear s) (c : WidthAffine I J) :
    (F.change c).IsLinear s :=
  h.pre (c.isLinear_pre E)

theorem IsLinear.shift (h : F.IsLinear s) {T : Width} (ht : GoodWidthIn J T) :
    (F.shift ht).IsLinear s :=
  h.change _

theorem IsLinear.subst (h : F.IsLinear s) {A : Width} (ha : RoundSubst A) (hs : A.On I J) :
    (F.subst ha hs).IsLinear s :=
  h.change _

theorem IsLinear.shrink (h : F.IsLinear s) (hs : I ⊆ J) :
    (F.shrink hs).IsLinear s :=
  h.change _

variable (F)

theorem scalarInt_change (c : WidthAffine I J) (a : Kalg) :
    (F.change c).scalarInt Kalg a = (F.scalarInt Kalg a).change c :=
  F.scalarInt_pre (c.isLinear_pre E) a

theorem change_act_scalar [EncodeAPI] (c : WidthAffine I J) (W : Width) (a : Kalg) :
    (F.change c).act W W (a • 1) = F.act (c.wt W) (c.wt W) (a • 1) := by
  rw [← scalarInt_eval, ← scalarInt_eval, scalarInt_change]; rfl

end LexMod
end OAI.NumberTheory.BSD
