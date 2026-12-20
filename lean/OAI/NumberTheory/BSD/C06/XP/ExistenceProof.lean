module

public import OAI.NumberTheory.BSD.C06.XP.Existence
public import OAI.NumberTheory.BSD.C06.Lex.Site
import OAI.NumberTheory.BSD.C06.XP.Pencil
import OAI.NumberTheory.BSD.C06.XP.BasicOps
import OAI.NumberTheory.BSD.C06.Lex.Scalars
import OAI.NumberTheory.BSD.Cat.NScalar
import OAI.NumberTheory.BSD.AG.VB.Section

noncomputable section

namespace OAI.NumberTheory.BSD.LexMod.ProductConstruction

open ShaFiniteness Stage AG

section

variable {ι : Type} [Finite ι] {S : ι → LexChart} {T : LexChart}
variable {p : ∀ i, AG.Hom T.X (S i).X} {C : Stage} [C.Tensor] (F : ∀ i, LexMod (S i) C)

abbrev Tuple (S : ι → LexChart) := ∀ i, (S i).Obj
abbrev Ar (U V : Tuple S) := ∀ i, (U i).vb ⟶ᵥ (V i).vb
abbrev val (U : Tuple S) := Obj.tensor fun i => (F i).obj (U i)
abbrev pureMap (U V : Tuple S) (f : Ar U V) : val F U ⟶ₒ val F V :=
  Obj.Hom.tensor fun i => (F i).map (U i) (V i) (f i)

variable (K : Type) [CommRing K] [∀ i, Over K (S i).X]

omit [CommRing K] [∀ i, Over K (S i).X] in
theorem pureMap_id (U : Tuple S) :
    pureMap F U U (fun i => (U i).vb.id) = (val F U).id := by
  simp only [pureMap, map_id, Obj.tensor_id]

/-- Internal scalars in a single slot. -/
def slot (i : ι) (U : Tuple S) : K →+* (val F U).End :=
  (Obj.tensorOneEnd (fun j => (F j).obj (U j)) i).comp
    (((F i).endApp (U i)).comp ((F i).scalarInt K))

/-- Scalar compatibility on all values that the external product is to
take on split bundles. -/
structure Actions where
  act (U : Tuple S) : K →+* (val F U).End
  slot_eq (i U r) : slot F K i U r = act U r
  natural (U V : Tuple S) (f : Ar U V) (r) :
    pureMap F U V f ∘ₒ act U r = act V r ∘ₒ pureMap F U V f

variable {F K}

theorem slot_natural (i : ι) (U V : Tuple S) (f : Ar U V) (r : K) :
    pureMap F U V f ∘ₒ slot F K i U r = slot F K i V r ∘ₒ pureMap F U V f :=
  (Obj.tensorOneEnd_sq _ i (fun j => (F j).map (U j) (V j) (f j))
    ⟨((F i).scalarInt K r).naturality (U i) (V i) (f i)⟩).w.symm

theorem slot_comp [DecidableEq ι] (i : ι) (U V : Tuple S) (f : Ar U V) (r : K) :
    slot F K i V r ∘ₒ pureMap F U V f =
      pureMap F U V (Function.update f i (r • f i)) := by
  rw [slot, RingHom.comp_apply, Obj.tensorOneEnd_apply, pureMap, ← Obj.Hom.tensor_comp]
  apply congrArg Obj.Hom.tensor
  funext j
  obtain rfl | hj := eq_or_ne j i
  · rw [Pi.mulSingle_eq_same, Function.update_self, map_smul_scalarInt]; rfl
  · rw [Pi.mulSingle_eq_of_ne hj, Function.update_of_ne hj]; rfl

theorem slot_of_linear (k : C.KLin K) (i : ι) (lin : (F i).IsLinear k.toScalars)
    (U : Tuple S) (r : K) :
    slot F K i U r = k.map (val F U) r := by
  rw [slot, lin.scalarInt_eq]
  exact k.tensorOneEnd_map (fun j => (F j).obj (U j)) i r

def linearActions (k : C.KLin K) (lin : ∀ i, (F i).IsLinear k.toScalars) : Actions F K where
  act U := k.map (val F U)
  slot_eq i := slot_of_linear k i (lin i)
  natural _ _ _ _ := k.comm _ _

/-! ## Extending over arrows between split bundles -/

namespace Actions

variable (s : Actions F K)

section
variable (U V : Tuple S)

@[implicit_reducible] def moduleHom : Module K (val F U ⟶ₒ val F V) where
  smul r f := s.act V r ∘ₒ f
  one_smul _ := by change s.act V _ ∘ₒ _ = _; rw [map_one]; rfl
  mul_smul _ _ _ := by change s.act V _ ∘ₒ _ = _; rw [map_mul]; rfl
  smul_zero _ := Obj.Hom.comp_zero _
  smul_add _ _ _ := Obj.Hom.comp_add ..
  zero_smul _ := by change s.act V _ ∘ₒ _ = _; rw [_root_.map_zero, Obj.Hom.zero_comp]
  add_smul _ _ _ := by change s.act V _ ∘ₒ _ = _; rw [_root_.map_add, Obj.Hom.add_comp]; rfl

def multi :
    letI := s.moduleHom U V
    MultilinearMap K (fun i => (U i).vb ⟶ᵥ (V i).vb) (val F U ⟶ₒ val F V) :=
  letI := s.moduleHom U V
  { toFun := pureMap F U V
    map_update_add' f i x y := by
      apply Obj.Hom.tensor_add i
      · simp only [Function.update_self, map_add]
      · intro j hj
        simp only [Function.update_of_ne hj, and_self]
    map_update_smul' f i r x := by
      change _ = s.act V r ∘ₒ pureMap F U V _
      rw [← s.slot_eq i, slot_comp, Function.update_self, Function.update_idem] }

abbrev box (p : ∀ i, AG.Hom T.X (S i).X) (U : Tuple S) := splitVB p fun i => (U i).vb

end

variable [Over K T.X] (h : HomKunneth K p) (U V W : Tuple S)

def extendLinear : letI := s.moduleHom U V; (box p U ⟶ᵥ box p V) →ₗ[K] (val F U ⟶ₒ val F V) :=
  letI := s.moduleHom U V
  (PiTensorProduct.lift (s.multi U V)).comp (h.equiv _ _).symm.toLinearMap

def extend (f : box p U ⟶ᵥ box p V) : val F U ⟶ₒ val F V :=
  s.extendLinear h U V f

theorem extend_add (f g) :
    s.extend h U V (f + g) = s.extend h U V f + s.extend h U V g :=
  _root_.map_add (s.extendLinear h U V) f g

theorem extend_smul (r : K) (f) :
    s.extend h U V (r • f) = s.act V r ∘ₒ s.extend h U V f :=
  letI := s.moduleHom U V
  map_smul (s.extendLinear h U V) r f

theorem extend_pure (f : Ar U V) :
    s.extend h U V (splitHom p f) = pureMap F U V f := by
  let := s.moduleHom U V
  rw [splitHom, ← h.equiv_tprod, extend, extendLinear, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, PiTensorProduct.lift.tprod]
  rfl

omit [Over K T.X] [∀ i, Over K (S i).X] [CommRing K] in
theorem box_id :
    (box p U).id = splitHom p (fun i => (U i).vb.id) :=
  (VB.Hom.prodTensor_id _).symm

theorem extend_id :
    s.extend h U U (box p U).id = (val F U).id := by
  rw [box_id, extend_pure, pureMap_id]

theorem extend_comp_pure (g : Ar V W) (f) :
    s.extend h U W ((splitHom p g).comp f) =
      pureMap F V W g ∘ₒ s.extend h U V f := by
  induction f using split_induction h with
  | smul r f =>
    have eq : (splitHom p g).comp (splitHom p f) =
        splitHom p (fun i => (g i).comp (f i)) :=
      (VB.Hom.prodTensor_comp _ _).symm
    rw [VB.Hom.comp_smul, eq, extend_smul, extend_pure, extend_smul, extend_pure,
      ← Obj.Hom.assoc (pureMap F V W g), s.natural, Obj.Hom.assoc]
    have mp (i) := (F i).map_comp (U i) (V i) (W i) (g i) (f i)
    simp_rw [pureMap, mp, Obj.Hom.tensor_comp]
  | add _ _ ha hb =>
    rw [VB.Hom.comp_add, extend_add, ha, hb, extend_add, Obj.Hom.comp_add]

theorem extend_comp (g : box p V ⟶ᵥ box p W) (f) :
    s.extend h U W (g.comp f) = s.extend h V W g ∘ₒ s.extend h U V f := by
  induction g using split_induction h with
  | smul r g =>
    rw [VB.Hom.smul_comp, extend_smul, extend_smul, extend_comp_pure, extend_pure, Obj.Hom.assoc]
  | add _ _ ha hb =>
    rw [VB.Hom.add_comp, extend_add, ha, hb, extend_add, Obj.Hom.add_comp]

variable {J : ι → Type} (B : ∀ i, J i → (S i).Obj)

abbrev inputs (a : ∀ i, J i) : Tuple S := fun i => B i (a i)

@[implicit_reducible] def data : SecData (fun a => (probes p B a).vb) C where
  obj a := val F (inputs B a)
  map a b := s.extend h (inputs B a) (inputs B b)
  map_id _ := s.extend_id h _
  map_comp _ _ _ := s.extend_comp h _ _ _
  map_add _ _ := s.extend_add h _ _

def splitData : SplitData p F B (s.data h B) where
  iso _ := .refl _
  naturality a b := s.extend_pure h (inputs B a) (inputs B b)

end Actions

/-! ## Existence and linearity -/

open Actions

variable [Over K T.X]

theorem linear_aux [LexCogenAPI] (G : LexMod T C) (k : C.KLin K)
    {I : Type*} (B : I → T.Obj) (h : Cogen B) {Y : I → C.Obj}
    (e : ∀ i, G.obj (B i) ≅ₒ Y i)
    (nat : ∀ i (r : K),
      (e i).hom ∘ₒ G.map (B i) (B i) (r • (B i).vb.id) = k.map (Y i) r ∘ₒ (e i).hom) :
    G.IsLinear k.toScalars := by
  refine isLinear_iff.mpr (RingHom.ext fun r => Hom.cogen_ext B h fun i => Obj.Hom.ext fun a => ?_)
  apply (e i).injective
  exact DFunLike.congr_fun ((nat i r).trans (k.comm _ r).symm) a

theorem exists_of_actions [LexSiteAPI] [LexCogenAPI] [XPUpgradeAPI]
    (h : ProductOK K p) (flat : ∀ i U, ((F i).obj U).Flat) (s : Actions F K) :
    ∃ G : LexMod T C, Nonempty (XP p F G) ∧
      ∀ k : C.KLin K, (∀ U, s.act U = k.map _) → G.IsLinear k.toScalars := by
  obtain ⟨J, B, cog, cog', r⟩ := probes_exist h flat
  obtain ⟨G, ⟨e⟩⟩ := r _ (s.splitData h.kunneth B)
  refine ⟨G, ?_, ?_⟩
  · have nat (a b) (f : Ar (inputs B a) (inputs B b)) :
        (e.app b).hom ∘ₒ G.hom (splitHom p f) =
          pureMap F (inputs B a) (inputs B b) f ∘ₒ (e.app a).hom := by
      rw [← s.extend_pure h.kunneth]
      exact e.naturality a b _
    exact ⟨(XP.upgrade p F G flat B cog e.app nat).choose⟩
  · intro k hk
    refine linear_aux G k _ cog' e.app ?_
    intro a r
    refine (e.naturality a a _).trans (congrArg (· ∘ₒ (e.app a).hom) ?_)
    let U := inputs B a
    change s.extend h.kunneth U U (r • (box p U).id) = _
    rw [extend_smul, extend_id, hk]
    rfl

theorem canXP [LexSiteAPI] [LexCogenAPI] [XPUpgradeAPI]
    (h : ProductOK K p) (k : C.KLin K) (lin : ∀ i, (F i).IsLinear k.toScalars)
    (flat : ∀ i U, ((F i).obj U).Flat) :
    CanXP T k p F := by
  obtain ⟨G, x, lin⟩ := exists_of_actions h flat (linearActions k lin)
  exact ⟨G, x, lin k (fun _ => rfl)⟩

theorem isLinear_of [LexCogenAPI] {G : LexMod T C} (x : XP p F G)
    (h : ProductOK K p) {k : C.KLin K} (i : ι) (lin : (F i).IsLinear k.toScalars) :
    G.IsLinear k.toScalars := by
  classical
  let B (U : Tuple S) : T.Obj := .ofVB (box p U)
  have cog : Cogen B := by
    intro W
    obtain ⟨V, e⟩ := h.cogen.embed W
    exact ⟨(fun j => .ofVB (V j)), e⟩
  refine linear_aux G k B cog x.iso ?_
  intro U r
  change _ ∘ₒ G.hom (r • (box p U).id) = k.map (val F U) r ∘ₒ _
  rw [box_id, ← splitHom_update_smul h.kunneth i]
  refine (x.naturality U U _).trans (congrArg (· ∘ₒ (x.iso U).hom) ?_)
  change pureMap F U U _ = k.map (val F U) r
  rw [← slot_comp, slot_of_linear k i lin, pureMap_id]
  rfl

end

/-! ## Binary products -/

variable {T : LexChart} {C : Stage} [C.Tensor] {K : Type} [CommRing K]

theorem tensorOneEnd_bool (X : Bool → C.Obj) (f : (X false).End) (g : (X true).End)
    (h : f ⊗ₕ (X true).id = (X false).id ⊗ₕ g) :
    Obj.tensorOneEnd X false f = Obj.tensorOneEnd X true g := by
  rw [Obj.tensorOneEnd_apply, Obj.tensorOneEnd_apply]
  apply Obj.Hom.ext
  intro a
  apply (show Function.Injective (Obj.tensorBool X).hom from (Obj.tensorBool X).injective)
  rw [(Obj.tensorBool_sq _).w_apply, (Obj.tensorBool_sq _).w_apply]
  exact DFunLike.congr_fun h _

def boolActions {S : Bool → LexChart} [∀ i, Over K (S i).X]
    {F : ∀ i, LexMod (S i) C} (bal : Balanced K (F false) (F true)) :
    Actions F K where
  act := slot F K false
  slot_eq i U r := by
    cases i
    · rfl
    · exact (tensorOneEnd_bool (fun i => (F i).obj (U i)) _ _ (bal (U false) (U true) r)).symm
  natural := slot_natural false

variable {S R : LexChart} {p : AG.Hom T.X S.X} {q : AG.Hom T.X R.X}
variable {F : LexMod S C} {G : LexMod R C} {H : LexMod T C}

theorem acyclic₂ [LexSiteAPI] (x : XP₂ p q F G H)
    {P Q I J : Type} {s : Line.Setup S.X P} {t : Line.Setup R.X Q}
    {L : I → Line S.X} {M : J → Line R.X}
    (good : (Line.Setup.combine₂ p q s t).Good)
    (sl : s.Stable L) (sr : t.Stable M)
    (hl : ∀ i, F.Acyclic (L i).vb) (hr : ∀ j, G.Acyclic (M j).vb)
    (i : I) (j : J) :
    H.Acyclic (splitVB₂ p q (L i).vb (M j).vb) := by
  let W : Bool → LexChart := Bool.rec S R
  let N : Bool → Type := Bool.rec P Q
  let K : Bool → Type := Bool.rec I J
  let z : ∀ i, AG.Hom T.X (W i).X := Bool.rec p q
  let st : ∀ i, Line.Setup (W i).X (N i) := Bool.rec s t
  let LM : ∀ i, K i → Line (W i).X := Bool.rec L M
  have hac := acyclic x.toBool (s := st) (L := LM)
    ((Line.Setup.good_combine_bool z st).mpr good) (Bool.rec sl sr) (Bool.rec hl hr)
    (Bool.rec i j)
  have hb := hac.iso (VB.prodTensorBool _)
  exact hb

variable [Over K S.X] [Over K R.X] [Over K T.X]

theorem canXP_balanced [LexSiteAPI] [LexCogenAPI] [XPUpgradeAPI]
    (h : ProductOK₂ K p q) (bal : Balanced K F G)
    (fl : ∀ U, (F.obj U).Flat) (fr : ∀ V, (G.obj V).Flat) :
    CanXP₂ T p q F G := by
  let W : Bool → LexChart := Bool.rec S R
  let z : ∀ i, AG.Hom T.X (W i).X := Bool.rec p q
  let M : ∀ i, LexMod (W i) C := Bool.rec F G
  let : ∀ i, Over K (W i).X := Bool.rec ‹_› ‹_›
  obtain ⟨H, ⟨x⟩, _⟩ := exists_of_actions (F := M)
    ((productOK_bool K z).mpr h) (Bool.rec fl fr) (boolActions (F := M) bal)
  exact ⟨H, ⟨x.bool⟩⟩

theorem exact₂ [LexSiteAPI] (x : XP₂ p q F G H)
    (h : ProductOK₂ K p q) (hl : F.Exact) (hr : G.Exact) :
    H.Exact := by
  let W : Bool → LexChart := Bool.rec S R
  let z : ∀ i, AG.Hom T.X (W i).X := Bool.rec p q
  let : ∀ i, Over K (W i).X := Bool.rec ‹_› ‹_›
  exact exact x.toBool ((productOK_bool K z).mpr h) (Bool.rec hl hr)

theorem isLinear₂ [LexCogenAPI] (x : XP₂ p q F G H) (h : ProductOK₂ K p q)
    {k : C.KLin K} (lin : F.IsLinear k.toScalars ∨ G.IsLinear k.toScalars) :
    H.IsLinear k.toScalars := by
  let W : Bool → LexChart := Bool.rec S R
  let z : ∀ i, AG.Hom T.X (W i).X := Bool.rec p q
  let : ∀ i, Over K (W i).X := Bool.rec ‹_› ‹_›
  have r := isLinear_of x.toBool ((productOK_bool K z).mpr h) (k := k)
  exact lin.elim (r false) (r true)

public theorem api [LexSiteAPI] [LexCogenAPI] [XPUpgradeAPI] : XPAPI where
  canXP := canXP
  acyclic x := acyclic x
  exact := exact
  isLinear_of x h := isLinear_of x h
  canXP_balanced := canXP_balanced
  acyclic₂ := acyclic₂
  exact₂ := exact₂
  isLinear_left x h hl := isLinear₂ x h (.inl hl)
  isLinear_right x h hr := isLinear₂ x h (.inr hr)

end OAI.NumberTheory.BSD.LexMod.ProductConstruction
