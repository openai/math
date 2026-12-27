module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Atlas.CompareLocalAlpha
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Atlas.CompactLocalAlpha
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Selmer.Encoding
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.LowDegree
public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.OverH

/-!
# Columns of encoding classes, connecting maps, edge readings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.MarkRead

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits SharedCat Common Raw Selmer
open _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex

variable {G : Type} [Group G] [TopologicalSpace G]
    {X : Type} [AddCommGroup X] [Finite X]

/-- A family of classes to mark in meromorphic cohomology, with
a specific representative at cocycle level. -/
structure Column (M : FRep G) (X : Type) [AddCommGroup X] where
  z : X →+ M.obj.Z1

abbrev src (X : Type) [AddCommGroup X] [Finite X] : FAb :=
  FAb.of (ModuleCat.of ℤ X)

namespace Column

section

variable {M : FRep G} (c : Column M X)

variable (G X) in
/-- Quotient: trivial action on X. -/
def quotient : FRep G :=
  letI : TopologicalSpace X := ⊥
  haveI : DiscreteTopology X := ⟨rfl⟩
  ⟨CRep.of (W := X) 1 continuous_snd, inferInstanceAs (Finite X),
    inferInstanceAs (DiscreteTopology X)⟩

/-- Same extension construction as for local conditions. -/
def extn : FRep G :=
  letI : TopologicalSpace X := ⊥
  haveI : DiscreteTopology X := ⟨rfl⟩
  FRep.of (Encoding.extension M c.z)

def insert : M ⟶ c.extn :=
  letI : TopologicalSpace X := ⊥
  haveI : DiscreteTopology X := ⟨rfl⟩
  ⟨Encoding.extensionInc M c.z⟩

def proj : c.extn ⟶ quotient G X :=
  ⟨CRep.Hom.ofAdd (AddMonoidHom.snd M.obj X) (fun _ _ => rfl) continuous_of_discreteTopology⟩

lemma ses : FRep.SES c.insert c.proj := by
  refine .of_module (fun _ _ h => congrArg (Prod.fst (α := M.obj) (β := X)) h)
    ?_ (fun x => ⟨(0, x), rfl⟩)
  rintro ⟨m, x⟩
  change x = 0 ↔ ∃ a, (a, 0) = (m, x)
  simp [eq_comm]

variable [IsTopologicalGroup G]

variable (G X) in
/-- Source identified with H⁰ of trivial quotient. -/
def invts : (src X).obj ⟶ (quotient G X).obj.H 0 :=
  ModuleCat.ofHom ((quotient G X).obj.h0Equiv.symm.toLinearMap.comp
    ((LinearMap.id : X →ₗ[ℤ] X).codRestrict _ (fun _ =>
      (CRep.mem_invariants _ _).mpr fun _ => rfl)))

variable (G X) in
instance : IsIso (invts G X) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  refine (quotient G X).obj.h0Equiv.symm.bijective.comp (f := fun x : X =>
    ⟨x, (CRep.mem_invariants _ _).mpr fun _ => rfl⟩)
    ⟨fun _ _ h => congrArg Subtype.val h, fun x => ⟨x.val, rfl⟩⟩

def zLin : X →ₗ[ℤ] M.obj.Z1 where
  __ := c.z
  map_smul' n x := by simpa using map_intCast_smul c.z ℤ ℤ n x

def cls : (src X).obj ⟶ M.obj.H 1 :=
  ModuleCat.ofHom (M.obj.cls1.comp c.zLin)

lemma cls_apply (x : X) : c.cls x = M.obj.h1Equiv.symm (CRep.H1.mk (c.z x)) := rfl

lemma invts_δ : invts G X ≫ c.ses.strict.δ 0 = c.cls := by
  apply ConcreteCategory.hom_ext
  intro x
  let x' : (quotient G X).obj.invariants := ⟨x, (CRep.mem_invariants _ _).mpr fun _ => rfl⟩
  let : TopologicalSpace X := ⊥
  have : DiscreteTopology X := ⟨rfl⟩
  have e := Encoding.extension_coboundary M c.z 0 (x : X)
  rw [map_zero, zero_add] at e
  refine c.ses.strict.cochains.δ_cls 0 _ ((quotient G X).obj.d_to0_invariants x')
    (c.extn.obj.to0 (0, x)) rfl (M.obj.to1 (c.z x)) ?_
  change c.extn.obj.to1 (c.insert.hom.Z1 (c.z x)) = c.extn.obj.cochains.d 0 1 _
  rw [c.extn.obj.d_to0]
  exact congrArg c.extn.obj.to1 e.symm

def aff : (src X).obj ⟶ M.obj.cochains.X 1 :=
  ConcreteCategory.ofHom (M.obj.to1.comp c.zLin)

lemma aff_closed : c.aff ≫ M.obj.cochains.d 1 (1+1) = 0 :=
  ConcreteCategory.hom_ext _ _ fun x => M.obj.d_to1 (c.z x)

lemma aff_cls : M.obj.cochains.clsHom 1 c.aff c.aff_closed = c.cls := by
  apply ConcreteCategory.hom_ext
  intro x
  rw [clsHom_apply]
  rfl

/-- Right homogeneous representative. -/
def cochain : (src X).obj ⟶ M.obj.homogeneous.X 1 :=
  c.aff ≫ M.obj.homogeneousIso.hom.f 1

lemma cochain_closed : c.cochain ≫ M.obj.homogeneous.d 1 (1+1) = 0 :=
  cycleHom_map M.obj.cochains 1 M.obj.homogeneousIso.hom _ c.aff_closed

lemma cochain_cls :
    M.obj.homogeneous.clsHom 1 c.cochain c.cochain_closed ≫
      homologyMap (M.obj.ambientRes (ContinuousMonoidHom.id G)) 1 =
        c.cls := by
  rw [← c.aff_cls, clsHom_homologyMap]
  apply clsHom_congr
  rw [cochain, CRep.ambientRes_id, Category.assoc, ← comp_f, Iso.hom_inv_id, id_f,
    Category.comp_id]

lemma cochain_apply (x : X) (g : Fin 2 → G) :
    (c.cochain x).val g = M.obj.ρ (g 0)⁻¹ (c.z x (g 0 * (g 1)⁻¹)) :=
  CRep.homogenize_apply (n := 1) (M.obj.to1 (c.z x)) g

/- The evaluation of the homogeneous cochain indeed gives a representative
of the corresponding class via alpha. -/
lemma cochain_eval {C : Type*} [Category* C] [Abelian C]
    (W : ModuleCat.{0} ℤ ⥤ C) [PreservesFiniteLimits W] [PreservesFiniteColimits W]
    {Y : CochainComplex C ℤ}
    (eval : (W.mapHomologicalComplex _).obj M.obj.homogeneous ⟶ Y)
    (alpha : W.obj (M.obj.H 1) ⟶ Y.homology 1)
    (fac : W.map (homologyMap (M.obj.ambientRes (ContinuousMonoidHom.id G)) 1) ≫ alpha =
      overH W eval 1) :
    W.map c.cls ≫ alpha =
      Y.clsHom 1 (W.map c.cochain ≫ eval.f 1)
        (cycleHom_over W eval 1 _ c.cochain_closed) := by
  rw [← c.cochain_cls, W.map_comp, Category.assoc, fac, map_clsHom_overH]

end

section Label

variable {K : Type} [Field K] [NumberField K] [Places K]
    {S : Finset Nat.Primes}
    (A : Atlas K S) {M : FRep (GalS K S)} (c : Column M X)
    {F : Finset ℝ} {i : ℝ} {e : Fin 2 → ℝ}
    {p : Paint}

/-- Edge formula, as a piecewise coefficient action. -/
def value (F : Finset ℝ) (i : ℝ) (e : Fin 2 → ℝ) (p : Paint) :
    src X ⟶ M.ab :=
  ⟨c.cochain ≫ (A.M M).listen F i (j := 1) e p⟩

variable (hi : i ∈ F) (he : ∀ k, e k ∈ F)

include hi he in
lemma label : (Node.glob S).Label F (c.value A F i e) := by
  have h (x : (src X).obj) : (Node.glob S).Label F (fun p => (c.value A F i e p).hom x) :=
    (A.M M).label_listen (j := 1) hi he (c.cochain x)
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).mpr fun p =>
    (Filter.eventually_all.mpr (fun x => (h x).lc.eventually_eq p)).mono
      fun _ => FAb.hom_ext, fun hp => FAb.hom_ext fun x => (h x).eq_of hp⟩

lemma value_miss (h : ¬ A.glob.Hit F p) :
    c.value A F i e p = 0 := by
  apply finiteAb.hom_ext
  change c.cochain ≫ _ = 0
  rw [(A.M M).listen_miss i e h]
  exact comp_zero

include hi he in
lemma value_apply (x : X) {g : ℝ → GalS K S} (h : A.glob.Tags F p g) :
    (c.value A F i e p).hom x =
      M.obj.ρ (g i * (g (e 0))⁻¹) (c.z x (g (e 0) * (g (e 1))⁻¹)) := by
  rw [map_mul]
  change (A.M M).listen _ _ (j := 1) _ _ (c.cochain x) = _
  rw [(A.M M).listen_tags hi he h]
  exact congrArg (M.obj.ρ (g i)) (c.cochain_apply x (g ∘ e))

/-- Label value in **first-vertex coordinates**; coefficients independent of
common right translate of g. -/
lemma value_first {g : ℝ → GalS K S} (h : A.glob.Tags F p g)
    (he : ∀ k, e k ∈ F) (x : X) :
    (c.value A F (e 0) e p).hom x =
      c.z x (g (e 1) * (g (e 0))⁻¹)⁻¹ := by
  rw [c.value_apply A (he 0) he x h, mul_inv_cancel, map_one, mul_inv_rev, inv_inv]
  rfl

end Label

open Formal
variable
    {C : P4.Context}

variable {K : Type} [Field K] [NumberField K] [Places K]
    {S : Finset Nat.Primes}
    (A : Atlas K S) (D : Sheet C) (J : Finset ℝ)
    {M : FRep (GalS K S)} (c : Column M X)

/- Meromorphic evaluation of a column, via its cochain
or equivalently via alpha; also via boundary. -/

/-- Explicit cycle representative. -/
def chain : D.PW.obj (src X).obj ⟶ (A.mero D J M).X 1 :=
  D.PW.map c.cochain ≫ (A.meroEval D J M).f 1

lemma chain_closed : c.chain A D J ≫ (A.mero D J M).d 1 (1+1) = 0 :=
  cycleHom_over D.PW (A.meroEval D J M) _ _ c.cochain_closed

def image : D.PW.obj (src X).obj ⟶ (A.mero D J M).homology 1 :=
  D.PW.map c.cls ≫ A.meroAlpha D J M 1

lemma chain_image : (A.mero D J M).clsHom 1 (c.chain A D J) (c.chain_closed A D J) =
    c.image A D J :=
  (c.cochain_eval D.PW (A.meroEval D J M) _ (A.meroAlpha_fac D J M 1)).symm

variable (X) in
def boundarySource : D.PW.obj (src X).obj ⟶ (A.mero D J (quotient _ X)).homology 0 :=
  D.PW.map (invts _ X) ≫ A.meroAlpha D J (quotient _ X) 0

lemma image_δ : boundarySource X A D J ≫ (A.mero_isSES D J c.ses).δ 0 = c.image A D J := by
  rw [boundarySource, Category.assoc, A.meroAlpha_δ D J c.ses, ← Category.assoc,
    ← Functor.map_comp, c.invts_δ]
  rfl

/-- Read any edge of the representative. Evaluate in the ordinary
sections (the sector is a summand): raw restriction for source
coefficients along the star (tap to the window), followed by a
piecewise coefficient action. The action is given by `Column.value_apply`.
`e` is the ordered pair of vertices, in our descending order. -/
theorem chain_edge (s : Faces J) (h : s.val.card = 2)
    (a : Wheel C (.glob S)) (ha : s.val ⊆ a.val.face) :
    let e := FaceRead.vertices s.val h
    c.chain A D J ≫
      faceCochain.π (-1) J ((A.M M).faces D) 1 s ≫
      (A.M M).proj D a ha ≫
      Pro.const.map ((A.M M).transport.split (D.venue _) a).ι =
        Pro.const.map (D.tap a (src X) ≫
          (D.venue _).act a (c.value A a.val.face a.val.root e)) := by
  intro e
  have he k : e k ∈ a.val.face := ha (FaceRead.mem s.val h k)
  rw [chain, Category.assoc]
  refine (congrArg (_ ≫ ·)
    ((A.M M).eval_proj_assoc (j := 1) D J s h a ha _)).trans ?_
  change Pro.const.map (D.W.map c.cochain) ≫ _ = _
  erw [← Functor.map_comp, ← Functor.map_comp, (A.M M).read_ι D]
  apply congrArg Pro.const.map
  apply EW.ext
  intro x
  rw [EW.gen_map_assoc]
  exact D.gen_emit_test a ((A.M M).label_listen (j := 1) a.val.root_mem he)
    (c.cochain x) x (c.label A a.val.root_mem he) (fun _ => rfl)

/- Same formulas in formal convention. -/

def chainF : (D.PWC .f).obj (src X).obj ⟶ (A.meroC .f D J M).X 1 :=
  (D.PWC .f).map c.cochain ≫ (A.meroEvalC .f D J M).f 1

lemma chain_closedF : c.chainF A D J ≫ (A.meroC .f D J M).d 1 (1+1) = 0 :=
  cycleHom_over (D.PWC .f) (A.meroEvalC .f D J M) _ _ c.cochain_closed

def imageF : (D.PWC .f).obj (src X).obj ⟶ (A.meroC .f D J M).homology 1 :=
  (D.PWC .f).map c.cls ≫ A.meroAlphaC .f D J M 1

lemma chain_imageF : (A.meroC .f D J M).clsHom 1 (c.chainF A D J) (c.chain_closedF A D J) =
    c.imageF A D J :=
  (c.cochain_eval (D.PWC .f) (A.meroEvalC .f D J M) _ (A.meroAlpha_facC .f D J M 1)).symm

variable (X) in
def boundarySourceF : (D.PWC .f).obj (src X).obj ⟶ (A.meroC .f D J (quotient _ X)).homology 0 :=
  (D.PWC .f).map (invts _ X) ≫ A.meroAlphaC .f D J (quotient _ X) 0

lemma image_δF : boundarySourceF X A D J ≫ (A.mero_isSESC .f D J c.ses).δ 0 = c.imageF A D J := by
  rw [boundarySourceF, Category.assoc, A.meroAlpha_δC .f D J c.ses, ← Category.assoc,
    ← Functor.map_comp, c.invts_δ]
  rfl

theorem chain_edgeF (s : Faces J) (h : s.val.card = 2)
    (a : Wheel C (.glob S)) (ha : s.val ⊆ a.val.face) :
    let e := FaceRead.vertices s.val h
    c.chainF A D J ≫
      faceCochain.π (-1) J ((A.M M).facesC .f D) 1 s ≫
      (A.M M).projC .f D a ha ≫
      Pro.const.map ((A.M M).transport.split (D.venueC .f _) a).ι =
        Pro.const.map ((D.tap_maps a (src X)).child .f ≫
          (D.venueC .f _).act a (c.value A a.val.face a.val.root e)) := by
  intro e
  have he k : e k ∈ a.val.face := ha (FaceRead.mem s.val h k)
  rw [chainF, Category.assoc]
  refine (congrArg (_ ≫ ·)
    ((A.M M).eval_projC_assoc .f (j := 1) D J s h a ha _)).trans ?_
  change Pro.const.map ((D.WC .f).map c.cochain) ≫ _ = _
  erw [← Functor.map_comp, ← Functor.map_comp, (A.M M).read_ιC .f D]
  apply congrArg Pro.const.map
  apply EW.ext
  intro x
  rw [EW.gen_map_assoc]
  exact (A.M M).gen_emitC .f D a e he
    (c.cochain x) x (c.label A a.val.root_mem he) (fun _ => rfl)

end Column
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.MarkRead
