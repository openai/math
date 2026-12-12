import OAI.CategoryTheory.DG.DGCat.Pushouts
import OAI.CategoryTheory.FilteredDG.CellFactorization

/-!
The associated graded of a cell attachment is obtained by attaching cells along the leading terms of
their boundaries.
-/

/-! ## Coefficient calculation -/

namespace OAI.CategoryTheory.FilteredDG

noncomputable section

open DG BigradedDG.Subquotient

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open OAI.Algebra.BigradedComplex BigradedDG DGCat

set_option backward.isDefEq.respectTransparency false

variable {R : Type} [AddCommGroup R] [Module ℂ R]

namespace Convolution

def Bound (n : ℕ) (x : ℕ → R) : Prop :=
  ∀ m, n < m → x m = 0

def pairs (k n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (n+1)) ×ˢ Finset.range (n+1)).filter fun p =>
    p.1 + (k + p.2) = n

lemma mem_pairs {k n} {p : ℕ × ℕ} :
    p ∈ pairs k n ↔ p.1 + (k + p.2) = n := by
  simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

variable {S T : Type} [AddCommGroup S] [AddCommGroup T] [Module ℂ S] [Module ℂ T]
  (k : ℕ) (p : R →ₗ[ℂ] S →ₗ[ℂ] T)

def join : (ℕ → R) →ₗ[ℂ] (ℕ → S) →ₗ[ℂ] (ℕ → T) where
  toFun x := LinearMap.pi fun n =>
    ∑ ij ∈ pairs k n, (p (x ij.1)).comp (LinearMap.proj ij.2)
  map_add' x y := by
    apply LinearMap.ext; intro z
    funext n
    simp [LinearMap.sum_apply, Finset.sum_add_distrib]
  map_smul' c x := by
    apply LinearMap.ext; intro z
    funext n
    simp [LinearMap.sum_apply, Finset.smul_sum]

lemma join_apply x y n :
    join k p x y n = ∑ ij ∈ pairs k n, p (x ij.1) (y ij.2) :=
  LinearMap.sum_apply ..

variable {x : ℕ → R} {y : ℕ → S} {u v : ℕ} (hx : Bound u x) (hy : Bound v y)
include hx hy

lemma zero {i j} (h : u < i ∨ v < j) : p (x i) (y j) = 0 := by
  rcases h with h|h
  · rw [hx _ h, map_zero, LinearMap.zero_apply]
  · rw [hy _ h, map_zero]

lemma bound : Bound (u+(k+v)) (join k p x y) := by
  intro m h
  rw [join_apply]
  refine Finset.sum_eq_zero fun ij e => zero p hx hy ?_
  rw [mem_pairs] at e
  omega

lemma top : join k p x y (u+(k+v)) = p (x u) (y v) := by
  rw [join_apply]
  refine Finset.sum_eq_single_of_mem (u, v) (mem_pairs.mpr rfl)
    fun ij e ne => zero p hx hy ?_
  rw [mem_pairs] at e
  by_contra! h
  exact ne (Prod.ext (by simp; omega) (by simp; omega))

end Convolution

namespace WeightFiltration

variable {X : Cochain} (P : WeightFiltration X)

def extendLead : X →ₗ[ℂ] (ℕ → P.gr) :=
  LinearMap.pi fun n =>
    (LinearMap.exists_extend (p := P.F n) (P.lead n).map).choose

lemma extendLead_eq (n x hx) : P.extendLead x n = P.leadingTerm n x hx :=
  DFunLike.congr_fun
    (LinearMap.exists_extend (p := P.F n) (P.lead n).map).choose_spec ⟨x, hx⟩

lemma bound {n x} (hx : x ∈ P.F n) : Convolution.Bound n (P.extendLead x) := by
  intro m h
  rw [P.extendLead_eq m _ (P.F_mono h.le hx), leadingTerm_zero]
  exact P.below_of_lt h hx

lemma exists_linear (p : X →ₗ[ℂ] (ℕ → R))
    (h : ∀ n x, x ∈ P.F n → Convolution.Bound n (p x)) :
    ∃ q : P.gr →ₗ[ℂ] R, ∀ n x hx, q (P.leadingTerm n x hx) = p x n := by
  let s (n) : P.layer n →ₗ[ℂ] R :=
    (P.lower n).σ.liftQ
      ((LinearMap.proj n).comp (p.comp (P.stage n).inclusion.map))
      (by
        intro x hx
        change p x.val n = 0
        cases n with
        | zero => rw [show x.val = 0 from hx,map_zero]; rfl
        | succ n => exact h n _ hx _ (Nat.lt_succ_self n))
  let c := isColimitCofanMkObjOfIsColimit Chains.vectors _ _ (DGCat.Subcomplexes.sigmaCofan P.layer)
  let l (n) : Chains.vectors.obj (P.layer n) ⟶ ModuleCat.of ℂ R :=
    ModuleCat.ofHom (s n)
  refine ⟨(Cofan.IsColimit.desc c l).hom, fun n x hx => ?_⟩
  exact ConcreteCategory.congr_hom (Cofan.IsColimit.fac c l n)
    ((P.lower n).projection ⟨x, hx⟩)

end WeightFiltration

end

noncomputable section

open DG BigradedDG.Subquotient

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open OAI.Algebra.BigradedComplex BigradedDG DGCat

namespace FilteredCells

open FilteredCat

set_option backward.isDefEq.respectTransparency false

variable {A : FilteredCat GradingBounds.full} (C : FilteredCells A)

abbrev associatedGr := grTotal GradingBounds.full

/-- Cells attaching along leading coefficients. -/
abbrev gradedCells : AttachingCells (associatedGr.obj A) where
  I := C.I
  src := C.src
  tgt := C.tgt
  deg := C.deg
  attachingCycle i := (A.filtration _ _).leadingTerm (C.level i) (C.attachingCycle i) (C.boundary_mem i)
  attachingCycle_gr i := ((A.filtration _ _).lead (C.level i)).preservesDegree
    ((mem_grading_iff _).mpr (show (⟨C.attachingCycle i, C.boundary_mem i⟩ :
      ((A.filtration _ _).stage (C.level i)).S).val ∈ (A.underlying.homComplex _ _).G _
      from C.attachingCycle_gr i))
  attachingCycle_closed i := by
    let P := A.filtration (C.src i) (C.tgt i)
    let n := C.level i
    let z : (P.stage n).S := ⟨_, C.boundary_mem i⟩
    have dz : (P.stage n).S.d z = 0 := Subtype.ext (C.attachingCycle_closed i)
    exact ((P.lead n).comm z).symm.trans (by rw [dz, map_zero])

abbrev gradedGenerator (i : C.I) :
    (associatedGr.obj C.attachmentCat).homComplex (C.src i) (C.tgt i) :=
  (C.filtration _ _).leadingTerm (C.level i) (C.gen i) (C.gen_mem i)

lemma map_generatedStage (a b n x hx) :
    (associatedGr.map C.inclusion).map a b ((A.filtration a b).leadingTerm n x hx) =
      (C.filtration a b).leadingTerm n (C.includeHom x) (GeneratedStage.of_base x hx) :=
  (C.inclusion.filteredMap a b).gr_leadingTerm ..

/-- Comparison to the grading of the attachment. -/
abbrev compare : C.gradedCells.attach ⟶ associatedGr.obj C.attachmentCat :=
  C.gradedCells.lift (associatedGr.map C.inclusion) C.gradedGenerator
    (fun i => ((C.filtration _ _).lead (C.level i)).preservesDegree
      ((mem_grading_iff _).mpr (show (⟨C.gen i, C.gen_mem i⟩ :
        ((C.filtration _ _).stage (C.level i)).S).val ∈
          (C.attach.homComplex _ _).G _ from C.gen_gr i)))
    (fun i => by
      let P := C.filtration (C.src i) (C.tgt i)
      let n := C.level i
      let z : (P.stage n).S := ⟨_, C.gen_mem i⟩
      exact ((P.lead n).comm z).symm.trans (Eq.trans
        (congrArg (P.lead n)
          (show (P.stage n).S.d z = ⟨_, GeneratedStage.of_base _ (C.boundary_mem i)⟩ from
            Subtype.ext (C.d_gen i)))
        (C.map_generatedStage _ _ _ _ (C.boundary_mem i)).symm))

lemma incl_compare : C.gradedCells.incl ≫ C.compare = associatedGr.map C.inclusion :=
  C.gradedCells.lift_ι ..

lemma compare_bottom (a b x) :
    C.compare.map a b (C.gradedCells.includeHom x) = (associatedGr.map C.inclusion).map a b x :=
  C.gradedCells.lift_map ..

lemma compare_gen (i : C.I) :
    C.compare.map _ _ (C.gradedCells.gen i) = C.gradedGenerator i :=
  C.gradedCells.lift_gen ..

abbrev appendGenerator {a b : A.Obj} (i : C.I) :
    (A.filtration (C.tgt i) b).gr →ₗ[ℂ]
      (C.filtration a (C.src i)).gr →ₗ[ℂ] (C.filtration a b).gr :=
  let T := associatedGr.obj C.attachmentCat
  (((T.comp a (C.tgt i) b).e.comp ((associatedGr.map C.inclusion).map _ _).map).flip.comp
    ((T.comp a (C.src i) (C.tgt i)).e (C.gradedGenerator i))).flip

lemma compare_cons {a b} (i : C.I) (y : (A.filtration (C.tgt i) b).gr)
    (w : C.gradedCells.attach.homComplex a (C.src i)) :
    C.compare.map a b (C.gradedCells.cons i y w) =
      C.appendGenerator i y (C.compare.map _ _ w) := by
  erw [AttachingCells.cons_apply, C.compare.map_comp, C.compare.map_comp,
    compare_bottom, compare_gen]
  rfl

lemma appendGenerator_leadingTerm {a b} (i : C.I) (u v y z)
    (hy : y ∈ (A.filtration (C.tgt i) b).F u)
    (hz : C.GeneratedStage a (C.src i) v z) :
    C.appendGenerator i ((A.filtration _ _).leadingTerm u y hy)
      ((C.filtration _ _).leadingTerm v z hz) =
      (C.filtration a b).leadingTerm (u+(C.level i+v)) (C.cons i y z)
        (GeneratedStage.cons i u v le_rfl hy hz) := by
  exact (congrArg₂ (fun r s => (Grade.comp C.attachmentCat a (C.tgt i) b).e r s)
    (C.map_generatedStage _ _ _ _ hy)
    (Grade.comp_leadingTerm C.attachmentCat a (C.src i) (C.tgt i) _ v _ z (C.gen_mem i) hz)).trans
      (Grade.comp_leadingTerm C.attachmentCat ..)

end FilteredCells

end

/-! ## Letter coefficients -/

noncomputable section

open DG BigradedDG.Subquotient

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open OAI.Algebra.BigradedComplex BigradedDG DGCat

namespace FilteredCells

open Convolution

set_option backward.isDefEq.respectTransparency false

variable {A : FilteredCat GradingBounds.full} (C : FilteredCells A)

abbrev GradedHom (a b : A.Obj) := C.gradedCells.attach.homComplex a b

structure CoefficientSystem (a : A.Obj) where
  coefficients : ∀ b, C.attach.homComplex a b →ₗ[ℂ] (ℕ → C.GradedHom a b)
  coefficients_base : ∀ b y n, coefficients b (C.includeHom y) n =
    C.gradedCells.includeHom ((A.filtration a b).extendLead y n)
  cons : ∀ b (i : C.I) y z, coefficients b (C.cons i y z) =
    join (C.level i) (C.gradedCells.cons i) ((A.filtration (C.tgt i) b).extendLead y) (coefficients _ z)

lemma coefficientSystem (a : A.Obj) : Nonempty (C.CoefficientSystem a) := by
  let f (b) : A.underlying.homComplex a b →ₗ[ℂ] (ℕ → C.GradedHom a b) :=
    LinearMap.pi fun n => C.gradedCells.includeHom.comp ((LinearMap.proj n).comp (A.filtration a b).extendLead)
  obtain ⟨p, pf, pg⟩ := C.word_rec (fun b => ℕ → C.GradedHom a b) a f
    (fun b i => (join (C.level i) (C.gradedCells.cons i)).comp (A.filtration (C.tgt i) b).extendLead)
  exact ⟨p, fun b y n => congrFun (pf b y) n, pg⟩

namespace CoefficientSystem

variable {C} {a : A.Obj} (L : C.CoefficientSystem a)

lemma bounds {b n x} (h : C.GeneratedStage a b n x) : Bound n (L.coefficients b x) := by
  induction h with
  | @of_base b n y hy =>
    intro m hm
    rw [L.coefficients_base, (A.filtration a b).bound hy _ hm, map_zero]
  | @cons b n i p q y z w hy _ ih =>
    rw [L.cons]
    intro m hm
    exact bound _ _ ((A.filtration _ _).bound hy) ih m (lt_of_le_of_lt w hm)
  | add _ _ hx hy =>
    intro m hm
    rw [map_add, Pi.add_apply, hx m hm, hy m hm, add_zero]

def toGradedAttachment (b : A.Obj) : (C.filtration a b).gr →ₗ[ℂ] C.GradedHom a b :=
  ((C.filtration a b).exists_linear (L.coefficients b) (fun _ _ => L.bounds)).choose

lemma leadingTerm (b n x hx) :
    L.toGradedAttachment b ((C.filtration a b).leadingTerm n x hx) = L.coefficients b x n :=
  ((C.filtration a b).exists_linear (L.coefficients b) (fun _ _ => L.bounds)).choose_spec ..

lemma toGradedAttachment_map (b) (y : (A.filtration a b).gr) :
    L.toGradedAttachment b ((associatedGr.map C.inclusion).map a b y) =
      C.gradedCells.includeHom y := by
  induction y using (A.filtration a b).gr_induction with
  | zero => erw [CochainMap.map_zero,map_zero,map_zero]
  | add _ _ hx hy => erw [CochainMap.map_add,map_add,hx,hy,map_add]
  | lc n y hy =>
    erw [C.map_generatedStage a b n y hy, L.leadingTerm, L.coefficients_base,
        (A.filtration a b).extendLead_eq n y hy]

lemma toGradedAttachment_appendGenerator (b) (i : C.I) (y : (A.filtration (C.tgt i) b).gr)
    (w : (C.filtration a (C.src i)).gr) :
    L.toGradedAttachment b (C.appendGenerator i y w) = C.gradedCells.cons i y
      (L.toGradedAttachment _ w) := by
  induction y using (A.filtration _ _).gr_induction with
  | zero => rw [map_zero,LinearMap.zero_apply,map_zero,map_zero,LinearMap.zero_apply]
  | add _ _ hx hy =>
    erw [map_add, LinearMap.add_apply, map_add, hx, hy, map_add, LinearMap.add_apply]
  | lc u y hy =>
    induction w using (C.filtration _ _).gr_induction with
    | zero => rw [map_zero,map_zero,map_zero,map_zero]
    | add _ _ hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
    | lc v z hz =>
      refine (congrArg (L.toGradedAttachment b) (C.appendGenerator_leadingTerm i u v y z hy
            hz)).trans ?_
      refine (L.leadingTerm ..).trans ?_
      refine Eq.trans ?_ (congrArg (C.gradedCells.cons i
            ((A.filtration (C.tgt i) b).leadingTerm u y hy))
        (L.leadingTerm (C.src i) v z hz)).symm
      refine (congrFun (L.cons b i y z) _).trans ?_
      exact (Convolution.top _ _ ((A.filtration _ _).bound hy)
        (L.bounds (show C.GeneratedStage a (C.src i) v z from hz))).trans
          (congrArg (fun t => C.gradedCells.cons i t (L.coefficients _ z v))
            ((A.filtration _ _).extendLead_eq u y hy))

lemma left (b) (x : C.GradedHom a b) :
    L.toGradedAttachment b (C.compare.map a b x) = x := by
  induction b, x using C.gradedCells.word_induction a with
  | old => erw [C.compare_bottom, L.toGradedAttachment_map]
  | cons _ _ _ _ h => erw [C.compare_cons, L.toGradedAttachment_appendGenerator,h]
  | add _ _ _ hx hy => erw [CochainMap.map_add,map_add,hx,hy]

end CoefficientSystem

abbrev image (a b) : Submodule ℂ (C.filtration a b).gr :=
  LinearMap.range (C.compare.map a b).map

lemma mem_leadingTerm {a b n w} (h : C.GeneratedStage a b n w) :
    (C.filtration a b).leadingTerm n w h ∈ C.image a b := by
  induction h with
  | @of_base b n y hy =>
    exact ⟨C.gradedCells.includeHom ((A.filtration a b).leadingTerm n y hy),
      (C.compare_bottom ..).trans (C.map_generatedStage a b n y hy)⟩
  | @add b n x y hx hy ih jh =>
    have e := map_add ((C.filtration a b).lead n) ⟨x, hx⟩ ⟨y, hy⟩
    exact (congrArg (· ∈ C.image a b) e).mpr ((C.image a b).add_mem ih jh)
  | @cons b n i p q y z e hy hz ih =>
    rcases lt_or_eq_of_le e with e|e
    · rw [((C.filtration a b).leadingTerm_zero _).mpr
        ((C.filtration a b).below_of_lt e (GeneratedStage.cons i p q le_rfl hy hz))]
      exact zero_mem _
    · subst n
      obtain ⟨t, r⟩ := ih
      let x := (A.filtration (C.tgt i) b).leadingTerm p y hy
      exact ⟨C.gradedCells.cons i x t, (C.compare_cons i x t).trans
        ((congrArg (C.appendGenerator i x) r).trans (C.appendGenerator_leadingTerm i p q y z hy hz))⟩

lemma mem_image {a b} (x : (C.filtration a b).gr) : x ∈ C.image a b := by
  induction x using (C.filtration a b).gr_induction with
  | zero => exact zero_mem _
  | add _ _ hx hy => exact add_mem hx hy
  | lc _ _ hx => exact C.mem_leadingTerm hx

instance : IsIso C.compare := by
  refine DGCat.iso_of _ Function.bijective_id ?_
  rintro a b _ _ rfl rfl
  obtain ⟨L⟩ := C.coefficientSystem a
  exact (Chains.iso_iff _).mpr
    ⟨Function.LeftInverse.injective (L.left b), fun x => C.mem_image x⟩

def moveAttach {E : Type 1} [Category.{0} E] {K : CellGenerators E} {X Y : E}
    {I : Type} {b : I → K.boundaries.obj X} (T : K.Attachment b)
    (i : T.obj ⟶ Y) [IsIso i] (j : X ⟶ Y)
    (e : T.ι ≫ i = j) : K.Attachment b where
  obj := Y
  ι := j
  gen a := K.disks.map i (T.gen a)
  boundary a := by rw [CellGenerators.boundary_map,T.boundary,← Functor.map_comp_apply,e]
  lift f x h := by
    obtain ⟨g, p, q⟩ := T.lift f x h
    exact ⟨inv i ≫ g,by rw [← e,Category.assoc,IsIso.hom_inv_id_assoc,p],
      fun a => by erw [← Functor.map_comp_apply,IsIso.hom_inv_id_assoc,q]⟩
  ext h k := by
    apply (cancel_epi i).mp
    refine T.ext ?_ (fun a => ?_)
    · rw [← Category.assoc, e, ← Category.assoc, e, h]
    · simpa only [Functor.map_comp_apply] using k a

abbrev gradedAttachment : DGCat.cellGenerators.Attachment C.gradedCells.boundary :=
  moveAttach C.gradedCells.attachment C.compare _ C.incl_compare

lemma cof_gr : cof DG.DGCat (associatedGr.map C.inclusion) := by
  rw [DGCat.cof_eq]
  exact C.gradedAttachment.llp

variable {B : FilteredCat GradingBounds.full} (f : A ⟶ B)

lemma push_gradedGenerator (i : C.I) :
    (associatedGr.map (C.push f)).map _ _ (C.gradedGenerator i) = (C.over f).gradedGenerator i :=
  (((C.push f).filteredMap _ _).gr_leadingTerm _ _ (C.gen_mem i)).trans
    (((C.over f).filtration _ _).leadingTerm_congr rfl (C.push_gen f i) ..)

lemma push_gr :
    IsPushout (associatedGr.map f) (associatedGr.map C.inclusion)
      (associatedGr.map (C.over f).inclusion) (associatedGr.map (C.push f)) := by
  refine C.gradedAttachment.push _ (C.over f).gradedAttachment _ (fun i => ?_)
    ((associatedGr.map_comp ..).symm.trans ((congrArg associatedGr.map (C.inclusion_push f).symm).trans
      (associatedGr.map_comp ..))) (fun i => ?_)
  · symm
    exact DGCat.Boundary.map_mk _ rfl rfl ((f.filteredMap _ _).gr_leadingTerm _ _
        (C.boundary_mem i))
  · exact DGCat.Disk.mk_congr
      ((congrArg ((associatedGr.map (C.push f)).map (C.src i) (C.tgt i)) (C.compare_gen i)).trans
        ((C.push_gradedGenerator f i).trans ((C.over f).compare_gen i).symm))

end FilteredCells

end

/-! ## Coproduct formulas -/

noncomputable section

open DG BigradedDG.Subquotient

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open OAI.Algebra.BigradedComplex BigradedDG DGCat

set_option backward.isDefEq.respectTransparency false

variable {I : Type}

open DG.DGCat

/-- Detect coproducts via fibers. -/
def coproductTest {F : Discrete I ⥤ DG.DGCat} (s : Cocone F)
    (ho : IsColimit (DGCat.objs.mapCocone s))
    (diag : ∀ i {a b x y} (ha : (s.ι.app i).obj a = x) (hb : (s.ι.app i).obj b = y),
      IsIso (on _ ha hb))
    (off : ∀ {i j}, i ≠ j → ∀ {a b x y}, (s.ι.app i).obj a = x →
      (s.ι.app j).obj b = y → Subsingleton (s.pt.homComplex x y)) :
    IsColimit s := by
  let t := colimit.cocone F
  let h : IsColimit t := colimit.isColimit F
  let f := h.desc s
  have e : DGCat.objs.map f =
      ((isColimitOfPreserves DGCat.objs h).coconePointUniqueUpToIso ho).hom :=
    (isColimitOfPreserves DGCat.objs h).uniq (DGCat.objs.mapCocone s)
      (DGCat.objs.map f) (fun i => congrArg (fun g => DGCat.objs.map g) (h.fac s i))
  have ig : IsIso (DGCat.objs.map f) := by rw [e]; infer_instance

  have : IsIso f := by
    refine iso_of f ((isIso_iff_bijective (DGCat.objs.map f)).mp ig) ?_
    intro x y _ _ hx hy
    obtain ⟨i, a, ha⟩ := lift_obj h x
    obtain ⟨j, b, hb⟩ := lift_obj h y
    have hx' := (obj_congr (h.fac s i).symm a).trans ((congrArg f.obj ha).trans hx)
    have hy' := (obj_congr (h.fac s j).symm b).trans ((congrArg f.obj hb).trans hy)
    by_cases d : i = j
    · subst j
      have : IsIso (on _ ha hb ≫ on f hx hy) := by
        erw [on_comp, on_congr (h.fac s i) _ _ hx' hy']
        exact diag ..
      have := coproduct_iso h i ha hb
      exact IsIso.of_isIso_comp_left (on _ ha hb) _
    · have := off d hx' hy'
      have := coproduct_zero h i d ha hb
      exact (Chains.iso_iff _).mpr ⟨fun _ _ _ => Subsingleton.elim ..,
        fun _ => ⟨0, Subsingleton.elim ..⟩⟩
  exact h.ofPointIso

variable {X Y : Cochain}

lemma WeightFiltration.subsingleton_gr [Subsingleton X] (P : WeightFiltration X) :
    Subsingleton P.gr := by
  have h (x : P.gr) : x = 0 := by
    induction x using P.gr_induction with
    | zero => rfl
    | add _ _ hx hy => rw [hx,hy,add_zero]
    | lc n x hx => exact (P.leadingTerm_zero hx).mpr (by rw [Subsingleton.elim x 0]; exact zero_mem _)
  exact ⟨fun x y => (h x).trans (h y).symm⟩

namespace PreservesFiltration

variable {P : WeightFiltration X} {Q : WeightFiltration Y}
  {f : X ⟶ Y} {g : Y ⟶ X} (p : PreservesFiltration P Q f) (q : PreservesFiltration Q P g)

lemma gr_left (e : f ≫ g = 𝟙 _) : p.gr ≫ q.gr = 𝟙 _ := by
  refine DFunLike.ext _ _ fun x => ?_
  change q.gr (p.gr x) = x
  induction x using P.gr_induction with
  | zero => rw [map_zero,map_zero]
  | add _ _ hx hy => rw [map_add,map_add,hx,hy]
  | lc n x hx =>
    rw [gr_leadingTerm, gr_leadingTerm]
    exact P.leadingTerm_congr rfl (Chains.app_eq x e) ..

include q in
lemma iso_gr [IsIso f] (e : f ≫ g = 𝟙 _) : IsIso p.gr :=
  ⟨q.gr, p.gr_left q e, q.gr_left p
    ((cancel_epi f).mp (by rw [← Category.assoc,e,Category.id_comp,Category.comp_id]))⟩

end PreservesFiltration

namespace FilteredCat

namespace BinaryCoproduct

variable (A B : FilteredCat GradingBounds.full)

abbrev filtration :
    (a b : A.Obj ⊕ B.Obj) → WeightFiltration ((coprodCat A.underlying B.underlying).homComplex a b)
  | .inl a, .inl b => A.filtration a b
  | .inr a, .inr b => B.filtration a b
  | _,_ => WeightFiltration.constant _

abbrev sum : FilteredCat GradingBounds.full where
  underlying := coprodCat A.underlying B.underlying
  filtration := filtration A B
  weightOperator_comp := by
    rintro (_|_) (_|_) (_|_) x y
    · exact A.weightOperator_comp x y
    case inr.inr.inr => exact B.weightOperator_comp x y
    all_goals exact map_zero _
  weightOperator_unit := by rintro (_|_); exacts [A.weightOperator_unit _,B.weightOperator_unit _]
  comp_mem := by
    rintro (_|_) (_|_) (_|_) m n x y hx hy
    · exact A.comp_mem hx hy
    case inr.inr.inr => exact B.comp_mem hx hy
    all_goals exact zero_mem _
  unit_mem := by rintro (_|_); exacts [A.unit_mem _,B.unit_mem _]
  fits _ _ := ⟨fun _ h => (h (Set.mem_univ _)).elim, fun _ e => by cases e⟩

abbrev inl : A ⟶ sum A B := ⟨Coproduct.inl .., fun _ _ => PreservesFiltration.id _⟩

abbrev inr : B ⟶ sum A B := ⟨Coproduct.inr .., fun _ _ => PreservesFiltration.id _⟩

end BinaryCoproduct

variable {F : Discrete I ⥤ FilteredCat GradingBounds.full} {s : Cocone F}

lemma cop_gr_iso (h : IsColimit s) (i)
    {a b x y} (hx : (s.ι.app i).underlying.obj a = x) (hy : (s.ι.app i).underlying.obj b = y) :
    IsIso (filteredMap_on _ hx hy).gr := by
  classical
  subst x y
  let leg (j) : F.obj j ⟶ BinaryCoproduct.sum (F.obj i) s.pt :=
    if w : i = j then eqToHom (congrArg F.obj w.symm) ≫ BinaryCoproduct.inl ..
    else s.ι.app j ≫ BinaryCoproduct.inr ..
  let d : Cocone F := ⟨_, Discrete.natTrans (fun j => leg j)⟩
  let p := h.desc d
  have e : (s.ι.app i).underlying ≫ p.underlying = Coproduct.inl .. := by
    have w : s.ι.app i ≫ p = leg i := h.fac d i
    simp only [leg, dite_eq_left, eqToHom_refl, Category.id_comp] at w
    exact congrArg Map.underlying w
  have t (z) : p.underlying.obj ((s.ι.app i).underlying.obj z) = Sum.inl z := obj_congr e z
  have : IsIso (on (s.ι.app i).underlying (a := a) (b := b) rfl rfl) :=
    coproduct_iso (isColimitOfPreserves (total _) h) i rfl rfl
  exact PreservesFiltration.iso_gr _ (filteredMap_on p (t a) (t b))
    ((on_comp _ p.underlying rfl rfl (t a) (t b)).trans (on_congr e _ _ rfl rfl))

def copGrColimit (h : IsColimit s) : IsColimit ((grTotal _).mapCocone s) := by
  let ho := isColimitOfPreserves (FilteredCat.objs _) h
  refine coproductTest _ ho ?_ ?_
  · intro i a b x y hx hy
    change IsIso (on ((grTotal _).map (s.ι.app i)) hx hy)
    erw [on_grTotal]
    exact cop_gr_iso h i hx hy
  · intro i j ne a b x y hx hy
    have : Subsingleton (s.pt.underlying.homComplex x y) :=
      coproduct_zero (isColimitOfPreserves (total _) h) i ne hx hy
    exact (s.pt.filtration x y).subsingleton_gr

instance : PreservesColimitsOfShape (Discrete I) (grTotal GradingBounds.full) :=
  ⟨fun {_} => ⟨fun {_} h => ⟨copGrColimit h⟩⟩⟩

variable {c : GradingBounds} {A B : FilteredCat c}

abbrev trivialFiltrationHom (ha : HasTrivialFiltration A) : A.underlying ⟶ (grTotal c).obj A :=
  trivialFiltrationLift ha ≫ Grade.emb A

instance (ha : HasTrivialFiltration A) : IsIso (trivialFiltrationHom ha) := by
  refine iso_of _ Function.bijective_id ?_
  rintro a b _ _ rfl rfl
  let P := A.filtration a b
  have e : P.F 0 = ⊤ := ha a b 0
  rw [Chains.iso_iff]
  change Function.Bijective ((trivialFiltrationHom ha).map a b)
  refine ⟨Function.LeftInverse.injective
    (g := fun x => (P.bottom x).val)
    (fun x => congrArg Subtype.val (P.bottom_zero x (by rw [e]; trivial))),?_⟩

  intro x
  change P.gr at x
  induction x using P.gr_induction with
  | zero => exact ⟨0,CochainMap.map_zero _⟩
  | add _ _ hx hy =>
    obtain ⟨x, rfl⟩ := hx
    obtain ⟨y, rfl⟩ := hy
    exact ⟨x+y, CochainMap.map_add ..⟩
  | lc n x hx =>
    cases n with
    | zero => exact ⟨x,rfl⟩
    | succ n =>
      have h : x ∈ P.F n := by rw [show P.F n = ⊤ from ha a b n]; trivial
      exact ⟨0, (CochainMap.map_zero _).trans ((P.leadingTerm_zero hx).mpr h).symm⟩

end FilteredCat

end

end OAI.CategoryTheory.FilteredDG
