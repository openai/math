module

public import OAI.NumberTheory.Langlands.AG.WP.Linear

import OAI.NumberTheory.Langlands.AG.QC.Spec
import OAI.NumberTheory.Langlands.AG.BundTensor
import OAI.NumberTheory.Langlands.AG.QC.QCLocus
import OAI.NumberTheory.Langlands.AG.Section
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.Smooth

/-!
# Normalized representatives and cone cuts
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.WP
open QC Space

variable {k : Type} [CommRing k] {X : Space k} {A B C : CommAlgCat.{0} k}

/-- Universal point. -/
def Uni (x : X A) := IsIso (ofPoint x)

lemma Uni.bij {x : X A} (h : Uni x) :
    Function.Bijective (fun φ : A ⟶ B => X.map φ x) :=
  (Space.isIso_iff_bijective _).mp h B

lemma uni_exists (h : IsAffine X) : ∃ A, ∃ x : X A, Uni x := by
  obtain ⟨A,⟨i⟩⟩ := h
  refine ⟨A,i.hom.app (𝟙 _), ?_⟩
  rw [Uni, ofPoint_app_id]
  infer_instance

variable {I : Type} [Finite I] {E : I → QC X}

structure Cut {X : Space k} {E : I → QC X} {w : Weights I} (s : (forms w E).Sec) where
  eqn : (unit (cone E)).Sec
  normalized {A : CommAlgCat.{0} k} (z : cone E A) (h : eqn.eval z = 1) : z.2.eval w (s.eval z.1) = 1

variable {w : Weights I}

def normalized {E : I → QC X} (s : (forms w E).Sec) : Cut s where
  eqn := {
    eval := fun z => z.2.eval w (s.eval z.1)
    naturality := by
      rintro A B z _ φ rfl
      erw [← s.naturality (x := z.1) φ rfl]
      exact (z.2.eval_map w φ rfl _).symm }
  normalized _ h := h

def Pivot.cut (d : Pivot E) (w : Weights I) : Cut (d.form w) where
  eqn := {
    eval := fun z => d.coord z.2
    naturality := by
      rintro A B z _ φ rfl
      exact (d.coord_map φ rfl z.2).symm }
  normalized z h := by
    rw [eval_form, show d.coord z.2 = 1 from h, one_pow]

namespace Cut
variable {s : (forms w E).Sec} (d : Cut s)

def slice : Subsp (cone E) where
  mem z := d.eqn.eval z = 1
  map φ z h := by
    rw [← d.eqn.naturality φ rfl,h]
    exact map_one φ.hom

lemma closed : ClosedImm d.slice.ι := by
  let t : (unit (cone E)).Sec := {
    eval := fun {A} z => d.eqn.eval z - (1 : A)
    naturality := by
      intro A B x y φ e
      rw [← d.eqn.naturality φ e]
      exact (map_sub φ.hom _ _).trans (by rw [map_one]) }
  have eq : d.slice = t.zeros := by
    ext A z
    exact sub_eq_zero.symm
  rw [eq]
  exact (Line.one _).closedImm_secZeros t

abbrev Y := d.slice.space

lemma regular (z : d.Y A) : z.val.2.Regular w :=
  Vec.regular_of_eval ((d.normalized z.val z.property).symm ▸ isUnit_one)

def map : d.Y ⟶ (Row.openOf s).space where
  app z := Row.pt (z.val.2.eval w) (d.normalized z.val z.property)
  naturality φ z := (Row.map_pt φ (z.val.2.eval_map w φ rfl)).symm

end Cut

section Generators

variable {R : CommAlgCat.{0} k} {E : I → QC (Spec R)}
variable {x : Spec R A} {y : Spec R B}

/-- Descend a row along an injection when coordinates descend. -/
lemma descend_row {M : QC (Spec R)} (φ : A ⟶ B) (inj : Function.Injective φ)
    (e : (Spec R).map φ x = y) (r : M.obj y →ₗ[B] B)
    (h : ∀ s : M.Sec, ∃ a, φ a = r (s.eval y)) :
    ∃ r' : M.obj x →ₗ[A] A, ∀ m, r (M.map φ e m) = φ (r' m) := by
  have ex (m) : ∃ a, φ a = r (M.map φ e m) := by
    induction m using (M.specMap_isBC x).inductionOn with
    | mem t => erw [map_specMap]; exact h (specSec t)
    | add _ _ ih ig =>
      obtain ⟨a, ha⟩ := ih
      obtain ⟨b, hb⟩ := ig
      exact ⟨a+b, by rw [_root_.map_add,ha,hb, M.map_add', _root_.map_add]⟩
    | smul r _ ih =>
      obtain ⟨a, ha⟩ := ih
      exact ⟨r*a, by rw [map_mul,ha, M.map_smul', _root_.map_smul]; rfl⟩
  choose f hf using ex
  refine ⟨⟨⟨f, fun _ _ => inj ?_⟩, fun _ _ => inj ?_⟩, fun m => (hf m).symm⟩
  · rw [hf,M.map_add',_root_.map_add,_root_.map_add,hf,hf]
  · change φ (f _) = φ (_ * f _)
    rw [hf,M.map_smul',_root_.map_smul,map_mul,hf]
    rfl

omit [Finite I] in
lemma descend_vec (φ : A ⟶ B) (inj : Function.Injective φ)
    (e : (Spec R).map φ x = y) (z : Vec E y)
    (h : ∀ d : Pivot E, ∃ a, φ a = d.coord z) :
    ∃ z' : Vec E x, z'.map φ e = z := by
  obtain ⟨a,ha⟩ := h .u
  choose v hv using fun i => descend_row φ inj e (z.v i) (fun s => h (.v i s))
  exact ⟨⟨a,v⟩,(Vec.map_eq_iff ..).mpr ⟨ha.symm,hv⟩⟩

lemma Cut.generates {s : (forms w E).Sec} {d : Cut s} {z : d.Y B} (hu : Uni z)
    (S : Subalgebra k B)
    (h0 : ∀ r, (show R ⟶ B from z.val.1) r ∈ S)
    (h : ∀ t : Pivot E, t.coord z.val.2 ∈ S) :
    ∀ b, b ∈ S := by
  let A := CommAlgCat.of k S
  let x : Spec R A := CommAlgCat.ofHom ((show R ⟶ B from z.val.1).hom.codRestrict S h0)
  let φ : A ⟶ B := CommAlgCat.ofHom S.val
  have inj : Function.Injective φ := Subtype.val_injective
  have e : (Spec R).map φ x = z.val.1 := rfl
  obtain ⟨v,hv⟩ := descend_vec φ inj e z.val.2 (fun t => ⟨⟨_,h t⟩, rfl⟩)
  let u : cone E A := ⟨_,v⟩
  have eu : (cone E).map φ u = z.val := congrArg (Sigma.mk _) hv
  have hz : d.slice.mem u :=
    inj (((d.eqn.naturality φ eu).trans z.property).trans (map_one φ.hom).symm)
  obtain ⟨ψ,hψ⟩ := hu.bij.2 ⟨u,hz⟩
  have id : ψ ≫ φ = 𝟙 _ := by
    apply hu.bij.1
    dsimp only at hψ ⊢
    rw [map_comp,hψ,Space.map_id]
    exact Subtype.ext eu
  intro b
  have hb : φ (ψ b) = b := congrArg (fun f : B ⟶ B => f b) id
  exact hb ▸ (show φ (ψ b) ∈ S from (ψ b).property)

end Generators


namespace Cut
variable {s : (forms w E).Sec} {d : Cut s} {z : d.Y B}
    {p : (Row.openOf s).space A} {φ : A ⟶ B}
    (e : (Row.openOf s).space.map φ p = d.map.app z)

lemma base_eq (e : (Row.openOf s).space.map φ p = d.map.app z) :
    X.map φ p.val.base = z.val.1 :=
  congrArg (·.val.base) e

include e

lemma eval_mem (t : (forms w E).Sec) :
    z.val.2.eval w (t.eval z.val.1) ∈ Set.range φ := by
  let g : (ProjB.O1 (forms w E)).Frame p.val := (Row.isFrame p).frame
  let t' := Row.sectionOf t
  have eq : (ProjB _).map φ p.val = (d.map.app z).val := congrArg (·.val) e
  let g' : (ProjB.O1 _).Frame (d.map.app z).val := ⟨(z.val.2.frame (d.regular z)).coeffL⟩
  have hg : g.map φ eq = g' := by
    apply Line.Frame.ext
    rw [Line.Frame.vec_map, show g.vec = _ from (Row.isFrame p).vec_frame,
      Sec.naturality]
    exact g'.coeff_injective ((d.normalized z.val z.property).trans g'.coeff_vec.symm)
  refine ⟨g.coeff (t'.eval p.val), ?_⟩
  rw [← g.coeff_map φ eq, Sec.naturality, hg]
  rfl


end Cut

section Spec
variable {R : CommAlgCat.{0} k} {E : I → QC (Spec R)}
    {s : (forms w E).Sec} {d : Cut s} {z : d.Y B}
    {p : (Row.openOf s).space A} {φ : A ⟶ B}

lemma Cut.scalar_mem (e : (Row.openOf s).space.map φ p = d.map.app z) (r : R) :
    (show R ⟶ B from z.val.1) r ∈ Set.range φ :=
  ⟨(show R ⟶ A from p.val.base) r,
    congrArg (fun f : R ⟶ B => f r) (base_eq e)⟩

lemma Cut.integral (e : (Row.openOf s).space.map φ p = d.map.app z) (hz : Uni z) :
    RingHom.IsIntegral φ.hom.toRingHom := by
  let := φ.hom.toRingHom.toAlgebra
  have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq'
    (RingHom.ext fun x => (φ.hom.commutes x).symm)
  have h {b} (hb : b ∈ Set.range φ) : IsIntegral A b := by
    obtain ⟨a,rfl⟩ := hb
    exact isIntegral_algebraMap
  refine fun b => show b ∈ (integralClosure A B).restrictScalars k from
    generates hz _ (fun r => h (scalar_mem e r)) (fun t => ?_) b
  change IsIntegral A _
  apply IsIntegral.of_pow (t.mult_pos w)
  rw [← t.eval_form]
  exact h (eval_mem e _)

end Spec


lemma bundle_forms (w : Weights I) (h : ∀ i, (E i).IsBundle) :
    (forms w E).IsBundle := by
  have hw (l) : (QC.word (fun i => block (E i)) l).IsBundle := by
    induction l with
    | nil => exact (unit_isLine _).isBundle
    | cons i l ih => exact (bundle_block (h i)).tensor ih
  exact IsBundle.qsum (fun _ => hw _)

namespace Cut
variable [Grass.API] [AmpleAPI] {s : (forms w E).Sec} (d : Cut s) (h : ∀ i, (E i).IsBundle)
include h

lemma affine : Affine (d.slice.ι ≫ coneProj E) :=
  d.closed.affine.comp (cone_affine h)

lemma row_affine :
    Affine ((Row.openOf s).ι ≫ Grass.π _ 1) :=
  Row.affine s (bundle_forms w h).isFinite

lemma ft : FiniteType d.map := by
  apply FiniteType.of_comp _ (row_affine (s := s) h).representable
    (row_affine h).separated.quasiSeparated
  exact ⟨(d.closed.finiteMap.finiteType.locallyFiniteType.comp
    (cone_smooth h).locallyFinitePresentation.locallyFiniteType), (d.affine h).quasiCompact⟩
end Cut

lemma Cut.finite [Grass.API] [AmpleAPI]
    {R : CommAlgCat.{0} k} {E : I → QC (Spec R)} {s : (forms w E).Sec}
    (d : Cut s) (h : ∀ i, (E i).IsBundle) : FiniteMap d.map := by
  refine IntegralMap.finiteMap_of ?_ (d.ft h).locallyFiniteType
  obtain ⟨B,z,hz⟩ := uni_exists ((d.affine h).isAffine (.spec _))
  obtain ⟨A,p,hp⟩ := uni_exists ((row_affine (s := s) h).isAffine (.spec _))
  obtain ⟨φ, e⟩ := hp.bij.2 (d.map.app z)
  have eq : Spec.map φ ≫ ofPoint p = ofPoint z ≫ d.map := by
    rw [← ofPoint_map, ofPoint_comp]
    exact congrArg ofPoint e
  have hf := (integralMap_spec φ).mpr (integral e hz)
  unfold Uni at hp hz
  rw [← IsIso.inv_hom_id_assoc (ofPoint z) d.map, ← eq]
  exact (IntegralMap.of_isIso _).comp (hf.comp (.of_isIso _))

end OAI.NumberTheory.Langlands.AG.WP

