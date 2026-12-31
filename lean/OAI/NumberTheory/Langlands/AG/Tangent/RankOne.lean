module

public import OAI.NumberTheory.Langlands.AG.EQC.BShort
public import OAI.NumberTheory.Langlands.AG.ELine.Line
public import OAI.NumberTheory.Langlands.AG.QC.DenseTest
public import OAI.NumberTheory.Langlands.AG.QC.QCLocus
public import OAI.NumberTheory.Langlands.AG.QC.Line.IsFrame
public import OAI.NumberTheory.Langlands.Submodule
import OAI.NumberTheory.Langlands.AG.EQCPic

/-!
# The left factor of a nowhere vanishing simple tensor
-/

@[expose] public noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.Tangent

variable {k : Type} [CommRing k]
variable {X Y Z : Space k} {G : GD X} {H : GD Y} {I : GD Z}

open Space
open scoped TensorProduct

variable {E F : EQC G}

namespace Split

def PropImage (s : E ⟶ F) : Prop :=
  ∀ {A} (x : X A), ∃ r : F.val.obj x →ₗ[A] LinearMap.range (s.hom.appL x),
    ∀ z : LinearMap.range (s.hom.appL x), r z = z

variable {s : E ⟶ F}

def imageVal (h : PropImage s) : QC X where
  obj x := ModuleCat.of _ (LinearMap.range (s.hom.appL x))
  map φ e v := ⟨F.val.map φ e v, by
    rcases v with ⟨_,v,rfl⟩
    exact ⟨_,s.hom.naturality φ e v⟩⟩
  map_add' φ e u v := Subtype.ext (F.val.map_add' φ e u v)
  map_smul' φ e a v := Subtype.ext (F.val.map_smul' φ e a v)
  map_id x v := Subtype.ext (F.val.map_id x v)
  map_map φ ψ e e' v := Subtype.ext (F.val.map_map φ ψ e e' v)
  isBC' {A B x y} φ e := by
    refine (F.val.isBC φ e).of_retract (Submodule.subtype _) (Submodule.subtype _)
      (fun _ => rfl) (h x) (top_unique ?_)
    rintro ⟨_,v,rfl⟩ -
    change (s.hom.appL y).rangeRestrict v ∈ _
    induction v using (E.val.isBC φ e).inductionOn with
    | mem v =>
      refine (congrArg (· ∈ _) ?_).mpr (mem_spanMap (m := (s.hom.appL x).rangeRestrict v) (Submodule.mem_top))
      exact Subtype.ext (s.hom.naturality φ e v)
    | add _ _ i j => rw [map_add]; exact add_mem i j
    | smul _ _ i => rw [map_smul]; exact Submodule.smul_mem _ _ i

def image (h : PropImage s) : EQC G where
  val := imageVal h
  act e := (F.act e).restrict (by
    rintro _ ⟨v,rfl⟩
    exact ⟨_, s.app_act e v⟩)
  act_bij e := by
    refine ⟨fun _ _ he => Subtype.ext ((F.act_bij e).1 (congrArg Subtype.val he)), ?_⟩
    rintro ⟨_,v,rfl⟩
    obtain ⟨v,rfl⟩ := (E.act_bij e).2 v
    exact ⟨⟨_,v,rfl⟩, Subtype.ext (s.app_act e v).symm⟩
  act_act e i j eq v := Subtype.ext (F.act_act e i j eq v.1)
  map_act φ e i hx hy eq v := Subtype.ext (F.map_act φ e i hx hy eq v.1)

lemma bundle_image (h : PropImage s) (hF : F.val.IsBundle) :
    (image h).val.IsBundle := by
  intro A x
  obtain ⟨_,_⟩ := hF x
  obtain ⟨r, hr⟩ := h x
  exact ⟨Module.Finite.of_surjective r (fun v => ⟨v.1,hr v⟩),
    Module.Projective.of_split (Submodule.subtype _) r (LinearMap.ext hr)⟩

def surj (h : PropImage s) : E ⟶ image h :=
  ⟨QC.Hom.mk' (fun x => (s.hom.appL x).rangeRestrict)
      (fun φ e v => Subtype.ext (s.hom.naturality φ e v)),
    fun e v => Subtype.ext (s.app_act e v)⟩

end Split

section

/-- Elementary rank-one condition and functional generation of the unit. -/
structure SimpleTest (s : E ⟶ F) : Prop where
  rel {A} (x : X A) (d : F.val.obj x →ₗ[A] A) (v w : E.val.obj x) :
    d (s.hom.app x v) • s.hom.app x w = d (s.hom.app x w) • s.hom.app x v
  one {A} (x : X A) (P : A → Prop)
    (pair : ∀ (d : F.val.obj x →ₗ[A] A) (v : E.val.obj x), P (d (s.hom.app x v)))
    (add : ∀ a b, P a → P b → P (a + b)) : P 1

lemma SimpleTest.split {s : E ⟶ F} (h : SimpleTest s) : Split.PropImage s := by
  intro A x
  let P (a : A) := ∃ r : F.val.obj x →ₗ[A] LinearMap.range (s.hom.appL x),
    ∀ z : LinearMap.range (s.hom.appL x), r z = a • z
  suffices P 1 by simpa [P] using this
  apply h.one x
  · intro d v
    refine ⟨d.smulRight (s.hom.appL x |>.rangeRestrict v), ?_⟩
    rintro ⟨_,w,rfl⟩
    exact Subtype.ext (h.rel x d w v)
  · rintro _ _ ⟨r,hr⟩ ⟨t,ht⟩
    exact ⟨r+t, by intro z; rw [LinearMap.add_apply, hr, ht, add_smul]⟩

lemma SimpleTest.left {s : E ⟶ F} (h : SimpleTest s) (hF : F.val.IsBundle) :
    ∃ (L : ELine G) (q : E ⟶ L.sheaf), QC.Surjective q.hom ∧
      ∀ {A} (x : X A) v, q.hom.app x v = 0 → s.hom.app x v = 0 := by
  have hl : (Split.image h.split).val.IsLine := by
    apply ((Split.bundle_image h.split hF).hasRank_iff _).mpr
    intro t
    induction t using Pt.inductionField with
    | point K x =>
      rw [QC.fiberRank_field]
      obtain ⟨d,v,hd⟩ : ∃ (d : F.val.obj x →ₗ[K] K) (v : _), d (s.hom.app x v) ≠ 0 := by
        by_contra! hc
        exact one_ne_zero (h.one x (· = 0) hc (by rintro _ _ rfl rfl; exact add_zero _))
      let w := (Split.surj h.split).hom.app x v
      have hw : w ≠ 0 := by
        intro he
        have : s.hom.app x v = 0 := congrArg Subtype.val he
        rw [this, map_zero] at hd
        contradiction
      apply (finrank_eq_one_iff_of_nonzero' w hw).mpr
      rintro ⟨_,u,rfl⟩
      refine ⟨(d (s.hom.app x v))⁻¹ * d (s.hom.app x u), Subtype.ext ?_⟩
      change _ • s.hom.app x v = s.hom.app x u
      erw [mul_smul, h.rel x d u v, inv_smul_smul₀ hd]
  refine ⟨⟨_,hl⟩, Split.surj h.split, ?_, fun _ _ e => congrArg Subtype.val e⟩
  rintro _ _ ⟨_,v,rfl⟩
  exact ⟨v,rfl⟩

end

section

def Often {X : Space k} (P : ∀ {A}, X A → Prop) : Prop :=
  Dense {t | ∃ (A : CommAlgCat.{0} k) (x : X A) (p : PrimeSpectrum A),
      point x p = t ∧ P x}

lemma Often.mono {P Q : ∀ {A}, X A → Prop} (h : Often P) (i : ∀ {A} (x : X A), P x → Q x) :
    Often Q :=
  Dense.mono (by rintro _ ⟨A,x,p,rfl,hx⟩; exact ⟨A,x,p,rfl,i x hx⟩) h

def Proportional (s : E ⟶ F) {A} (x : X A) : Prop :=
  ∃ (u : E.val.obj x →ₗ[A] A) (w : F.val.obj x), ∀ v, s.hom.app x v = u v • w

def Determines (G : GD X) (P : ∀ {A}, X A → Prop) : Prop :=
  ∀ {M N : EQC G}, M.val.IsBundle → N.val.IsBundle →
  ∀ {f g : M ⟶ N}, (∀ {A} (x : X A), P x → ∀ t, f.hom.app x t = g.hom.app x t) → f = g

lemma Often.determines {P : ∀ {A}, X A → Prop} (h : Often P) (hx : Reduced X) :
    Determines G P := fun {_ _} _ hb {_ _} he =>
  EQC.hom_ext (QC.hom_ext_dense hx hb (h.mono he))

lemma Determines.mono {P Q : ∀ {A}, X A → Prop} (h : Determines G P)
    (i : ∀ {A} (x : X A), P x → Q x) : Determines G Q :=
  fun {_ _} hM hN {_ _} he => h hM hN (fun x hx => he x (i x hx))

lemma swap (hE : E.val.IsBundle) (s : E ⟶ F) (hF : F.val.IsBundle)
    (h : Determines G (Proportional s))
    {A} (x : X A) (v w : E.val.obj x) :
    s.hom.app x v ⊗ₜ[A] s.hom.app x w = s.hom.app x w ⊗ₜ[A] s.hom.app x v := by
  let f := EQC.tensorHom s s
  have : f = (EQC.tensorComm E E).hom ≫ f := by
    refine h (hE.tensor hE) (hF.tensor hF) ?_
    rintro B y ⟨u,z,e⟩ t
    induction t using TensorProduct.inductionOn with
    | add _ _ i j => rw [QC.Hom.app_add, QC.Hom.app_add, i,j]
    | tmul a b =>
      change s.hom.app y a ⊗ₜ[B] s.hom.app y b = s.hom.app y b ⊗ₜ[B] s.hom.app y a
      rw [e, e]
      simp only [TensorProduct.smul_tmul', TensorProduct.tmul_smul]
      rw [smul_comm]
  exact congrArg (fun f => f.hom.app x (v ⊗ₜ[A] w)) this

lemma simple_curry (hE : E.val.IsBundle) (T : EQC.Bund G) (L : ELine G)
    (s : E.tensor T.obj ⟶ L.sheaf) (hs : QC.Surjective s.hom)
    (h : Determines G (Proportional (EQC.curry T s))) :
    SimpleTest (EQC.curry T s) where
  rel {A} x d v w := by
    have t := swap hE (EQC.curry T s)
      (QC.IsBundle.homObj T.val L.isLine.isBundle) h x v w
    exact congrArg ((TensorProduct.lid A _).toLinearMap.comp
      (TensorProduct.map d (LinearMap.id (M := (EQC.homObj T L.sheaf).val.obj x)))) t
  one {A} x P pair add := by
    refine L.val.pair_induction_one x P ?_ add
    intro d v
    obtain ⟨v,rfl⟩ := hs x v
    induction v using TensorProduct.inductionOn with
    | add _ _ i j => rw [QC.Hom.app_add,map_add]; exact add _ _ i j
    | tmul a b =>
      let ev : (EQC.homObj T L.sheaf).val.obj x →ₗ[A] L.sheaf.val.obj x :=
        LinearMap.applyₗ b
      exact pair (d.comp ev) a

end

end OAI.NumberTheory.Langlands.AG.Tangent
