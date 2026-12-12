module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.RationalLie
public import Mathlib.GroupTheory.NoncommCoprod
public import OAI.NumberTheory.Transcendence.Groups.RSys.Joint
import OAI.NumberTheory.Transcendence.Groups.Group.Descent
import OAI.NumberTheory.Transcendence.Groups.Group.Image
import OAI.NumberTheory.Transcendence.Groups.Affine.Euclidean

/-!
# Product of rational groups

Block sum using `OAI.NumberTheory.Transcendence.Groups.glSum`.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QGrp
variable (G H : QGrp) {K L : QGrp}

def glPair : (G × H) →* GL (G.n ⊕ H.n) ℂ :=
  glSum.comp (G.std.prodMap H.std)

lemma regular_glPair : Regular (glPair G H) :=
  regular_glSum.comp (regular_fst.subtype_val.prodMk regular_snd.subtype_val)

lemma inj_glPair : Function.Injective (glPair G H) := by
  intro x y e
  have E : (x.1.val,x.2.val) = (y.1.val,y.2.val) := glSum_injective e
  exact Prod.ext (Subtype.ext (congrArg Prod.fst E)) (Subtype.ext (congrArg Prod.snd E))

/-- Product in block matrix model. -/
def pair : QGrp where
  n := G.n ⊕ H.n
  sub := (glPair G H).range
  closed := (regular_glPair G H).zClosed_monoidHom_range
  rational := by
    rintro σ - _ ⟨x,rfl⟩
    exact ⟨(G.gal σ x.1,H.gal σ x.2),(twist_glSum σ x.1.val x.2.val).symm⟩

lemma conn_pair (hg : G.Conn) (hh : H.Conn) : (G.pair H).Conn := by
  have E : ((glPair G H).range : Set (GL (G.n ⊕ H.n) ℂ)) =
      glSum '' ((G.sub : Set (GL G.n ℂ)) ×ˢ (H.sub : Set (GL H.n ℂ))) := by
    ext
    constructor
    · rintro ⟨⟨x,y⟩,rfl⟩
      exact ⟨(x.val,y.val),⟨x.property,y.property⟩,rfl⟩
    · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
      exact ⟨(⟨x,hx⟩,⟨y,hy⟩),rfl⟩
  change ZConnected ((glPair G H).range : Set (GL (G.n ⊕ H.n) ℂ))
  rw [E]
  exact (ZConnected.prod hg hh).image regular_glSum

def duo : (G × H) ≃* G.pair H :=
  MulEquiv.ofBijective (glPair G H).rangeRestrict
    ⟨fun _ _ e => inj_glPair G H (congrArg Subtype.val e),MonoidHom.rangeRestrict_surjective _⟩

lemma regular_duo : Regular (duo G H) := (regular_glPair G H).subtype_mk _

lemma regular_duo_symm : Regular (duo G H).symm := by
  rw [((regular_glPair G H).zInducing_of_injective (inj_glPair G H)).regular_iff]
  have reg : Regular (fun x : G.pair H => x.val) := regular_subtype_val
  exact reg.congr fun x => congrArg Subtype.val ((duo G H).apply_symm_apply x).symm

lemma gal_duo (σ) (p) :
    (G.pair H).gal σ (duo G H p) = duo G H (G.gal σ p.1,H.gal σ p.2) :=
  Subtype.ext (twist_glSum σ p.1.val p.2.val)

lemma duo_symm_gal (σ) (x) :
    (duo G H).symm ((G.pair H).gal σ x) =
      (G.gal σ ((duo G H).symm x).1,H.gal σ ((duo G H).symm x).2) := by
  apply (duo G H).injective
  rw [← gal_duo,MulEquiv.apply_symm_apply,MulEquiv.apply_symm_apply]

lemma continuous_duo : Continuous (duo G H) := (regular_duo G H).continuous_euclidean

variable {G H}

/-- Pair elements. -/
def both (x : G) (y : H) : G.pair H := duo G H (x,y)

lemma both_one : both (1 : G) (1 : H) = 1 := map_one (duo G H)
lemma both_mul (a b : G) (c d : H) :
    both (a*b) (c*d) = both a c * both b d := map_mul (duo G H) (a,c) (b,d)

lemma gal_both (σ) (x : G) (y : H) :
    (G.pair H).gal σ (both x y) = both (G.gal σ x) (H.gal σ y) :=
  gal_duo G H σ _

lemma both_val (x : G) (y : H) : (both x y).val = glSum (x.val,y.val) := rfl

@[elab_as_elim] def both_induction {motive : G.pair H → Sort*} (z)
    (h : ∀ x y, motive (both x y)) : motive z :=
  (duo G H).apply_symm_apply z ▸ h ((duo G H).symm z).1 ((duo G H).symm z).2

def fst : (G.pair H).Hom G where
  hom := (MonoidHom.fst _ _).comp (duo G H).symm.toMonoidHom
  regular := regular_fst.comp (regular_duo_symm G H)
  gal σ x := congrArg Prod.fst (duo_symm_gal G H σ x)

def snd : (G.pair H).Hom H where
  hom := (MonoidHom.snd _ _).comp (duo G H).symm.toMonoidHom
  regular := regular_snd.comp (regular_duo_symm G H)
  gal σ x := congrArg Prod.snd (duo_symm_gal G H σ x)

lemma both_unpair (x : G.pair H) : both (fst x) (snd x) = x := (duo G H).apply_symm_apply x

lemma pair_ext {x y : G.pair H} (h : fst x = fst y) (k : snd x = snd y) : x = y :=
  (duo G H).symm.injective (Prod.ext h k)

@[simp] lemma fst_both (x : G) (y : H) : fst (both x y) = x :=
  congrArg Prod.fst ((duo G H).symm_apply_apply (x,y))
@[simp] lemma snd_both (x : G) (y : H) : snd (both x y) = y :=
  congrArg Prod.snd ((duo G H).symm_apply_apply (x,y))

lemma surj_fst : Function.Surjective (fst (G := G) (H := H)) :=
  fun x => ⟨_, fst_both x 1⟩
lemma surj_snd : Function.Surjective (snd (G := G) (H := H)) :=
  fun y => ⟨_, snd_both 1 y⟩

def trivialHom (G H : QGrp) : G.Hom H where
  hom := 1
  regular := regular_const
  gal σ _ := (H.gal_one σ).symm

namespace Hom

def join (f : K.Hom G) (g : K.Hom H) : K.Hom (G.pair H) where
  hom := (duo G H).toMonoidHom.comp (f.hom.prod g.hom)
  regular := (regular_duo G H).comp (f.regular.prodMk g.regular)
  gal σ x := by
    change both (f _) (g _) = (G.pair H).gal σ (both (f x) (g x))
    rw [f.gal,g.gal,gal_both]

lemma join_apply (f : K.Hom G) (g : K.Hom H) (x) :
    f.join g x = both (f x) (g x) := rfl

def cross (f : G.Hom K) (g : H.Hom L) : (G.pair H).Hom (K.pair L) :=
  (f.comp fst).join (g.comp snd)

variable (f : G.Hom K) (g : H.Hom L)

lemma cross_apply (x) : f.cross g x = both (f (fst x)) (g (snd x)) := rfl

lemma cross_both (x y) :
    f.cross g (both x y) = both (f x) (g y) := by
  rw [cross_apply,fst_both,snd_both]

lemma surj_cross (hf : Function.Surjective f) (hg : Function.Surjective g) :
    Function.Surjective (f.cross g) := by
  intro z
  induction z using both_induction with
  | _ x y =>
    obtain ⟨a,rfl⟩ := hf x
    obtain ⟨b,rfl⟩ := hg y
    exact ⟨_,cross_both ..⟩

lemma inj_cross (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (f.cross g) := by
  intro x y e
  rw [cross_apply,cross_apply] at e
  have e₁ := congrArg fst.hom e
  have e₂ := congrArg snd.hom e
  rw [fst_both,fst_both] at e₁
  rw [snd_both,snd_both] at e₂
  exact pair_ext (hf e₁) (hg e₂)

variable (g' : H.Hom K) (h : ∀ x y, Commute (f x) (g' y))

def merge : (G.pair H).Hom K where
  hom := (f.hom.noncommCoprod g'.hom h).comp (duo G H).symm.toMonoidHom
  regular := (f.regular.comp fst.regular).mul (g'.regular.comp snd.regular)
  gal σ x := by
    change f (fst _) * g' (snd _) = K.gal σ (f (fst x)*g' (snd x))
    rw [fst.gal,snd.gal,f.gal,g'.gal,K.gal_mul]

lemma merge_apply (x) :
    f.merge g' h x = f (fst x) * g' (snd x) := rfl

end Hom

def inl (H : QGrp) : G.Hom (G.pair H) := G.id.join (trivialHom G H)
def inr (G : QGrp) : H.Hom (G.pair H) := (trivialHom H G).join H.id

lemma inl_apply (x : G) : inl H x = both x 1 := rfl
lemma inr_apply (x : H) : inr G x = both 1 x := rfl

lemma both_pts {R : Type} [Field R] [Algebra R ℂ] (x : G) (y : H)
    (hx : x ∈ G.pts R) (hy : y ∈ H.pts R) :
    both x y ∈ (G.pair H).pts R := by
  rw [mem_pts_iff] at *
  intro σ hs
  rw [gal_both,hx _ hs,hy _ hs]

lemma pair_pts {R : Type} [Field R] [Algebra R ℂ] (x : G.pair H) :
    x ∈ (G.pair H).pts R ↔ fst x ∈ G.pts R ∧ snd x ∈ H.pts R := by
  refine ⟨fun h => ⟨fst.mem_pts h,snd.mem_pts h⟩,fun h => ?_⟩
  rw [← both_unpair x]
  exact both_pts _ _ h.1 h.2
