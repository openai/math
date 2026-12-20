module

public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Relative.Test
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Sigma

/-!
# Presentations by bundle families

Represent a map on families as a matrix between chosen bundles.
Compatibility of direct sums.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.AG

open CategoryTheory Space

variable {A R S : Type} [CommRing A] [CommRing R] [CommRing S]
variable {X Y T : Space A}
variable {m : Type} [Fintype m] [DecidableEq m]
variable {ι κ : Type}

namespace LinFam

def pi (M : ι → LinFam Y) : LinFam Y where
  obj q := ∀ i, M i q
  map q f :=
    { toFun := fun x i => (M i).map q f (x i)
      map_add' := fun _ _ => funext fun _ => map_add _ _ _
      map_smul' := fun _ _ => funext fun _ => map_smulₛₗ _ _ _ }
  map_id q x := funext fun i => (M i).map_id q (x i)
  map_comp q f g x := funext fun i => (M i).map_comp q f g (x i)

variable {M N : ι → LinFam Y}

def piHom {L : LinFam Y} (u : ∀ i, Hom L (M i)) : Hom L (pi M) where
  app q := LinearMap.pi fun i => (u i).app q
  natural q f x := funext fun i => (u i).natural q f x

def piMap (u : ∀ i, Hom (M i) (N i)) : Hom (pi M) (pi N) where
  app q := LinearMap.pi fun i => (u i).app q ∘ₗ LinearMap.proj i
  natural q f x := funext fun i => (u i).natural q f (x i)

lemma piMap_surj (u : ∀ i, Hom (M i) (N i)) (q : FiberPt Y R)
    (h : ∀ i, Function.Surjective ((u i).app q)) :
    Function.Surjective ((piMap u).app q) :=
  Function.Surjective.piMap h

def piIso (u : ∀ i, Iso (M i) (N i)) : Iso (pi M) (pi N) where
  app q := LinearEquiv.piCongrRight fun i => (u i).app q
  natural q f x := funext fun i => (u i).natural q f (x i)

def curryIso {n : ι → Type} (M : (Σ i, n i) → LinFam Y) :
    Iso (pi M) (pi (fun i => pi (fun j => M ⟨i,j⟩))) where
  app _ :=
    { toFun := fun x i j => x ⟨i,j⟩
      invFun := fun x i => x i.1 i.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  natural _ _ _ := rfl

end LinFam

namespace Bundle

section

variable [Fintype ι] [DecidableEq ι]
variable {n : ι → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]

def sigmaFam (V : ∀ i, Bundle Y (n i)) :
    (sigma V).fam.Iso (LinFam.pi (fun i => (V i).fam)) where
  app {R} _ q := (sigmaRightEquiv (fun i => q.vb (V i))
    (free (pt R) Unit)).restrictScalars R
  natural _ _ _ := rfl

def linesFam (L : ι → Line ((pt A).prod Y)) :
    (lines (fun i => (L i).pull (Y.toPt.pair (𝟙 _)))).fam.Iso
      (LinFam.pi (fun i => (L i).sectionFam)) where
  app {R} _ q := (sectsLinesEquiv (fun i => q.fiber (L i))).restrictScalars R
  natural _ _ _ := rfl

lemma exists_linesFam (L : ι → Line ((pt A).prod Y)) (V : Bundle Y ι)
    (h : V = lines (fun i => (L i).pull (Y.toPt.pair (𝟙 _)))) :
    ∃ e : V.fam.Iso (LinFam.pi (fun i => (L i).sectionFam)),
      ∀ {R} [CommRing R] (q : FiberPt Y R) (x : V.fam q) (i : ι),
        (e.app q x i).val = x.val i () := by
  subst V
  exact ⟨linesFam L, fun _ _ _ => rfl⟩

end

variable {n : Type} [Fintype n] [DecidableEq n]
variable {V : Bundle Y m} {W : Bundle Y n}
variable {a b : Matrix n m Y.Fn}

lemma famMap_ext (ha : a ∈ V.hom W) (hb : b ∈ V.hom W)
    (h : ∀ {R} [CommRing R] (q : FiberPt Y R) (x : V.fam q),
      (famMap ha).app q x = (famMap hb).app q x) :
    a = b :=
  famMap_inj ha hb (LinFam.Hom.ext _ _ h)

lemma famMap_zero (q : FiberPt Y R) (x : V.fam q) :
    (famMap (V.hom W).zero_mem).app q x = 0 := by
  apply Subtype.ext
  simp [famMap_val]

lemma famMap_mul {p : Type} [Fintype p] [DecidableEq p] {U : Bundle Y p}
    {c : Matrix p n Y.Fn}
    (hc : c ∈ W.hom U) (ha : a ∈ V.hom W)
    (q : FiberPt Y R) (x : V.fam q) :
    (famMap (Bundle.mul_mem hc ha)).app q x =
      (famMap hc).app q ((famMap ha).app q x) := by
  apply Subtype.ext
  simp only [famMap_val, Matrix.map_mul, Matrix.mul_assoc]

variable {M N : LinFam Y} (e : V.fam.Iso M) (d : W.fam.Iso N) (u : M.Hom N)

/-- Matrix representing a morphism of families, via the given presentations. -/
def rep : Matrix n m Y.Fn :=
  (famMap_surj (d.inv.comp (u.comp e.hom))).choose

lemma rep_mem : rep e d u ∈ V.hom W :=
  (famMap_surj (d.inv.comp (u.comp e.hom))).choose_spec.choose

lemma rep_app (q : FiberPt Y R) (x : V.fam q) :
    d.app q ((famMap (rep_mem e d u)).app q x) = u.app q (e.app q x) := by
  unfold rep
  rw [(famMap_surj (d.inv.comp (u.comp e.hom))).choose_spec.choose_spec]
  exact (d.app q).apply_symm_apply _

lemma rep_epi (h : ∀ {F} [Field F] (q : FiberPt Y F), Function.Surjective (u.app q)) :
    Mat.SplitEpi (rep e d u) := by
  refine splitEpi_fam (rep_mem e d u) fun q y => ?_
  obtain ⟨x,hx⟩ := h q (d.app q y)
  obtain ⟨x,rfl⟩ := (e.app q).surjective x
  exact ⟨x, (d.app q).injective ((rep_app e d u q x).trans hx)⟩

lemma rep_mono (h : ∀ {F} [Field F] (q : FiberPt Y F), Function.Injective (u.app q)) :
    Mat.SplitMono (rep e d u) := by
  refine splitMono_fam (rep_mem e d u) fun q x y hxy => (e.app q).injective (h q ?_)
  rw [← rep_app e d, ← rep_app e d, hxy]

end Bundle
end OAI.NumberTheory.BSD.RADCOM.AG
