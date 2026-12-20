module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Basic

/-!
# Comparing two groups on affine fibres

`AGp.HomOver A s B t` is the same type of data as a homomorphism
between the two groups after pulling back to Spec R by s,t. It is
the natural additive action on points of R-algebras. Use `pt` for
strict evaluation and `pt'` to allow equal composites on both
sides of an evaluation.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.AGp

variable {k l m n R S T : Type} [CommRing k] [CommRing l] [CommRing m] [CommRing n]
    [CommRing R] [CommRing S] [CommRing T]

abbrev atPt (A : AGp (Sp k)) (s : k →+* R) := A.pt (Sp.pt s)

section
variable (A : AGp (Sp k)) {s : k →+* R} {s' : k →+* S} {s'' : k →+* T}

def mapPt (φ : R →+* S) (h : φ.comp s = s') : A.atPt s →+ A.atPt s' :=
  A.map φ (by rw [Sp.pt_map,h])

lemma mapPt_eq (φ : R →+* S) (h : φ.comp s = s') :
    A.mapPt φ h = A.map φ (by rw [Sp.pt_map,h]) := rfl

lemma val_mapPt (φ : R →+* S) (h : φ.comp s = s') (x : A.atPt s) :
    (A.mapPt φ h x).val = x.val.map φ := rfl

@[simp] lemma mapPt_id (x : A.atPt s) : A.mapPt (.id R) (RingHom.id_comp s) x = x :=
  A.map_id x

@[simp] lemma mapPt_mapPt (φ : R →+* S) (h : φ.comp s = s') (ψ : S →+* T)
    (h' : ψ.comp s' = s'') (x : A.atPt s) :
    A.mapPt ψ h' (A.mapPt φ h x) =
      A.mapPt (ψ.comp φ) (by rw [RingHom.comp_assoc,h,h']) x :=
  A.map_map φ _ ψ _ x

lemma mapPt_congr {φ ψ : R →+* S} {h : φ.comp s = s'} {h' : ψ.comp s = s'} (e : φ = ψ) :
    A.mapPt φ h = A.mapPt ψ h' := e ▸ rfl

@[simp] lemma Hom.pt_mapPt {A B : AGp (Sp k)} (f : A ⟶ B) (φ : R →+* S) (h : φ.comp s = s')
    (x : A.atPt s) :
    f.pt (Sp.pt s') (A.mapPt φ h x) = B.mapPt φ h (f.pt (Sp.pt s) x) :=
  f.naturality ..
end

structure HomOver (A : AGp (Sp k)) (s : k →+* R) (B : AGp (Sp l)) (t : l →+* R) where
  pt {S : Type} [CommRing S] (i : R →+* S) : A.atPt (i.comp s) →+ B.atPt (i.comp t)
  naturality {S T : Type} [CommRing S] [CommRing T] (i : R →+* S) (φ : S →+* T)
      (x : A.atPt (i.comp s)) :
    pt (φ.comp i) (A.mapPt φ (RingHom.comp_assoc ..).symm x) =
      B.mapPt φ (RingHom.comp_assoc ..).symm (pt i x)

namespace HomOver

variable {A : AGp (Sp k)} {B : AGp (Sp l)} {C : AGp (Sp m)} {D : AGp (Sp n)}
    {s : k →+* R} {t : l →+* R} {u : m →+* R} {v : n →+* R}
    {s' : k →+* S} {t' : l →+* S} {u' : m →+* S}
    {s'' : k →+* T} {t'' : l →+* T}

@[ext] lemma ext {f g : HomOver A s B t}
    (h : ∀ {S : Type} [CommRing S] (i : R →+* S) (x : A.atPt (i.comp s)), f.pt i x = g.pt i x) :
    f = g := by
  cases f; cases g
  congr; funext _ _ i
  exact AddMonoidHom.ext (h i)

variable (f : HomOver A s B t)

lemma naturality' {i : R →+* S} {j : R →+* T} (φ : S →+* T) (e : φ.comp i = j)
    (x : A.atPt (i.comp s)) :
    f.pt j (A.mapPt φ (by rw [← RingHom.comp_assoc,e]) x) =
      B.mapPt φ (by rw [← RingHom.comp_assoc,e]) (f.pt i x) := by
  subst j; exact f.naturality i φ x

def id (A : AGp (Sp k)) (s : k →+* R) : HomOver A s A s :=
  ⟨fun _ => .id _, fun _ _ _ => rfl⟩

@[simp] lemma id_pt (i : R →+* S) : (id A s).pt i = .id _ := rfl

def comp (g : HomOver B t C u) (f : HomOver A s B t) : HomOver A s C u :=
  ⟨fun i => (g.pt i).comp (f.pt i), fun i φ x => by
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, f.naturality, g.naturality]⟩

@[simp] lemma comp_pt (g : HomOver B t C u) (f : HomOver A s B t) (i : R →+* S) :
    (g.comp f).pt i = (g.pt i).comp (f.pt i) := rfl

@[simp] lemma comp_id : f.comp (id A s) = f := rfl
@[simp] lemma id_comp : (id B t).comp f = f := rfl
lemma comp_assoc (h : HomOver C u D v) (g : HomOver B t C u) (f : HomOver A s B t) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

instance : AddCommGroup (HomOver A s B t) :=
  letI : Zero (HomOver A s B t) :=
    ⟨⟨fun _ => 0, fun _ _ _ => (map_zero _).symm⟩⟩
  letI : Add (HomOver A s B t) :=
    ⟨fun f g => ⟨fun i => f.pt i + g.pt i, by intros; simp [naturality]⟩⟩
  letI : Neg (HomOver A s B t) :=
    ⟨fun f => ⟨fun i => -f.pt i, by intros; simp [naturality]⟩⟩
  letI : Sub (HomOver A s B t) :=
    ⟨fun f g => ⟨fun i => f.pt i - g.pt i, by intros; simp [naturality]⟩⟩
  letI : SMul ℕ (HomOver A s B t) :=
    ⟨fun n f => ⟨fun i => n • f.pt i, by intros; simp [naturality]⟩⟩
  letI : SMul ℤ (HomOver A s B t) :=
    ⟨fun n f => ⟨fun i => n • f.pt i, by intros; simp [naturality]⟩⟩
  let ev : HomOver A s B t →
      (S : Type) → [CommRing S] → (i : R →+* S) → A.atPt (i.comp s) →+ B.atPt (i.comp t) :=
    fun f _ _ => f.pt
  Function.Injective.addCommGroup ev (fun _ _ h => ext fun {_} _ i x =>
    congrArg (fun g => g _ i x) h) rfl
      (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

@[simp] lemma zero_pt (i : R →+* S) : (0 : HomOver A s B t).pt i = 0 := rfl
@[simp] lemma add_pt (g : HomOver A s B t) (i : R →+* S) :
    (f+g).pt i = f.pt i + g.pt i := rfl
@[simp] lemma neg_pt (i : R →+* S) : (-f).pt i = -f.pt i := rfl
@[simp] lemma sub_pt (g : HomOver A s B t) (i : R →+* S) :
    (f-g).pt i = f.pt i - g.pt i := rfl
@[simp] lemma nsmul_pt (a : ℕ) (i : R →+* S) : (a • f).pt i = a • f.pt i := rfl
@[simp] lemma zsmul_pt (a : ℤ) (i : R →+* S) : (a • f).pt i = a • f.pt i := rfl

/-- Evaluation with both base composites specified. -/
def pt' (i : R →+* S) (hs : i.comp s = s') (ht : i.comp t = t') :
    A.atPt s' →+ B.atPt t' := by subst s' t'; exact f.pt i

lemma pt'_pt (i : R →+* S) : f.pt' i rfl rfl = f.pt i := rfl

lemma pt'_congr {i j : R →+* S} (w : i = j)
    {hs : i.comp s = s'} {ht : i.comp t = t'}
    {ks : j.comp s = s'} {kt : j.comp t = t'} :
    f.pt' i hs ht = f.pt' j ks kt := by subst i; rfl

lemma pt'_natural (i : R →+* S) (hs : i.comp s = s') (ht : i.comp t = t')
    (j : R →+* T) (ks : j.comp s = s'') (kt : j.comp t = t'')
    (φ : S →+* T) (w : φ.comp i = j) (x : A.atPt s') :
    f.pt' j ks kt (A.mapPt φ (by rw [← hs,← RingHom.comp_assoc,w,ks]) x) =
      B.mapPt φ (by rw [← ht,← RingHom.comp_assoc,w,kt]) (f.pt' i hs ht x) := by
  subst s' t' s'' t'' j
  exact f.naturality i φ x

lemma id_pt' (i : R →+* S) (hs : i.comp s = s') :
    (id A s).pt' i hs hs = .id _ := by subst s'; rfl

lemma comp_pt' (g : HomOver B t C u) (f : HomOver A s B t) (i : R →+* S)
    (hs : i.comp s = s') (ht : i.comp t = t') (hu : i.comp u = u') :
    (g.comp f).pt' i hs hu = (g.pt' i ht hu).comp (f.pt' i hs ht) := by
  subst s' t' u'; rfl

/-- Base change, specifying composites. -/
def bc (φ : R →+* S) (hs : φ.comp s = s') (ht : φ.comp t = t') : HomOver A s' B t' where
  pt i := f.pt' (i.comp φ) (by rw [RingHom.comp_assoc,hs]) (by rw [RingHom.comp_assoc,ht])
  naturality i ψ x := by
    subst s' t'
    exact f.naturality (i.comp φ) ψ x

lemma bc_pt (φ : R →+* S) (hs : φ.comp s = s') (ht : φ.comp t = t') (i : S →+* T) :
    (f.bc φ hs ht).pt i =
      f.pt' (i.comp φ) (by rw [RingHom.comp_assoc,hs]) (by rw [RingHom.comp_assoc,ht]) := rfl

lemma bc_pt' (φ : R →+* S) (hs : φ.comp s = s') (ht : φ.comp t = t')
    (i : S →+* T) (ks : i.comp s' = s'') (kt : i.comp t' = t'') :
    (f.bc φ hs ht).pt' i ks kt =
      f.pt' (i.comp φ) (by rw [RingHom.comp_assoc,hs,ks]) (by rw [RingHom.comp_assoc,ht,kt]) := by
  subst s'' t''; rfl

@[simp] lemma bc_id : f.bc (.id R) (RingHom.id_comp s) (RingHom.id_comp t) = f := rfl

@[simp] lemma bc_bc (φ : R →+* S) (hs : φ.comp s = s') (ht : φ.comp t = t')
    (ψ : S →+* T) (ks : ψ.comp s' = s'') (kt : ψ.comp t' = t'') :
    (f.bc φ hs ht).bc ψ ks kt =
      f.bc (ψ.comp φ) (by rw [RingHom.comp_assoc,hs,ks]) (by rw [RingHom.comp_assoc,ht,kt]) := by
  subst s' t' s'' t''; rfl

lemma bc_congr {φ ψ : R →+* S} (w : φ = ψ)
    {hs : φ.comp s = s'} {ht : φ.comp t = t'}
    {ks : ψ.comp s = s'} {kt : ψ.comp t = t'} :
    f.bc φ hs ht = f.bc ψ ks kt := by subst ψ; rfl

lemma id_bc (φ : R →+* S) (hs : φ.comp s = s') :
    (id A s).bc φ hs hs = id A s' := by subst s'; rfl

lemma comp_bc (g : HomOver B t C u) (f : HomOver A s B t)
    (φ : R →+* S) (hs : φ.comp s = s') (ht : φ.comp t = t') (hu : φ.comp u = u') :
    (g.comp f).bc φ hs hu = (g.bc φ ht hu).comp (f.bc φ hs ht) := by
  subst s' t' u'; rfl

lemma add_bc (g : HomOver A s B t) (φ : R →+* S) (hs : φ.comp s = s') (ht : φ.comp t = t') :
    (f + g).bc φ hs ht = f.bc φ hs ht + g.bc φ hs ht := by subst s' t'; rfl

end HomOver

namespace Hom

variable {A B C : AGp (Sp k)}

def atOver (f : A ⟶ B) (s : k →+* R) : HomOver A s B s where
  pt i := f.pt (Sp.pt (i.comp s))
  naturality _ _ _ := pt_mapPt ..

@[simp] lemma atOver_pt (f : A ⟶ B) (s : k →+* R) (i : R →+* S) :
    (f.atOver s).pt i = f.pt (Sp.pt (i.comp s)) := rfl

@[simp] lemma atOver_id (s : k →+* R) : atOver (𝟙 A) s = HomOver.id A s := rfl

lemma atOver_comp (f : A ⟶ B) (g : B ⟶ C) (s : k →+* R) :
    (f ≫ g).atOver s = (g.atOver s).comp (f.atOver s) := rfl

lemma bc_atOver (f : A ⟶ B) {s : k →+* R} {s' : k →+* S}
    (φ : R →+* S) (e : φ.comp s = s') :
    (f.atOver s).bc φ e e = f.atOver s' := by subst s'; rfl

end Hom
end OAI.NumberTheory.Transcendence.AGp
