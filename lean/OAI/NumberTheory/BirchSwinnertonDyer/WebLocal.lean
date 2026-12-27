module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Web
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Ardy
import Mathlib.Topology.Subpath
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Étale locality of web morphisms
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Function Set
namespace BSD.Plate

theorem all_paths_of_local {A : Type} [TopologicalSpace A]
    (P : ∀ {a b : A}, Path a b → Prop)
    (trans : ∀ {a b c : A} {p : Path a b} {q : Path b c} {r : Path a c},
      (p.trans q).Homotopic r → P p → P q → P r)
    (h : ∀ x : A, ∃ U : Set A, x ∈ U ∧ IsOpen U ∧
      ∀ {a b : A} (p : Path a b), range p ⊆ U → P p)
    {a b : A} (p : Path a b) : P p := by
  choose U hx op hh using h
  obtain ⟨t,ht,mono,⟨n,hn⟩,sub⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (fun x => (op x).preimage p.continuous)
    (fun i _ => mem_iUnion.mpr ⟨p i,hx _⟩)
  have H (m : ℕ) : P (p.subpath 0 (t m)) := by
    induction m with
    | zero =>
      rw [ht,Path.subpath_self]
      exact hh (p 0) _ (by rintro _ ⟨i,rfl⟩; exact hx _)
    | succ m ih =>
      refine trans ⟨.subpathTransSubpath p _ _ _⟩ ih ?_
      obtain ⟨x,hx⟩ := sub m
      apply hh x
      rw [Path.range_subpath_of_le _ _ _ (mono (Nat.le_succ _))]
      exact image_subset_iff.mpr hx
  have H' := H n
  rw [hn n le_rfl,Path.subpath_zero_one] at H'
  have aux {c d : A} (hc : c = a) (hd : d = b) : P (p.cast hc hd) → P p := by
    subst c d; exact id
  exact aux _ _ H'

namespace Web

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {X Y Z : Web R} {Ω : Type} [Field Ω] [IsAlgClosed Ω]
variable {b b' : R →+* ℂ}
variable {I : Type} {A : I → Type} [∀ i, CommRing (A i)]

def IsLocalMap (m : ∀ b, X.F b → Y.F b) : Prop :=
  ∀ b : R →+* ℂ, ∃ (S : Type) (_ : CommRing S) (i : R →+* S) (c : S →+* ℂ)
    (u : X.bc i ⟶ Y.bc i), i.Etale ∧ c.comp i = b ∧ ∀ d, m (d.comp i) = u.app d

namespace IsLocalMap

variable {m : ∀ b, X.F b → Y.F b}

lemma gal (h : IsLocalMap m) (r : R →+* Ω) (σ τ : Ω →+* ℂ)
    (x : X.F (σ.comp r)) : m _ (X.gal r σ τ x) = Y.gal r σ τ (m _ x) := by
  obtain ⟨S,_,i,c,u,hi,hc,hu⟩ := h (σ.comp r)
  have ft := hi.smooth_ET.finiteType_ET
  obtain ⟨s,rfl⟩ : ∃ s : S →+* Ω, s.comp i = r := by
    rw [ft.lift_point_iff, ← r.specPointET_comp σ, ← ft.lift_point_iff]
    exact ⟨c,hc⟩
  erw [hu (σ.comp s),hu (τ.comp s)]
  exact u.gal s σ τ x

lemma tr (h : IsLocalMap m) (p : Path b b') :
    ∀ x, m _ (X.tr p x) = Y.tr p (m _ x) := by
  let P {b b'} (p : Path b b') := ∀ x, m _ (X.tr p x) = Y.tr p (m _ x)
  refine all_paths_of_local P ?_ ?_ p
  · intro _ _ _ q r s ht hq hr x
    rw [← X.tr_homotopic ht, ← Y.tr_homotopic ht, X.tr_trans,Y.tr_trans,hr,hq]
  · intro z
    obtain ⟨S,_,i,c,u,hi,rfl,hu⟩ := h z
    obtain ⟨e,hc,he⟩ := hi.isLocalHomeomorph c
    refine ⟨e.target, ?_, e.open_target, ?_⟩
    · change webMap i c ∈ _; rw [he]; exact e.map_source hc
    have sec (y) (hy : y ∈ e.target) : (e.symm y).comp i = y :=
      (congrFun he _).trans (e.right_inv hy)
    have lift {c d : S →+* ℂ} (q : Path c d) : P (bcPath i q) := by
      intro x; rw [hu,hu]; exact u.tr q x
    have aux {b₁ b₂ b₃ b₄} (q : Path b₁ b₂) (hq : P q) (h₁ : b₃ = b₁) (h₂ : b₄ = b₂) :
        P (q.cast h₁ h₂) := by subst_vars; exact hq
    intro y y' r hr
    have hy := hr ⟨0,r.source⟩
    have hy' := hr ⟨1,r.target⟩
    let q := r.map' (e.continuousOn_symm.mono hr)
    have eq : (bcPath i q).cast (sec _ hy).symm (sec _ hy').symm = r :=
      Path.ext (funext fun t => sec _ (hr (mem_range_self t)))
    exact eq ▸ aux _ (lift q) _ _

def hom (h : IsLocalMap m) : X ⟶ Y := ⟨m,h.tr,h.gal⟩

end IsLocalMap

lemma glue (f : ∀ i, R →+* A i) (hf : ∀ i, (f i).Etale)
    (cov : ∀ b : R →+* ℂ, ∃ i, ∃ c : A i →+* ℂ, c.comp (f i) = b)
    (u : ∀ i, X.bc (f i) ⟶ Y.bc (f i))
    (h : ∀ i j (c : A i →+* ℂ) (d : A j →+* ℂ)
      (e : c.comp (f i) = d.comp (f j)) (x : X.F (c.comp (f i))),
      Y.cast e ((u i).app c x) = (u j).app d (X.cast e x)) :
    ∃ v : X ⟶ Y, ∀ i, v.bc (f i) = u i := by
  have H (b) : ∃ m : X.F b → Y.F b, ∀ i (c : A i →+* ℂ)
      (e : b = c.comp (f i)) (x), Y.cast e (m x) = (u i).app c (X.cast e x) := by
    obtain ⟨i,c,rfl⟩ := cov b
    exact ⟨(u i).app c, fun j d => h i j c d⟩
  choose m hm using H
  have loc : IsLocalMap m := by
    intro b
    obtain ⟨i,c,hc⟩ := cov b
    exact ⟨_,_,_,c,u i,hf i,hc,fun d => funext (hm _ i d rfl)⟩
  exact ⟨loc.hom, fun i => hom_ext fun c => hm _ i c rfl⟩

lemma glueOne (f : R →+* S) (hf : f.Etale)
    (cov : ∀ b : R →+* ℂ, ∃ c : S →+* ℂ, c.comp f = b)
    (u : X.bc f ⟶ Y.bc f)
    (h : ∀ (c d : S →+* ℂ) (e : c.comp f = d.comp f) (x : X.F (c.comp f)),
      Y.cast e (u.app c x) = u.app d (X.cast e x)) :
    ∃ v : X ⟶ Y, v.bc f = u := by
  obtain ⟨v,hv⟩ := glue (fun _ : Unit => f) (fun _ => hf) (fun b => ⟨(),cov b⟩)
    (fun _ => u) (fun _ _ => h)
  exact ⟨v,hv ()⟩

end Web
end BSD.Plate

variable {I : Type} {A : I → Type} [∀ i, CommRing (A i)]

lemma RingHom.IsEtCover.eval (A : I → Type) [∀ i, CommRing (A i)] (i : I) :
    (Pi.evalRingHom A i).IsEtCover := by
  classical
  let := (Pi.evalRingHom A i).toAlgebra
  have h : IsIdempotentElem (Pi.single i 1 : ∀ i, A i) := by
    simp [IsIdempotentElem, ← Pi.single_mul_left]
  have : IsLocalization.Away (Pi.single i 1 : ∀ i, A i) (A i) :=
    IsLocalization.away_of_isIdempotentElem h (RingHom.ker_evalRingHom _ _)
      (Pi.evalRingHom A i).surjective
  exact of_loc h

namespace BSD.Plate.Web

lemma point_eval_unique {i j : I} (c : A i →+* ℂ) (d : A j →+* ℂ)
    (h : c.comp (Pi.evalRingHom A i) = d.comp (Pi.evalRingHom A j)) : i = j := by
  classical
  by_contra hn
  simpa [Ne.symm hn] using DFunLike.congr_fun h (Pi.single i 1)

variable [Finite I]

lemma exists_point_eval (b : (∀ i, A i) →+* ℂ) :
    ∃ i, ∃ c : A i →+* ℂ, c.comp (Pi.evalRingHom A i) = b := by
  obtain ⟨i,q,hq⟩ := PrimeSpectrum.exists_comap_evalRingHom_eq b.specPointET
  have ht := (RingHom.IsEtCover.eval A i).etale.smooth_ET.finiteType_ET
  exact ⟨i, (ht.lift_point_iff b).mpr ⟨q,hq⟩⟩

lemma glue_pi {X Y : Web (∀ i, A i)}
    (u : ∀ i, X.bc (Pi.evalRingHom A i) ⟶ Y.bc (Pi.evalRingHom A i)) :
    ∃ v : X ⟶ Y, ∀ i, v.bc (Pi.evalRingHom A i) = u i := by
  apply glue _ (fun i => (RingHom.IsEtCover.eval A i).etale) exists_point_eval
  intro i j c d h x
  obtain rfl := point_eval_unique c d h
  obtain rfl := (RingHom.cancel_right (Pi.evalRingHom A i).surjective).mp h
  rfl

lemma embed_const {X : Web (∀ i, A i)} {J : I → Type}
    (e : ∀ i, const _ (J i) ≅ X.bc (Pi.evalRingHom A i)) :
    ∃ v : X ⟶ const _ (Σ i, J i), ∀ b, Injective (v.app b) := by
  obtain ⟨v,hv⟩ := glue_pi (Y := const _ (Σ i, J i))
    (fun i => (e i).inv ≫ constMap _ (Sigma.mk i))
  refine ⟨v, fun b => ?_⟩
  obtain ⟨i,c,rfl⟩ := exists_point_eval b
  change Injective ((v.bc _).app c)
  rw [hv i]
  exact sigma_mk_injective.comp (iso_bijective (e i).symm c).injective

end BSD.Plate.Web

namespace BSD.Plate.Web

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {X Y Z : Web R} {Ω : Type} [Field Ω] [IsAlgClosed Ω]
variable {b b' : R →+* ℂ}

lemma Stable.invariant {P : ∀ b, X.F b → Prop} (h : X.Stable P)
    (i : R →+* S) (s : (X.bc i).Section) :
    Ardy.Invariant fun c => P (c.comp i) (s.app c) where
  path p hp := s.tr p ▸ (h.tr (bcPath i p) _).mp hp
  gal r σ τ hp := s.gal r σ τ ▸ (h.gal (r.comp i) σ τ _).mp hp

namespace Hom

private lemma invariance (f : X ⟶ Y) (P : ∀ {D E : Type}, (D → E) → Prop)
    (h : ∀ {D E D' E' : Type} {f : D → E} {g : D' → E'}
      (i : D ≃ D') (j : E ≃ E'), (∀ x, g (i x) = j (f x)) → P f → P g) :
    Ardy.Invariant fun b => P (f.app b) where
  path p := h _ _ (f.tr p)
  gal r σ τ := h _ _ (f.gal r σ τ)

lemma invariant_injective (f : X ⟶ Y) :
    Ardy.Invariant fun b => Injective (f.app b) := by
  apply invariance f (fun f => Injective f)
  intro _ _ _ _ _ _ i j h hf x y e
  obtain ⟨x,rfl⟩ := i.surjective x; obtain ⟨y,rfl⟩ := i.surjective y
  rw [h,h] at e
  rw [hf (j.injective e)]

lemma invariant_surjective (f : X ⟶ Y) :
    Ardy.Invariant fun b => Surjective (f.app b) := by
  apply invariance f (fun f => Surjective f)
  intro _ _ _ _ _ _ i j h hf y
  obtain ⟨y,rfl⟩ := j.surjective y; obtain ⟨x,rfl⟩ := hf y
  exact ⟨_,h x⟩

lemma invariant_bijective (f : X ⟶ Y) :
    Ardy.Invariant fun b => Bijective (f.app b) where
  path p h := ⟨f.invariant_injective.path p h.1, f.invariant_surjective.path p h.2⟩
  gal r σ τ h := ⟨f.invariant_injective.gal r σ τ h.1, f.invariant_surjective.gal r σ τ h.2⟩

lemma invariant_eq (f g : X ⟶ Y) :
    Ardy.Invariant fun b => f.app b = g.app b where
  path p h := funext fun x => by
    obtain ⟨x,rfl⟩ := (X.tr p).surjective x
    rw [f.tr,g.tr,h]
  gal r σ τ h := funext fun x => by
    obtain ⟨x,rfl⟩ := (X.gal r σ τ).surjective x
    rw [f.gal,g.gal,h]

lemma ext_point [IsDomain R] (hr : Ardy R) {f g : X ⟶ Y} (h : f.app b = g.app b) :
    f = g :=
  hom_ext fun _ _ => congrFun (hr.everywhere (invariant_eq f g) h _) _

lemma isIso_of_bijective [IsDomain R] (hr : Ardy R)
    (f : X ⟶ Y) (h : Bijective (f.app b)) : IsIso f :=
  f.isIso_iff.mpr (hr.everywhere f.invariant_bijective h)

end Hom
end BSD.Plate.Web

end OAI.NumberTheory.BirchSwinnertonDyer
