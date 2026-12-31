module

public import OAI.NumberTheory.Langlands.AG.OrbitSpace
public import OAI.NumberTheory.Langlands.AG.DimensionRelative
public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Topology.Constructible

import OAI.NumberTheory.Langlands.AG.DimensionBasic
import OAI.NumberTheory.Langlands.AG.T0
import OAI.NumberTheory.Langlands.AG.Trdeg

/-!
# Dimension on constructible sets of rational points

When k is algebraically closed, constructible subsets amount to
constructible sets on k-points. Some dimension calculations need less
bookkeeping in the latter form.
-/

public section
noncomputable section
open CategoryTheory Topology TopologicalSpace
namespace OAI.NumberTheory.Langlands.AG
open Space

variable {k : Type} [Field k] {X Y Z : Space k}

/-- The spaces we use: locally of finite expansion, topologically noetherian. -/
class Scene (X : Space k) : Prop where
  expansion : LocallyFiniteExpansion (toPt X)
  noetherian : NoetherianSpace X.Pt

instance (priority := 50) [Scene X] : NoetherianSpace X.Pt := Scene.noetherian
instance (priority := 50) [Scene X] : IsScheme X := Scene.expansion.scheme

lemma Scene.bound (X : Space k) [Scene X] : dim X < ⊤ := Scene.expansion.dim_lt_top

/-- Constructible on k-points. -/
@[expose] def KSet (s : Set X.BasePts) : Prop :=
  ∃ a : Set X.Pt, IsConstructible a ∧ ratPt ⁻¹' a = s

/-- Inner dimension; agrees on constructible sets with dimension of
the corresponding subset on geometric points. -/
def kdim (s : Set X.BasePts) : WithBot ℕ∞ :=
  ⨆ (a : Set X.Pt) (_ : IsConstructible a) (_ : ratPt ⁻¹' a ⊆ s), dimSet a

variable {s s' : Set X.BasePts} {a b : Set X.Pt}

lemma KSet.trace (ha : IsConstructible a) : KSet (ratPt ⁻¹' a) :=
  ⟨_,ha,rfl⟩

lemma kdim_le {n} (h : ∀ a : Set X.Pt, IsConstructible a → ratPt ⁻¹' a ⊆ s →
    dimSet a ≤ n) : kdim s ≤ n :=
  iSup_le fun a => iSup_le fun c => iSup_le (h a c)

lemma le_kdim (ha : IsConstructible a) (hs : ratPt ⁻¹' a ⊆ s) :
    dimSet a ≤ kdim s := le_iSup_of_le a (le_iSup_of_le ha (le_iSup_of_le hs le_rfl))

lemma kdim_mono (h : s ⊆ s') : kdim s ≤ kdim s' :=
  kdim_le fun _ c hs => le_kdim c (hs.trans h)

lemma KSet.inter (h : KSet s) (h' : KSet s') : KSet (s ∩ s') := by
  obtain ⟨_,c,rfl⟩ := h
  obtain ⟨_,c',rfl⟩ := h'
  exact trace (c.inter c')

lemma KSet.univ : KSet (Set.univ : Set X.BasePts) := trace .univ

variable [Scene X]

lemma Scene.retro (a : Set X.Pt) : IsRetrocompact a :=
  fun _ _ _ => NoetherianSpace.isCompact _

lemma Scene.of_open (h : IsOpen a) : IsConstructible a :=
  (retro a).isConstructible h

lemma Scene.of_closed (h : IsClosed a) : IsConstructible a := by
  simpa using (of_open h.isOpen_compl).compl

lemma Scene.of_lc (h : IsLocallyClosed a) : IsConstructible a := by
  obtain ⟨_,_,o,c,rfl⟩ := h
  exact (of_open o).inter (of_closed c)

lemma Scene.preimage (f : X ⟶ Y) {t : Set Y.Pt} (ht : IsConstructible t) :
    IsConstructible (ptMap f ⁻¹' t) :=
  ht.preimage (continuous_ptMap f) (fun _ _ _ => retro _)

lemma KSet.preimage (f : X ⟶ Y) {t} (ht : KSet t) :
    KSet (f.app ⁻¹' t) := by
  obtain ⟨_,c,rfl⟩ := ht
  exact trace (Scene.preimage f c)

lemma kdim_bound (s : Set X.BasePts) : kdim s < ⊤ :=
  (kdim_le fun _ _ _ => dimSet_le_dim).trans_lt (Scene.bound _)

lemma ratTrace_one (x : X.BasePts) : ratPt ⁻¹' {ratPt x} = {x} :=
  Set.ext fun _ => (ratPt_injective X).eq_iff

lemma KSet.one (x : X.BasePts) : KSet {x} := by
  rw [← ratTrace_one]
  exact trace (Scene.of_closed (isClosed_ratPt _))

class SceneAPI (k : Type) [Field k] : Prop where
  enough {X : Space k} [Scene X] {a : Set X.Pt} :
    IsConstructible a → a.Nonempty → ∃ x, ratPt x ∈ a
  image {X Y : Space k} [Scene X] [Scene Y] (f : X ⟶ Y) {a : Set X.Pt} :
    IsConstructible a → IsConstructible (ptMap f '' a)
  count {X Y : Space k} [Scene X] [Scene Y] (f : X ⟶ Y) {a : Set X.Pt} (ha : IsConstructible a)
    (d : WithBot ℕ∞) (h : ∀ y, ratPt y ∈ ptMap f '' a →
      dimSet (a ∩ ptMap f ⁻¹' {ratPt y}) = d) :
    dimSet a = dimSet (ptMap f '' a) + d

variable [SceneAPI k]

lemma of_trace_sub (ha : IsConstructible a) (hb : IsConstructible b)
    (h : ratPt ⁻¹' a ⊆ ratPt ⁻¹' b) : a ⊆ b := by
  by_contra! ne
  obtain ⟨x, hx, hx'⟩ := SceneAPI.enough (ha.sdiff hb) (Set.sdiff_nonempty.mpr ne)
  exact hx' (h hx)

lemma kdim_trace (ha : IsConstructible a) : kdim (ratPt ⁻¹' a) = dimSet a :=
  le_antisymm (kdim_le fun _ c h => dimSet_mono (of_trace_sub c ha h))
    (le_kdim ha subset_rfl)

@[simp] lemma kdim_univ : kdim (Set.univ : Set X.BasePts) = dim X :=
  (kdim_trace .univ).trans dimSet_univ

omit [SceneAPI k] in
lemma ratPt_dimCl (x : X.BasePts) : dimCl (ratPt x) = 0 :=
  dimCl_eq_zero.mpr (isMax_iff_closed.mpr (isClosed_ratPt _))

@[simp] lemma kdim_one (x : X.BasePts) : kdim {x} = 0 := by
  rw [← ratTrace_one, kdim_trace (Scene.of_closed (isClosed_ratPt _)), dimSet_singleton,
    ratPt_dimCl]; rfl

lemma kdim_nonneg (h : s.Nonempty) : 0 ≤ kdim s := by
  obtain ⟨x,hx⟩ := h
  rw [← kdim_one x]
  exact kdim_mono (Set.singleton_subset_iff.mpr hx)

lemma finite_of_trace (ha : IsConstructible a) (h : (ratPt ⁻¹' a).Finite) :
    a.Finite ∧ ∀ x ∈ a, IsClosed {x} := by
  have hc := Set.Finite.isClosed_biUnion h fun x _ => isClosed_ratPt x
  rw [← Set.image_eq_iUnion] at hc
  have sub := of_trace_sub ha (Scene.of_closed hc) (Set.subset_preimage_image _ _)
  refine ⟨(h.image _).subset sub, ?_⟩
  intro x hx
  obtain ⟨_,_,rfl⟩ := sub hx
  exact isClosed_ratPt _

lemma kdim_finite (hs : s.Finite) (hne : s.Nonempty) : kdim s = 0 := by
  refine le_antisymm (kdim_le ?_) (kdim_nonneg hne)
  intro a c h
  rw [dimSet_le_iff]
  intro x hx
  rw [dimCl_eq_zero.mpr (isMax_iff_closed.mpr ((finite_of_trace c (hs.subset h)).2 x hx))]
  exact le_rfl

variable [Scene Y]

lemma trace_image (f : X ⟶ Y) (ha : IsConstructible a) :
    ratPt ⁻¹' (ptMap f '' a) = f.app '' (ratPt ⁻¹' a) := by
  ext y
  constructor
  · rintro ⟨x,hx,e⟩
    obtain ⟨x',hx',e'⟩ := SceneAPI.enough (ha.inter
      (Scene.preimage f (Scene.of_closed (isClosed_ratPt y)))) ⟨x,hx,e⟩
    exact ⟨x',hx',ratPt_injective Y e'⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨_,hx,rfl⟩

lemma KSet.image (hs : KSet s) (f : X ⟶ Y) : KSet (f.app '' s) := by
  obtain ⟨_,c,rfl⟩ := hs
  rw [← trace_image f c]
  exact trace (SceneAPI.image f c)

omit [Scene X] [SceneAPI k] in
lemma trace_fiber (f : X ⟶ Y) (a : Set X.Pt) (y : Y.BasePts) :
    ratPt ⁻¹' (a ∩ ptMap f ⁻¹' {ratPt y}) = ratPt ⁻¹' a ∩ f.app ⁻¹' {y} := by
  rw [← ratTrace_one]
  rfl

lemma KSet.count (hs : KSet s) (f : X ⟶ Y) (d : WithBot ℕ∞)
    (hd : ∀ x ∈ s, kdim (s ∩ f.app ⁻¹' {f.app x}) = d) :
    kdim s = kdim (f.app '' s) + d := by
  obtain ⟨a,c,rfl⟩ := hs
  rw [← trace_image f c, kdim_trace (SceneAPI.image f c), kdim_trace c]
  apply SceneAPI.count f c
  intro y hy
  obtain ⟨x,hx,rfl⟩ : y ∈ f.app '' (ratPt ⁻¹' a) := by rw [← trace_image f c]; exact hy
  rw [← kdim_trace (c.inter <| Scene.preimage _ <| Scene.of_closed <| isClosed_ratPt _),
    trace_fiber,hd x hx]

lemma KSet.inj (hs : KSet s) (f : X ⟶ Y) (hf : s.InjOn f.app) :
    kdim (f.app '' s) = kdim s := by
  rw [hs.count f 0]
  · rw [add_zero]
  · intro x hx
    rw [show s ∩ f.app ⁻¹' {f.app x} = {x} from Set.ext fun _ =>
      ⟨fun h => hf h.1 hx h.2, by rintro rfl; exact ⟨hx,rfl⟩⟩, kdim_one]

lemma KSet.bij (hs : KSet s) (f : X ⟶ Y) {t} (hf : Set.BijOn f.app s t) :
    kdim t = kdim s := by rw [← hf.image_eq, hs.inj f hf.injOn]

lemma kdim_nat (h : s.Nonempty) : ∃ n : ℕ, kdim s = n := by
  have h₁ := kdim_nonneg h
  have h₂ := kdim_bound s
  generalize kdim s = d at *
  cases d with
  | bot => simp at h₁
  | coe d =>
    cases d with
    | top => exact (lt_irrefl _ h₂).elim
    | coe n => exact ⟨n, rfl⟩

lemma kdim_cancel (h : s.Nonempty) {u v} (e : u + kdim s = v + kdim s) : u = v := by
  obtain ⟨n,eq⟩ := kdim_nat h
  rwa [eq,ENat.WithBot.add_natCast_cancel] at e

end OAI.NumberTheory.Langlands.AG
