module

public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Relative.Test
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Tensor
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Pic
import OAI.NumberTheory.BSD.RADCOM.EC.AG.Relative.Adjunction

/-! Multiplication and restriction for relative rows. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.AG

open CategoryTheory Space

variable {A R S : Type} [CommRing A] [CommRing R] [CommRing S]
variable {X Y T : Space A}
variable {m : Type} [Fintype m] [DecidableEq m]

variable {n : Type} [Fintype n] [DecidableEq n]
variable {p : Type} [Fintype p] [DecidableEq p]
variable {U : Bundle Y p} {V : Bundle Y m} {W : Bundle Y n}
variable {L : Line (T.prod Y)}
variable {e : Matrix Unit p (T.prod Y).Fn}

open Function
open scoped Kronecker

namespace RelRow

/-- If a row generates on every fiber, it gives a surjection of bundles. -/
lemma lift_epi (h : RelRow L U e)
    {f} (hf : f ∈ (V.pull (snd T Y)).hom L.bundle)
    (hs : ∀ {F} [Field F] (q : FiberPt Y F), Surjective (q.pushEval hf)) :
    ∃ a ∈ V.hom U, Mat.SplitEpi a ∧ e * a.map (snd T Y).comap = f := by
  obtain ⟨a,ha,rfl⟩ := h.lift hf
  refine ⟨a, ha, Bundle.splitEpi_fam ha fun q y => ?_, rfl⟩
  obtain ⟨x,hx⟩ := hs q ((Line.rowHom h.mem).app q y)
  change (Line.rowHom hf).app q x = _ at hx
  rw [Line.rowHom_comp h.mem ha] at hx
  exact ⟨x, (h.bijective q).1 hx⟩

section Multiply

/-- Product of row matrices. -/
def product {i j : Type} {B : Type*} [CommRing B]
    (a : Matrix Unit i B) (b : Matrix Unit j B) :
    Matrix Unit (i × j) B :=
  (a ⊗ₖ b).submatrix (fun _ => ((),())) id

lemma product_map {i j : Type} {B C : Type*} [CommRing B] [CommRing C]
    {H : Type*} [FunLike H B C] [RingHomClass H B C] (φ : H)
    (a : Matrix Unit i B) (b : Matrix Unit j B) :
    (product a b).map φ = product (a.map φ) (b.map φ) :=
  Matrix.ext fun _ _ => map_mul φ _ _

lemma product_mul_tmul {i j : Type} [Fintype i] [Fintype j] {B : Type*} [CommRing B]
    (a : Matrix Unit i B) (b : Matrix Unit j B)
    (s : Matrix i Unit B) (t : Matrix j Unit B) :
    (product a b * Mat.tmul s t) () () = (a*s) () () * (b*t) () () :=
  Matrix.ext_iff.mpr (Mat.kron_mul_tmul a b s t) ((),()) ()

lemma product_mem {L₁ L₂ : Line Y} {a b}
    (ha : a ∈ V.hom L₁.bundle) (hb : b ∈ W.hom L₂.bundle) :
    product a b ∈ (V.tensor W).hom (L₁+L₂).bundle := by
  have k := Bundle.reindex_mem (Equiv.punitProd Unit) (.refl _) (Bundle.kron_mem ha hb)
  exact k

variable {L₁ L₂ : Line (T.prod Y)}
variable {e₁ : Matrix Unit m (T.prod Y).Fn} {e₂ : Matrix Unit n (T.prod Y).Fn}
variable (h₁ : RelRow L₁ V e₁) (h₂ : RelRow L₂ W e₂)
include h₁ h₂

lemma product_mem' :
    product e₁ e₂ ∈ ((V.tensor W).pull (snd T Y)).hom (L₁+L₂).bundle :=
  by rw [Bundle.pull_tensor]; exact product_mem h₁.mem h₂.mem

lemma product_range (q : FiberPt Y R)
    {s t} (hs : s ∈ (q.fiber L₁).sects) (ht : t ∈ (q.fiber L₂).sects) :
    ∃ z, (q.pushEval (h₁.product_mem' h₂) z).val = s*t := by
  obtain ⟨x,hx⟩ := (h₁.bijective q).2 ⟨s,hs⟩
  obtain ⟨y,hy⟩ := (h₂.bijective q).2 ⟨t,ht⟩
  have hz : Mat.tmul x.val y.val ∈ (q.vb (V.tensor W)).sects := by
    rw [FiberPt.vb, Bundle.base_tensor, Bundle.pull_tensor]
    exact Bundle.tmul_mem x.property y.property
  refine ⟨⟨_,hz⟩,?_⟩
  change _ = (Subtype.val (⟨s,hs⟩ : (q.fiber L₁).sects)) * (Subtype.val (⟨t,ht⟩ : (q.fiber L₂).sects))
  rw [← hx, ← hy]
  simp only [FiberPt.pushEval_val, product_map, Mat.tmul_map, product_mul_tmul]

lemma multiply (h : RelRow (L₁+L₂) U e)
    (hs : ∀ {F} [Field F] (q : FiberPt Y F) (s), s ∈ (q.fiber L₁ + q.fiber L₂).sects →
      ∃ x ∈ (q.fiber L₁).sects, ∃ y ∈ (q.fiber L₁).sects,
      ∃ u ∈ (q.fiber L₂).sects, ∃ v ∈ (q.fiber L₂).sects, x*u + y*v = s) :
    ∃ a ∈ (V.tensor W).hom U, Mat.SplitEpi a ∧
      e * a.map (snd T Y).comap = product e₁ e₂ := by
  refine h.lift_epi (h₁.product_mem' h₂) (fun q s => ?_)
  obtain ⟨x,hx,y,hy,u,hu,v,hv,h⟩ := hs q _ s.property
  obtain ⟨z,hz⟩ := h₁.product_range h₂ q hx hu
  obtain ⟨w,hw⟩ := h₁.product_range h₂ q hy hv
  exact ⟨z+w, Subtype.ext (by rw [map_add, Submodule.coe_add, hz, hw, h])⟩

end Multiply

section Restrict

variable (h : RelRow L U e) (g : X ⟶ T)
include h

lemma restrict_mem :
    e.map (g.prod (𝟙 _)).comap ∈ (U.pull (snd X Y)).hom (L.pull (g.prod (𝟙 _))).bundle :=
  (Bundle.comap_mem (g.prod (𝟙 _)) h.mem : _)

lemma restrict_surj (q : FiberPt Y R)
    (hs : Surjective ((q.fiber L).Γpull (g.base q.φ))) :
    Surjective (q.pushEval (h.restrict_mem g)) := by
  intro s
  obtain ⟨t,ht⟩ := hs s
  obtain ⟨x,rfl⟩ := (h.bijective q).2 t
  refine ⟨x, Subtype.ext (Eq.trans ?_ (congrArg Subtype.val ht))⟩
  rw [Line.Γpull_val, FiberPt.pushEval_val, FiberPt.pushEval_val]
  exact (Matrix.ext_iff.mpr (Matrix.map_mul (f := (g.base q.φ).comap)
    (L := e.map (q.spec T)) (M := x.val.map (toPt _).comap)) () ()).symm

lemma restrict {f} (h' : RelRow (L.pull (g.prod (𝟙 _))) V f)
    {P : Prop} (hs : P → ∀ {F} [Field F] (q : FiberPt Y F),
      Surjective ((q.fiber L).Γpull (g.base q.φ))) :
    ∃ a ∈ U.hom V, (P → Mat.SplitEpi a) ∧
      f * a.map (snd X Y).comap = e.map (g.prod (𝟙 _)).comap := by
  by_cases hp : P
  · obtain ⟨a,ha,he,hh⟩ := h'.lift_epi (h.restrict_mem g) (fun q => h.restrict_surj g q (hs hp q))
    exact ⟨a,ha,fun _ => he,hh⟩
  · obtain ⟨a,ha,hh⟩ := h'.lift (h.restrict_mem g)
    exact ⟨a,ha,fun h => (hp h).elim,hh⟩

end Restrict
end RelRow
end OAI.NumberTheory.BSD.RADCOM.AG
