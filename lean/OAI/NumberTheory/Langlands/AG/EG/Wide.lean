module

public import OAI.NumberTheory.Langlands.AG.EG.EGroupCore
public import OAI.NumberTheory.Langlands.IsBCExact
import OAI.NumberTheory.Langlands.Change

/-! # Wide

The coherent modules are a wide subcategory on any net with
a coherent affine atlas. Wetness and support are stable; for
finite presentation test at that atlas.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace EG
open Function

variable {A B : Type} [CommRing A] [CommRing B] {σ : A →+* B}
variable {L : Type} [AddCommGroup L] [Module A L]
variable {M : Type} [AddCommGroup M] [Module A M]
variable {N : Type} [AddCommGroup N] [Module A N]
variable {L' : Type} [AddCommGroup L'] [Module B L']
variable {M' : Type} [AddCommGroup M'] [Module B M']
variable {N' : Type} [AddCommGroup N'] [Module B N']
variable {f : L →ₗ[A] M} {g : M →ₗ[A] N}
variable {f' : L' →ₗ[B] M'} {g' : M' →ₗ[B] N'}
variable {u : L →ₛₗ[σ] L'} {v : M →ₛₗ[σ] M'} {w : N →ₛₗ[σ] N'}


lemma change_surj (hw : IsBC w) (hg : Surjective g) (q : ∀ x, w (g x) = g' (v x)) :
    Surjective g' := by
  intro z
  change z ∈ g'.range
  induction z using hw.inductionOn with
  | mem x => obtain ⟨y,rfl⟩ := hg x; exact ⟨_,(q y).symm⟩
  | add _ _ a b => exact Submodule.add_mem _ a b
  | smul _ _ a => exact Submodule.smul_mem _ _ a

lemma middleBC (hu : IsBC u) (hw : IsBC w)
    (e : Exact f g) (hg : Surjective g)
    (e' : Exact f' g') (hf' : Injective f')
    (p : ∀ x, v (f x) = f' (u x)) (q : ∀ x, w (g x) = g' (v x)) :
    IsBC v := by
  have h := isBC_toChange σ M
  let i := hu.lift ((toChange σ M).comp f)
  have c : (h.lift v).comp i = f' := by
    apply hu.ext
    simp [i,p]
  let j := g'.comp (h.lift v)
  have b (x) : w (g x) = j (toChange σ M x) := by simp [j,q]
  have a : Exact i j := hu.preserves_exact h hw (fun _ => by simp [i]) b e (.inr hg)
  have d y : h.lift v (i y) = f' y := DFunLike.congr_fun c y
  rw [h.iff_bijective_lift]
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨y,rfl⟩ := (a x).mp (by simp [j,hx])
    rw [d] at hx
    rw [hf' (hx.trans (map_zero _).symm),map_zero]
  · intro z
    obtain ⟨x,bx⟩ := change_surj hw hg b (g' z)
    obtain ⟨y,by'⟩ := (e' (z - h.lift v x)).mp (by rw [map_sub]; exact sub_eq_zero.mpr bx.symm)
    exact ⟨i y + x, by rw [map_add,d,by',sub_add_cancel]⟩

lemma exactQ (s : Submodule A M) : Exact s.subtype s.mkQ := by
  intro x
  rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
  exact ⟨fun h => ⟨⟨x,h⟩,rfl⟩, by rintro ⟨y,rfl⟩; exact y.property⟩

lemma restrictBC (hv : IsBC v) (j : σ.Flat) {s : Submodule A M} {t : Submodule B M'}
    (h : s ≤ t.comap v) (le : t ≤ spanMap v s) :
    IsBC (v.restrict (@h)) := by
  obtain rfl := le.antisymm (spanMap_le.mpr h)
  exact hv.of_left_exact (hv.mapQ s) j (exactQ _) (Submodule.subtype_injective _)
    (exactQ _) (Submodule.subtype_injective _) (fun _ => rfl) (fun _ => rfl)

lemma fp_middle (hl : Module.FinitePresentation A L) (hn : Module.FinitePresentation A N)
    (hf : Injective f) (e : Exact f g) (hg : Surjective g) : Module.FinitePresentation A M := by
  have : Module.FinitePresentation A g.ker := by
    rw [e.linearMap_ker_eq]
    exact .of_equiv (LinearEquiv.ofInjective f hf)
  exact Module.finitePresentation_of_ker g hg

lemma fp_right (hl : Module.FinitePresentation A L) (hm : Module.FinitePresentation A M)
    (e : Exact f g) (hg : Surjective g) : Module.FinitePresentation A N := by
  apply Module.finitePresentation_of_surjective g hg
  rw [e.linearMap_ker_eq, ← Module.Finite.iff_fg]; infer_instance

def Coherent (A : Type) [CommRing A] :=
  ∀ ⦃M : Type⦄ [AddCommGroup M] [Module A M], Module.FinitePresentation A M →
    ∀ s : Submodule A M, s.FG → Module.FinitePresentation A s

lemma Coherent.range (c : Coherent A) (hl : Module.FinitePresentation A L)
    (hm : Module.FinitePresentation A M) (f : L →ₗ[A] M) :
    Module.FinitePresentation A f.range :=
  c hm _ (Module.Finite.iff_fg.mp inferInstance)

lemma Coherent.ker (c : Coherent A) (hl : Module.FinitePresentation A L)
    (hm : Module.FinitePresentation A M) (f : L →ₗ[A] M) :
    Module.FinitePresentation A f.ker := by
  have := c.range hl hm f
  have h := Module.FinitePresentation.fg_ker _ f.surjective_rangeRestrict
  rw [LinearMap.ker_rangeRestrict] at h
  exact c hl _ h

lemma Coherent.left (c : Coherent A) (hm : Module.FinitePresentation A M)
    (hn : Module.FinitePresentation A N) (hf : Injective f) (e : Exact f g) :
    Module.FinitePresentation A L := by
  have h := c.ker hm hn g
  rw [e.linearMap_ker_eq] at h
  exact .of_equiv (LinearEquiv.ofInjective f hf).symm

open BComplex

lemma Coherent.H (c : Coherent A) (P : BComplex A) (p : Module.FinitePresentation A P.M) (i) :
    Module.FinitePresentation A (P.H i) := by
  let a := (P.p i - LinearMap.id).prod P.d
  have z : Module.FinitePresentation A (P.cycles i) := by
    rw [show P.cycles i = a.ker by ext; simp [cycles, Deg, a, sub_eq_zero]]
    exact c.ker p inferInstance _
  let b : P.M →ₗ[A] P.cycles i :=
    ((P.p i).comp P.d).codRestrict _ fun x =>
      ⟨deg_p .., by rw [LinearMap.comp_apply,p_d,d_d]⟩
  refine fp_right (f := b) (g := P.cls i) p z ?_ (P.boundaries i).mkQ_surjective
  rintro ⟨x,h⟩
  change cl x h = 0 ↔ _
  rw [cl_eq_zero]
  exact ⟨fun ⟨y,e⟩ => ⟨y,Subtype.ext ((congrArg (P.p i) e).trans h.1)⟩,
    fun ⟨y,e⟩ => ⟨_,(P.p_d i y).symm.trans (congrArg Subtype.val e)⟩⟩

end EG
end OAI.NumberTheory.Langlands.AG

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space Mesh
variable {k : Type} [Field k] {X Y : Space k} {G : GD X} {s : Set X.Pt}
namespace EG

/-- Only the FP testing property of the atlas enters. -/
def Detect {A} (x : G.net.pt A) :=
  ∀ ⦃M : MD G.net⦄, M.Wet → Module.FinitePresentation A (M.obj x) →
    ∀ ⦃B⦄ (y : G.net.pt B), Module.FinitePresentation B (M.obj y)

variable {A} {x : G.net.pt A} {L M N : MD G.net}

lemma image_ok (d : Detect x) (c : Coherent A)
    (f : L ⟶ M) (l : Ok G s L) (m : Ok G s M) :
    Ok G s (MD.image f) := by
  have w : (MD.image f).Wet := by
    intro _ _ _ _ _ a h
    exact restrictBC (m.wet a h) h
      (by rintro _ ⟨v,rfl⟩; exact ⟨_,(f.nat a v).symm⟩)
      ((l.wet a h).range_le_spanMap (fun v => (f.nat a v).symm))
  refine ⟨w,d w (c.range (l.fp x) (m.fp x) (f.app x)),?_⟩
  intro _ _ y hy
  exact ⟨fun _ _ => Subtype.ext ((m.supp y hy).elim _ _)⟩

lemma right_ok (e : MD.SES L M N) (l : Ok G s L) (m : Ok G s M) : Ok G s N := by
  obtain ⟨f,g,h⟩ := e
  refine ⟨?_, fun _ y => fp_right (l.fp y) (m.fp y) (h y).2.1 (h y).2.2, ?_⟩
  · intro _ _ _ x y a k
    exact (l.wet a k).of_right_exact (m.wet a k)
      (h x).2.1 (h x).2.2 (h y).2.1 (h y).2.2 (f.nat a) (g.nat a)
  · intro _ _ x j
    have := m.supp x j
    exact (h x).2.2.subsingleton

lemma left_ok (d : Detect x) (c : Coherent A) (e : MD.SES L M N)
    (m : Ok G s M) (n : Ok G s N) : Ok G s L := by
  obtain ⟨f,g,h⟩ := e
  have w : L.Wet := by
    intro _ _ _ x y a k
    exact (m.wet a k).of_left_exact (n.wet a k) k
      (h x).2.1 (h x).1 (h y).2.1 (h y).1 (f.nat a) (g.nat a)
  refine ⟨w,d w (c.left (m.fp _) (n.fp _) (h x).1 (h x).2.1), ?_⟩
  intro _ _ y j
  have := m.supp y j
  exact (h y).1.subsingleton

lemma middle_ok (e : MD.SES L M N) (l : Ok G s L) (n : Ok G s N) : Ok G s M := by
  obtain ⟨f,g,h⟩ := e
  refine ⟨?_, fun _ y => fp_middle (l.fp _) (n.fp _) (h y).1 (h y).2.1 (h y).2.2, ?_⟩
  · intro _ _ _ x y a k
    exact middleBC (l.wet a k) (n.wet a k)
      (h x).2.1 (h x).2.2 (h y).2.1 (h y).1 (f.nat a) (g.nat a)
  · intro _ _ y j
    have := l.supp y j
    exact Function.Surjective.subsingleton
      (show Function.Surjective (f.app y) from fun v => ((h y).2.1 v).mp ((n.supp y j).elim _ _))

lemma coh_of_detect (g : G.CanNet) (d : Detect x) (c : Coherent A) : Coh G where
  can := g
  wide _ := {
    vanish := replete.vanish
    bij := replete.bij
    image := image_ok d c
    ext := middle_ok
    left := left_ok d c
    right := right_ok
  }
  fpH {P} p i w := d w (c.H (P.obj x) (p x) i)

end EG
end OAI.NumberTheory.Langlands.AG
