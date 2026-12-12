module

public import OAI.AlgebraicGeometry.ZilberPink.AG.Graph
public import OAI.AlgebraicGeometry.ZilberPink.AG.ZKMap
public import OAI.AlgebraicGeometry.ZilberPink.AG.Scalar
import OAI.AlgebraicGeometry.ZilberPink.AG.AffineCover
import OAI.AlgebraicGeometry.ZilberPink.AG.GroupsDim
import OAI.NumberTheory.Transcendence.Groups.Affine.Fiber

/-!
# Dimension lower bound from fibers, via encoding in affine space
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

variable {X Y : Type} [Var X] [Var Y]

variable (X) in
lemma exists_encode :
    ∃ (ι : Type) (_ : Finite ι) (f : X → ι → ℂ), ZKMap f ∧ Function.Injective f := by
  classical
  obtain ⟨ι,_,u,_,_,a,e⟩ := exists_affine_cover X
  choose J _ g hg using fun i => exists_closedImm (X := ↥(u i))
  let p i (x : u i) (j : Option (J i)) : ℂ := j.elim 1 (g i x)
  let f (x : X) (j : Σ i, Option (J i)) :=
    if h : x ∈ u j.1 then p j.1 ⟨x,h⟩ j.2 else 0
  refine ⟨_,inferInstance,f,ZKMap.pi ?_,?_⟩
  · rintro ⟨i,j⟩
    apply zkMap_extend (f := fun y => p i y j)
    cases j
    · exact .const _
    · exact .of_morph ((hg i).morph.apply _)
  · intro x y h
    obtain ⟨i,hx⟩ := mem_iUnion.mp (e.ge (mem_univ x))
    have hy : y ∈ u i := by
      by_contra k
      simpa [f,p,hx,k] using congrFun h ⟨i,none⟩
    have k : g i ⟨x,hx⟩ = g i ⟨y,hy⟩ := funext fun j => by
      simpa [f,p,hx,hy] using congrFun h ⟨i,some j⟩
    exact congrArg Subtype.val ((hg i).imm.injective k)

lemma ZKMap.graphOn_univ {f : X → Y} (h : ZKMap f) : ZK (univ.graphOn f) := h.graphOn zk_univ

lemma ZKMap.dimZ_image_injective {f : X → Y} (h : ZKMap f) (i : Function.Injective f) (s : Set X) :
    dimZ (f '' s) = dimZ s :=
  dimZ_image_of_graph h.graphOn_univ i.injOn (subset_univ _)

variable {f : X → Y} {s : Set X} {t : Set Y} {n : ℕ}

open OAI.NumberTheory.Transcendence.Groups in
lemma ZKMap.dimZ_add_le (hf : ZKMap f) (ht : t.Nonempty) (h : t ⊆ f '' s)
    (d : ∀ y ∈ t, n ≤ dimZ (s ∩ f ⁻¹' {y})) :
    dimZ t + n ≤ dimZ s := by
  obtain ⟨ι,_,a,ha,ia⟩ := exists_encode X
  obtain ⟨κ,_,b,hb,ib⟩ := exists_encode Y
  have k := ha.prodMk (hb.comp hf)
  have i : Function.Injective (fun x => (a x,b (f x))) :=
    fun _ _ h => ia (congrArg Prod.fst h)
  rw [← hb.dimZ_image_injective ib, ← k.dimZ_image_injective i,
    dimZ_eq_zdim,dimZ_eq_zdim]
  refine regular_snd.zdim_add_le (ht.image b) ?_ ?_
  · rw [image_image]
    exact (image_mono h).trans (image_image ..).le
  · rintro _ ⟨y,hy,rfl⟩
    rw [← dimZ_eq_zdim]
    refine (d y hy).trans ((k.dimZ_image_injective i _).ge.trans (dimZ_mono ?_))
    rintro _ ⟨x,⟨hx,hxy⟩,rfl⟩
    exact ⟨mem_image_of_mem _ hx, congrArg _ (mem_singleton_iff.mp hxy)⟩

lemma Morph.dimZ_add_le (hf : Morph f) (ht : t.Nonempty) (h : t ⊆ f '' s)
    (d : ∀ y ∈ t, n ≤ dimZ (s ∩ f ⁻¹' {y})) :
    dimZ t + n ≤ dimZ s :=
  (ZKMap.of_morph hf).dimZ_add_le ht h d

lemma dimZ_prod (hs : s.Nonempty) (ht : t.Nonempty) :
    dimZ (s ×ˢ t) = dimZ s + dimZ t := by
  obtain ⟨ι,_,a,ha,ia⟩ := exists_encode X
  obtain ⟨κ,_,b,hb,ib⟩ := exists_encode Y
  have k : ZKMap (Prod.map a b) := (ha.precomp morph_fst).prodMk (hb.precomp morph_snd)
  rw [← ha.dimZ_image_injective ia, ← hb.dimZ_image_injective ib,
    ← k.dimZ_image_injective (ia.prodMap ib),prodMap_image_prod,
    dimZ_eq_zdim,dimZ_eq_zdim,dimZ_eq_zdim]
  exact Groups.zdim_prod (hs.image _) (ht.image _)

lemma dimZ_prod_le : dimZ (s ×ˢ t) ≤ dimZ s + dimZ t := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · simp
  rcases t.eq_empty_or_nonempty with rfl|ht
  · simp
  exact (dimZ_prod hs ht).le

end OAI.AlgebraicGeometry.ZilberPink.AG
