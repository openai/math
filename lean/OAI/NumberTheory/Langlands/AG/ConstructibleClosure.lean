module

public import OAI.NumberTheory.Langlands.AG.ConstructibleAPI
import OAI.NumberTheory.Langlands.AG.FiberDimension.Pieces
import OAI.NumberTheory.Langlands.AG.T0
import Mathlib.Topology.Spectral.ConstructibleTopology

/-!
# Fiber dimension theorem

Use `piece` and a finite subcover in the constructible topology.
-/

open CategoryTheory Topology TopologicalSpace

namespace OAI.NumberTheory.Langlands.AG
open FiberDimension Space

namespace FiberDimension

section Topology
variable {T : Type*} [TopologicalSpace T] [NoetherianSpace T]

private lemma lc {s : Set T} (h : IsLocallyClosed s) : IsConstructible s := by
  obtain ⟨u,z,hu,hz,rfl⟩ := h
  exact ((NoetherianSpace.isCompact _).isConstructible hu).inter
    (isConstructible_compl.mp ((NoetherianSpace.isCompact _).isConstructible hz.isOpen_compl))

private lemma clopen {s : Set T} (h : IsConstructible s) :
    IsClopen (WithTopology.ofTopology ⁻¹' s : Set (WithConstructibleTopology T)) := by
  induction h using IsConstructible.empty_union_induction with
  | open_retrocompact u hu _ =>
    constructor
    swap
    · apply WithConstructibleTopology.isOpen_iff.mpr
      exact (NoetherianSpace.isCompact _).isOpen_constructibleTopology_of_isOpen hu
    · apply isOpen_compl_iff.mp
      apply WithConstructibleTopology.isOpen_iff.mpr
      exact (NoetherianSpace.isCompact _).isOpen_constructibleTopology_of_isClosed hu.isClosed_compl
  | union _ _ _ _ ih ih' => exact ih.union ih'
  | compl _ _ ih => exact ih.compl

private lemma finite_cover [QuasiSober T] {s : Set T} (h : IsConstructible s)
    {ι : Type*} (P : ι → Set T) (hc : ∀ i, IsConstructible (P i)) (eq : s = ⋃ i, P i) :
    ∃ I : Finset ι, s = ⋃ i : I, P i := by
  obtain ⟨I,e⟩ := (clopen h).isClosed.isCompact.elim_finite_subcover _
    (fun i => (clopen (hc i)).isOpen)
    (by rw [eq, Set.preimage_iUnion])
  refine ⟨I,Set.Subset.antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp (@e (WithTopology.toTopology _ x) hx)
    exact Set.mem_iUnion.mpr ⟨⟨i,hi⟩,hx⟩
  · rw [eq]; exact Set.iUnion_subset (fun i => Set.subset_iUnion P i.val)

omit [NoetherianSpace T] in
/-- Factors through finitely many constructible sets. -/
private lemma factors {ι : Type*} [Finite ι] {α : Type*} (f : T → α)
    (P : ι → Set T) (h : ∀ i, IsConstructible (P i))
    (fac : ∀ x y, (∀ i, x ∈ P i ↔ y ∈ P i) → f x = f y) (t : Set α) :
    IsConstructible (f ⁻¹' t) := by
  let c (x : T) := {i | x ∈ P i}
  have : f ⁻¹' t = ⋃ p : c '' (f ⁻¹' t), ⋂ i, {x | x ∈ P i ↔ i ∈ p.val} := by
    ext x
    rw [Set.mem_iUnion]
    exact ⟨fun hx => ⟨⟨_,x,hx,rfl⟩, Set.mem_iInter.mpr fun _ => Iff.rfl⟩, by
      rintro ⟨⟨_,y,hy,rfl⟩,e⟩
      rw [Set.mem_preimage, fac x y (Set.mem_iInter.mp e)]
      exact hy⟩
  rw [this]
  refine .iUnion fun p => .iInter fun i => ?_
  by_cases b : i ∈ p.val
  · simpa only [b, iff_true, Set.ofPred_mem_eq] using h i
  · simp only [b, iff_false]; exact (h i).compl
end Topology

variable {k : Type} [Field k] {X Y : Space k}

private lemma scheme_sober [IsScheme X] : QuasiSober X.Pt := by
  have h : IsOpenCover (fun c : Chart X => (⟨_, c.openImm.isOpen⟩ : Opens X.Pt)) :=
    top_unique fun x _ => Opens.mem_iSup.mpr (by
      obtain ⟨c, hc⟩ := Chart.cover x
      rw [← c.range_ptMap] at hc
      exact ⟨c, hc⟩)
  exact h.quasiSober_iff_forall.mpr fun c =>
    (c.openImm.pt.isEmbedding.toHomeomorph.symm.trans (ptSpec _)).isOpenEmbedding.quasiSober

private lemma add_dimSet (d : WithBot ℕ∞) (s : Set X.Pt) :
    d + dimSet s = ⨆ x ∈ s, d + (dimCl x : WithBot ℕ∞) := by
  cases d with
  | bot => simp
  | coe d =>
    rcases s.eq_empty_or_nonempty with rfl | h
    · simp
    have := h.to_subtype
    unfold dimSet
    rw [← iSup_subtype (f := fun x : s => (dimCl x.val : WithBot ℕ∞)), ← WithBot.coe_iSup (OrderTop.bddAbove _), ← WithBot.coe_add,
      ENat.add_iSup, WithBot.coe_iSup (OrderTop.bddAbove _), iSup_subtype]
    simp only [WithBot.coe_add]

private lemma exists_closed
    (hx : Small X) {s : Set X.Pt} (hs : IsConstructible s) (h : s.Nonempty) :
    ∃ x ∈ s, IsClosed {x} := by
  have := hx.scheme
  obtain ⟨_,mem⟩ := h
  obtain ⟨B,inst,i,hi,-,sub⟩ := source hs mem isOpen_univ (Set.mem_univ _)
  obtain ⟨m,hm⟩ := Ideal.exists_maximal B
  let z := (ptSpec B).symm ⟨m,hm.isPrime⟩
  refine ⟨_, (sub (Set.mem_range_self z)).1, ?_⟩
  rw [← isMax_iff_closed, ← dimCl_eq_zero, hi.dim hx, dimCl_spec,
    Homeomorph.apply_symm_apply, Order.coheight_eq_zero, PrimeSpectrum.isMax_iff]
  exact hm

variable (hx : Small X) (hy : Small Y) (f : X ⟶ Y)
include hx hy

private lemma slice (s : Set X.Pt) (y : Y.Pt) :
    (dimCl y : WithBot ℕ∞) + fiberDim f s y = dimSet (s ∩ ptMap f ⁻¹' {y}) := by
  unfold fiberDim
  rw [add_dimSet]
  have h := (lfe f hx hy).dimCl_formula hx hy y
  apply le_antisymm
  · refine iSup₂_le fun z hz => ?_
    rw [← WithBot.coe_add, ← h]
    exact dimCl_le_dimSet ⟨hz,fiber.maps _ _ _⟩
  · apply dimSet_le_iff.mpr
    rintro x ⟨m,e⟩
    obtain ⟨z,rfl⟩ := fiber.exists_pt f y x e
    rw [h, WithBot.coe_add]
    exact le_iSup₂_of_le z m le_rfl

private lemma piece_dim {Z : Space k} {i : Z ⟶ X} {n : ℕ} (hi : Emb i)
    (u : Uniform (i ≫ f) n) {y : Y.Pt} (mem : y ∈ Set.range (ptMap (i ≫ f))) :
    fiberDim f (Set.range (ptMap i)) y = ((n : ℕ∞) : WithBot ℕ∞) := by
  have hc : Function.Injective ((dimCl y : WithBot ℕ∞) + ·) := by
    intro a b h
    beta_reduce at h
    cases a <;> cases b
    · rfl
    · simp only [WithBot.add_bot, ← WithBot.coe_add, WithBot.bot_ne_coe] at h
    · simp only [WithBot.add_bot, ← WithBot.coe_add, WithBot.coe_ne_bot] at h
    · rw [← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_eq_coe] at h
      rw [ENat.add_right_injective_of_ne_top (hy.dimCl_lt_top y).ne h]
  apply hc
  beta_reduce
  rw [slice hx hy, ← WithBot.coe_add]
  refine le_antisymm (dimSet_le_iff.mpr ?_) ?_
  · rintro _ ⟨⟨z,rfl⟩,e⟩
    have : ptMap (i ≫ f) z = y := by rw [ptMap_comp]; exact e
    rw [hi.dim hx, ← this]
    exact WithBot.coe_le_coe.mpr (u.upper z)
  · obtain ⟨z,e,d⟩ := u.sharp y mem
    rw [← d, ← hi.dim hx]
    rw [ptMap_comp] at e
    exact dimCl_le_dimSet ⟨Set.mem_range_self _,e⟩

omit hx hy in
private lemma image_iff (s : Set X.Pt) (y : Y.Pt) :
    fiberDim f s y ≠ ⊥ ↔ y ∈ ptMap f '' s := by
  rw [fiberDim, Ne, dimSet_eq_bot, ← Ne, ← Set.nonempty_iff_ne_empty]
  exact ⟨fun ⟨z,h⟩ => ⟨_,h,fiber.maps _ _ z⟩, by
    rintro ⟨x,h,e⟩
    obtain ⟨z,rfl⟩ := fiber.exists_pt f y x e
    exact ⟨z,h⟩⟩

variable [NoetherianSpace X.Pt] [NoetherianSpace Y.Pt]
  {s : Set X.Pt} (hs : IsConstructible s)
include hs

private lemma constructible (t : Set (WithBot ℕ∞)) :
    IsConstructible (fiberDim f s ⁻¹' t) := by
  have := hx.scheme
  have : QuasiSober X.Pt := scheme_sober
  choose Z i n hi hit sub u using fun x : s => piece hx hy f hs x.property
  let p x := Set.range (ptMap (i x))
  let q x := Set.range (ptMap (i x ≫ f))
  obtain ⟨I,eq⟩ := finite_cover hs p (fun x => lc (hi x).lc)
    (Set.Subset.antisymm (fun x hx => Set.mem_iUnion.mpr ⟨⟨x,hx⟩,hit _⟩) (Set.iUnion_subset sub))
  refine factors _ (fun x : I => q x) (fun x => lc (u x).locallyClosed) ?_ t
  have lw y : fiberDim f s y = ⨆ x : I, fiberDim f (p x) y := by
    unfold fiberDim
    conv => lhs; rw [eq]
    rw [Set.preimage_iUnion, dimSet_iUnion]
  have b x y (hy : y ∉ q x) : fiberDim f (p x) y = ⊥ := by
    unfold q at hy
    rw [range_comp, ← image_iff] at hy
    exact not_ne_iff.mp hy
  intro y y' h
  rw [lw, lw]
  refine iSup_congr fun x => ?_
  by_cases m : y ∈ q x
  · exact (piece_dim hx hy f (hi x) (u x) m).trans
      (piece_dim hx hy f (hi x) (u x) ((h x).mp m)).symm
  · rw [b _ _ m, b _ _ ((h x).not.mp m)]

private lemma law : FiberDimLaw f s := by
  have := hy.scheme
  have c y (e : IsClosed {y}) :
      fiberDim f s y = dimSet (s ∩ ptMap f ⁻¹' {y}) := by
    rw [← slice hx hy, dimCl_eq_zero.mpr (isMax_iff_closed.mpr e), WithBot.coe_zero, zero_add]
  have img : IsConstructible (ptMap f '' s) := by
    have eq : ptMap f '' s = fiberDim f s ⁻¹' {d | d ≠ ⊥} :=
      Set.ext fun y => (image_iff f s y).symm
    rw [eq]
    exact constructible hx hy f hs _
  have closedTest (p : WithBot ℕ∞ → Prop)
      (test : ∀ y ∈ ptMap f '' s, IsClosed {y} → p (dimSet (s ∩ ptMap f ⁻¹' {y})))
      (y) (m : y ∈ ptMap f '' s) : p (fiberDim f s y) := by
    by_contra bad
    obtain ⟨z,⟨mz,b⟩,e⟩ := exists_closed hy
      (img.inter (constructible hx hy f hs {d | ¬p d})) ⟨y,m,bad⟩
    exact b ((c z e).symm ▸ test z mz e)
  refine ⟨constructible hx hy f hs,img,fun {y} => c y,?_,?_⟩
  · intro n test
    rw [add_comm, add_dimSet]
    refine iSup₂_le fun y m => ?_
    rw [add_comm]
    exact (add_le_add le_rfl (closedTest (n ≤ ·) test y m)).trans
      ((slice hx hy _ _ _).le.trans (dimSet_mono Set.inter_subset_left))
  · intro n test
    apply dimSet_le_iff.mpr
    intro x h
    have m : ptMap f x ∈ ptMap f '' s := ⟨x,h,rfl⟩
    apply le_trans _ (add_le_add (dimCl_le_dimSet m) (closedTest (· ≤ n) test _ m))
    rw [slice hx hy]
    exact dimCl_le_dimSet ⟨h,rfl⟩

end FiberDimension

public theorem fiberDimAPI : FiberDimAPI where
  law hx hy f _ hs := law hx hy f hs
  exists_closed hx := exists_closed hx

end OAI.NumberTheory.Langlands.AG
