module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout.Display
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout.PriceLimits

/-!
# Compact predicates on displays
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout.Display

open Set
open Pre (compact)

variable {W : Field} {Y Z ι : Type} [MulAction (Endo W) Y] [MulAction (Endo W) Z]

theorem pre_inter (d : Display W Y) [Nonempty ι] (A : ι → Set Y) :
    d.pre (⋂ i, A i) = ⋂ i, d.pre (A i) := by
  refine Subset.antisymm (subset_iInter (fun i => d.pre_mono (iInter_subset _ i))) ?_
  intro x hx
  obtain ⟨y,_,g⟩ := mem_iInter.mp hx Classical.ofNonempty
  exact ⟨y,mem_iInter.mpr fun i => (d.mem g _).mp (mem_iInter.mp hx i),g⟩

theorem inter (d : Display W Y) {A : ι → Set Y} (a : ∀ i, compact (Endo W) (A i)) :
    compact (Endo W) (⋂ i, A i) := by
  apply d.compact_of_pre
  cases isEmpty_or_nonempty ι
  · rw [iInter_of_empty]; exact d.dom_compact
  rw [pre_inter]
  exact k_iInter fun i => d.pre_compact (a i)

private def graph (f : Y → Z) (A : Set Y) : Set (Y × Z) :=
  {p | p.1 ∈ A ∧ f p.1 = p.2}

private theorem graph_k {A} (a : compact (Endo W) A) {f : Y → Z}
    (eq : Pre.equivar (Endo W) f) :
    compact (Endo W) (graph f A) := by
  rcases a with rfl|⟨y,rfl⟩
  · exact .inl (eq_empty_of_forall_notMem (fun _ h => h.1))
  refine .inr ⟨(y,f y),Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨m,rfl⟩
    exact ⟨⟨m,rfl⟩,eq m y⟩
  · rintro ⟨u,v⟩ ⟨⟨m,h⟩,g⟩
    exact ⟨m,Prod.ext h ((eq m y).symm.trans ((congrArg f h).trans g))⟩

theorem project (d : Display W Y) (e : Display W Z)
    {f : Y → Z} (eq : Pre.equivar (Endo W) f)
    [Nonempty ι] {A : ι → Set Y} (dir : Directed (· ⊇ ·) A)
    (a : ∀ i, compact (Endo W) (A i)) :
    (⋂ i, f '' A i) ⊆ f '' (⋂ i, A i) := by
  let g := d.prod e
  let B (i) : Set (Tu W (d.α ⊕ e.α)) := g.pre (graph f (A i))
  have b (i) : Kpt (B i) := g.pre_compact (graph_k (a i) eq)
  have d' : Directed (· ⊇ ·) B := by
    intro i j
    obtain ⟨_,h,k⟩ := dir i j
    exact ⟨_,g.pre_mono (fun _ t => ⟨h t.1,t.2⟩),g.pre_mono (fun _ t => ⟨k t.1,t.2⟩)⟩
  intro z hz
  obtain ⟨w,s⟩ := e.surj z
  have h : w ∈ ⋂ i, snd '' B i := by
    refine mem_iInter.mpr fun i => ?_
    obtain ⟨y,hy,rfl⟩ := mem_iInter.mp hz i
    obtain ⟨x,t⟩ := d.surj y
    exact ⟨Sum.elim x w,⟨(y,f y),⟨hy,rfl⟩,t,s⟩,rfl⟩
  obtain ⟨v,hv,rfl⟩ := projection_directed b d' _ Sum.inr_injective h
  obtain ⟨⟨y,z'⟩,⟨_,eq'⟩,r⟩ := mem_iInter.mp hv Classical.ofNonempty
  exact ⟨y,mem_iInter.mpr (fun i => ((g.mem r _).mp (mem_iInter.mp hv i)).1),
    eq'.trans (e.unique r.2 s)⟩

variable (d : Display W Y)

theorem test {A} (a : compact (Endo W) A) {x y} (g : d.has x y) :
    cost {m : Endo W | m • y ∈ A} = price (orb x) (d.pre A) := by
  rw [← cost_hit x (d.pre_compact a)]
  exact congrArg cost (Set.ext fun m => (d.mem (d.move m g) A).symm)

theorem reflect (d : Display W Y) {A : Set Y} (a : compact (Endo W) A) {y : Y}
    (h : cost {m : Endo W | m • y ∈ A} = 0) : y ∈ A := by
  obtain ⟨x,g⟩ := d.surj y
  rw [d.test a g] at h
  exact (d.mem g _).mp ((d.pre_compact a).reflection h (self_orb x))

theorem above (d : Display W Y) {A : ι → Set Y} (dir : Directed (· ⊇ ·) A)
    (a : ∀ i, compact (Endo W) (A i)) (C) :
    Pre.h (cost (W := W)) C (⋂ i, A i) ≤ ⨆ i, Pre.h (cost (W := W)) C (A i) := by
  refine iSup₂_le fun y hy => ?_
  cases isEmpty_or_nonempty ι
  · rw [iInter_of_empty]
    exact cost_univ.trans_le zero_le
  obtain ⟨x,g⟩ := d.surj y
  rw [d.test (d.inter a) g,pre_inter]
  have dir' : Directed (· ⊇ ·) (d.pre ∘ A) := by
    intro i j
    obtain ⟨_,h,k⟩ := dir i j
    exact ⟨_,d.pre_mono h,d.pre_mono k⟩
  exact (price_directed (fun i => d.pre_compact (a i)) dir' _).trans
    (iSup_mono fun i => le_iSup₂_of_le y hy (d.test (a i) g).ge)

theorem price_le {A B : Set Y} (a : compact (Endo W) A) (b : compact (Endo W) B) :
    price (d.pre A) (d.pre B) ≤ Pre.h (cost (W := W)) A B := by
  rw [← h_price _ (d.pre_compact b) (d.pre_compact a)]
  refine iSup₂_le fun x hx => ?_
  obtain ⟨y,hy,g⟩ := hx
  refine le_iSup₂_of_le y hy ?_
  rw [d.test b g]
  exact (cost_hit x (d.pre_compact b)).le

private theorem hull_k (A : Set (Tu W d.α)) :
    Kpt (Pre.hull (Endo W) A) :=
  .of_separated fun _ hx => mem_iInter₂.mpr fun _ a =>
    Kpt.separated a.1 _ (fun _ t => hx _ (fun _ h => t (mem_iInter₂.mp h _ a)))

theorem hull (d : Display W Y) [Countable ι] {A : ι → Set Y}
    (a : ∀ i, compact (Endo W) (A i)) {B : Set Y} (b : compact (Endo W) B) :
    Pre.h (cost (W := W)) (Pre.hull (Endo W) (⋃ i, A i)) B ≤
      ⨆ i, Pre.h (cost (W := W)) (A i) B := by
  let C := Pre.hull (Endo W) (⋃ i, d.pre (A i))
  have k : Kpt C := d.hull_k _
  have sub : C ⊆ d.pre univ :=
    iInter₂_subset _ ⟨d.dom_compact,iUnion_subset fun _ => d.pre_mono (subset_univ _)⟩
  have le : (⋃ i, A i) ⊆ d.img C := by
    refine iUnion_subset fun i y hy => ?_
    obtain ⟨x,g⟩ := d.surj y
    exact ⟨x,mem_iInter₂.mpr (fun _ h => h.2 (mem_iUnion.mpr ⟨i,y,hy,g⟩)),g⟩
  refine iSup₂_le fun y hy => ?_
  obtain ⟨x,hx,g⟩ := mem_iInter₂.mp hy _ ⟨d.img_compact k sub,le⟩
  rw [d.test b g]
  exact (price_mono (k.orb_sub hx) _).trans
    ((price_countable _ _).trans (iSup_mono fun i => d.price_le (a i) b))

end OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout.Display
