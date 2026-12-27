module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Descends
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.High
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SatHigh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.Shift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.QuotConc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Compare
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Displayed
import Mathlib.Order.Filter.Prod

/-!
# Comparison descends to regular slots

On high sections, regularity gives the universal mapping property of
the quotient slot. Thus comparison follows from preserving cokernels.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open _root_.CategoryTheory CategoryTheory Limits Filter BSD.SharedCat

variable {I J K : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
variable [Finite K] [LinearOrder K]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {V : Type*} [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
variable [Abelian C] [Abelian D] [Abelian E]

variable {A B H : Type}
variable [AddCommGroup A] [PartialOrder A]
variable [AddCommGroup B] [PartialOrder B]
variable [AddCommGroup H] [PartialOrder H]

variable [IsOrderedAddMonoid A] [IsDirectedOrder A]
variable [IsOrderedAddMonoid B] [IsDirectedOrder B]
variable [IsOrderedAddMonoid H] [IsDirectedOrder H]
variable {X : Sh I T C} {Y : Sh J U D} {Z : Sh K V E}
variable {r : RayData I A T} {s : RayData J B U} {t : RayData K H V}

variable {ps : List (Cut T)} {qs : List (Cut U)} {ls : List (Cut V)}

namespace SlotProof
open QSlot
set_option backward.isDefEq.respectTransparency false


section Projection

variable {M : T ⥤ C} {x : T}

private def Via {a b c : C} (f : a ⟶ b) (g : a ⟶ c) :=
  ∃ h, f ≫ h = g

private lemma via_iff {a b : C} {f : M.obj x ⟶ a} (hf : IsProjection M ps f)
    (g : M.obj x ⟶ b) :
    Via f g ↔ Kills M ps g :=
  ⟨by rintro ⟨u,rfl⟩ p hp; rw [← Category.assoc, hf.kills p hp, zero_comp],
    hf.factors g⟩

private lemma projection_map (F : C ⥤ D) [PreservesFiniteColimits F] {a : C}
    {f : M.obj x ⟶ a} (hf : IsProjection M ps f) :
    IsProjection (M ⋙ F) ps (F.map f) := by
  have := hf.epi
  refine ⟨fun p hp => ?_, (inferInstance : Epi (F.map f)), ?_⟩
  · change F.map (inc M p x) ≫ _ = 0
    rw [← Functor.map_comp, hf.kills p hp, Functor.map_zero]
  intro b g hg
  obtain ⟨u,hu⟩ := (isQuotient_whiskerRight_π F M ps x).factors g hg
  obtain ⟨v,hv⟩ := hf.factors _ (π_kills M ps x)
  exact ⟨F.map v ≫ u, by rw [← F.map_comp_assoc, hv]; exact hu⟩


private lemma via_iso {C : Type*} [Category* C] [Abelian C]
    {a b c d : C} {f : a ⟶ b} {g : c ⟶ d} (e : a ≅ c)
    (hf : Epi f) (hg : Epi g)
    (h : ∀ {z} (k : c ⟶ z), Via f (e.hom ≫ k) ↔ Via g k) :
    ∃ e' : b ≅ d, f ≫ e'.hom = e.hom ≫ g := by
  obtain ⟨u,hu⟩ := (h g).mpr ⟨𝟙 _,by simp⟩
  obtain ⟨v,hv⟩ := (h (e.inv ≫ f)).mp ⟨𝟙 _,by simp⟩
  refine ⟨⟨u,v,?_,?_⟩,hu⟩
  · rw [← cancel_epi f, ← Category.assoc, hu, Category.assoc, hv]
    simp
  · rw [← cancel_epi g, ← Category.assoc, hv, Category.assoc, hu]
    simp

private lemma kills_iso {N : U ⥤ C} {τ : TMap T U}
    (e : M ≅ τ.functor ⋙ N) {z} (g : N.obj (τ x) ⟶ z) :
    Kills M ps ((e.app x).hom ≫ g) ↔ Kills N (ps.map τ.cut) g := by
  rw [← kills_reindex_iff]
  unfold Kills inc
  refine forall_congr' fun p => forall_congr' fun _ => ?_
  rw [Iso.app_hom, e.hom.naturality_assoc]
  simp

end Projection


section Both

variable {μ : BiAdd C D E} {M : T ⥤ C} {N : U ⥤ D}
variable {x : T} {y : U} {a : C} {b : D}
variable {f : M.obj x ⟶ a} {g : N.obj y ⟶ b}
variable (hf : IsProjection M ps f) (hg : IsProjection N qs g)
variable [PreservesFiniteColimits (μ.left a)]
variable [∀ b, PreservesFiniteColimits (μ.right b)]
include hf hg

private lemma epi_both : Epi (μ.map f g) := by
  have hr : Epi (μ.map f (𝟙 (N.obj y))) := (projection_map (μ.right _) hf).epi
  have hl : Epi (μ.map (𝟙 a) g) := (projection_map (μ.left a) hg).epi
  have := epi_comp (μ.map f (𝟙 _)) (μ.map (𝟙 _) g)
  rwa [μ.comp_map, Category.id_comp, Category.comp_id] at this

private lemma via_both {z} (h : μ.obj (M.obj x) (N.obj y) ⟶ z) :
    Via (μ.map f g) h ↔
      Kills (M ⋙ μ.right (N.obj y)) ps (x := x) h ∧
      Kills (N ⋙ μ.left (M.obj x)) qs (x := y) h := by
  constructor
  · rintro ⟨u,rfl⟩
    constructor
    · intro p hp
      change μ.map (inc M p x) (𝟙 _) ≫ _ = _
      rw [μ.comp_map_assoc, hf.kills p hp, μ.map_zero₁, zero_comp]
    · intro q hq
      change μ.map (𝟙 _) (inc N q y) ≫ _ = _
      rw [μ.comp_map_assoc, hg.kills q hq, μ.map_zero₂, zero_comp]
  · rintro ⟨hh,hh'⟩
    obtain ⟨u,hu⟩ := (projection_map (μ.right _) hf).factors _ hh
    change μ.map f (𝟙 _) ≫ u = h at hu
    have k : Kills (N ⋙ μ.left a) qs (x := y) u := by
      intro q hq
      have := hh' q hq
      rw [← hu] at this
      change μ.map (𝟙 _) (inc N q y) ≫ _ = _ at this ⊢
      rw [μ.comp_map_assoc, Category.id_comp, Category.comp_id] at this
      have : Epi (μ.map f (𝟙 (N.obj (y-q)))) := (projection_map (μ.right _) hf).epi
      rwa [← cancel_epi (μ.map f (𝟙 _)), μ.comp_map_assoc, Category.comp_id,
        Category.id_comp, comp_zero]
    obtain ⟨v,hv⟩ := (projection_map (μ.left _) hg).factors _ k
    change μ.map (𝟙 _) g ≫ v = u at hv
    rw [← hv, μ.comp_map_assoc, Category.comp_id, Category.id_comp] at hu
    exact ⟨v,hu⟩

end Both


/-- If translating by every proposed cut respects our high filter, we
can arrange corners. -/
private lemma corners {α : Type*} {L : Filter α} {d : α → T} {P : T → Prop}
    (h : ∀ᶠ a in L, P (d a))
    (shift : ∀ p ∈ ps, ∃ f, Tendsto f L L ∧ ∀ a, d (f a) = d a - p.val) :
    ∀ᶠ a in L, Corners ps (d a) P := by
  induction ps with
  | nil => simpa
  | cons p ps ih =>
    obtain ⟨f,hf,ef⟩ := shift p List.mem_cons_self
    specialize ih (fun q hq => shift q (List.mem_cons_of_mem _ hq))
    filter_upwards [ih,hf.eventually ih] with a ha hfa
    rw [Corners.cons, ← ef]; exact ⟨ha,hfa⟩

private abbrev proj (X : Sh I T C) (ps : List (Cut T)) := Γmap (π X ps)

private abbrev Presents (X : Sh I T C) (ps : List (Cut T)) (x : T) :=
  IsProjection (Γ X) ps ((proj X ps).app x)

section Single

variable {F : C ⥤ D} [PreservesFiniteLimits F] [PreservesFiniteColimits F]
variable {τ : TMap T U}

private lemma single {F : C ⥤ D} [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {τ : TMap T U} (S : Txn F τ X Y) {x}
    (hx : Presents X ps x) (hy : Presents Y qs (τ x))
    (cuts : ∀ q, q ∈ qs ↔ q ∈ ps.map τ.cut) :
    ∃ e, F.map ((proj X ps).app x) ≫ Iso.hom e =
      (S.app x).hom ≫ (proj Y qs).app (τ x) := by
  apply via_iso _ (projection_map F hx).epi hy.epi
  intro z k
  rw [via_iff (projection_map F hx), via_iff hy]
  refine (kills_iso S.iso k).trans ?_
  unfold Kills
  simp only [cuts]


lemma txn (S : Txn F τ X Y)
    (rays : τ.Rays r s)
    (hX : r.IsWeak X) (hY : s.IsWeak Y) (cx : r.ConcentratedHigh (RΓ X))
    (hp : QSlot.Regular X ps) (hq : QSlot.Regular Y qs)
    (cuts : ∀ q, q ∈ qs ↔ q ∈ ps.map τ.cut) :
    S.Descends ps qs := by
  let P (x) := Presents X ps x ∧ Corners qs (τ x) (Concentrated Y)
  have high : ∀ᶠ x in r.high, P x := by
    refine (hp.isProjection_high cx).and (corners (Eventually.mono cx (fun _ => S.conc)) ?_)
    intro q hq
    obtain ⟨p,-,rfl⟩ := List.mem_map.mp ((cuts q).mp hq)
    exact ⟨_, r.high_shift (-p.val), fun x => by simp [τ.add,sub_eq_add_neg]⟩
  choose e he using fun x (hx : P x) => single S hx.1 (hq.isProjection hx.2) cuts
  let seed : Txn.Seed F τ r s (QSlot X ps) (QSlot Y qs) :=
    { p := P
      hp := high
      rays := rays
      weakX := hX.qslot _
      weakY := hY.qslot _
      highX := hp.concentratedHigh cx
      conc := fun hx => hq.concentrated hx.2
      app := e _
      naturality := by
        intro x x' hx hx' i
        have : Epi (F.map ((proj X ps).app x)) := (projection_map F hx.1).epi
        rw [← cancel_epi (F.map ((proj X ps).app x)), ← F.map_comp_assoc,
          ← NatTrans.naturality, F.map_comp_assoc, he, S.naturality_assoc,
          NatTrans.naturality, ← Category.assoc, ← Category.assoc, he] }
  obtain ⟨R,hR⟩ := Txn.extendable seed
  refine ⟨R, Txn.natRel_high rays (hY.qslot _) ?_⟩
  filter_upwards [high] with x hx
  rw [hR hx]
  exact he x hx

end Single


section Stack

variable {μ : BiAdd C D E} {τ : TMap₂ T U V}

private lemma double (S : Stack μ τ X Y Z) {x y}
    (ux : Concentrated X x) (uy : Concentrated Y y)
    (hx : Presents X ps x) (hy : Presents Y qs y) (hz : Presents Z ls (τ x y))
    (cuts : ∀ l, l ∈ ls ↔ l ∈ ps.map (τ.right 0).cut ++ qs.map (τ.left 0).cut)
    [PreservesFiniteColimits (μ.left ((Γ (QSlot X ps)).obj x))]
    [∀ b, PreservesFiniteColimits (μ.right b)] :
    ∃ e, μ.map ((proj X ps).app x) ((proj Y qs).app y) ≫ Iso.hom e =
      (S.app x y).hom ≫ (proj Z ls).app (τ x y) := by
  apply via_iso _ (epi_both hx hy) hz.epi
  intro z k
  rw [via_both hx hy, via_iff hz]
  refine (and_congr (kills_iso (S.right uy).iso k) (kills_iso (S.left ux).iso k)).trans ?_
  unfold Kills
  simp only [cuts, List.mem_append, or_imp, forall_and]
  rfl


private lemma descend_high {A B H : Type}
    [AddCommGroup A] [PartialOrder A] [AddCommGroup B] [PartialOrder B]
    [AddCommGroup H] [PartialOrder H]
    [IsOrderedAddMonoid A] [IsDirectedOrder A]
    [IsOrderedAddMonoid B] [IsDirectedOrder B]
    [IsOrderedAddMonoid H] [IsDirectedOrder H]
    {X : Sh I T C} {Y : Sh J U D} {Z : Sh K V E}
    {r : RayData I A T} {s : RayData J B U} {t : RayData K H V}
    {ps : List (Cut T)} {qs : List (Cut U)} {ls : List (Cut V)}
    {μ : BiAdd C D E} {τ : TMap₂ T U V}
    (S : Stack μ τ X Y Z)
    (rl : ∀ x, (τ.left x).Rays s t) (rr : ∀ y, (τ.right y).Rays r t)
    (hZ : t.IsWeak Z) (R : Stack μ τ (QSlot X ps) (QSlot Y qs) (QSlot Z ls))
    (h : ∀ᶠ x in r.high, ∀ᶠ y in s.high,
      μ.map ((proj X ps).app x) ((proj Y qs).app y) ≫ (R.app x y).hom =
        (S.app x y).hom ≫ (proj Z ls).app (τ x y)) :
    S.Descends ps qs ls := by
  refine ⟨R, fun x y => (rr y).high_ext (hZ.qslot _) ?_⟩
  filter_upwards [h] with x' hx'
  intro i
  apply (rl x').high_ext (hZ.qslot _)
  filter_upwards [hx'] with y' hy'
  intro j
  dsimp only [TMap₂.left_apply, TMap₂.right_apply]
  simp only [Category.assoc, ← (Γ _).map_comp, homOfLE_comp]
  unfold proj at hy'
  rw [← R.naturality i j, μ.comp_map_assoc, ← NatTrans.naturality, ← NatTrans.naturality,
    ← μ.comp_map_assoc, hy', S.naturality_assoc, NatTrans.naturality]


lemma stack (S : Stack μ τ X Y Z)
    (rl : ∀ x, (τ.left x).Rays s t)
    (rr : ∀ y, (τ.right y).Rays r t)
    (hX : r.IsWeak X) (hY : s.IsWeak Y) (hZ : t.IsWeak Z)
    (cx : r.ConcentratedHigh (RΓ X)) (cy : s.ConcentratedHigh (RΓ Y))
    (hp : QSlot.Regular X ps) (hq : QSlot.Regular Y qs) (hl : QSlot.Regular Z ls)
    (cuts : ∀ l, l ∈ ls ↔ l ∈ ps.map (τ.right 0).cut ++ qs.map (τ.left 0).cut)
    (ex₁ : ∀ᶠ x in r.high,
      let G := μ.left ((Γ (QSlot X ps)).obj x)
      PreservesFiniteLimits G ∧ PreservesFiniteColimits G)
    (ex₂ : ∀ b, PreservesFiniteLimits (μ.right b) ∧ PreservesFiniteColimits (μ.right b)) :
    S.Descends ps qs ls := by
  have hz : ∀ᶠ a : T × U in r.high ×ˢ s.high, Corners ls (τ a.1 a.2) (Concentrated Z) := by
    apply corners
    · exact eventually_prod_iff.mpr ⟨_,cx,_,cy,fun {_} u {_} v => S.conc u v⟩
    · intro l hl
      rcases List.mem_append.mp ((cuts l).mp hl) with hp | hq
      · obtain ⟨p,-,rfl⟩ := List.mem_map.mp hp
        exact ⟨_, (r.high_shift (-p.val)).prodMap tendsto_id, fun a =>
          (τ.right a.2).add _ _ |>.trans (by rw [map_neg,sub_eq_add_neg]; rfl)⟩
      · obtain ⟨q,-,rfl⟩ := List.mem_map.mp hq
        exact ⟨_, tendsto_id.prodMap (s.high_shift (-q.val)), fun a =>
          (τ.left a.1).add _ _ |>.trans (by rw [map_neg,sub_eq_add_neg]; rfl)⟩
  obtain ⟨p,pp,q,qq,k⟩ := eventually_prod_iff.mp hz
  let P (x) := (p x ∧ Concentrated X x) ∧ Presents X ps x ∧
    (let G := μ.left ((Γ (QSlot X ps)).obj x)
     PreservesFiniteLimits G ∧ PreservesFiniteColimits G)
  let Q (y) := (q y ∧ Concentrated Y y) ∧ Presents Y qs y
  have ex : ∀ᶠ x in r.high, P x := (pp.and cx).and ((hp.isProjection_high cx).and ex₁)
  have ey : ∀ᶠ y in s.high, Q y := (qq.and cy).and (hq.isProjection_high cy)

  have : ∀ b, PreservesFiniteColimits (μ.right b) := fun b => (ex₂ b).2
  choose e he using fun x y (hx : P x) (hy : Q y) =>
    have := hx.2.2.2
    double S hx.1.2 hy.1.2 hx.2.1 hy.2 (hl.isProjection (k hx.1.1 hy.1.1)) cuts
  let seed : Stack.Seed μ τ r s t (QSlot X ps) (QSlot Y qs) (QSlot Z ls) :=
    { p := P
      q := Q
      hp := ex
      hq := ey
      rays_left := rl
      rays_right := rr
      weakX := hX.qslot _
      weakY := hY.qslot _
      weakZ := hZ.qslot _
      highX := hp.concentratedHigh cx
      highY := hq.concentratedHigh cy
      conc := fun hx hy => hl.concentrated (k hx.1.1 hy.1.1)
      exact_left := fun hx => hx.2.2
      exact_right := fun _ => ex₂ _
      app := e _ _
      naturality := by
        intro x y x' y' hx hy hx' hy' i j
        have := hx.2.2.2
        have := epi_both (μ := μ) hx.2.1 hy.2
        rw [← cancel_epi (μ.map ((proj X ps).app x) ((proj Y qs).app y)),
          μ.comp_map_assoc, ← NatTrans.naturality, ← NatTrans.naturality,
          ← μ.comp_map_assoc, he, S.naturality_assoc, NatTrans.naturality,
          ← Category.assoc, ← Category.assoc, he] }
  obtain ⟨R,hR⟩ := Stack.extendable seed
  apply descend_high S rl rr hZ R
  filter_upwards [ex] with x hx
  filter_upwards [ey] with y hy
  rw [hR hx hy]
  exact he x y hx hy

end Stack
end SlotProof
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
