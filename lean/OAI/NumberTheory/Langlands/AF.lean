module

public import OAI.NumberTheory.Langlands.AF.AFDefs
public import OAI.NumberTheory.Langlands.RelA.RelABasic
public import OAI.NumberTheory.Langlands.LayoutSplit
public import OAI.NumberTheory.Langlands.AFBasic

/-!
# Additive functors preserve relations calculus

`F.relMap` preserves graphs and compatibility squares for all additive functors;
this action is natural in `F`. With exactness, preserves all relation operations.
-/

public section

namespace OAI.NumberTheory.Langlands

open scoped Ac
open RelA bip

variable {C D E : Ac} [Abel C] [Abel D] [Abel E]
variable {X Y Z W : C} {F G : AF C D}

namespace RelA

@[simp] theorem sb_inj {R S : RelA X Y} : R.sb = S.sb ↔ R = S :=
  (sbIso X Y).injective.eq_iff

theorem restrict_eq_pull (R : RelA X Y) (f : Mor Z X) (g : Mor Z Y) :
    R.restrict f g = (lift f g).pull R.sb := by ext; simp

/-- Naturality square from compatible isomorphisms. -/
theorem Maps.natural {R : RelA X Y} {S : RelA Z W}
    (e : IsoA X Z) (d : IsoA Y W)
    (h : R.Maps S e.hom d.hom) (k : S.Maps R e.inv d.inv) :
    R ≫ᵣ d.hom.asRel = e.hom.asRel ≫ᵣ S := by
  ext x w
  constructor
  · rintro ⟨y, hxy, rfl⟩
    exact ⟨_, rfl, h hxy⟩
  · rintro ⟨_, rfl, hxw⟩
    exact ⟨_, by simpa using k hxw, by simp⟩

end RelA

namespace AF

section

variable (F)

theorem relMap_mem (R : RelA X Y) (x : El (F X)) (y : El (F Y)) :
    F.relMap R x y ↔ (F.bipIso X Y).inv (pair x y) ∈ F.sub R.sb := by
  rw [← pair_mem_sb, sb_relMap, IsoA.push_eq_pull]; rfl

theorem relMap_pair (R : RelA X Y) (p : El (F (bip X Y))) :
    F.relMap R (F.map fst p) (F.map snd p) ↔ p ∈ F.sub R.sb := by
  rw [relMap_mem, ← bipIso_hom_fst, ← bipIso_hom_snd, Mor.seq_apply, Mor.seq_apply, pair_eta]
  simp

omit [Abel C] in
theorem exists_relMap_pair (x : El (F X)) (y : El (F Y)) :
    ∃ p : El (F (bip X Y)), F.map fst p = x ∧ F.map snd p = y := by
  obtain ⟨p, hp⟩ := (F.bipIso X Y).hom_epic (pair x y)
  exact ⟨p, by rw [← bipIso_hom_fst, Mor.seq_apply, hp, fst_pair],
    by rw [← bipIso_hom_snd, Mor.seq_apply, hp, snd_pair]⟩

theorem sub_sb (R : RelA X Y) :
    F.sub R.sb = (F.relMap R).restrict (F.map fst) (F.map snd) := by
  ext p; exact (F.relMap_pair R p).symm

theorem relMap_mono : Monotone (F.relMap (X := X) (Y := Y)) := by
  intro R S h
  rw [← sb_le, sb_relMap, sb_relMap]
  exact Mor.push_mono _ (F.sub_mono (sb_le.mpr h))

@[simp] theorem relMap_bot : F.relMap (⊥ : RelA X Y) = ⊥ := by
  rw [← sb_inj, sb_relMap, sb_bot, sub_bot, Mor.push_bot, sb_bot]

@[simp] theorem relMap_top : F.relMap (⊤ : RelA X Y) = ⊤ := by
  rw [← sb_inj, sb_relMap, sb_top, sub_top, Mor.push_top, (F.bipIso _ _).hom_epic.range, sb_top]

@[simp] theorem relMap_asRel (f : Mor X Y) : F.relMap f.asRel = (F.map f).asRel := by
  rw [← sb_inj, sb_relMap, sb_asRel, sub_graph, sb_asRel]

@[simp] theorem relMap_refl (X : C) : F.relMap (.refl X) = .refl (F X) := by
  rw [← aid_asRel, relMap_asRel, map_aid, aid_asRel]

@[simp] theorem id_relMap (R : RelA X Y) : (AF.id C).relMap R = R := by
  ext x y
  simpa using (AF.id C).relMap_pair R (pair x y)

theorem relMap_ofSb (S : Sb (bip X Y)) :
    F.relMap (ofSb S) = ofSb ((F.bipIso X Y).hom.push (F.sub S)) := by
  rw [← sb_inj, sb_relMap, sb_ofSb, sb_ofSb]

theorem pull_relMap_restrict (R : RelA X Y) (f : Mor Z X) (g : Mor Z Y) :
    (F.map (lift f g)).pull (F.sub R.sb) = (F.relMap R).restrict (F.map f) (F.map g) := by
  rw [restrict_eq_pull, sb_relMap, ← bipIso_lift, Mor.seq_pull,
    (F.bipIso X Y).hom_monic.pull_push]

theorem sub_le_restrict {R : RelA X Y} {f : Mor Z X} {g : Mor Z Y}
    {A : Sb Z} (h : A ≤ R.restrict f g) :
    F.sub A ≤ (F.relMap R).restrict (F.map f) (F.map g) := by
  apply (F.sub_mono h).trans
  rw [← pull_relMap_restrict, restrict_eq_pull]
  exact F.sub_pull_le _ _

theorem relMap_maps {R : RelA X Y} {S : RelA Z W} {f : Mor X Z} {g : Mor Y W}
    (h : R.Maps S f g) :
    (F.relMap R).Maps (F.relMap S) (F.map f) (F.map g) := by
  have h₀ : R.sb ≤ S.restrict (fst ≫ₐ f) (snd ≫ₐ g) := by
    intro p hp
    simpa using h hp
  have h' := F.sub_le_restrict h₀
  intro x y hxy
  obtain ⟨p, rfl, rfl⟩ := F.exists_relMap_pair x y
  simpa using h' ((F.relMap_pair _ _).mp hxy)

@[simp] theorem relMap_flip (R : RelA X Y) :
    F.relMap R.flip = (F.relMap R).flip := by
  have aux {X Y : C} (R : RelA X Y) : F.relMap R.flip ≤ (F.relMap R).flip := by
    intro x y hxy
    obtain ⟨p, rfl, rfl⟩ := F.exists_relMap_pair x y
    have : R.flip.sb ≤ R.restrict snd fst := le_rfl
    exact F.sub_le_restrict this ((F.relMap_pair _ _).mp hxy)
  exact le_antisymm (aux R) (flip_le_flip.mp (aux R.flip))

end

theorem Faithful.relMap_le (h : F.Faithful) {R S : RelA X Y} :
    F.relMap R ≤ F.relMap S ↔ R ≤ S := by
  rw [← sb_le, sb_relMap, sb_relMap, (F.bipIso _ _).hom_monic.push_le_push, h.sub_le_sub, sb_le]

theorem Faithful.relMap_injective (h : F.Faithful) :
    Function.Injective (F.relMap (X := X) (Y := Y)) :=
  fun _ _ e => le_antisymm (h.relMap_le.mp e.le) (h.relMap_le.mp e.ge)

namespace Exact

variable (h : F.Exact)
include h

theorem relMap_inf (R S : RelA X Y) :
    F.relMap (R ⊓ S) = F.relMap R ⊓ F.relMap S := by
  rw [← sb_inj, sb_inf, sb_relMap, sb_relMap, sb_relMap, sb_inf, h.sub_inf,
    (F.bipIso _ _).hom_monic.push_inf]

theorem relMap_sup (R S : RelA X Y) :
    F.relMap (R ⊔ S) = F.relMap R ⊔ F.relMap S := by
  rw [← sb_inj, sb_sup, sb_relMap, sb_relMap, sb_relMap, sb_sup, h.sub_sup, Mor.push_sup]

theorem sub_restrict (R : RelA X Y) (f : Mor Z X) (g : Mor Z Y) :
    F.sub (R.restrict f g) = (F.relMap R).restrict (F.map f) (F.map g) := by
  rw [restrict_eq_pull, h.sub_pull, pull_relMap_restrict]

theorem sub_rel_push (R : RelA X Y) (A : Sb X) :
    F.sub (R.push A) = (F.relMap R).push (F.sub A) := by
  rw [push_eq, h.sub_push, h.sub_inf, h.sub_pull, push_eq, sb_relMap, ← bipIso_hom_fst,
    ← bipIso_hom_snd, Mor.seq_push, Mor.seq_pull, Mor.push_inf_pull]

theorem sub_rel_pull (R : RelA X Y) (B : Sb Y) :
    F.sub (R.pull B) = (F.relMap R).pull (F.sub B) := by
  rw [pull, h.sub_rel_push, relMap_flip]; rfl

theorem sub_rel_range (R : RelA X Y) :
    F.sub R.range = (F.relMap R).range := by simpa using h.sub_rel_push R ⊤

theorem sub_rel_dom (R : RelA X Y) :
    F.sub R.dom = (F.relMap R).dom := by simpa using h.sub_rel_pull R ⊤

theorem sub_rel_mulVal (R : RelA X Y) :
    F.sub R.mulVal = (F.relMap R).mulVal := by simpa using h.sub_rel_push R ⊥

theorem sub_rel_ker (R : RelA X Y) :
    F.sub R.ker = (F.relMap R).ker := by simpa using h.sub_rel_pull R ⊥

theorem relMap_prod_rel (R : RelA X Y) (S : RelA Z W) (a b) :
    F.relMap (R.prod S) a b ↔
      F.relMap R (F.map fst a) (F.map fst b) ∧ F.relMap S (F.map snd a) (F.map snd b) := by
  obtain ⟨p, rfl, rfl⟩ := F.exists_relMap_pair a b
  have e : (R.prod S).sb =
      R.restrict (fst ≫ₐ fst) (snd ≫ₐ fst) ⊓ S.restrict (fst ≫ₐ snd) (snd ≫ₐ snd) := by
    ext; simp
  rw [relMap_pair, e, h.sub_inf, h.sub_restrict, h.sub_restrict]
  simp

theorem relMap_prod_rel_iff (R : RelA X Y) (S : RelA Z W) (a b) :
    F.relMap (R.prod S) a b ↔
      (F.relMap R).prod (F.relMap S) ((F.bipIso _ _).hom a) ((F.bipIso _ _).hom b) := by
  rw [h.relMap_prod_rel, prod_rel]
  simp only [← Mor.seq_apply, bipIso_hom_fst, bipIso_hom_snd]

theorem relMap_prod_natural (R : RelA X Y) (S : RelA Z W) :
    F.relMap (R.prod S) ≫ᵣ (F.bipIso _ _).hom.asRel =
      (F.bipIso _ _).hom.asRel ≫ᵣ (F.relMap R).prod (F.relMap S) := by
  apply Maps.natural
  · exact fun _ _ => (h.relMap_prod_rel_iff ..).mp
  · intro x y hxy
    rw [h.relMap_prod_rel_iff]
    simpa using hxy

theorem relMap_seq (R : RelA X Y) (S : RelA Y Z) :
    F.relMap (R ≫ᵣ S) = F.relMap R ≫ᵣ F.relMap S := by
  rw [← sb_inj, sb_relMap, sb_seq, h.sub_rel_push, ← asRel_push, ← seq_push,
    h.relMap_prod_natural, relMap_refl, seq_push, asRel_push, ← sb_relMap, ← sb_seq]

theorem seq_relMap (H : AF D E) (R : RelA X Y) :
    (F.seq H).relMap R = H.relMap (F.relMap R) := by
  rw [← sb_inj, sb_relMap, h.seq_sub, sb_relMap, sb_relMap,
    H.sub_push_of_monic (F.bipIso _ _).hom_monic, ← Mor.seq_push]
  have e : ((F.seq H).bipIso X Y).hom =
      H.map (F.bipIso X Y).hom ≫ₐ (H.bipIso _ _).hom :=
    (H.bipIso_lift (F.map fst) (F.map snd)).symm
  rw [e]

end Exact
end AF

theorem AT.relMap_maps (α : AT F G) (R : RelA X Y) :
    (F.relMap R).Maps (G.relMap R) (α.app X) (α.app Y) := by
  intro x y hxy
  obtain ⟨p, rfl, rfl⟩ := F.exists_relMap_pair x y
  rw [F.relMap_pair] at hxy
  rw [← Mor.seq_apply, α.natural, ← Mor.seq_apply (F.map snd), α.natural,
    Mor.seq_apply, Mor.seq_apply, G.relMap_pair]
  exact α.sends_sub _ hxy

theorem AI.relMap_natural (α : AI F G) (R : RelA X Y) :
    F.relMap R ≫ᵣ (α.app Y).hom.asRel = (α.app X).hom.asRel ≫ᵣ G.relMap R :=
  Maps.natural _ _ (α.hom.relMap_maps R) (α.inv.relMap_maps R)

theorem AI.relMap_iff (α : AI F G) (R : RelA X Y) (x y) :
    G.relMap R ((α.app _).hom x) ((α.app _).hom y) ↔ F.relMap R x y := by
  refine ⟨fun h => ?_, fun h => α.hom.relMap_maps R h⟩
  have := α.inv.relMap_maps R h
  change F.relMap R ((α.app _).inv _) ((α.app _).inv _) at this
  simpa using this

end OAI.NumberTheory.Langlands
