module

public import OAI.NumberTheory.Langlands.AG.Picked
public import OAI.NumberTheory.Langlands.SpacePullback

/-!
# Changing base of a palette
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Langlands

open Set _root_.CategoryTheory Langlands.AG Space

variable {k : Type} [CommRing k] {A B : CommAlgCat.{0} k}
  {X Z Y W : Space k} {f : Z ⟶ X} {g : W ⟶ Y} {a : W ⟶ Z} {b : Y ⟶ X}
  {α : Type} (cf : Colorable f) (s : IsPullback a g f b)

namespace Coloring

def sluice (y : Y A) : Relay g f y (b.app y) where
  fw _ w _ := a.app w
  compat φ w hw := by rw [← b.naturality, hw, s.w_app]
  naturality _ _ _ _ := (a.naturality ..).symm
  inj _ _ _ h h' e := s.app_ext e (h.symm.trans h')
  surj φ z hz := by
    rw [← b.naturality] at hz
    obtain ⟨w, e, h⟩ := s.exists_app _ _ hz.symm
    exact ⟨w,h.symm,e⟩

def feed (c : Coloring g α A) : Coloring f α A :=
  (sluice s c.base).send c rfl

lemma feed_base (c : Coloring g α A) : (feed s c).base = b.app c.base := rfl

lemma feed_color (c : Coloring g α A) (φ : A ⟶ B) w h h' :
    (feed s c).color φ (a.app w) h = c.color φ w h' :=
  (sluice s c.base).color_send φ c rfl w h' h

lemma feed_eq {c : Coloring g α A} {d : Coloring f α A}
    (hb : d.base = b.app c.base)
    (h : ∀ (B) (φ : A ⟶ B) w h₁ h₂, c.color φ w h₁ = d.color φ (a.app w) h₂) :
    feed s c = d :=
  (sluice s c.base).eq c d rfl hb fun _ _ _ _ => h _ _ _

lemma feed_map (c : Coloring g α A) (φ : A ⟶ B) :
    feed s (c.map φ) = (feed s c).map φ := by
  apply feed_eq s (b.naturality φ _).symm
  intro C ψ w h₁ h₂
  exact (feed_color s c (φ ≫ ψ) w _ _).symm

lemma Single.feed {c : Coloring g (Option α) A} (h : c.Single) : (feed s c).Single :=
  (sluice s c.base).single rfl h

lemma feed_inj {c d : Coloring g α A} (e : feed s c = feed s d) (h : c.base = d.base) :
    c = d := by
  refine ext h fun B φ w h₁ h₂ => congrFun ?_
  rw [← feed_color s c, ← feed_color s d]
  · exact Coloring.congr e rfl rfl
  · rw [feed_base,← b.naturality,h₂,s.w_app]
  · rw [feed_base,← b.naturality,h₁,s.w_app]

def well (c : Coloring f α A) (y : Y A) (e : c.base = b.app y) : Coloring g α A where
  base := y
  color φ w h := c.color φ (a.app w) (by rw [e, ← b.naturality, h, s.w_app])
  lc _ _ _ := c.lc _ _ _
  naturality _ _ _ _ _ := (c.naturality ..).trans
    (congrFun (Coloring.congr rfl rfl (a.naturality ..).symm) _)

lemma feed_well (c : Coloring f α A) (y : Y A) (e : c.base = b.app y) :
    feed s (well s c y e) = c :=
  feed_eq s e fun _ _ _ _ _ => rfl

lemma Single.well {c : Coloring f (Option α) A} (h : c.Single)
    (y : Y A) (e : c.base = b.app y) :
    (well s c y e).Single := by
  intro B φ p w w' h₁ h₂ hw hw'
  apply s.app_ext
  · rw [a.naturality, a.naturality]
    exact h φ p _ _ _ _ hw hw'
  · rw [g.naturality,g.naturality,←h₁,←h₂]

end Coloring

include cf s in
lemma Colorable.pull : Colorable g := by
  intro α A
  let := cf α A
  refine small_of_injective (f := fun c => (Coloring.feed s c,c.base)) ?_
  exact fun _ _ e => Coloring.feed_inj s (Prod.mk.inj e).1 (Prod.mk.inj e).2

namespace palette

def bank (α : Type) : palette g α ⟶ palette f α :=
  lift cf (fun x => Coloring.feed s (read x))
    (fun φ x => by rw [read_map,Coloring.feed_map])
    (fun x => (single x).feed s)

lemma read_bank (x : palette g α A) :
    read ((bank cf s α).app x) = Coloring.feed s (read x) :=
  read_write cf _ ((single x).feed s)

lemma bank_proj_app (x : palette g α A) :
    (proj f α).app ((bank cf s α).app x) = b.app ((proj g α).app x) :=
  congrArg Coloring.base (read_bank cf s x)

lemma bank_proj (α : Type) : bank cf s α ≫ proj f α = proj g α ≫ b :=
  hom_ext fun _ => bank_proj_app cf s

lemma pb_bank (α : Type) : IsPullback (bank cf s α) (proj g α) (proj f α) b := by
  refine isPullback_of_app (bank_proj cf s α) ?_ ?_
  · intro A x x' h h'
    refine read_injective (Coloring.feed_inj s ?_ h')
    rw [← read_bank cf,← read_bank cf,h]
  · intro A x y e
    refine ⟨write (cf.pull s) _ ((single x).well s y e), ?_, ?_⟩
    · exact read_injective (by erw [read_bank,read_write,Coloring.feed_well])
    · exact congrArg Coloring.base (read_write (cf.pull s) _ ((single x).well s y e))

lemma picked_bank_of (x : palette g α A) (w : W A) (i : α)
    (h : g.app w = (proj g α).app x) :
    Picked ((bank cf s α).app x) (a.app w) i ↔ Picked x w i := by
  unfold Picked
  rw [read_bank]
  have h' : Y.map (𝟙 A) (read x).base = g.app w := (Y.map_id _).trans h.symm
  have h'' : X.map (𝟙 A) (Coloring.feed s (read x)).base = f.app (a.app w) := by
    rw [Coloring.feed_base,← b.naturality,h',s.w_app]
  constructor
  · rintro ⟨_,hh⟩
    rw [Coloring.feed_color s _ _ _ _ h'] at hh
    exact ⟨_,hh⟩
  · rintro ⟨_,hh⟩
    exact ⟨h'',by rwa [Coloring.feed_color s _ _ _ _ h']⟩

lemma picked_bank (x : palette g α A) (z : Z A) (i : α) :
    Picked ((bank cf s α).app x) z i ↔ ∃ w, Picked x w i ∧ a.app w = z := by
  constructor
  · intro h
    have h₀ := h.over
    rw [bank_proj_app] at h₀
    obtain ⟨w,rfl,e⟩ := s.exists_app _ _ h₀.symm
    exact ⟨w,(picked_bank_of cf s _ _ _ e).mp h,rfl⟩
  · rintro ⟨w,h,rfl⟩
    exact (picked_bank_of cf s _ _ _ h.over.symm).mpr h

lemma cap_bank (α : Type) : ptMap (bank cf s α) ⁻¹' cap f α = cap g α := by
  apply Subset.antisymm
  · refine preimage_cap_subset _ fun _ _ x z i hx => ?_
    obtain ⟨_,h,_⟩ := (picked_bank ..).mp hx
    exact h.cap
  · refine cap_subset fun _ _ x w i h p => ?_
    rw [mem_preimage,ptMap_point]
    exact ((picked_bank ..).mpr ⟨w,h,rfl⟩).cap p

end OAI.NumberTheory.Langlands.AG.palette
