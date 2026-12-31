module

public import OAI.NumberTheory.Langlands.AG.Palette

/-!
# Relay colors between two fibers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG
open Space CategoryTheory

variable {k : Type} [CommRing k] {A B C : CommAlgCat.{0} k}
  {X Z : Space k} {f : Z ⟶ X} {α : Type}

variable {Y W : Space k} {g : W ⟶ Y}

namespace Coloring

/-- Identification of available branches. -/
structure Relay (f : Z ⟶ X) (g : W ⟶ Y) (x : X A) (y : Y A) where
  fw {B : _} (φ : A ⟶ B) (z : Z B) : X.map φ x = f.app z → W B
  compat {B : _} (φ : A ⟶ B) z h : Y.map φ y = g.app (fw φ z h)
  naturality {B C : _} (φ : A ⟶ B) (ψ : B ⟶ C) z h :
    W.map ψ (fw φ z h) = fw (φ ≫ ψ) (Z.map ψ z) (by rw [X.map_comp, h, f.naturality])
  inj {B : _} (φ : A ⟶ B) z z' h h' : fw φ z h = fw φ z' h' → z = z'
  surj {B : _} (φ : A ⟶ B) w : Y.map φ y = g.app w → ∃ z h, fw φ z h = w

namespace Relay

variable {x : X A} {y : Y A} (r : Relay f g x y) (φ : A ⟶ B)

def bk (w : W B) (h : Y.map φ y = g.app w) : Z B := (r.surj φ w h).choose

lemma src (w : W B) (h) : X.map φ x = f.app (r.bk φ w h) :=
  (r.surj φ w h).choose_spec.choose

lemma fw_bk (w : W B) (h h') : r.fw φ (r.bk φ w h) h' = w :=
  (r.surj φ w h).choose_spec.choose_spec

lemma eq_bk (z : Z B) w h (h' : X.map φ x = f.app z) (e : r.fw φ z h' = w) :
    z = r.bk φ w h :=
  r.inj φ z _ h' (r.src ..) (e.trans (r.fw_bk ..).symm)

lemma bk_fw (z : Z B) (h h') : r.bk φ (r.fw φ z h) h' = z :=
  (r.eq_bk φ z _ _ h rfl).symm

lemma natural_bk (ψ : B ⟶ C) w h :
    Z.map ψ (r.bk φ w h) = r.bk (φ ≫ ψ) (W.map ψ w) (by rw [Y.map_comp,h,g.naturality]) := by
  apply r.eq_bk _ _ _ _ (by rw [X.map_comp,r.src φ w h,f.naturality])
  rw [← r.naturality _ _ _ (r.src ..), r.fw_bk]

def send (c : Coloring f α A) (hc : c.base = x) : Coloring g α A where
  base := y
  color φ w h := c.color φ (r.bk φ w h) (by rw [hc]; exact r.src ..)
  lc _ _ _ := c.lc _ _ _
  naturality φ ψ w h p := by
    rw [c.naturality]
    exact congrFun (Coloring.congr rfl rfl (r.natural_bk ..)) _

lemma color_send (c : Coloring f α A) (hc : c.base = x) z h h' :
    (r.send c hc).color φ (r.fw φ z h) h' = c.color φ z (by rwa [hc]) :=
  Coloring.congr rfl rfl (r.bk_fw ..)

lemma fw_congr {φ ψ : A ⟶ B} {z z' : Z B} {h h'}
    (e : φ = ψ) (e' : z = z') : r.fw φ z h = r.fw ψ z' h' := by
  cases e; cases e'; rfl

lemma single {c : Coloring f (Option α) A} (hc : c.base = x) (hs : c.Single) :
    (r.send c hc).Single := by
  intro B φ p w w' h h' h₁ h₂
  obtain ⟨z, hz, rfl⟩ := r.surj φ w h
  obtain ⟨z', hz', rfl⟩ := r.surj φ w' h'
  rw [r.color_send] at h₁ h₂
  rw [r.naturality, r.naturality]
  exact r.fw_congr rfl (hs φ p z z' _ _ h₁ h₂)

lemma eq (c : Coloring f α A) (d : Coloring g α A) hc (hd : d.base = y)
    (h : ∀ (B) (φ : A ⟶ B) z hz h₁ h₂, c.color φ z h₁ = d.color φ (r.fw φ z hz) h₂) :
    r.send c hc = d :=
  ext hd.symm (by
    intro B φ w h₁ h₂ p
    obtain ⟨z, hz, rfl⟩ := r.surj φ w h₁
    rw [r.color_send]
    exact congrFun (h ..) _)

end Relay
end Coloring
end OAI.NumberTheory.Langlands.AG
