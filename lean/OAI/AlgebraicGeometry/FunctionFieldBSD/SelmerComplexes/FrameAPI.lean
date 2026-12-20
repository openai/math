module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.Frame
public import OAI.NumberTheory.Transcendence.Geo.Cx.Cart
import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.Fiber

/-!
# Weil comparison: permanence and naturality
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Cx

variable {X : Cx} {Y : Cx} {Z : Cx}

lemma Hom.comp_mf (n : ℕ) (g : Y ⟶ₖ Z) (f : X ⟶ₖ Y) :
    (g.comp f).mf n = (g.mf n).comp (f.mf n) := rfl

lemma ShortExact.mf (n : ℕ) {f : X ⟶ₖ Y} {g : Y ⟶ₖ Z}
    (s : ShortExact f g) : ShortExact (f.mf n) (g.mf n) :=
  ShortExact.fiber_maps _ _ _ (by ext; simp) (by ext; simp) s s

end OAI.NumberTheory.Transcendence.Cx

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Sel.Frame

open OAI.NumberTheory.Transcendence Cx

structure Hom (F : Frame) (G : Frame) where
  ar : F.ar ⟶ₖ G.ar
  geo : F.geo ⟶ₖ G.geo
  res : G.res.comp ar = geo.comp F.res
  phi : G.Φ.comp geo = geo.comp F.Φ

variable {F : Frame} {G : Frame} {K : Frame}

lemma Hom.diff (f : F.Hom G) :
    (Cx.Hom.id _ - G.Φ).comp f.geo = f.geo.comp (Cx.Hom.id _ - F.Φ) := by
  ext i x
  simpa using congrArg (fun g => f.geo.f i x - g.f i x) f.phi

def Hom.W (f : F.Hom G) : F.W ⟶ₖ G.W :=
  fiber.map f.geo f.geo f.diff

lemma Hom.hs (f : F.Hom G) :
    G.hs.comp f.ar = f.W.comp F.hs := by
  ext i x
  · exact congrArg (fun g => g.f i x) f.res
  · simp [Hom.W, Frame.hs]

lemma Hom.hs_mf (f : F.Hom G) (n : ℕ) :
    (f.W.mf n).comp (F.hs.mf n) = (G.hs.mf n).comp (f.ar.mf n) :=
  congrArg (·.mf n) f.hs.symm

structure ShortExact (f : F.Hom G) (g : G.Hom K) : Prop where
  ar : Cx.ShortExact f.ar g.ar
  geo : Cx.ShortExact f.geo g.geo

namespace ShortExact

variable {f : F.Hom G} {g : G.Hom K}

lemma W (s : ShortExact f g) : Cx.ShortExact f.W g.W :=
  Cx.ShortExact.fiber_maps _ _ _ f.diff.symm g.diff.symm s.geo s.geo

lemma left (s : ShortExact f g) (hg : G.Good) (hk : K.Good) : F.Good :=
  fun n _ => ((s.ar.mf n).maps (s.W.mf n) _ _ _ (f.hs_mf n) (g.hs_mf n)).left (hg n) (hk n)

lemma mid (s : ShortExact f g) (hf : F.Good) (hk : K.Good) : G.Good :=
  fun n _ => ((s.ar.mf n).maps (s.W.mf n) _ _ _ (f.hs_mf n) (g.hs_mf n)).mid (hf n) (hk n)

end ShortExact

section
variable (hf : F.Good) (n : ℕ) [NeZero n] {i j : ℤ}

lemma hs_cupMod (h : i+2=j) (x : F.ar.H i) :
    (F.hs.mf n).H j (cupMod hf n h x) =
      fiber.δ _ (show i+1+1=j by omega) (fiber.δ _ rfl (F.res.H i x)) :=
  (AddEquiv.ofBijective _ (hf n j)).apply_symm_apply _

lemma Hom.cupMod (f : F.Hom G) (hg : G.Good) (h : i+2=j) (x : F.ar.H i) :
    Frame.cupMod hg n h (f.ar.H i x) = (f.ar.mf n).H j (Frame.cupMod hf n h x) := by
  apply (hg n j).1
  rw [hs_cupMod,
    ← AddMonoidHom.comp_apply (G.res.H _), ← Cx.Hom.comp_H, f.res,
    Cx.Hom.comp_H, AddMonoidHom.comp_apply,
    ← AddMonoidHom.comp_apply ((G.hs.mf n).H _),
    ← Cx.Hom.comp_H, ← f.hs_mf, Cx.Hom.comp_H,
    AddMonoidHom.comp_apply, hs_cupMod,
    fiber.naturality _ _ f.diff]
  apply fiber.naturality

lemma Hom.cup (f : F.Hom G) (hg : G.Good) (h : i+2=j) (x : F.ar.H i) :
    Frame.cup hg n h (f.ar.H i x) = f.ar.H j (Frame.cup hf n h x) := by
  dsimp only [Frame.cup, AddMonoidHom.comp_apply]
  rw [f.cupMod hf n, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H,
    Cx.Hom.mf, fiber.π_map, Cx.Hom.comp_H]
  rfl

lemma ShortExact.δ_cupMod {f : F.Hom G} {g : G.Hom K} (s : ShortExact f g) (hk : K.Good)
    {k w : ℤ} (h : i+2=j) (hic : i+1=k) (hjw : j+1=w) (x : K.ar.H i) :
    (s.ar.mf n).δ hjw (cupMod hk n h x) =
      cupMod hf n (show k+2=w by omega) (s.ar.δ hic x) := by
  have r : i+1+1=j := by omega
  subst k; subst r; subst w
  apply (hf n _).1
  rw [hs_cupMod,
    ← (s.ar.mf n).naturality (s.W.mf n) _ _ _ (f.hs_mf n) (g.hs_mf n),
    hs_cupMod]
  erw [(s.W.mf n).δ_fiber_δ s.W, s.W.δ_fiber_δ s.geo,
    s.ar.naturality s.geo _ _ _ f.res.symm g.res.symm, map_neg, neg_neg]

lemma ShortExact.δ_cup {f : F.Hom G} {g : G.Hom K} (s : ShortExact f g) (hk : K.Good)
    {k w : ℤ} (h : i+2=j) (hic : i+1=k) (hjw : j+1=w) (x : K.ar.H i) :
    s.ar.δ hjw (cup hk n h x) =
      cup hf n (show k+2=w by omega) (s.ar.δ hic x) := by
  dsimp only [cup, AddMonoidHom.comp_apply]
  rw [← s.δ_cupMod hf n hk h hic hjw]
  exact (s.ar.mf n).naturality s.ar _ (fiber.π _) _ rfl rfl _ _

end

end OAI.AlgebraicGeometry.FunctionFieldBSD.Sel.Frame
