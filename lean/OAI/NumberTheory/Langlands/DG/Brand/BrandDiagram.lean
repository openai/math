module

public import OAI.NumberTheory.Langlands.DG.Brand.BrandWhisk
public import OAI.NumberTheory.Langlands.DG.PostWhisk

/-!
# Raising words to diagram categories
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.Brand

open CategoryTheory

variable {A C D : DGCat.{0}}

def high (K : Shape) : Brand (Enh C D) →* Brand (Enh (K ⤇ C) (K ⤇ D)) :=
  map (postFunctor K C D).h

lemma Fits.high {w : Brand (Enh C D)} {f g} (h : w.Fits f g) (K : Shape) :
    (Brand.high K w).Fits (f.post K) (g.post K) :=
  h.map _

def highIso {f g : Enh C D} (K : Shape) (e : f ≅ g) : f.post K ≅ g.post K :=
  asIso (post2 K e.hom)

lemma sig_high {f g : Enh C D} (K : Shape) (e : f ≅ g) :
    sig (highIso K e) = high K (sig e) := by
  rw [high, ← sig_map]
  exact aligned (post2_aligned K e.hom)

lemma high_pre (K : Shape) (f : Enh A C) (w : Brand (Enh C D)) :
    high K (pre f w) = pre (f.post K) (high K w) := by
  have h : (high (D:=D) K).comp (pre f) = (pre (f.post K)).comp (high K) := by
    refine ext (fun e => ?_)
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, ← sig_pre, ← sig_high, ← sig_high, ← sig_pre]
    exact aligned (post2_preMap K e.hom f)
  exact DFunLike.congr_fun h _


lemma high_post (K : Shape) (f : Enh D A) (w : Brand (Enh C D)) :
    high K (post f w) = post (f.post K) (high K w) := by
  have h : (high (C:=C) K).comp (post f) = (post (f.post K)).comp (high K) := by
    refine ext (fun e => ?_)
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, ← sig_post, ← sig_high, ← sig_high, ← sig_post]
    exact aligned (post2_postMap K f e.hom)
  exact DFunLike.congr_fun h _

lemma vertex_high {K : Shape} (w : Brand (Enh C D)) (x : Diag K C) :
    vertex x (high K w) = pre x w := by
  rw [vertex, high, ← map_comp, ← Strict.comp_h, vert_postFunctor]
  rfl

lemma post_high {K : Shape} (i : K.Obj) (w : Brand (Enh C D)) :
    post (vert D i).enh (high K w) = pre (vert C i).enh w := by
  rw [post, Strict.enh_post, push_enh, high, ← map_comp, ← Strict.comp_h, post_vert_postFunctor]
  rfl

end OAI.NumberTheory.Langlands.DG.Brand
