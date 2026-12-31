module

public import OAI.NumberTheory.Langlands.AG.GD.Action
public import OAI.NumberTheory.Langlands.AG.EQC.Tensor
public import OAI.NumberTheory.Langlands.AG.QC.Move
public import OAI.NumberTheory.Langlands.Submodule

/-!
# Equivariant space of spanning tuples
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open Space

variable {k : Type} [CommRing k] {X : Space k}
variable {A B : CommAlgCat.{0} k} {n : ℕ}

namespace QC

structure Frame (M : QC X) (n : ℕ) (A : CommAlgCat.{0} k) where
  x : X A
  v : Fin n → M.obj x
  span : Submodule.span A (Set.range v) = ⊤

variable {M : QC X}

lemma Frame.ext {p q : Frame M n A} (e : p.x = q.x)
    (h : ∀ i, M.move e (p.v i) = q.v i) : p = q := by
  obtain ⟨x,v,hv⟩ := p
  obtain ⟨y,w,hw⟩ := q
  change x = y at e
  subst y
  obtain rfl : v = w := funext h
  rfl

lemma Frame.span_image (p : Frame M n A) {y : X B}
    {σ : A →+* B} (f : M.obj p.x →ₛₗ[σ] M.obj y) (hf : spanMap f ⊤ = ⊤) :
    Submodule.span B (Set.range (fun i => f (p.v i))) = ⊤ := by
  refine top_unique (hf.ge.trans (spanMap_le.mpr ?_))
  exact p.span.ge.trans (Submodule.span_le.mpr (by
    rintro _ ⟨i,rfl⟩; exact Submodule.subset_span (Set.mem_range_self _)))

/-- Space of spanning n-tuples. -/
def frames (M : QC X) (n : ℕ) : Space k where
  obj := Frame M n
  map φ p := ⟨_,_,p.span_image _ (M.isBC φ rfl).spanMap_top⟩
  map_id p := Frame.ext (X.map_id _) (by simp)
  map_comp φ ψ p := Frame.ext (X.map_comp ..) (by simp)

@[simp] lemma frames_map_x (φ : A ⟶ B) (p : M.frames n A) :
    ((M.frames n).map φ p).x = X.map φ p.x := rfl

@[simp] lemma frames_map_v (φ : A ⟶ B) (p : M.frames n A) (i) :
    ((M.frames n).map φ p).v i = M.map φ rfl (p.v i) := rfl

@[simps]
def framesProj (M : QC X) (n : ℕ) : M.frames n ⟶ X where
  app p := p.x
  naturality _ _ := rfl

end QC

namespace EQC

variable {G : GD X} (M : EQC G) {a : G.arr A}

/-- Acts on a frame, with prescribed endpoint. -/
def framesGo (p : M.val.frames n A) {y} (h : G.Edge a p.x y) : M.val.frames n A :=
  ⟨_,_,p.span_image (M.act h) (by
    rw [spanMap_eq_map, Submodule.map_top, LinearMap.range_eq_top]
    exact (M.act_bij h).surjective)⟩

lemma framesGo_eq (p : M.val.frames n A) {y z}
    (h : G.Edge a p.x y) (h' : G.Edge a p.x z) :
    M.framesGo p h = M.framesGo p h' := by
  obtain rfl := h.tgt.symm.trans h'.tgt
  rfl

lemma framesGo_map (p : M.val.frames n A) {y}
    (h : G.Edge a p.x y) (φ : A ⟶ B) :
    (M.val.frames n).map φ (M.framesGo p h) =
    M.framesGo ((M.val.frames n).map φ p) (h.map φ) :=
  QC.Frame.ext rfl (fun _ => M.map_act φ h (h.map φ) rfl rfl rfl _)

/-- Action on spanning tuples. -/
def framesAction (M : EQC G) (n : ℕ) : G.Action (M.val.framesProj n) where
  act a p h := M.framesGo p (a := a) ⟨h,rfl⟩
  app_act _ _ _ := rfl
  act_map φ _ _ _ := by
    rw [framesGo_map]; exact framesGo_eq ..
  act_id x p h := by
    have : x = p.x := (G.src_id _).symm.trans h
    subst x
    exact (framesGo_eq M p _ (G.edge_id _)).trans
      (QC.Frame.ext rfl (fun _ => M.act_id _))
  act_comp a b p e h := by
    have ha : G.Edge a p.x _ := ⟨h,rfl⟩
    have hb : G.Edge b _ _ := ⟨e.symm,rfl⟩
    exact (framesGo_eq M p _ (ha.comp hb)).trans
      (QC.Frame.ext rfl (fun _ => (M.act_act ha hb (ha.comp hb) rfl _).symm))

end EQC
end OAI.NumberTheory.Langlands.AG
