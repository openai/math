module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CutCore
public import OAI.NumberTheory.Langlands.RawPP.Hom.PPHomBasic

/-!
# Untyped map along predicate-system homomorphisms

Simp maps through algebraic operations. For intervals the projections are
simp lemmas in the direction `(I.map F).lo` → `I.lo.map F`.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
variable {S T U : PP Mat} {a b : Mat} (F : S.Hom T)

namespace Cut

@[simp] protected theorem map_id (X : Cut S) :
    X.map (.id S.toRawPP) = X := by
  obtain ⟨a, e, p, rfl⟩ := X.exists_place
  simp

@[simp] protected theorem map_comp (G : T.Hom U) (X : Cut S) :
    X.map (G.comp F) = (X.map F).map G := by
  obtain ⟨a, e, p, rfl⟩ := X.exists_place
  simp

@[simp] theorem shadow_map (e : Frame a) (X : Cut S) :
    shadow e (X.map F) = F (shadow e X) := by
  obtain ⟨b, f, p, rfl⟩ := X.exists_place
  simp [shadow_place_change]

@[simp] protected theorem map_bot :
    map F ⊥ = ⊥ := by
  rw [← place_bot (.single 0), map_place, F.app_bot, place_bot]

@[simp] protected theorem map_axis (s : Finset Key) :
    map F (axis s) = axis s := by simp [axis]

@[simp] protected theorem map_unit :
    map F unit = unit := by simp [unit]

theorem In.map {s : Set Key} {X : Cut S} (hx : X.In s) :
    (X.map F).In s := by
  suffices h : (X.map F).In X.keys from h.mono (in_iff.mp hx)
  rw [← le_axis, ← Cut.map_axis F]
  exact map_mono F (le_axis.mpr X.in_keys)

theorem Bare.map {X : Cut S} (hx : X.Bare) :
    (X.map F).Bare :=
  In.map F hx

@[simp] protected theorem map_graph (e : Frame a) (f : Frame b) (u : Mor a b) :
    map F (graph e f u) = graph e f u := by simp [graph, RawPP.graph]

@[simp] protected theorem map_axTo (k : Key) :
    map F (axTo k) = axTo k := Cut.map_graph ..

@[simp] protected theorem map_axFrom (s : Finset Key) (k : Key) :
    map F (axFrom s k) = axFrom s k := Cut.map_graph ..

@[simp] protected theorem map_push (u : Idx a → Key) (p : S.pred a) :
    map F (push u p) = push u (F p) := by
  obtain ⟨b, e, v, rfl⟩ := Frame.exists_factor u
  simp [← place_push]

private theorem app_finset_inf {ι : Type} (s : Finset ι) (f : ι → S.pred a) :
    F (s.inf f) = s.inf fun i => F (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s _ ih => simpa using congrArg (F (f i) ⊓ ·) ih

theorem app_rect (p : S.pred a) (q : S.pred b) :
    F (S.rect p q) = T.rect (F p) (F q) := by
  simp only [RawPP.rect, RawPP.cols, RawPP.rows, F.app_inf, app_finset_inf, F.app_pre]

end Cut

@[simp] theorem Ivl.map_lo (I : Ivl S) : (I.map F).lo = I.lo.map F := rfl
@[simp] theorem Ivl.map_hi (I : Ivl S) : (I.map F).hi = I.hi.map F := rfl

namespace Cut

@[simp] protected theorem map_sup (X Y : Cut S) :
    map F (X ⊔ Y) = (X.map F) ⊔ (Y.map F) := by
  obtain ⟨a, e, p, q, rfl, rfl⟩ := exists_joint X Y
  simp only [← place_sup, map_place, place_inj]
  simp

@[simp] protected theorem map_prod (X Y : Cut S) :
    map F (X.prod Y) = (X.map F).prod (Y.map F) := by
  obtain ⟨a, e, p, q, rfl, rfl⟩ := exists_joint X Y
  simp only [← place_prod, map_place, place_inj]
  simp [RawPP.prod]

@[simp] protected theorem map_diag (X : Cut S) :
    map F (X.diag) = (X.map F).diag := by
  obtain ⟨a, e, p, rfl⟩ := X.exists_place
  simp only [← place_diag, map_place, place_inj]
  simp

@[simp] protected theorem map_seq (R V : Cut S) :
    map F (R ≫ₖ V) = (R.map F) ≫ₖ (V.map F) := by
  classical
  obtain ⟨K, ⟨p, rfl⟩, q, rfl⟩ := (R.ev_pair.and V.ev_pair).exists
  simp only [← place_seq, map_place, place_inj]
  simp [RawPP.seq]

@[simp] protected theorem map_image (R X : Cut S) :
    map F (R.image X) = (R.map F).image (X.map F) := by
  classical
  obtain ⟨K, ⟨p, rfl⟩, q, rfl⟩ := (R.ev_pair.and X.ev_place).exists
  simp only [← place_image, map_place, place_inj]
  simp [RawPP.image]

@[simp] protected theorem map_dom (R : Cut S) :
    map F (R.dom) = (R.map F).dom := by
  obtain ⟨a, b, e, f, p, rfl⟩ := R.exists_place_pair
  simp only [← place_dom, map_place, place_inj]
  simp [RawPP.dom]

@[simp] protected theorem map_ran (R : Cut S) :
    map F (R.ran) = (R.map F).ran := by
  obtain ⟨a, b, e, f, p, rfl⟩ := R.exists_place_pair
  simp only [← place_ran, map_place, place_inj]
  simp [RawPP.ran]

@[simp] protected theorem map_ker (R : Cut S) :
    map F (R.ker) = (R.map F).ker := by
  obtain ⟨a, b, e, f, p, rfl⟩ := R.exists_place_pair
  simp only [← place_ker, map_place, place_inj]
  simp [RawPP.ker]

@[simp] protected theorem map_mulVal (R : Cut S) :
    map F (R.mulVal) = (R.map F).mulVal := by
  obtain ⟨a, b, e, f, p, rfl⟩ := R.exists_place_pair
  simp only [← place_mulVal, map_place, place_inj]
  simp [RawPP.mulVal]

@[simp] protected theorem map_rev (R : Cut S) :
    map F (R.rev) = (R.map F).rev := by
  obtain ⟨a, b, e, f, p, rfl⟩ := R.exists_place_pair
  simp only [← place_rev, map_place, place_inj]
  simp [RawPP.rev]

@[simp] protected theorem map_add (R V : Cut S) :
    map F (R + V) = (R.map F) + (V.map F) := by
  classical
  obtain ⟨K, ⟨p, rfl⟩, q, rfl⟩ := (R.ev_pair.and V.ev_pair).exists
  simp only [← place_add, map_place, place_inj]
  simp [RawPP.addGraph]

@[simp] protected theorem map_neg (R : Cut S) :
    map F (-R) = -(R.map F) := by
  obtain ⟨a, b, e, f, p, rfl⟩ := R.exists_place_pair
  simp only [← place_neg, map_place, place_inj]
  simp [RawPP.negGraph]

@[simp] protected theorem map_sub (R V : Cut S) :
    map F (R - V) = (R.map F) - (V.map F) := by
  simp [sub_def]

@[simp] protected theorem map_tensor (X Y : Cut S) :
    map F (X ⊗ᵤ Y) = (X.map F) ⊗ᵤ (Y.map F) := by
  obtain ⟨a, e, p, q, rfl, rfl⟩ := exists_joint X Y
  simp [tensor_place, app_rect]

@[simp] protected theorem map_ident (I : Ivl S) :
    map F (I.ident) = (I.map F).ident := by
  simp [Ivl.ident_eq]

@[simp] protected theorem map_zero (I J : Ivl S) :
    map F (I.zero J) = (I.map F).zero (J.map F) := by
  simp [Ivl.zero]

@[simp] protected theorem map_clamp (I : Ivl S) (X : Cut S) :
    map F (I.clamp X) = (I.map F).clamp (X.map F) := by
  simp [Ivl.clamp]

@[simp] protected theorem map_rect (I J : Ivl S) (X Y : Cut S) :
    map F (I.rect J X Y) = (I.map F).rect (J.map F) (X.map F) (Y.map F) := by
  simp [Ivl.rect, Ivl.tensor_lo]

@[simp] protected theorem map_corect (I J : Ivl S) (X Y : Cut S) :
    map F (I.corect J X Y) = (I.map F).corect (J.map F) (X.map F) (Y.map F) := by
  simp [Ivl.corect]

@[simp] protected theorem map_wk (I J : Ivl S) (R : Cut S) (K : Ivl S) :
    map F (I.wk J R K) = (I.map F).wk (J.map F) (R.map F) (K.map F) := by
  simp [Ivl.wk, Ivl.tensor_lo]

end Cut

namespace Ivl

@[simp] protected theorem map_ivl (X : Cut S) :
    map F (X.ivl) = (X.map F).ivl := by
  apply Ivl.ext <;> simp

@[simp] protected theorem map_prod (I J : Ivl S) :
    map F (I.prod J) = (I.map F).prod (J.map F) := by
  apply Ivl.ext <;> simp

@[simp] protected theorem map_sub (I : Ivl S) (X : Cut S) :
    map F (I.sub X) = (I.map F).sub (X.map F) := by
  apply Ivl.ext <;> simp

@[simp] protected theorem map_quot (I : Ivl S) (X : Cut S) :
    map F (I.quot X) = (I.map F).quot (X.map F) := by
  apply Ivl.ext <;> simp

@[simp] protected theorem map_tensor (I J : Ivl S) :
    map F (I ⊗ᵥ J) = (I.map F) ⊗ᵥ (J.map F) := by
  apply Ivl.ext <;> simp [tensor_lo, tensor_hi]

@[simp] protected theorem map_id (I : Ivl S) :
    I.map (.id S.toRawPP) = I := by apply Ivl.ext <;> simp

@[simp] protected theorem map_comp (G : T.Hom U) (I : Ivl S) :
    I.map (G.comp F) = (I.map F).map G := by apply Ivl.ext <;> simp

theorem In.map {s : Set Key} {I : Ivl S} (h : I.In s) :
    (I.map F).In s := Cut.In.map F h

theorem Bare.map {I : Ivl S} (h : I.Bare) :
    (I.map F).Bare := Cut.Bare.map F h

theorem Has.map {I : Ivl S} {X : Cut S} (h : I.Has X) :
    (I.map F).Has (X.map F) :=
  ⟨Cut.map_mono F h.1, Cut.map_mono F h.2⟩

end Ivl
namespace Cut

@[simp] protected theorem map_put (k : Key) (X : Cut S) :
    map F (put k X) = put k (X.map F) := by simp [put]

variable {I J : Ivl S} {R : Cut S}

theorem Rel.map (h : R.Rel I J) :
    (R.map F).Rel (I.map F) (J.map F) := by
  rw [Rel, ← Ivl.map_prod]
  exact Ivl.Has.map F h

theorem Hom.map (h : R.Hom I J) :
    (R.map F).Hom (I.map F) (J.map F) where
  rel := h.rel.map F
  dom := by rw [← Cut.map_dom, h.dom, Ivl.map_hi]
  mulVal := by rw [← Cut.map_mulVal, h.mulVal, Ivl.map_lo]

theorem Iso.map (h : R.Iso I J) :
    (R.map F).Iso (I.map F) (J.map F) where
  hom := h.hom.map F
  rev_hom := by rw [← Cut.map_rev]; exact h.rev_hom.map F

end Cut
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
