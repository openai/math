module

public import OAI.NumberTheory.Langlands.Ctx.Emb.Position
public import OAI.NumberTheory.Langlands.CohNat
import OAI.NumberTheory.Langlands.Port.Laws
import OAI.NumberTheory.Langlands.Ctx.SplitMore
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.AcBasic

/-!
# Laws for position ports
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Ctx

open scoped Ac

variable {α β : Type*} {C : Ac} [Tensor C] {X Y Z : Ctx α} (L : α → C)

namespace Emb

theorem port_split {e : Emb X Y} (s : e.Split) :
    e.port L = .mk _ (s.iso.coh L) := by
  obtain ⟨f,h⟩ := e.split.compare s
  rw [port, h, Iso.coh_trans, Iso.coh_pair, Iso.coh_refl]
  exact Port.mk_eq_mk.mpr ⟨f.coh L, rfl⟩

theorem port_trans (e : Emb X Y) (f : Emb Y Z) :
    (e.trans f).port L = (e.port L).trans (f.port L) := by
  rw [port_split L (e.split.trans f.split)]
  unfold Split.trans
  dsimp only
  rw [Iso.coh_trans, Iso.coh_symm, Iso.coh_assoc, Iso.coh_trans, Iso.coh_pair, Iso.coh_refl]
  rfl

theorem port_inl (X Y : Ctx α) :
    (inl X Y).port L = .inl .. := by
  rw [port_split L ⟨Y,.refl _,fun _ => rfl⟩]
  dsimp only
  rw [Iso.coh_refl]
  rfl

theorem port_inr (X Y : Ctx α) :
    (inr X Y).port L = .inr .. := by
  rw [port_split L ⟨X,.braid Y X,fun _ => rfl⟩]
  dsimp only
  rw [Iso.coh_braid]
  rfl

end Emb

theorem Iso.port_emb (e : Iso X Y) :
    e.emb.port L = .ofIso (e.coh L) := by
  rw [Emb.port_split L ⟨.one,(Iso.runit X).trans e,fun _ => rfl⟩]
  dsimp only
  rw [Iso.coh_trans, Iso.coh_runit]
  rfl

theorem Emb.port_refl (X : Ctx α) :
    (refl X).port L = .refl _ := by
  change (Iso.refl X).emb.port L = _
  rw [Iso.port_emb, Iso.coh_refl]
  rfl

theorem Emb.port_heq {s t : Shape} {x x' : s.pos → α} {y y' : t.pos → α}
    (e : Emb ⟨s,x⟩ ⟨t,y⟩) (f : Emb ⟨s,x'⟩ ⟨t,y'⟩)
    (hx : ∀ i, x i = x' i) (hy : ∀ i, y i = y' i)
    (he : ∀ i, e i = f i) :
    HEq (e.port L) (f.port L) := by
  cases funext hx
  cases funext hy
  cases Emb.ext he
  rfl

theorem Emb.port_relabel (e : Emb X Y) (f : α → β) (H : β → C) :
    (e.relabel f).port H = e.port (fun a => H (f a)) := by
  induction e using Emb.induction with
  | inl X Y =>
    have k : ((inl X Y).relabel f).port H =
        (inl (X.relabel f) (Y.relabel f)).port H := by
      apply eq_of_heq
      refine port_heq H _ _ (fun _ => rfl) ?_ (fun _ => rfl)
      rintro (_|_) <;> rfl
    rw [k, port_inl, port_inl]
  | iso e =>
    change (e.relabel f).emb.port H = _
    rw [Iso.port_emb, Iso.port_emb, Iso.coh_relabel]
  | trans e e' h h' =>
    change ((e.relabel f).trans (e'.relabel f)).port H = _
    rw [port_trans,h,h',port_trans]

theorem Emb.port_fit {D : Ac} [Tensor D] (F : TFun C D) (e : Emb X Y) :
    (Port.ofIso (F.fit X L)).trans ((e.port L).map F) =
      (e.port (fun a => F (L a))).trans (.ofIso (F.fit Y L)) := by
  rw [port, Port.map_mk, Port.trans_ofIso_mk, port, Port.trans_mk_ofIso]
  symm
  refine Port.mk_eq_mk.mpr ⟨F.fit _ L, ?_⟩
  rw [← F.fit_coh_iso, F.fit_pair]
  simp only [IsoA.trans_hom, IsoA.tensor_hom, IsoA.refl_hom, Mor.seq_assoc]
  rw [← Mor.seq_assoc, tMap_seq_tMap, Mor.seq_aid, Mor.aid_seq]

end OAI.NumberTheory.Langlands.Ctx
