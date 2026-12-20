module
public import OAI.NumberTheory.BSD.C12.Amp.Rank
public import OAI.NumberTheory.BSD.C12.Action.HomRank
public import OAI.NumberTheory.BSD.C06.Lex.Inj
import OAI.NumberTheory.BSD.C06.Lex.Biprod
import OAI.NumberTheory.BSD.AG.VB.Detect

/-! # Rank formula for exact lex on spaces with lines

For an exact lex F, not only the volume but even the rank of any
natural transformation out of F is proportional to bundle rank.

For any lex F, if volume is bounded on cofinal lines, then volume is
proportional; in a strict stage this means F exact.
-/

public section
namespace OAI.NumberTheory.BSD.LexMod

open ShaFiniteness ShaFiniteness.Stage AG

variable {S : LexChart} {C : Stage} {F G : LexMod S C}

namespace Hom

theorem rk_on_prod (t : F.Hom G) (V W : VB S.X) :
    (t.on (V.prod W)).rk = (t.on V).rk + (t.on W).rk := by
  rw [← (G.prodIso V W).rk_post, t.prodIso_comp_on, Obj.Iso.rk_pre, Obj.Hom.rk_prodMap]

theorem injGrowth_rk (t : F.Hom G) :
    VB.InjGrowth (fun V => (t.on V).rk) where
  prod := t.rk_on_prod
  mono {V W f} hf := by
    rw [← Obj.Hom.rk_comp_of_injective (G.hom_inj hf), ← t.naturality_hom]
    exact Obj.Hom.rk_comp_le_left ..

theorem surjGrowth_rk (t : F.Hom G) (h : F.Exact) :
    VB.SurjGrowth (fun V => (t.on V).rk) where
  prod := t.rk_on_prod
  mono {V W f} hf := by
    rw [← Obj.Hom.rk_comp_of_surjective _ (h.hom_surj hf), t.naturality_hom]
    exact Obj.Hom.rk_comp_le_right ..

theorem rk_app (t : F.Hom G) (h : F.Exact) (hX : S.X.HasLines) (U : S.Obj) :
    (t.app U).rk = U.vb.rank * t.base.rk := by
  have he : (t.on U.vb).comp (F.toVB U).hom = (G.toVB U).hom.comp (t.app U) :=
    t.naturality U (.ofVB U.vb) U.vb.id
  rw [← (G.toVB U).rk_post, ← he, Obj.Iso.rk_pre]
  exact VB.growth_rank t.injGrowth_rk (t.surjGrowth_rk h) hX _

end Hom

theorem Exact.homRank (h : F.Exact) (hX : S.X.HasLines) : F.HomRank :=
  fun t => t.rk_app h hX

theorem Exact.vol_obj (h : F.Exact) (hX : S.X.HasLines) (U : S.Obj) :
    (F.obj U).vol = U.vb.rank * F.base.vol :=
  HomRank.vol (h.homRank hX) U

theorem Exact.vol_on (h : F.Exact) (hX : S.X.HasLines) (V : VB S.X) :
    (F.on V).vol = V.rank * F.base.vol :=
  h.vol_obj hX (.ofVB V)

theorem Exact.vol_sec (h : F.Exact) (hX : S.X.HasLines) (L : Line S.X) :
    (F.sec L).vol = F.base.vol := by
  simpa using h.vol_on hX L.vb

theorem injGrowth_vol (F : LexMod S C) : VB.InjGrowth (fun V => (F.on V).vol) := by
  have e (V) : (F.on V).vol = (F.id.on V).rk := Obj.Hom.rk_id.symm
  simp_rw [e]
  exact F.id.injGrowth_rk

theorem vol_add_rk_of_ses (F : LexMod S C)
    {V W Z : VB S.X} {f : V ⟶ᵥ W} {g : W ⟶ᵥ Z}
    (hs : VB.SES f g) :
    (F.on W).vol = (F.on V).vol + (F.hom g).rk := by
  have h := F.hom_ses hs
  rw [← (F.hom g).rk_add_len_ker, ← h.2, add_comm, ← Obj.Hom.rk_of_injective h.1]
  rfl

theorem exact_of_vol_on [C.Strict]
    (h : ∀ V, (F.on V).vol = V.rank * F.base.vol) : F.Exact := by
  intro V
  refine acyclic_of_surj ?_
  intro W Z f g hs
  apply Obj.Hom.rk_eq_tgt.mp
  have he := F.vol_add_rk_of_ses hs
  apply add_left_cancel (a := (F.on V).vol)
  rw [← he]
  cases isEmpty_or_nonempty (Point S.X)
  · have he' (U) : (F.on U).vol = 0 := F.injGrowth_vol.isZero fun p => isEmptyElim p
    rw [he', he', he', add_zero]
  · rw [h W, h V, h Z, hs.rank_eq (Classical.arbitrary _), Nat.cast_add, add_mul]

theorem vol_of_bounded
    {c : ℝ} (hb : ∀ V : VB S.X, ∃ (L : Line S.X) (n : ℕ)
      (f : V ⟶ᵥ VB.pi (fun _ : Fin n => L.vb)), f.Inj ∧ (F.sec L).vol ≤ c)
    (U : S.Obj) : (F.obj U).vol = U.vb.rank * F.base.vol := by
  rw [(F.toVB U).vol_eq]
  refine F.injGrowth_vol.rank_of_bounded ?_ hb U.vb
  intro V W Z f g hs
  rw [F.vol_add_rk_of_ses hs]
  exact add_le_add le_rfl (F.hom g).rk_le_tgt

theorem exact_of_bounded [C.Strict]
    {c : ℝ} (hb : ∀ V : VB S.X, ∃ (L : Line S.X) (n : ℕ)
      (f : V ⟶ᵥ VB.pi (fun _ : Fin n => L.vb)), f.Inj ∧ (F.sec L).vol ≤ c) :
    F.Exact :=
  exact_of_vol_on fun V => vol_of_bounded hb (.ofVB V)

end OAI.NumberTheory.BSD.LexMod
