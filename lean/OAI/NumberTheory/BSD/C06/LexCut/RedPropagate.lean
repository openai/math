module
public import OAI.NumberTheory.BSD.C06.LexCut.Red
public import OAI.NumberTheory.BSD.C06.LexCut.Detect
import OAI.NumberTheory.BSD.C12.Amp.Lex
import OAI.NumberTheory.BSD.AG.VB.Bicart

/-!
# Propagation from cogenerators

* `LexMod.propagate_vol`: If volume of F ≤ volume of G,
  with equality on cogenerators, equality propagates to all
  arguments acyclic in G; they are also acyclic in F with strictness.
* `BLex.specCut_le_of_cogen`, `specCut_eq_of_cogen`.
* `BLex.CanRed.propagate`: specialization from cogenerators.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD

open ShaFiniteness ShaFiniteness.Stage HeckeWeil.AR AG

variable {S : LexChart} {ι : Type*} {B : ι → S.Obj}

namespace LexMod

variable {C D : Stage}

private theorem descSurj (F : LexMod S C) {U V W Z : VB S.X} {f : U ⟶ᵥ V}
    {g : U ⟶ᵥ W} {i : V ⟶ᵥ Z} {j : W ⟶ᵥ Z}
    (h : VB.Bicart f g i j) (hi : Function.Surjective (F.hom i)) :
    Function.Surjective (F.hom g) := by
  have e := (F.hom_prod_ses h.ses).exact
  rw [hom_neg] at e
  intro y
  obtain ⟨x,hx⟩ := hi (F.hom j y)
  obtain ⟨z,hz⟩ := e.exists_eq (y := (x,y)) (show F.hom i x + -(F.hom j y) = 0 from
    add_neg_eq_zero.mpr hx)
  exact ⟨z,congrArg Prod.snd hz⟩

variable {F : LexMod S C} {G : LexMod S D}

/-- Comparison propagation. -/
theorem propagate_vol (hc : Cogen B)
    (h : ∀ V, (F.on V).vol ≤ (G.on V).vol)
    (hb : ∀ i, (G.obj (B i)).vol ≤ (F.obj (B i)).vol)
    (U : S.Obj) (ha : G.Acyclic U.vb) :
    (F.obj U).vol = (G.obj U).vol ∧ (C.Strict → F.Acyclic U.vb) := by
  have step (i) (n : ℕ) {W : VB S.X}
      {f : U.vb ⟶ᵥ VB.pi (fun _ : Fin n => (B i).vb)}
      {g : _ ⟶ᵥ W} (s : VB.SES f g) :
      (F.on U.vb).vol = (G.on U.vb).vol ∧ (F.hom g).rk = (F.on W).vol := by
    have a := h U.vb
    have b := (F.hom g).rk_le_tgt.trans (h W)
    have c : (G.on U.vb).vol + (G.on W).vol ≤
        (F.on U.vb).vol + (F.hom g).rk := by
      rw [← (ha.short s).vol, ← F.vol_add_rk_of_ses s,
        (G.piObjIso (fun _ => B i)).vol_eq, (F.piObjIso (fun _ => B i)).vol_eq,
        Obj.vol_pi, Obj.vol_pi]
      exact Finset.sum_le_sum fun _ _ => hb i
    exact ⟨a.antisymm (le_of_add_le_add_right (c.trans (add_le_add le_rfl b))),
      (F.hom g).rk_le_tgt.antisymm
        ((h W).trans (le_of_add_le_add_left (c.trans (add_le_add a le_rfl))))⟩
  constructor
  · obtain ⟨i,n,_,hi⟩ := hc U.vb
    obtain ⟨_,_,s⟩ := hi.coker
    rw [(F.toVB U).vol_eq, (G.toVB U).vol_eq]
    exact (step i n s).1
  · intro inst
    apply acyclic_of_surj
    intro V W f g s
    obtain ⟨i,n,_,hi⟩ := hc V
    obtain ⟨_,_,_,t⟩ := hi.pushout g
    exact descSurj F t (Obj.Hom.rk_eq_tgt.mp (step i n (t.ses_right s)).2)

end LexMod

namespace BLex

variable {A : AC} [A.Tensor] (F : BLex S A) (P : A.Point)
variable {X : F.gen.Cut} {Y : (F.red P).Cut}

theorem specCut_le_of_cogen (hc : LexMod.Cogen B)
    (h : ∀ i, F.atSpec P X (B i) ≤ Y.obj (B i)) :
    F.specCut P X ≤ Y :=
  (F.specCut_le P).mpr fun U _ hx =>
    Y.mem_of_cogen hc U fun i f =>
      h i (F.map_atSpec P X U (B i) f ⟨_, hx, rfl⟩)

theorem specCut_eq_of_cogen (hc : LexMod.Cogen B)
    (h : ∀ i, F.atSpec P X (B i) = Y.obj (B i)) :
    F.specCut P X = Y :=
  le_antisymm (F.specCut_le_of_cogen P hc fun i => (h i).le)
    (LexMod.Cut.le_of_cogen hc fun i => (h i).ge.trans (F.le_specCut P X (B i)))

namespace CanRed

variable {F P}

theorem propagate (hr : F.CanRed P) (hc : LexMod.Cogen B)
    (h : ∀ i, F.atSpec P X (B i) = Y.obj (B i))
    (U : S.Obj) (ha : Y.Acyclic U.vb) :
    X.Acyclic U.vb ∧ F.atSpec P X U = Y.obj U := by
  obtain rfl := F.specCut_eq_of_cogen P hc h
  have hv := LexMod.propagate_vol (F := X.sub) (G := (F.specCut P X).sub) hc
    (fun V => by
      rw [LexMod.on, X.sub_vol, LexMod.on, LexMod.Cut.sub_vol]
      exact hr.len_le_specCut X _)
    (fun i => by rw [X.sub_vol, LexMod.Cut.sub_vol, ← h, hr.len_atSpec]) U ha
  rw [X.sub_vol, LexMod.Cut.sub_vol] at hv
  exact ⟨hv.2 inferInstance, (hr.atSpec_eq_iff X U).mpr hv.1⟩

end CanRed
end BLex
end OAI.NumberTheory.BSD
