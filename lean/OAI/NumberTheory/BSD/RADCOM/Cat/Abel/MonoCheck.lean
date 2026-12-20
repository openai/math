module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Abel.Natural
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Tensor
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Tensor

/-!
# Natural split candidates; checking monoidality
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Abel
open Ob Arr
open Slice

variable {C D E : Sheet}

private lemma over_via_iso {s t : E.Slice} (hs : s.Valid)
    (ti : t.i :ₒ t.mid ⟶ t.host) (tp : t.p :ₒ t.mid ⟶ t.obj)
    {f g b} (hf : f :ₒ s.host ⟶ t.host) (hg : g :ₒ s.obj ⟶ t.obj)
    (hb : b :ₒ s.mid ⟶ t.mid)
    (fi : f.Iso) (gi : g.Iso) (bi : b.Iso)
    (l : f ⊚ s.i = t.i ⊚ b) (r : g ⊚ s.p = t.p ⊚ b) :
    Over s t f g := by
  refine ⟨hs, ⟨ti,tp,?_,?_⟩, hf, hg, b, hb, l, r⟩
  · have m := fi.mono.comp hs.mono (hs.i.tgt.trans hf.src.symm)
    rw [l] at m
    have e := m.comp bi.inv.mono (Presentation.on_inv b.on_self).tgt
    rw [comp_assoc, bi.comp_inv, comp_id (ti.src.trans hb.tgt.symm)] at e
    exact e
  · have e := gi.epi.comp hs.epi (hs.p.tgt.trans hg.src.symm)
    rw [r] at e
    exact e.of_comp

variable [D.Tensor] [E.Tensor]

/-- Candidate split for a total map. -/
structure Split (H : D.Map E) (s : D.Ob → D.Ob → E.Arr) : Prop where
  on (X Y) : s X Y :ₒ H.ob (X*Y) ⟶ H.ob X * H.ob Y
  iso (X Y) : (s X Y).Iso
  nat {X Y Z W f g} : (f :ₒ X ⟶ Z) → (g :ₒ Y ⟶ W) →
    H.arr f * H.arr g ⊚ s X Y = s Z W ⊚ H.arr (f*g)

lemma split_ok (H : D.Map E) [H.Total] [H.Sym] : Split H H.split where
  on := H.split_on
  iso _ _ := H.iso_split (H.dom_all _) (H.dom_all _)
  nat hf hg := H.split_nat_on hf hg (H.dom_all _) (H.dom_all _) (H.dom_all _) (H.dom_all _)

variable {j : C.Map D} {H K : D.Map E} [H.Total] [H.PP]

lemma Split.over {σ} (h : Split H σ) {s t : D.Slice} (hs : s.Valid) (ht : t.Valid)
    (v : (s*t).Valid) :
    Over (H.slice (s*t)) (H.slice s * H.slice t)
      (σ s.host t.host) (σ s.obj t.obj) :=
  over_via_iso (v.map H) ((H.arr_on hs.i).mul (H.arr_on ht.i))
    ((H.arr_on hs.p).mul (H.arr_on ht.p))
    (h.on ..) (h.on ..) (h.on s.mid t.mid) (h.iso ..) (h.iso ..) (h.iso ..)
    (h.nat hs.i ht.i).symm (h.nat hs.p ht.p).symm

lemma flat_ob (j : C.Map D) [j.FlatImage] {X} (d : j.Dom X) : (j.ob X).Flat :=
  Map.FlatImage.flat_sub d (on_self _) (mono_id _)

variable [j.FlatImage]

lemma Presentation.host_flat (P : Presentation j) : P.host.Flat :=
  P.host_eq ▸ flat_ob j P.dom

lemma Presentation.mid_flat (P : Presentation j) : P.mid.Flat :=
  Map.FlatImage.flat_sub P.dom (P.host_eq ▸ P.valid.i) P.valid.mono

variable [D.RightExact]

lemma Presentation.mul_valid (P Q : Presentation j) : (P.toSlice * Q.toSlice).Valid :=
  P.valid.mul_flat Q.valid P.host_flat Q.mid_flat

variable [K.Total] [K.PP] [K.Sym] [H.Sym]

lemma monoidal (j : C.Map D) [j.Spans] [j.FlatImage]
    (η : H.Trans K)
    (unit : K.unit ⊚ η.app 1 = H.unit)
    (split : ∀ X Y, j.Dom X → j.Dom Y →
      K.split (j.ob X) (j.ob Y) ⊚ η.app (j.ob X * j.ob Y) =
      η.app (j.ob X) * η.app (j.ob Y) ⊚ H.split (j.ob X) (j.ob Y)) :
    η.Monoidal where
  unit := unit
  split A B _ _ := by
    obtain ⟨P,rfl⟩ := Presentation.exists_obj j A
    obtain ⟨Q,rfl⟩ := Presentation.exists_obj j B
    have v := P.mul_valid Q
    have h := (split_ok H).over P.valid Q.valid v
    have k := (split_ok K).over P.valid Q.valid v
    have l := k.comp (trans_over η v)
    have r := ((trans_over η P.valid).mul_of_valid
        (trans_over η Q.valid) h.tgt k.tgt).comp h
    rw [host_mul, P.host_eq, Q.host_eq] at l
    rw [P.host_eq, Q.host_eq, ← split _ _ P.dom Q.dom] at r
    exact l.unique r

end OAI.NumberTheory.BSD.RADCOM.Sheet.Abel
