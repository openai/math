module

public import OAI.NumberTheory.BSD.C07.Melt.Rank.Frost
public import OAI.NumberTheory.BSD.Central.Point.TensorMaps
public import OAI.NumberTheory.BSD.C14.Box.PointDefs
public import OAI.NumberTheory.BSD.C03.Ops

/-!
# Tested cuts at a Point

Physical branch viewed as a two-part piece: vertical × leg,
itself horizontal × probe. A primal cut on vertical × horizontal sits
in the branch via amplification on probe (`cup`); and similarly
in the whole piece with fuel instead of one probe.

We isolate the easy consequence that a trial (frost meet such
an amplified cut, in dual) will give a glass. And the compatibility
between primal amplification and dual projection onto
(vertical × horizontal), regardless of the Point.

Finally, single-leg evaluation-splitting bookkeeping via `stitchOne`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Rank
open ShaFiniteness Stage Obj

variable {S : AC} [S.Tensor] (P : S.Point)

def cupIso (Y Z V : S.Bundle) :
    P.obj (Y ⊗ᵦ Z) ⊗ₒ P.obj V ≅ₒ P.obj (Y ⊗ᵦ Z ⊗ᵦ V) :=
  (P.tensIso ..).symm.trans (P.mapIso (Y.assoc ..))

def cup {Y Z : S.Bundle} (V : S.Bundle) (D : (P.obj (Y ⊗ᵦ Z)).Cut) :
    (P.obj (Y ⊗ᵦ Z ⊗ᵦ V)).Cut :=
  (cupIso P Y Z V).hom.map (D ⊗ₛ ⊤)

variable {Y Z V Y' Z' V' : S.Bundle}

lemma cup_sq (y : Y ⟶ᵦ Y') (z : Z ⟶ᵦ Z') (v : V ⟶ᵦ V') :
    Sq (cupIso P Y Z V).hom (cupIso P Y' Z' V').hom
      (P.map (y ⊗ₕᵦ z) ⊗ₕ P.map v) (P.map (y ⊗ₕᵦ z ⊗ₕᵦ v)) := by
  let h : Sq (P.tensIso ..).hom (P.tensIso ..).hom (P.map ((y ⊗ₕᵦ z) ⊗ₕᵦ v)) _ :=
    ⟨P.tensIso_nat ..⟩
  refine h.vinv.vert ⟨?_⟩
  change P.map _ ∘ₒ P.map _ = P.map _ ∘ₒ P.map _
  rw [← P.map_comp, ← P.map_comp, AC.Bundle.assoc_nat]

lemma map_cup (v : V ⟶ᵦ V') (D : (P.obj (Y ⊗ᵦ Z)).Cut) :
    (P.map (Y.id ⊗ₕᵦ Z.id ⊗ₕᵦ v)).map (cup P V D) ≤ cup P V' D := by
  unfold cup
  rw [← (cup_sq P Y.id Z.id v).w_map, Hom.map_tens, AC.Bundle.id_tens_id, P.map_id, Hom.id_map]
  exact Hom.map_mono _ (Cut.tens_mono le_rfl le_top)

open OrderDual in
lemma cup_dual (D : (P.obj (Y ⊗ᵦ Z)).DCut) :
    cup P V (ofDual D) =
    ofDual ((P.map (Y.assoc Z V).symm.hom).dmap (P.dbox _ _ D ⊤)) := by
  unfold cup AC.Point.dbox
  rw [Hom.ofDual_dmap, Hom.ofDual_dmap,
    DCut.ofDual_tens, ofDual_top, Cut.cross_bot, ← Hom.comp_comap]
  rw [← Iso.symm_hom_comap_eq, cupIso, Iso.symm_trans, Iso.symm_symm,
    ← P.mapIso_symm, Iso.trans_hom, P.mapIso_hom]

lemma cup_gen (D : (Y ⊗ᵦ Z).Cut) :
    cup S.genPoint V D =
    (assoc ..).hom.map (D ⊗ₛ ⊤) := by
  have e : cupIso S.genPoint Y Z V = assoc .. := by
    unfold cupIso
    change ((Iso.refl _).symm.trans (assoc ..)) = assoc ..
    simp
  rw [cup, e]
  rfl

section Port

variable {ι κ : Type} {A : S.Bundle}

structure BPorts (p : ι → A ⟶ᵦ V) (q : ι → V ⟶ᵦ A) : Prop where
  diag (i) : p i ∘ᵦ q i = V.id
  off {i j} (h : i ≠ j) : p i ∘ᵦ q j = 0

variable {p : ι → A ⟶ᵦ V} {q : ι → V ⟶ᵦ A}

lemma BPorts.tens (h : BPorts p q) (Y : S.Bundle) :
    BPorts (fun i => Y.id ⊗ₕᵦ p i) (fun i => Y.id ⊗ₕᵦ q i) where
  diag i := by simp [h.diag]
  off hn := by simp [h.off hn]

lemma BPorts.point (h : BPorts p q) :
    Ports (fun i => P.map (p i)) (fun i => P.map (q i)) where
  diag i := by rw [← P.map_comp, h.diag, P.map_id]
  off hn := by rw [← P.map_comp, h.off hn, P.map_zero]

omit [S.Tensor] in
open AC.Bundle in
lemma BPorts.spices [Finite κ] [Finite ι] [DecidableEq (κ × ι)]
    (v : κ → S.Bundle) (k : κ) :
    BPorts (V := v k) (fun i : ι => eval (fun s => v s.1) (k,i))
      (fun i => single (fun s => v s.1) (k,i)) where
  diag i := eval_single _ _
  off hn := eval_single_of_ne _ (by simp [hn])

lemma glass_cup [Fintype ι] (h : BPorts p q) {H : P.D.Obj}
    (d : κ → ι → P.obj (Y ⊗ᵦ Z ⊗ᵦ V) ⟶ₒ H) (D : (P.obj (Y ⊗ᵦ Z)).Cut) :
    let r := fun i => P.map (Y.id ⊗ₕᵦ Z.id ⊗ₕᵦ p i)
    Glass d r (frost d r ⊔ cup P A D) (cup P V D) :=
  ⟨_, _, ((h.tens Z).tens Y).point P, rfl,
    fun _ => map_cup .., fun _ => map_cup ..⟩

end Port

section Stitch

variable {X A X' A' : P.D.Obj}

def stitchOne (x : X ≅ₒ A ⊗ₒ P.obj V) (a : A ≅ₒ P.obj (Y ⊗ᵦ Z)) :
    X ≅ₒ P.obj (Y ⊗ᵦ Z ⊗ᵦ V) :=
  (x.trans (a.tens (.refl _))).trans (cupIso ..)

variable {x : X ≅ₒ A ⊗ₒ P.obj V} {a : A ≅ₒ P.obj (Y ⊗ᵦ Z)}

lemma stitchOne_sq
    {x' : X' ≅ₒ A' ⊗ₒ P.obj V'} {a' : A' ≅ₒ P.obj (Y' ⊗ᵦ Z')}
    {f : X ⟶ₒ X'} {α : A ⟶ₒ A'}
    {y : Y ⟶ᵦ Y'} {z : Z ⟶ᵦ Z'} {v : V ⟶ᵦ V'}
    (hx : Sq x.hom x'.hom f (α ⊗ₕ P.map v))
    (ha : Sq a.hom a'.hom α (P.map (y ⊗ₕᵦ z))) :
    Sq (stitchOne P x a).hom (stitchOne P x' a').hom f (P.map (y ⊗ₕᵦ z ⊗ₕᵦ v)) :=
  (hx.vert (ha.tens (.vid _))).vert (cup_sq ..)

lemma stitchOne_cut {W : X.Cut} {B : A.Cut} {D : (P.obj (Y ⊗ᵦ Z)).Cut}
    (hx : x.hom.map W = B ⊗ₛ ⊤) (ha : a.hom.map B = D) :
    (stitchOne P x a).hom.map W = cup P V D := by
  simp only [stitchOne, Iso.trans_hom, Iso.tens_hom, Iso.refl_hom, Hom.comp_map, hx,
    Hom.map_tens, Hom.id_map, ha, cup]

end Stitch

end OAI.NumberTheory.BSD.C07.Rank
