module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Thread
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Canvas.Color

/-! # Primitive of the Chern cocycle away from the divisor -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Canvas

open CategoryTheory NumberTheory.Langlands.AG QIdeal Gm Needle

variable {K : Type} [CommRing K] {X T : Spc} (u : X ⟶ spec K)
    {P : Family X}

section

variable (b : (Gm X).LocalData P)

def hue : (canvas full u P).bix.X 0 1 :=
  (b.map (dyeHom u (full_tail 1))).cochain

def shade : (canvas full u P).total.X 1 :=
  (canvas full u P).bix.single rfl (hue u b)

lemma v_hue : ((canvas full u P).bix.col 0).d 1 (hue u b) = 0 :=
  funext fun w => d_dye _ (full_tail 1) (b.cochain w)

lemma h_hue : ((canvas full u P).bix.d 0).f 1 (hue u b) =
    pigment u (full_tail 1) b.diff := by
  have h := (b.map (dyeHom u (full_tail 1))).alt_cochain
  rw [Psh.LocalData.diff_map] at h
  exact h

lemma d_shade : (canvas full u P).total.d 1 (shade u b) =
    color u (full_tail 1) b.diff := by
  apply ((canvas full u P).bix.diff_single ..).trans
  rw [h_hue,v_hue,map_zero,smul_zero,add_zero]
  rfl

lemma map_hue {n} (α : Δ 1 n) (w : P.Word n) :
    (((canvas full u P).map α).f 1 (hue u b)) w =
      dye (P.base w ≫ u) (full_tail 1) (b.val (P.meetSlice w (α 0))) :=
  (b.map (dyeHom u (full_tail 1))).map_cochain α w

end

variable (s : Stamp X) (e : Frames s.L P) (j : T ⟶ X)

lemma thread_unit (hj : s.ideal.pull j = ⊤)
    {V : Spc} {v : V ⟶ T} (t : (P.pull j).Slice v) :
    IsUnit (thread s (e.slice ((P.pullHom j).slice t))) :=
  Needle.isUnit _ _ (by rw [QIdeal.pull_comp,hj]; rfl)

def rainbow (hj : s.ideal.pull j = ⊤) : (Gm T).LocalData (P.pull j) where
  val t := Additive.ofMul (thread_unit s e j hj t).unit
  natural _ _ := Additive.toMul.injective (Units.ext rfl)

variable (hj : s.ideal.pull j = ⊤)

lemma rainbow_val {n} (w : P.Word n) (i : Fin n) :
    ((rainbow s e j hj).val ((P.pull j).meetSlice w i)).toMul.val =
      Func.pull ((P.pullHom j).meet w) (thread s (e.slice (P.meetSlice w i))) := rfl

lemma rainbow_diff :
    (rainbow s e j hj).diff = e.cocycle.pull (P.pullHom j) := by
  apply Psh.Cocycle.ext
  funext V v t t'
  apply sub_eq_iff_eq_add.mpr
  exact Additive.toMul.injective (Units.ext (thread_eq s
    (e.slice ((P.pullHom j).slice t)) (e.slice ((P.pullHom j).slice t'))))

def advance (u : X ⟶ spec K) (P : Family X) (j : T ⟶ X) :
    (canvas full u P).Hom (canvas full (j ≫ u) (P.pull j)) :=
  go u full (P.pullHom j)

lemma advance_color :
    (advance u P j).total.f 2 (color u (full_tail 1) e.cocycle) =
      (canvas full (j ≫ u) (P.pull j)).total.d 1 (shade (j ≫ u) (rainbow s e j hj)) := by
  rw [advance,go_color,d_shade,rainbow_diff]

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Canvas
