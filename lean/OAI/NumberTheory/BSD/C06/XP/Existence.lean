module

public import OAI.NumberTheory.BSD.C06.XP.Geometry
public import OAI.NumberTheory.BSD.C06.Lex.Sec
import OAI.NumberTheory.BSD.AG.VB.Section
import OAI.NumberTheory.BSD.C06.XP.Basic

@[expose] public section
namespace OAI.NumberTheory.BSD.LexMod
open ShaFiniteness ShaFiniteness.Stage AG

class XPAPI : Prop where
  canXP {ι : Type} [Finite ι] {S : ι → LexChart} {T : LexChart}
    {p : ∀ i, AG.Hom T.X (S i).X} {C : Stage} [C.Tensor] {F : ∀ i, LexMod (S i) C}
    {K : Type} [CommRing K] [Over K T.X] [∀ i, Over K (S i).X]
    (h : ProductOK K p) (k : C.KLin K)
    (lin : ∀ i, (F i).IsLinear k.toScalars)
    (flat : ∀ i U, ((F i).obj U).Flat) :
    CanXP T k p F

  acyclic {ι : Type} [Finite ι] {S : ι → LexChart} {T : LexChart}
    {p : ∀ i, AG.Hom T.X (S i).X} {C : Stage} [C.Tensor] {F : ∀ i, LexMod (S i) C}
    {G : LexMod T C} (x : XP p F G)
    {P J : ι → Type} {s : ∀ i, Line.Setup (S i).X (P i)}
    {L : ∀ i, J i → Line (S i).X}
    (good : (Line.Setup.combine p s).Good)
    (stable : ∀ i, (s i).Stable (L i))
    (ha : ∀ i j, (F i).Acyclic (L i j).vb) (a : ∀ i, J i) :
    G.Acyclic (splitVB p fun i => (L i (a i)).vb)

  exact {ι : Type} [Finite ι] {S : ι → LexChart} {T : LexChart}
    {p : ∀ i, AG.Hom T.X (S i).X} {C : Stage} [C.Tensor] {F : ∀ i, LexMod (S i) C}
    {G : LexMod T C}
    {K : Type} [CommRing K] [Over K T.X] [∀ i, Over K (S i).X]
    (x : XP p F G) (h : ProductOK K p) (ha : ∀ i, (F i).Exact) :
    G.Exact

  isLinear_of {ι : Type} [Finite ι] {S : ι → LexChart} {T : LexChart}
    {p : ∀ i, AG.Hom T.X (S i).X} {C : Stage} [C.Tensor] {F : ∀ i, LexMod (S i) C}
    {G : LexMod T C}
    {K : Type} [CommRing K] [Over K T.X] [∀ i, Over K (S i).X] {k : C.KLin K}
    (x : XP p F G) (h : ProductOK K p) (i : ι)
    (lin : (F i).IsLinear k.toScalars) :
    G.IsLinear k.toScalars

  canXP_balanced {S R T : LexChart} {p : AG.Hom T.X S.X} {q : AG.Hom T.X R.X}
    {C : Stage} [C.Tensor] {F : LexMod S C} {G : LexMod R C}
    {K : Type} [CommRing K] [Over K T.X] [Over K S.X] [Over K R.X]
    (h : ProductOK₂ K p q) (bal : Balanced K F G)
    (fl : ∀ U, (F.obj U).Flat) (fr : ∀ V, (G.obj V).Flat) :
    CanXP₂ T p q F G

  acyclic₂ {S R T : LexChart} {p : AG.Hom T.X S.X} {q : AG.Hom T.X R.X}
    {C : Stage} [C.Tensor] {F : LexMod S C} {G : LexMod R C}
    {H : LexMod T C} (x : XP₂ p q F G H)
    {P Q I J : Type} {s : Line.Setup S.X P} {t : Line.Setup R.X Q}
    {L : I → Line S.X} {M : J → Line R.X}
    (good : (Line.Setup.combine₂ p q s t).Good)
    (sl : s.Stable L) (sr : t.Stable M)
    (hl : ∀ i, F.Acyclic (L i).vb) (hr : ∀ j, G.Acyclic (M j).vb)
    (i : I) (j : J) :
    H.Acyclic (splitVB₂ p q (L i).vb (M j).vb)

  exact₂ {S R T : LexChart} {p : AG.Hom T.X S.X} {q : AG.Hom T.X R.X}
    {C : Stage} [C.Tensor] {F : LexMod S C} {G : LexMod R C}
    {H : LexMod T C}
    {K : Type} [CommRing K] [Over K T.X] [Over K S.X] [Over K R.X]
    (x : XP₂ p q F G H) (h : ProductOK₂ K p q) (hl : F.Exact) (hr : G.Exact) :
    H.Exact

  isLinear_left {S R T : LexChart} {p : AG.Hom T.X S.X} {q : AG.Hom T.X R.X}
    {C : Stage} [C.Tensor] {F : LexMod S C} {G : LexMod R C}
    {H : LexMod T C}
    {K : Type} [CommRing K] [Over K T.X] [Over K S.X] [Over K R.X] {k : C.KLin K}
    (x : XP₂ p q F G H) (h : ProductOK₂ K p q) (hl : F.IsLinear k.toScalars) :
    H.IsLinear k.toScalars

  isLinear_right {S R T : LexChart} {p : AG.Hom T.X S.X} {q : AG.Hom T.X R.X}
    {C : Stage} [C.Tensor] {F : LexMod S C} {G : LexMod R C}
    {H : LexMod T C}
    {K : Type} [CommRing K] [Over K T.X] [Over K S.X] [Over K R.X] {k : C.KLin K}
    (x : XP₂ p q F G H) (h : ProductOK₂ K p q) (hr : G.IsLinear k.toScalars) :
    H.IsLinear k.toScalars

namespace ProductOK
export XPAPI (canXP)
end ProductOK

namespace XP
export XPAPI (acyclic exact isLinear_of)
end XP

namespace ProductOK₂
export XPAPI (canXP_balanced)
end ProductOK₂

namespace XP₂
export XPAPI (isLinear_left isLinear_right)
end XP₂

theorem XP.isLinear [XPAPI] {ι : Type} [Finite ι] {S : ι → LexChart} {T : LexChart}
    {p : ∀ i, AG.Hom T.X (S i).X} {C : Stage} [C.Tensor] {F : ∀ i, LexMod (S i) C}
    [Nonempty ι] {G : LexMod T C}
    {K : Type} [CommRing K] [Over K T.X] [∀ i, Over K (S i).X] {k : C.KLin K}
    (x : XP p F G) (h : ProductOK K p) (lin : ∀ i, (F i).IsLinear k.toScalars) :
    G.IsLinear k.toScalars := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact x.isLinear_of h i (lin i)

section

variable {S R T : LexChart} {p : AG.Hom T.X S.X} {q : AG.Hom T.X R.X}
    {C : Stage} [C.Tensor] {F : LexMod S C} {G : LexMod R C}
variable {H : LexMod T C}

theorem XP₂.acyclic [XPAPI] (x : XP₂ p q F G H)
    {P Q I J : Type} {s : Line.Setup S.X P} {t : Line.Setup R.X Q}
    {L : I → Line S.X} {M : J → Line R.X}
    (good : (Line.Setup.combine₂ p q s t).Good)
    (sl : s.Stable L) (sr : t.Stable M)
    (hl : ∀ i, F.Acyclic (L i).vb) (hr : ∀ j, G.Acyclic (M j).vb)
    (i : I) (j : J) :
    H.Acyclic (splitVB₂ p q (L i).vb (M j).vb) :=
  XPAPI.acyclic₂ x good sl sr hl hr i j

variable {K : Type} [CommRing K] [Over K S.X] [Over K R.X]

theorem Balanced.of_linear (k : C.KLin K) (hF : F.IsLinear k.toScalars)
    (hG : G.IsLinear k.toScalars) : Balanced K F G := by
  intro U V r
  rw [hF.map_smul, hG.map_smul, map_id, map_id, ← k.act_tens, ← k.act_tens']

variable [Over K T.X]

theorem XP₂.balanced (x : XP₂ p q F G H) (hp : p.IsOver K) (hq : q.IsOver K) :
    Balanced K F G := by
  intro U V r
  rw [← map_id F U, ← map_id G V]
  apply Obj.Hom.ext
  intro a
  obtain ⟨b, rfl⟩ := (x.iso U V).surjective a
  rw [← x.naturality_apply, ← x.naturality_apply, VB.Hom.smul_pull _ _ hp,
    VB.Hom.smul_pull _ _ hq, VB.Hom.smul_tensor, VB.Hom.tensor_smul]

variable [XPAPI]

theorem ProductOK₂.canXP (h : ProductOK₂ K p q) (k : C.KLin K)
    (hl : F.IsLinear k.toScalars) (hr : G.IsLinear k.toScalars)
    (fl : ∀ U, (F.obj U).Flat) (fr : ∀ V, (G.obj V).Flat) :
    CanXP₂ T p q F G :=
  h.canXP_balanced (.of_linear k hl hr) fl fr

theorem XP₂.exact (x : XP₂ p q F G H) (h : ProductOK₂ K p q)
    (hl : F.Exact) (hr : G.Exact) : H.Exact :=
  XPAPI.exact₂ x h hl hr

end

/-! ## Upgrade from probes

A split structure given on cogenerating families in each slot extends to
an external product witness on all tuples. Requires flatness of the input
values, no assumptions on the projections.
-/

class XPUpgradeAPI : Prop where
  upgrade {ι : Type} [Finite ι] {S : ι → LexChart} {T : LexChart}
    (p : ∀ i, AG.Hom T.X (S i).X) {C : Stage} [C.Tensor]
    (F : ∀ i, LexMod (S i) C) (G : LexMod T C)
    (flat : ∀ i W, ((F i).obj W).Flat)
    {J : ι → Type} (U : ∀ i, J i → (S i).Obj)
    (cogen : ∀ i, Cogen (U i))
    (e : ∀ a : ∀ i, J i,
      G.on (splitVB p fun i => (U i (a i)).vb) ≅ₒ Obj.tensor fun i => (F i).obj (U i (a i)))
    (nat : ∀ (a b : ∀ i, J i) (f : ∀ i, (U i (a i)).vb ⟶ᵥ (U i (b i)).vb),
      (e b).hom ∘ₒ G.hom (splitHom p f) =
        (Obj.Hom.tensor fun i => (F i).map (U i (a i)) (U i (b i)) (f i)) ∘ₒ (e a).hom) :
    ∃ x : XP p F G, ∀ a : ∀ i, J i, x.iso (fun i => U i (a i)) = e a

  upgrade₂ {S R T : LexChart} (p : AG.Hom T.X S.X) (q : AG.Hom T.X R.X)
    {C : Stage} [C.Tensor] (F : LexMod S C) (G : LexMod R C) (H : LexMod T C)
    (fl : ∀ W, (F.obj W).Flat) (fr : ∀ W, (G.obj W).Flat)
    {I J : Type} (U : I → S.Obj) (V : J → R.Obj)
    (cu : Cogen U) (cv : Cogen V)
    (e : ∀ a b, H.on (splitVB₂ p q (U a).vb (V b).vb) ≅ₒ F.obj (U a) ⊗ₒ G.obj (V b))
    (nat : ∀ a a' b b' f g,
      (e a' b').hom ∘ₒ H.hom (splitHom₂ p q f g) =
        (F.map (U a) (U a') f ⊗ₕ G.map (V b) (V b') g) ∘ₒ (e a b).hom) :
    ∃ x : XP₂ p q F G H, ∀ a b, x.iso (U a) (V b) = e a b

  isMap_of_cogen {ι : Type} [Finite ι] {S : ι → LexChart} {T : LexChart}
    {p : ∀ i, AG.Hom T.X (S i).X} {C : Stage} [C.Tensor] {F : ∀ i, LexMod (S i) C}
    {F' : ∀ i, LexMod (S i) C} {G G' : LexMod T C}
    (x : XP p F G) (y : XP p F' G') (f : ∀ i, (F i).Hom (F' i)) (g : G.Hom G')
    {J : ι → Type} (U : ∀ i, J i → (S i).Obj)
    (cogen : ∀ i, Cogen (U i))
    (h : ∀ a : ∀ i, J i,
      (y.iso (fun i => U i (a i))).hom ∘ₒ g.on _ =
        (Obj.Hom.tensor fun i => (f i).app (U i (a i))) ∘ₒ
          (x.iso (fun i => U i (a i))).hom) :
    x.IsMap y f g

  isMap_of_cogen₂ {S R T : LexChart} {p : AG.Hom T.X S.X} {q : AG.Hom T.X R.X}
    {C : Stage} [C.Tensor] {F : LexMod S C} {G : LexMod R C}
    {F' : LexMod S C} {G' : LexMod R C} {H H' : LexMod T C}
    (x : XP₂ p q F G H) (y : XP₂ p q F' G' H') (f : F.Hom F') (g : G.Hom G') (k : H.Hom H')
    {I J : Type} (U : I → S.Obj) (V : J → R.Obj)
    (cu : Cogen U) (cv : Cogen V)
    (h : ∀ i j,
      (y.iso (U i) (V j)).hom ∘ₒ k.on _ =
        (f.app (U i) ⊗ₕ g.app (V j)) ∘ₒ (x.iso (U i) (V j)).hom) :
    x.IsMap y f g k

namespace XP
export XPUpgradeAPI (upgrade isMap_of_cogen)
end XP

namespace XP₂
export XPUpgradeAPI (upgrade₂ isMap_of_cogen₂)
end XP₂

theorem XP.ext_of_cogen [XPUpgradeAPI]
    {ι : Type} [Finite ι] {S : ι → LexChart} {T : LexChart}
    {p : ∀ i, AG.Hom T.X (S i).X} {C : Stage} [C.Tensor] {F : ∀ i, LexMod (S i) C}
    {G : LexMod T C} {x y : XP p F G}
    {J : ι → Type} (U : ∀ i, J i → (S i).Obj)
    (cogen : ∀ i, Cogen (U i))
    (h : ∀ a : ∀ i, J i, x.iso (fun i => U i (a i)) = y.iso (fun i => U i (a i))) :
    x = y :=
  XP.isMap_id_iff.mp (x.isMap_of_cogen y _ _ U cogen fun a => by
    rw [h a]; exact y.isMap_id _)

theorem XP₂.ext_of_cogen [XPUpgradeAPI]
    {S R T : LexChart} {p : AG.Hom T.X S.X} {q : AG.Hom T.X R.X}
    {C : Stage} [C.Tensor] {F : LexMod S C} {G : LexMod R C}
    {H : LexMod T C} {x y : XP₂ p q F G H}
    {I J : Type} (U : I → S.Obj) (V : J → R.Obj)
    (cu : Cogen U) (cv : Cogen V)
    (h : ∀ i j, x.iso (U i) (V j) = y.iso (U i) (V j)) : x = y :=
  XP₂.isMap_id_iff.mp (x.isMap_of_cogen₂ y _ _ _ U V cu cv fun i j => by
    rw [h i j]; exact y.isMap_id _ _)

end OAI.NumberTheory.BSD.LexMod
