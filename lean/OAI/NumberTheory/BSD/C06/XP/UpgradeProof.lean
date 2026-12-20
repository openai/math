module

public import OAI.NumberTheory.BSD.C06.XP.Existence
public import OAI.NumberTheory.BSD.C06.Lex.Cogen
import OAI.NumberTheory.BSD.C06.XP.MultiLex
import OAI.NumberTheory.BSD.C06.XP.BasicOps
import OAI.NumberTheory.BSD.Cat.Exact

/-!
# Upgrading an external product structure from probe tuples

Proof using multi-variable detection and extension.
-/

namespace OAI.NumberTheory.BSD.LexMod
open ShaFiniteness Stage AG MultiLex

namespace UpgradeProof

variable {C : Stage} [C.Tensor]

theorem upgrade {ι : Type} [Finite ι] {S : ι → LexChart} {T : LexChart}
    (p : ∀ i, AG.Hom T.X (S i).X)
    (F : ∀ i, LexMod (S i) C) (G : LexMod T C)
    (flat : ∀ i W, ((F i).obj W).Flat)
    {J : ι → Type} (U : ∀ i, J i → (S i).Obj)
    (ok : ∀ i, ProbeFamily C (U i))
    (e : ∀ a : ∀ i, J i,
      G.on (splitVB p fun i => (U i (a i)).vb) ≅ₒ Obj.tensor fun i => (F i).obj (U i (a i)))
    (nat : ∀ (a b : ∀ i, J i) (f : ∀ i, (U i (a i)).vb ⟶ᵥ (U i (b i)).vb),
      (e b).hom ∘ₒ G.hom (splitHom p f) =
        (Obj.Hom.tensor fun i => (F i).map (U i (a i)) (U i (b i)) (f i)) ∘ₒ (e a).hom) :
    ∃ x : XP p F G, ∀ a : ∀ i, J i, x.iso (fun i => U i (a i)) = e a := by
  obtain ⟨x, hx, h⟩ := extend U ok (.split p G) (.tensor F flat) e nat
  exact ⟨⟨x, h⟩, hx⟩

theorem isMap_of_cogen {ι : Type} [Finite ι] {S : ι → LexChart} {T : LexChart}
    {p : ∀ i, AG.Hom T.X (S i).X} {F : ∀ i, LexMod (S i) C}
    {F' : ∀ i, LexMod (S i) C} {G G' : LexMod T C}
    (x : XP p F G) (y : XP p F' G') (f : ∀ i, (F i).Hom (F' i)) (g : G.Hom G')
    {J : ι → Type} (U : ∀ i, J i → (S i).Obj)
    (ok : ∀ i, ProbeFamily C (U i))
    (h : ∀ a : ∀ i, J i,
      (y.iso (fun i => U i (a i))).hom ∘ₒ g.on _ =
        (Obj.Hom.tensor fun i => (f i).app (U i (a i))) ∘ₒ
          (x.iso (fun i => U i (a i))).hom) :
    x.IsMap y f g := by
  rw [XP.isMap_iff]
  have s (a) : g.on _ = x.mapApp y f (probe U a) := by
    refine (Obj.Hom.cancel_left (y.iso (probe U a)).injective).mp ?_
    exact (h a).trans (x.mapApp_sq y f (probe U a)).w.symm
  intro V
  apply detect_hom U ok (.split p G') V
  intro a t
  change G'.hom (splitHom p t) ∘ₒ g.on _ = G'.hom (splitHom p t) ∘ₒ _
  rw [← g.naturality_hom, s a]
  exact (x.mapApp_naturality y f V (probe U a) t).w

theorem upgrade₂ {S R T : LexChart} (p : AG.Hom T.X S.X) (q : AG.Hom T.X R.X)
    (F : LexMod S C) (G : LexMod R C) (H : LexMod T C)
    (fl : ∀ W, (F.obj W).Flat) (fr : ∀ W, (G.obj W).Flat)
    {I J : Type} (U : I → S.Obj) (V : J → R.Obj)
    (cu : ProbeFamily C U) (cv : ProbeFamily C V)
    (e : ∀ a b, H.on (splitVB₂ p q (U a).vb (V b).vb) ≅ₒ F.obj (U a) ⊗ₒ G.obj (V b))
    (nat : ∀ a a' b b' f g,
      (e a' b').hom ∘ₒ H.hom (splitHom₂ p q f g) =
        (F.map (U a) (U a') f ⊗ₕ G.map (V b) (V b') g) ∘ₒ (e a b).hom) :
    ∃ x : XP₂ p q F G H, ∀ a b, x.iso (U a) (V b) = e a b := by
  let L : Bool → LexChart := Bool.rec S R
  let r : ∀ i, AG.Hom T.X (L i).X := Bool.rec p q
  let M : ∀ i, LexMod (L i) C := Bool.rec F G
  let J' : Bool → Type := Bool.rec I J
  let W : ∀ i, J' i → (L i).Obj := Bool.rec U V
  obtain ⟨x, hx⟩ := upgrade r M H (Bool.rec fl fr) W (Bool.rec cu cv)
    (fun a => (XP.boolIsoEquiv r M H (probe W a)).symm (e (a false) (a true)))
    (by
      intro a b f
      refine ((XP.boolIsoEquiv_sq r M H (probe W a) (probe W b) f _ _).mp ?_).w
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact ⟨nat (a false) (b false) (a true) (b true) (f false) (f true)⟩)
  refine ⟨x.bool, ?_⟩
  intro a b
  have h := x.bool_iso_equiv (probe W (Bool.rec a b))
  rw [hx, Equiv.apply_symm_apply] at h
  exact h

theorem isMap_of_cogen₂ {S R T : LexChart} {p : AG.Hom T.X S.X} {q : AG.Hom T.X R.X}
    {F : LexMod S C} {G : LexMod R C}
    {F' : LexMod S C} {G' : LexMod R C} {H H' : LexMod T C}
    (x : XP₂ p q F G H) (y : XP₂ p q F' G' H') (f : F.Hom F') (g : G.Hom G') (k : H.Hom H')
    {I J : Type} (U : I → S.Obj) (V : J → R.Obj)
    (cu : ProbeFamily C U) (cv : ProbeFamily C V)
    (h : ∀ i j,
      (y.iso (U i) (V j)).hom ∘ₒ k.on _ =
        (f.app (U i) ⊗ₕ g.app (V j)) ∘ₒ (x.iso (U i) (V j)).hom) :
    x.IsMap y f g k := by
  let L : Bool → LexChart := Bool.rec S R
  let r : ∀ i, AG.Hom T.X (L i).X := Bool.rec p q
  let M : ∀ i, LexMod (L i) C := Bool.rec F G
  let J' : Bool → Type := Bool.rec I J
  let W : ∀ i, J' i → (L i).Obj := Bool.rec U V
  let M' : ∀ i, LexMod (L i) C := Bool.rec F' G'
  rw [← XP₂.isMap_toBool]
  refine isMap_of_cogen _ _ _ _ W (Bool.rec cu cv) ?_
  intro a
  refine ((XP.boolIsoEquiv_map_sq r M H (F' := M') (Bool.rec f g) k (probe W a) _ _).mp ?_).w
  rw [← x.toBool.bool_iso_equiv, ← y.toBool.bool_iso_equiv, x.bool_toBool, y.bool_toBool]
  exact ⟨h (a false) (a true)⟩

omit [C.Tensor] in
theorem probes [LexCogenAPI] {S : LexChart} {J : Type} {P : J → S.Obj}
    (h : Cogen P) : ProbeFamily C P where
  detect F _ _ _ := F.cogen_ext P h
  extend F G e nat :=
    let a : (F.restrict P).Iso (G.restrict P) := ⟨e, nat⟩
    ⟨extendIso P h a, extendIso_app P h a⟩

end UpgradeProof

public theorem mkXPUpgradeAPI [LexCogenAPI] : XPUpgradeAPI where
  upgrade := by
    intro ι _ S T p C _ F G flat J U cg
    exact UpgradeProof.upgrade p F G flat U (fun i => UpgradeProof.probes (cg i))
  upgrade₂ := by
    intro S R T p q C _ F G H fl fr I J U V cu cv
    exact UpgradeProof.upgrade₂ p q F G H fl fr U V
      (UpgradeProof.probes cu) (UpgradeProof.probes cv)
  isMap_of_cogen := by
    intro ι _ S T p C _ F F' G G' x y f g J U cg
    exact UpgradeProof.isMap_of_cogen x y f g U (fun i => UpgradeProof.probes (cg i))
  isMap_of_cogen₂ := by
    intro S R T p q C _ F G F' G' H H' x y f g k I J U V cu cv
    exact UpgradeProof.isMap_of_cogen₂ x y f g k U V
      (UpgradeProof.probes cu) (UpgradeProof.probes cv)

end OAI.NumberTheory.BSD.LexMod
