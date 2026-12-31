module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.OnePinLaw.OnePin
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Descent.Recede
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Overlap
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Applause
import OAI.NumberTheory.Langlands.AFExact

/-! Propagating pins and readings from one sightline. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open _root_.CategoryTheory DG
open LatticeModifications Cache

open scoped Ac

variable {ι : Type} {U : Studio ι} {L : Lab ι} {c : Seal.Mode} {b : ℕ}

/-- To propagate a property across sightlines, enough to do it when they agree after
display on one common metal. -/
theorem hop [CanvasLaw] (v : U.Valid L b) (p : U.test.Packet)
    (P : ∀ {Y}, U.Sightline L c Y → Prop)
    (step : ∀ {Y Z : Mint U.heart} {N : Metal} {F : Y.metal.C ⟶ N.C} {G : Z.metal.C ⟶ N.C}
      {d : U.Sightline L c Y} {t : U.Sightline L c Z} {r s}
      (_ : Z.Good r) (_ : N.Good) (_ : G.Shows Z.metal.price N.price s)
      (e : Y.up ⋙ F.h ≅ Z.up ⋙ G.h)
      (k : U.seen L c Y p ⋙ F.h ≅ U.seen L c Z p ⋙ G.h),
      (∀ x h, k.hom.app (((U.stage L).gen c).obj x) ≫ G.h.map (t.iso x p h).hom =
        F.h.map (d.iso x p h).hom ≫ e.hom.app (U.roll.obj x p)) → P d → P t)
    {Y Z} {d : U.Sightline L c Y} {t : U.Sightline L c Z}
    {r s} (y : Y.Good r) (z : Z.Good s) (h : P d) : P t := by
  obtain ⟨A,m⟩ := MintLaw.rich U.heart
  obtain ⟨a⟩ := v.sightline c m.toGood
  have master : P a := by
    obtain ⟨N,n,F,G,f,g,⟨e⟩⟩ := m.common y
    obtain ⟨k,q⟩ := Overlap.faces v n y m.toGood g f d a e.symm p
    exact step m.toGood n f e.symm k q h
  obtain ⟨N,n,F,G,f,g,⟨e⟩⟩ := m.common z
  obtain ⟨k,q⟩ := Overlap.faces v n m.toGood z f g a t e p
  exact step z n g e k q master

section

variable {H D A B C : Type} [Category* H] [Category* D]
  [Category* A] [Category* B] [Category* C]
variable {S : D ⥤ A} {T : D ⥤ B} {X : H ⥤ A} {Y : H ⥤ B} {F : A ⥤ C} {G : B ⥤ C}

private theorem slide
    (e : X ⋙ F ≅ Y ⋙ G) (k : S ⋙ F ≅ T ⋙ G)
    {v w : D} {u z : H} {p : u ⟶ z} {a : v ⟶ w}
    {d : S.obj w ≅ X.obj z} {t : T.obj w ≅ Y.obj z}
    {i : S.obj v ≅ X.obj u} (old : i.hom ≫ X.map p = S.map a ≫ d.hom)
    (sq : k.hom.app w ≫ G.map t.hom = F.map d.hom ≫ e.hom.app z) :
    ((k.app v).symm ≪≫ F.mapIso i ≪≫ e.app u).hom ≫ G.map (Y.map p) =
      G.map (T.map a ≫ t.hom) := by
  have en : e.hom.app u ≫ G.map (Y.map p) = F.map (X.map p) ≫ e.hom.app z :=
    (e.hom.naturality p).symm
  have kn : k.hom.app v ≫ G.map (T.map a) = F.map (S.map a) ≫ k.hom.app w :=
    (k.hom.naturality a).symm
  change ((k.app v).inv ≫ F.map i.hom ≫ e.hom.app u) ≫ _ = _
  rw [← cancel_epi (k.app v).hom, Category.assoc (k.app v).inv,Iso.hom_inv_id_assoc]
  change _ = k.hom.app v ≫ _
  erw [G.map_comp,← Category.assoc (k.hom.app v),kn,
    Category.assoc,Category.assoc,en,← Category.assoc,← F.map_comp,old,
    F.map_comp,Category.assoc,sq]

private theorem slideRow {M : Type}
    (e : X ⋙ F ≅ Y ⋙ G) (k : S ⋙ F ≅ T ⋙ G)
    {R : Row M D} {s : Row M H} {w : D} {z : H} {p : s.src ⟶ z} {a : R.src ⟶ w}
    {d : S.obj w ≅ X.obj z} {t : T.obj w ≅ Y.obj z}
    {i : R.map S ≅ s.map X} (old : i.hom.src ≫ X.map p = S.map a ≫ d.hom)
    (sq : k.hom.app w ≫ G.map t.hom = F.map d.hom ≫ e.hom.app z) :
    ∃ j : (R.map T).map G ≅ (s.map Y).map G,
      j.hom.src ≫ G.map (Y.map p) = G.map (T.map a ≫ t.hom) :=
  ⟨(R.moveIso k).symm ≪≫ Row.mapIso i F ≪≫ s.moveIso e,
    slide e k (i := Row.srcIso i) old sq⟩

end

theorem onePin [CanvasLaw] : OnePinLaw := by
  intro ι U L c M v P b Y Z r s d d' X a p h hv _ mono y z old
  apply hop hv p (fun l => P.Pins l a p h) _ y z old
  intro Y Z N F G l t r s z n g e k sq pinned
  obtain ⟨i,f⟩ := pinned
  have tr := slide e k f (sq v h)
  obtain ⟨j,j1,_⟩ := Descent.recede_pin g z.metal n (z.exact.map_monic mono) _
    (u := (U.seen L c Z p).map a ≫ (t.iso v p h).hom) tr
  exact ⟨j,j1⟩

/-- Heart length completeness of integral complete metal. -/
def Deep : Prop :=
  ∀ (M : Metal) (m : M.Good),
    letI := m.integral.iMeasured
    LengthComplete M.heart

section Local

variable {M : Type} [GeneralizedBooleanAlgebra M] {Ω : M}
  {H : Heart} [LengthComplete H.C] {Y : Mint H} {R : Row M Y.metal.C.Obj} {S : Row M H.C}
  {V : H.C}

private theorem recede (deep : Deep)
    {N : Metal} {F : Y.metal.C ⟶ N.C} {r s}
    (y : Y.Good r) (n : N.Good) (g : F.Shows Y.metal.price N.price s)
    {K μ} (h : Assembly Ω K μ S.cash)
    {p : S.src ⟶ V} (hp : Mor.Monic p) {a : R.src ⟶ Y.up.obj V}
    (i : R.map F.h ≅ (S.map Y.up).map F.h)
    (eq : i.hom.src ≫ F.h.map (Y.up.map p) = F.h.map a) :
    ∃ j : R ≅ S.map Y.up, j.hom.src ≫ Y.up.map p = a := by
  obtain ⟨u,e,um⟩ := Descent.recede_pin g y.metal n (y.exact.map_monic hp)
    (Row.srcIso i) (u := a) eq
  let v : F.h.obj (Y.lift S.tgt).1 ≅ F.h.obj R.tgt := Row.tgtIso i.symm
  have tr (m) : F.h.map (Y.up.map (S.cash m)) ≫ v.hom =
      F.h.map (u.inv ≫ R.cash m) := by
    -- Uses equation on square after meter change
    have iu : F.h.mapIso u = Row.srcIso i := Iso.ext um
    have w : F.h.map u.inv = i.inv.src := congrArg Iso.inv iu
    rw [F.h.map_comp,w]
    exact i.inv.comm m
  let := y.metal.integral.iMeasured
  have assembly := Pair.scale_assembly h (CoinSky.lift_scales y)
  obtain ⟨w,we,_⟩ := Descent.recede_cash g y.metal n v (u := fun m => u.inv ≫ R.cash m)
    tr (deep _ y.metal) assembly
  refine ⟨Row.isoMk u w.symm ?_, e⟩
  intro m
  have wm : Y.up.map (S.cash m) ≫ w.hom = u.inv ≫ R.cash m := we m
  change R.cash m ≫ w.inv = u.hom ≫ Y.up.map (S.cash m)
  erw [← cancel_mono w.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Category.assoc,wm,Iso.hom_inv_id_assoc]

end Local

theorem Pod.propagate [CanvasLaw] (deep : Deep) (hv : U.Valid L b)
    [LengthComplete U.heart.C] {M : Type} [GeneralizedBooleanAlgebra M]
    {v : U.seed.Obj} {P : Pod U M v} {Ω : M} (h : P.Ready Ω)
    {R : Row M ((U.stage L).sec c).C.Obj} {a : R.src ⟶ ((U.stage L).gen c).obj v}
    {Y : Mint U.heart} {r} (y : Y.Good r)
    {d : U.Sightline L c Y} (old : ∀ p l, P.ok p → P.Reads d R a p l) :
    P.Issued R a := by
  intro Z s z t p l ok
  apply hop hv p (fun k => P.Reads k R a p l) _ y z (old p l ok)
  intro Y Z N F G d t _ _ z n g e k sq
  rintro ⟨i,w⟩
  obtain ⟨j,j1⟩ := slideRow e k w (sq v l)
  obtain ⟨K,hK⟩ := h.assembly ok
  exact recede deep z n g hK (h.mono ok) j j1

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
