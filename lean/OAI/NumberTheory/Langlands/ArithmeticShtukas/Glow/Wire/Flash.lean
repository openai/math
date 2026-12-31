module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Pump.Rail
public import OAI.NumberTheory.Langlands.BUP.Wire
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Data
public import OAI.NumberTheory.Langlands.DG.StableDiag

public import OAI.NumberTheory.Langlands.DG.UnderlyingFunctor

import OAI.NumberTheory.Langlands.DG.Exact

/-!
# From credit after specialization to joint epic against ghosts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

open LatticeModifications Collapse _root_.CategoryTheory Limits DG
open scoped Ac

namespace Wire

variable {C D : TriCat.{0}} {ι I : Type} {U : UFrame I}
  {V E : DGCat.{0}} [Stable E]
  {K : BUP U (fun _ => V ⇉ E)} {L : BUP U (fun _ => E)}
  (Q : Price L.cat.triCat)
  (H : E.Obj ⥤ L.cat.Obj)

local notation "o" => (-1/2 : ℝ)

/-- A raw arrow's underlying natural transformation, after diagonal. -/
abbrev send {A T : Enh V E} (f : A ⟶ T) : A.h ⋙ H ⟶ T.h ⋙ H :=
  Functor.whiskerRight ((underlying V E).map f) H

/-- Input on a seed beta. Represented by a real arrow in the specialized
category; good width at p and q; generation hypothesis after diagonal. -/
def Fresh (R : Enh V E ⥤ K.cat.Obj)
    (m : Mark V) (p q : V.Obj) {X Y : K.cat.Obj} (f : X ⟶ Y) : Prop :=
  ∃ (A T : Enh V E) (a : A ⟶ T) (i : R.obj A ≅ X) (j : R.obj T ≅ Y),
    R.map a ≫ j.hom = i.hom ≫ f ∧
    Q.High (-1) (H.obj (A.ob q)) ∧
    Q.High (-1) (H.obj (T.ob q)) ∧
    Q.High (-1) (H.obj (T.ob p)) ∧
    Pump.Flow Q (send H a) m p q

/-- Jump-annihilation hypothesis on an object, after passage to the
ultraproduct display. -/
def Free (m : Mark V) (x : K.cat.Obj) : Prop :=
  ∃ y : K.pre.Obj, Nonempty (K.ob y ≅ x) ∧
    ∀ i v, (y.1 i).h.map (m.arrow v) = 0

abbrev atWire (K : BUP U (fun _ => V ⇉ E)) (L : BUP U (fun _ => E)) (p : V.Obj)
    (F : K.cat.Obj ⥤ L.cat.Obj) :=
  K.Wires L (vert E (K := V.bar) p).h F

variable {Q H} {p q : V.Obj} {m : Mark V}
  {R : (V ⇉ E).Obj ⥤ K.cat.Obj}
  {F G : K.cat.Obj ⥤ L.cat.Obj}

private def wire (f : p ⟶ q) :
    (vert E (K := V.bar) p).h ⟶ (vert E (K := V.bar) q).h where
  app y := y.h.map f
  naturality _ _ a := (atV_nat a f).symm

private lemma wire_free {f : p ⟶ q} (hf : Pump.Via m f) {x}
    (hx : Free m (K := K) x) (a : F ⟶ G)
    (h : ∀ x : K.pre.Obj, (∀ i, (wire f).app (x.1 i) = 0) → a.app (K.ob x) = 0) :
    a.app x = 0 := by
  obtain ⟨y,⟨e⟩,k⟩ := hx
  rw [← cancel_epi (F.map e.hom), a.naturality, h, zero_comp,comp_zero]
  obtain ⟨_,rfl⟩ := hf
  intro i
  change (y.1 i).h.map _ = 0
  rw [Functor.map_comp,k,zero_comp]

variable (ek : K.Valid) (hr : K.rollTube R) (hh : L.rollTube H)
    (wf : atWire K L p F) (wg : atWire K L q G)

include ek hr hh wf wg

private theorem hit {X Y} {b : X ⟶ Y} (h : Fresh Q H R m p q b) :
    Q.High (-1) (G.obj X) ∧ Q.High (-1) (G.obj Y) ∧ Q.High (-1) (F.obj Y) ∧
    ∀ ⦃U⦄ (r : Mor (Q.H o (G.obj Y)) U),
      Q.Hmap o (G.map b) ≫ₐ r = 0 →
      (∀ a : F ⟶ G, (∀ x, Free m x → a.app x = 0) →
        Q.Hmap o (a.app Y) ≫ₐ r = 0) →
      r = 0 := by
  obtain ⟨e,d,move⟩ := BUP.Wires.transmit ek hr hh wf wg
  obtain ⟨A,T,a,i,j,c,ha,ht,hp,h⟩ := h
  let i' : H.obj (A.ob q) ≅ G.obj X := (d.app A).symm ≪≫ G.mapIso i
  let j' : H.obj (T.ob q) ≅ G.obj Y := (d.app T).symm ≪≫ G.mapIso j
  let k : H.obj (T.ob p) ≅ F.obj Y := (e.app T).symm ≪≫ F.mapIso j
  refine ⟨Q.high_iso ha i', Q.high_iso ht j', Q.high_iso hp k, ?_⟩
  have com : (send H a).app q ≫ j'.hom = i'.hom ≫ G.map b := by
    change (send H a).app q ≫ d.inv.app T ≫ G.map j.hom =
      (d.inv.app A ≫ G.map i.hom) ≫ G.map b
    have nat : (send H a).app q ≫ d.inv.app T = d.inv.app A ≫ G.map (R.map a) :=
      d.inv.naturality a
    erw [← Category.assoc,nat,Category.assoc,← G.map_comp,c, G.map_comp, Category.assoc]
  intro U' r kill noise
  suffices x : Q.Hmap o j'.hom ≫ₐ r = 0 by
    rw [← Mor.aid_seq r, ← Q.Hmap_id, ← j'.inv_hom_id, Q.Hmap_comp,Mor.seq_assoc,x,Mor.seq_zero]
  apply h
  · erw [← Mor.seq_assoc, ← Q.Hmap_comp, com, Q.Hmap_comp, Mor.seq_assoc, kill,Mor.seq_zero]
  · intro f hf
    obtain ⟨t,n,z⟩ := move (wire f)
    specialize noise t (fun _ x => wire_free hf x t z)
    have w : H.map (T.h.map f) ≫ d.inv.app T = e.inv.app T ≫ t.app (R.obj T) := by
      let el : F.obj (R.obj T) ≅ H.obj (T.ob p) := e.app T
      let dl : G.obj (R.obj T) ≅ H.obj (T.ob q) := d.app T
      have c : t.app (R.obj T) ≫ dl.hom = el.hom ≫ H.map (T.h.map f) := n T
      change _ ≫ dl.inv = el.inv ≫ _
      rw [← cancel_epi el.hom,← Category.assoc,← c,Category.assoc,
        Iso.hom_inv_id,Category.comp_id,Iso.hom_inv_id_assoc]
    have w' : H.map (T.h.map f) ≫ j'.hom = k.hom ≫ t.app Y := by
      change _ ≫ d.inv.app T ≫ G.map j.hom = (e.inv.app T ≫ F.map j.hom) ≫ _
      erw [← Category.assoc,w,Category.assoc, ← t.naturality,Category.assoc]
    change Q.Hmap o (H.map (T.h.map f)) ≫ₐ _ = 0
    rw [← Mor.seq_assoc, ← Q.Hmap_comp, w', Q.Hmap_comp,Mor.seq_assoc,noise,Mor.seq_zero]
theorem fresh {E' : D ⥤ K.cat.triCat} {b : Bow D} {J : C ⥤ D} {Good : D → Prop}
    (free : ∀ X, Free m (E'.obj (b.T.obj (J.obj X))))
    (seed : ∀ X, Good X → Fresh Q H R m p q (E'.map (b.β.app X)))
    (ef : TriCat.Exact (D := L.cat.triCat) (E' ⋙ F))
    (eg : TriCat.Exact (D := L.cat.triCat) (E' ⋙ G)) :
    (shutter b _ eg).Fresh Q Good J := by
  have t := fun X hx => hit ek hr hh wf wg (seed X hx)
  refine ⟨⟨(shutter b _ eg).exactA, fun X hx => (t X hx).1⟩,
    ⟨(shutter b _ eg).exactT, fun X hx => (t X hx).2.1⟩, ?_⟩
  intro X hx U' r kill noise
  apply (t X hx).2.2.2 r kill
  intro a ha
  exact noise (shutter b _ ef).T ⟨(shutter b _ ef).exactT, fun Y hy => (t Y hy).2.2.1⟩
    (Functor.whiskerLeft (b.T ⋙ E') a) (fun X => ha _ (free X))

end Wire

namespace Wire

variable {ι I : Type} {U : UFrame I}
  {E : DGCat.{0}} [Stable E] {S : Test ι}
  {K : BUP U (fun _ => S.T ⇉ E)} {L : BUP U (fun _ => E)}
  (Q : Price L.cat.triCat)
  (H : E.Obj ⥤ L.cat.Obj)
  (R : (S.T ⇉ E).Obj ⥤ K.cat.Obj)
  (m : ℚ≥0 → Mark S.T) (h v : ι → ℚ)

/-- A seed arrow represented by a paid arrow through the bill,
at positive widths (width-only unit vector h).
Credit hypotheses after passage to displayed coefficients. -/
def Current (l t : ℚ) {X Y : K.cat.Obj} (f : X ⟶ Y) : Prop :=
  ∃ (A T : Enh S.T E) (a : A ⟶ T) (i : R.obj A ≅ X) (j : R.obj T ≅ Y),
    R.map a ≫ j.hom = i.hom ≫ f ∧
    (∀ p, Pump.At S h p t → Q.High (-1) (H.obj (A.ob (S.gen.obj p)))) ∧
    Pump.Credit Q (send H a) m h v l t

variable {Q H R m h v}

lemma Current.fresh [RoofLaw] [H.Additive] (hex : TriCat.Exact
      (C := E.triCat) (D := L.cat.triCat) H)
    {r} (motor : Pump.Motor m h v r)
    {t} {p q} (a : ℚ≥0)
    (hp : Pump.At S h p (t - (a : ℚ) * r)) (hq : Pump.At S h q t)
    {X Y} {f : X ⟶ Y}
    (curr : Current Q H R m h v (t - 2*(a : ℚ)*r) t f) :
    Fresh Q H R (m a) (S.gen.obj p) (S.gen.obj q) f := by
  obtain ⟨A,T,b,i,j,c,ha,hc⟩ := curr
  have hi {x} (l : t - 2*(a : ℚ)*r ≤ x) (u : x ≤ t) (p) (hp : Pump.At S h p x) :
      Q.High (-1) (H.obj (T.ob (S.gen.obj p))) := by
    obtain ⟨_,e,g⟩ := hc
    have w := g l u 0 (by simpa using e.le) p (by simpa using hp.1) hp.2
    exact Q.high_mono w.1 (by norm_num)
  have w : 0 ≤ (a : ℚ) * r := mul_nonneg a.2 motor.rate
  exact ⟨A,T,b,i,j,c,ha q hq,hi (by linarith) le_rfl q hq,
    hi (by linarith) (by linarith) p hp,
    motor.flow (T.exact.comp hex) a hc hp hq⟩

end Wire

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow
