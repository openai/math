module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Repertoire
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Beacon

/-!
# Extending sightings

For one spot in a rail: the year sensor matches. If this holds on
raw cell arrows it holds on *all* arrows between cells. Indeed the
raw action there is playable on scripts. We use this for passage
between plain and pin years (without having to track denominators).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

open _root_.CategoryTheory DG Carousel DG.Brand DG.seq

set_option backward.isDefEq.lazyProjDelta false

variable {r : Type} [SmallCategory r] [Preadditive r] [Linear ℚ r]

lemma cpxBrand {Z : DGCat.{0}} [Stable Z] [MoritaLaw]
    {a b : Enh (cpx r) Z} (v : r → Brand Z.Obj)
    (n : ∀ x y, Z.NoNeg ((cells a).obj x) ((cells a).obj y))
    (h : ∀ {x y} (f : x ⟶ y), Across (v x) (v y) ((cells a).map f) ((cells b).map f)) :
    ∃ w, Fits w a b ∧ ∀ x, vertex (cpx.single r x) w = v x := by
  let g (x) := (h (𝟙 x)).left.iso
  obtain ⟨e,u⟩ := (cpx.control Z).lift_iso (F := a) (G := b)
    (fun x y => (n x y).of_iso (Iso.refl _) (g y))
    (NatIso.ofComponents g (fun f => (h f).comm))
  refine ⟨_,fits e,fun x => ?_⟩
  have s : sig (g x) = v x := (h (𝟙 x)).left.sig_iso
  rw [← sig_vertex, ← s]
  exact congrArg _ (Iso.ext (u x))


variable {J Y Z : DGCat.{0}} [Stable J] [Stable Y] [Stable Z]
    {U : Price J.triCat} {P : Price Y.triCat} {Q : Price Z.triCat}
    {I : Type} {m : I → Enh Y Z}

structure Sighting (U : Price J.triCat) (Q : Price Z.triCat)
    (a : r ⥤ J.Obj) (g : r ⥤ Y.Obj) (t : Enh Y Z)
    (scan : Enh J Z) (v : r → Brand Z.Obj) : Prop where
  bounded : U.MapBounded Q scan.h
  noNeg (x y) : Z.NoNeg (t.ob (g.obj x)) (t.ob (g.obj y))
  across {x y} (f : x ⟶ y) : Across (v x) (v y) (t.h.map (g.map f)) (scan.h.map (a.map f))

variable {S : Diag seq (cpx r) → Prop} {a : Enh (cpx r) J} {g : Enh (cpx r) Y}

omit [Stable Y] in
lemma Sighting.lift [MoritaLaw] {t : Enh Y Z} {scan : Enh J Z} {v}
    (h : Sighting U Q (cells a) (cells g) t scan v) :
    ∃ w, Fits w (t.comp g) (scan.comp a) ∧ ∀ x, vertex (cpx.single r x) w = v x :=
  cpxBrand v h.noNeg (by rw [cells_post, cells_post]; exact fun f => h.across f)

omit [Stable J] in
lemma ReadyRaw.fill (c : P.DirectComplete) (route : Route S a)
    (h : ReadyRaw P S a g) :
    ∃ G w, Fill P S a G ∧ Fits w (G.comp a) g := by
  obtain ⟨G,k,⟨e⟩⟩ := (route.up Y).extend _ (h.admits c) h.2
  refine ⟨G,_,fun W m _ _ u => ?_,fits e⟩
  have t := ((stable_readyRaw ..).via_iso e.symm h).1 W m
  rw [DGCat.Obj.comp_assoc] at t
  exact (t.conv_iff c).mpr (k W m _ _ u)

variable [RoofLaw]

set_option backward.isDefEq.respectTransparency.types false in
lemma Beacon.resume {scan : I → Enh J Z} {v : I → r → Brand Z.Obj}
    (b : Beacon P Q m) (c : P.DirectComplete) (d : Q.DirectComplete)
    {a : r ⥤ J.Obj} (rep : Repertoire U a)
    {g : r ⥤ Y.Obj} [g.Additive] (neg : ∀ x y, Y.NoNeg (g.obj x) (g.obj y))
    (h : ∀ t, Sighting U Q a g (m t) (scan t) (v t)) {x y}
    (f : a.obj x ⟶ a.obj y) :
    ∃ e : g.obj x ⟶ g.obj y, ∀ t,
      Across (v t x) (v t y) ((m t).h.map e) ((scan t).h.map f) := by
  obtain ⟨_,a,p,rfl⟩ := rep
  obtain ⟨g,vg⟩ : ∃ G : Enh (cpx r) Y, cells G = g := cpx.enhance _ neg
  rw [← vg] at h ⊢

  obtain ⟨G,w,k,z⟩ := ReadyRaw.fill c p.route (g := g)
    (b.verify c d fun t => by
      obtain ⟨_,l,_⟩ := (h t).lift
      refine ⟨_,⟨l.iso⟩,(p.fill (h t).bounded).ready p.route.admits d,fun W m => ?_⟩
      rw [DGCat.Obj.comp_assoc]
      exact (p.strong W m).comp p.complete (h t).bounded)
  obtain ⟨e,s⟩ := (z.vertex (cpx.single r x)).reach (z.vertex (cpx.single r y)) (G.h.map f)
  refine ⟨e,fun t => ?_⟩
  obtain ⟨u,l,atx⟩ := (h t).lift
  obtain ⟨word,j,equ⟩ := p.route.compare_any
    ((k.post (b.bounded t)).realizes d) ((p.fill (h t).bounded).realizes d)
    (u := post (m t) w * u)
    (by rw [DGCat.Obj.comp_assoc]; exact (z.post _).trans l)
  have jn := vertex_natural j (x := a.ob (cpx.single r x)) (y := a.ob (cpx.single r y)) f
  rw [DGCat.Obj.comp_h_map, ← vertex_pre, ← vertex_pre, equ,
    map_mul, map_mul, atx, atx, vertex_post, vertex_post] at jn
  simpa only [inv_mul_cancel_left] using! (s.push (m t)).symm.trans jn

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
