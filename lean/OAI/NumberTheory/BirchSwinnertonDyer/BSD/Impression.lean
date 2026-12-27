module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Blots
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.Press

/-!
# Profiles via impressions

Fix window and poses, ribbons `X,Y` and a terminal star `Z`.

For a morphism `m` of arch bands X → Y, we consider components at
poles a → b and ending depths l → t. It gives an impression
for matrix φ with denominator P on the sheet at Z with mark L if

* these X,Y marked slots restrict to the sheet;
* m here is given by Sat f of exact gain;
* and there's another g on the sheet, of degree gain + P, with
  a print (sensor certificate for φ); it agrees via restriction.

This is a *positive* notion (no subtracting or inverting pins).

`Column` says we can do this with active denominators independent of L,
for arbitrarily long markers, at each a and sufficiently large b.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4

open Filter P2 P3 SharedCat _root_.CategoryTheory CategoryTheory

abbrev Ribbon.Pen (C : Context) (X Y : Ribbon) :=
  ((X.wide C).band (.infinite ratInf) ⟶ (Y.wide C).band (.infinite ratInf))

namespace WX.Pose.Lays

variable {C : Context} {W : WX C}
variable {p q r s : W.Pose} {X Y Z D : Ribbon}
variable (hx : p.Lays (fun _ => X)) (hy : q.Lays (fun _ => Y))
variable (hz : r.Lays (fun _ => Z)) (hd : s.Lays (fun _ => D))

abbrev Reach (L u : W.Depth) : Prop :=
  W.station.Restr (hx.sheet u) (hz.sheet L)

abbrev pressDown {L u} (h : hx.Reach hz L u) :
    hx.sysR W.north u ⟶ hx.proofSlot hz L :=
  (hx.proof_slot hz L).res h

/-- A single impression. -/
def Impression (m : Ribbon.Pen C X Y) (φ : X.Signal Y)
    (a b : W.Cap) (P : Cut W.T) (L l t : W.Depth) : Prop :=
  ∃ (i : hx.Reach hz L (W.north.capDur a l))
    (j : hy.Reach hz L (W.north.capDur b t))
    (f : hx.Seal hy W.north a b l t)
    (g : Sat (hx.proofSlot hz L) (hy.proofSlot hz L) (hx.gain hy a b + P)),
    hx.Seals hy W.north a b l t (fun _ => m) f ∧
    Sat.Touches (hx.pressDown hz i) (hy.pressDown hz j) f g ∧
    Printed hx hy hz L g φ

/-- Stabilized impressions. -/
def Column (m : Ribbon.Pen C X Y) (φ : X.Signal Y) : Prop :=
  ∀ a, ∀ᶠ b in atTop, ∃ P, W.Pins r.seats P ∧
    ∀ L, ∀ᶠ t in atTop, ∀ᶠ l in atTop, hx.Impression hy hz m φ a b P L l t

lemma eventually_reach [Nonempty W.α] (le : X.star ≤ Z.star) (a L) :
    ∀ᶠ l in atTop, hx.Reach hz L (W.north.capDur a l) :=
  (W.north.capDur_tendsto a).eventually (hx.eventually_restrict hz _ (fun _ => le) L)

variable {hx hy hz hd}
variable {m n : Ribbon.Pen C X Y} {k : Ribbon.Pen C Y D}
variable {φ ψ : X.Signal Y} {χ : Y.Signal D}
variable {a b c : W.Cap} {P Q : Cut W.T} {L l t u : W.Depth}

namespace Impression

lemma zero (i : hx.Reach hz L (W.north.capDur a l)) (j : hy.Reach hz L (W.north.capDur b t)) :
    hx.Impression hy hz 0 0 a b P L l t :=
  ⟨i,j,0,0,Seals.zero ..,.zero (le_add_of_nonneg_right P.2),.zero _ _ _ _⟩

variable (h : hx.Impression hy hz m φ a b P L l t)
include h

lemma congr (e : ∀ ℓ t g, Z.star.Positive t g → φ ℓ g = ψ ℓ g) :
    hx.Impression hy hz m ψ a b P L l t :=
  let ⟨_,_,_,_,F,G,H⟩ := h
  ⟨_,_,_,_,F,G,H.congr e⟩

lemma mono (le : P ≤ Q) :
    hx.Impression hy hz m φ a b Q L l t :=
  let ⟨_,_,_,_,F,G,H⟩ := h
  ⟨_,_,_,_,F,G.relax_right (add_le_add_right (show P.val ≤ Q.val from le) _),H.relax _⟩

lemma add (h' : hx.Impression hy hz n ψ a b P L l t) :
    hx.Impression hy hz (m+n) (φ+ψ) a b P L l t :=
  let ⟨_,_,_,_,F,G,H⟩ := h
  let ⟨_,_,_,_,F',G',H'⟩ := h'
  ⟨_,_,_,_,F.add F',G.add G',H.add H'⟩

lemma neg :
    hx.Impression hy hz (-m) (-φ) a b P L l t :=
  let ⟨_,_,_,_,F,G,H⟩ := h
  ⟨_,_,_,_,F.neg,G.neg,H.neg⟩

lemma comp (h' : hy.Impression hd hz k χ b c Q L t u) :
    hx.Impression hd hz (m ≫ k) (fun ℓ g => χ ℓ g * φ ℓ g) a c (P+Q) L l u := by
  obtain ⟨_,_,_,_,F,G,H⟩ := h
  obtain ⟨_,_,_,_,F',G',H'⟩ := h'
  have w : hx.gain hy a b + P + (hy.gain hd b c + Q) ≤ hx.gain hd a c + ↑(P+Q) := by
    rw [add_add_add_comm]
    exact add_le_add_left (hx.gain_trans hy hd ..) _
  exact ⟨_,_,_,_,F.comp F',(G.comp G').relax _ w (le_add_of_nonneg_right (P+Q).2),
    (H.comp H').relax w⟩

end Impression

open QSlot
attribute [local instance_reducible] QSlot

lemma reach_self (le : t ≤ u) : hx.Reach hx t u := by
  refine W.station.restr_of_le (fun _ m => ?_)
  rcases List.mem_cons.mp m with rfl|m
  · exact ⟨_, List.mem_cons_self, W.pin_mono _ _ le⟩
  · exact ⟨_, List.mem_cons_of_mem _ m, le_rfl⟩

lemma pressDown_self (le : t ≤ u) (i : hx.Reach hx t u) :
    hx.pressDown hx i = shrink hx.sys (W.pin_mono _ _ le) :=
  Sat.Touches.res_cons₂ _ ((hx.proof_slot hx t).restr i)

lemma shrink_down (le : t ≤ u) (i : hx.Reach hz L u) (j : hx.Reach hz L t) :
    shrink hx.sys (W.pin_mono _ _ le) ≫ hx.pressDown hz j = hx.pressDown hz i := by
  rw [← pressDown_self le (reach_self le)]
  exact res_comp ..

lemma Impression.tr (ab : a ≤ b) (tl : t ≤ l)
    (e : W.north.capDur b t ≤ W.north.capDur a l)
    (j : hx.Reach hz L (W.north.capDur b t)) :
    hx.Impression hx hz (𝟙 _) 1 a b P L l t := by
  have i := (reach_self e).trans j
  have g := le_add_of_nonneg_right (a := hx.gain hx a b) P.2
  refine ⟨i,j,_,_,Seals.tr ab tl e,?_,(Printed.id hx hz _).relax ((hx.gain_self ab).trans g)⟩
  rw [← shrink_down e i j]
  exact ((Sat.Touches.id _).prepend_left _).relax _ _ g

namespace Column

lemma zero [Nonempty W.α] (lx : X.star ≤ Z.star) (ly : Y.star ≤ Z.star) :
    hx.Column hy hz 0 0 := fun a =>
  Eventually.of_forall fun b => ⟨_, .zero, fun L =>
    (hy.eventually_reach hz ly b L).mono fun _ j =>
      (hx.eventually_reach hz lx a L).mono fun _ i => .zero i j⟩

lemma id [Nonempty W.α] (le : X.star ≤ Z.star) : hx.Column hx hz (𝟙 _) 1 := by
  intro a
  filter_upwards [eventually_ge_atTop a] with b ab
  refine ⟨_,.zero,fun L => ?_⟩
  filter_upwards [hx.eventually_reach hz le b L] with t j
  filter_upwards [eventually_ge_atTop t,
    (W.north.capDur_tendsto a).eventually (eventually_ge_atTop (W.north.capDur b t))] with l tl e
  exact .tr ab tl e j

variable (h : hx.Column hy hz m φ)
include h

lemma congr (e : ∀ ℓ t g, Z.star.Positive t g → φ ℓ g = ψ ℓ g) :
    hx.Column hy hz m ψ := by
  intro a
  filter_upwards [h a] with _ k
  obtain ⟨_,pin,j⟩ := k
  exact ⟨_,pin,fun L => (j L).mono fun _ k => k.mono fun _ imp => imp.congr e⟩

lemma neg : hx.Column hy hz (-m) (-φ) := by
  intro a
  filter_upwards [h a] with _ k
  obtain ⟨_,pin,j⟩ := k
  exact ⟨_,pin,fun L => (j L).mono fun _ k => k.mono fun _ imp => imp.neg⟩

lemma add (h' : hx.Column hy hz n ψ) : hx.Column hy hz (m+n) (φ+ψ) := by
  intro a
  filter_upwards [h a,h' a] with _ k k'
  obtain ⟨p,hp,j⟩ := k
  obtain ⟨q,hq,j'⟩ := k'
  refine ⟨_,hp.add hq, fun L => ?_⟩
  filter_upwards [j L,j' L] with t ht ht'
  filter_upwards [ht,ht'] with _ i i'
  exact (i.mono (le_add_of_nonneg_right q.2)).add
    (i'.mono (le_add_of_nonneg_left p.2))

lemma comp (h' : hy.Column hd hz k χ) :
    hx.Column hd hz (m ≫ k) (fun ℓ g => χ ℓ g * φ ℓ g) := by
  intro a
  obtain ⟨b,p,hp,j⟩ := (h a).exists
  filter_upwards [h' b] with _ k'
  obtain ⟨q,hq,j'⟩ := k'
  refine ⟨_,hp.add hq, fun L => ?_⟩
  filter_upwards [j' L] with u hu
  obtain ⟨t,ht,it⟩ := ((j L).and hu).exists
  exact ht.mono fun _ i => i.comp it

end Column

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.append_shrink_shrink
    {T D : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [Category* D] [Abelian D] {F G : T ⥤ D} {d} {p q r : Cut T}
    (f : Sat F (QSlot G [r]) d) (h : q ≤ r) (k : p ≤ q) :
    (f.append (shrink G h)).append (shrink G k) = f.append (shrink G (k.trans h)) := by
  ext
  rw [Sat.append_app, Sat.append_app, Sat.append_app, Category.assoc, ← NatTrans.comp_app]
  unfold shrink
  rw [res_comp]

lemma Column.allows (h : hx.Column hy hy m 0) (a : W.Cap) (u : W.Depth) (i : W.α) :
    Wide.Band.Hom.Allows m (W.north.fromCap a i) (u i) := by
  obtain ⟨b,P,hp,j⟩ := (h a).exists
  obtain ⟨L,le,k⟩ := hy.blots W.north hp (W.north.capDur b u)
  obtain ⟨t,⟨ut,lt⟩,ht⟩ :=
    (((eventually_ge_atTop u).and
      ((W.north.capDur_tendsto b).eventually (eventually_ge_atTop L))).and (j L)).exists
  obtain ⟨l,_,n,f,g,F,G,H⟩ := ht.exists
  have d : (f.append (shrink hy.sys (W.pin_mono _ _ lt))).Dries P := by
    rw [← pressDown_self lt n]
    exact G.eq_zero H.detect
  have z := k d
  rw [Sat.append_shrink_shrink] at z
  exact (F.shorten ut).allows z i

open Wide.Band.Hom in
lemma Column.detect [Nonempty W.α] (h : hx.Column hy hy m 0) : m = 0 := by
  refine Wide.Band.Hom.ext _ _ fun k l => ?_
  have a : Allows m k l := by
    obtain ⟨i⟩ : Nonempty W.α := inferInstance
    have t := h.allows (W.north.single (-Ctrl.const _ k)) (Ctrl.const _ l) i
    rwa [Places.fromCap,Places.get_single,neg_neg] at t
  exact ⟨l,k,a,a,.zero ..,.zero ..,(app_zero_of m _ _ a).trans (app_zero ..).symm⟩

end WX.Pose.Lays
end BSD.P4

/-! ## Globalizing the predicate

Sufficiently large point windows; always canonical poses (at source and target).
-/

namespace BSD.P4
open Filter

namespace NodePose
variable {I : Type} (p : NodePose I)

/-- Leaves in the canonical order. -/
def Canon : Prop := p.nodes = p.leaves.toList

lemma canonize : ∃ q : NodePose I, p.root = q.root ∧ p.leaves = q.leaves ∧ q.Canon := by
  let q : NodePose I := ⟨p.root,p.leaves.toList,by simp [p.leaves.nodup_toList]⟩
  have e : q.leaves = p.leaves := by ext; simp [mem_leaves,q]
  exact ⟨q,rfl,e.symm,by rw [Canon,e]⟩

end NodePose

namespace WX.Pose

variable {C : Context} {W : WX C}

lemma Fits.unique_canon [Nonempty W.α] {X} {p q : W.Pose}
    (hx : p.Fits X) (hy : q.Fits X) (hp : p.Canon) (hq : q.Canon) :
    p = q :=
  NodePose.ext (hx.root_unique hy) (by rw [hp,hq,hx.leaves_unique hy])

lemma Lays.same_canon [Nonempty W.α] {X Y} {p q : W.Pose}
    (hx : p.Lays X) (hy : q.Lays Y) (hp : p.Canon) (hq : q.Canon)
    (e : ∀ i, (X i).star = (Y i).star) :
    p = q :=
  (hx.toFits.of_star e).unique_canon hy.toFits hp hq

end WX.Pose

namespace Ribbon
open _root_.CategoryTheory CategoryTheory

variable {C : Context} {X Y Z D : Ribbon}

lemma Valid.lays_canon (h : X.Valid C) :
    ∀ᶠ v in C.large, ∃ p : v.w.Pose, p.Canon ∧ p.Lays (fun _ => X) := by
  filter_upwards [h.block.covers] with v hc
  obtain ⟨p,hp⟩ := hc.lays h
  obtain ⟨q,e,f,g⟩ := p.canonize
  exact ⟨q,g,hp.toSample,hp.toFits.change e f⟩

/-- Internal definition of BWrites. -/
structure Imprint (m : Pen C X Y) (φ : Signal X Y) : Prop where
  src : X.Valid C
  tgt : Y.Valid C
  le : X.star ≤ Y.star
  column {Z : Ribbon} : Y.star ≤ Z.star →
    ∀ᶠ v in C.large, ∀ {p q r : v.w.Pose}
      (hx : p.Lays (fun _ => X)) (hy : q.Lays (fun _ => Y)) (hz : r.Lays (fun _ => Z)),
      p.Canon → q.Canon → hx.Column hy hz m φ

namespace Imprint

open WX.Pose.Lays
variable {m n : Pen C X Y} {φ ψ : Signal X Y}

lemma make (x : X.Valid C) (y : Y.Valid C) (le : X.star ≤ Y.star)
    (h : ∀ {Z : Ribbon}, Y.star ≤ Z.star →
      ∀ {W : WX C} [Nonempty W.α] [Subsingleton W.α] {p q r : W.Pose}
        (hx : p.Lays (fun _ => X)) (hy : q.Lays (fun _ => Y)) (hz : r.Lays (fun _ => Z)),
        p.Canon → q.Canon → hx.Column hy hz m φ) :
    Imprint m φ := by
  refine ⟨x,y,le,?_⟩
  intro Z z
  filter_upwards [x.block.covers] with v hc
  have := hc.one
  have : Nonempty v.w.α := ⟨v.i⟩
  exact fun {_ _ _} hx hy hz => h z hx hy hz

lemma zero (x : X.Valid C) (y : Y.Valid C) (le : X.star ≤ Y.star) :
    Imprint (0 : Pen C X Y) 0 :=
  make x y le fun {_} z {_} _ _ {_ _ _} _ _ _ _ _ => Column.zero (le.trans z) z

lemma id (x : X.Valid C) : Imprint (𝟙 _ : Pen C X X) 1 := by
  refine make x x le_rfl ?_
  intro _ le _ _ _ _ _ _ hx hy hz hp hq
  cases hx.toFits.unique_canon hy.toFits hp hq
  exact Column.id le

variable (h : Imprint m φ)
include h

lemma congr (e : ∀ ℓ t g, Y.star.Positive t g → φ ℓ g = ψ ℓ g) : Imprint m ψ := by
  refine ⟨h.src,h.tgt,h.le,?_⟩
  intro Z z
  filter_upwards [h.column z] with _ j
  exact fun hx hy hz hp hq => (j hx hy hz hp hq).congr fun ℓ t g pos => e ℓ t g (pos.of_le z)

lemma add (k : Imprint n ψ) : Imprint (m+n) (φ+ψ) := by
  refine ⟨h.src,h.tgt,h.le,?_⟩
  intro Z z
  filter_upwards [h.column z,k.column z] with _ i j
  exact fun hx hy hz hp hq => (i hx hy hz hp hq).add (j hx hy hz hp hq)

lemma neg : Imprint (-m) (-φ) := by
  refine ⟨h.src,h.tgt,h.le,?_⟩
  intro Z z
  filter_upwards [h.column z] with _ i
  exact fun hx hy hz hp hq => (i hx hy hz hp hq).neg

lemma comp {f : Pen C Y D} {χ} (k : Imprint f χ) :
    Imprint (m ≫ f) (fun ℓ g => χ ℓ g * φ ℓ g) := by
  refine ⟨h.src,k.tgt,h.le.trans k.le,?_⟩
  intro Z z
  filter_upwards [h.column (k.le.trans z),k.column z,h.tgt.lays_canon] with _ i j y
  obtain ⟨_,hq,hy⟩ := y
  exact fun hx hd hz hp hr => (i hx hy hz hp hq).comp (j hy hd hz hq hr)

omit h in
lemma detect (k : Imprint m 0) : m = 0 := by
  obtain ⟨v,j,⟨_,hp,hx⟩,_,hq,hy⟩ :=
    ((k.column le_rfl).and (k.src.lays_canon.and k.tgt.lays_canon)).exists
  have : Nonempty v.w.α := ⟨v.i⟩
  exact (j hx hy hy hp hq).detect

lemma unique (k : Imprint n φ) : m = n := by
  have z := h.add k.neg
  rw [add_neg_cancel] at z
  exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact z.detect)

end Imprint
end Ribbon
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
