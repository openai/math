module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Pass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.PF.Geyser

/-!
# Caption criterion and plate test
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Raw.Cabin

open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 P4 P5 PF

variable {C : Context} {b : Cabin C} (M : ModuleCat.{0} ℤ)

attribute [local irreducible] Γ
attribute [local instance_reducible] Alcove

local notation "F" => C.R.eval.obj M

lemma gush [Finite M] (t : Jet b.I) {H L X A B : Dress C}
    (hi : b.Caption t.hi H) (lo : b.Caption t.lo L)
    (x : b.Caption t.entrance X) (a : b.Caption t.port A) (g : b.Caption t.side B)
    (u : H.raw ⟶ X.raw) (r : X.raw ⟶ L.raw)
    (yes : u ≫ X.res A = H.res A)
    (no : u ≫ X.res B = 0)
    (walk : b.W.Enact () (b.title t.mid) (b.title t.gate) (b.title t.lock) r) :
    Runs (X:=Post (b.studio M) t.v.i t.K) t.v t.s
      (hi.printIso M).inv ((F).map (u ≫ r ≫ L.res H) ≫ (hi.printIso M).inv) := by
  obtain ⟨y,mid,last⟩ := print_Walk M x lo t.enter t.check t.focus t.solve walk
  rw [← Category.assoc,(F).map_comp,Category.assoc,print_link M lo hi t.out,
    ← Category.assoc]
  apply (b.studioDesk M).press t _ ((F).map u ≫ (x.printIso M).inv) _ ((F).map u ≫ y)
  · rw [Category.assoc,← print_link M x a t.good, ← Category.assoc,
      ← Functor.map_comp,yes,print_link M hi a t.see]
  · rw [Category.assoc,← print_link M x g t.kill, ← Category.assoc,
      ← Functor.map_comp,no, Functor.map_zero, zero_comp]
  · rw [Category.assoc,Category.assoc,mid]
  · rw [Category.assoc,last, ← Category.assoc, ← Functor.map_comp,Category.assoc]

lemma blank_mark (v : Pair b.I) (K : Cut Pole) (d) :
    blurb (b.studio M) [unaryCut v.i K] (le_refl d) =
      atCut (b.studio M) (unaryCut v.i K) d :=
  Folio.Sends.res_of_proj _

lemma film_flash (v : Pair b.I) (K : Cut Pole) {D : C.R.Rect} (hd : b.Seated D)
    {d} (j : b.slab D ≤ d) {B} (a : b.Caption (v.node K d) B) :
    (b.printing.rectangle M hd).hom ≫ atCut (b.studio M) (unaryCut v.i K) (b.slab D)
      ≫ up (Post (b.studio M) v.i K) j =
    (F).map ((C.plain D).res B) ≫ (a.printIso M).inv := by
  rw [← blank_mark M v,← v.climb K j]
  unfold blurb
  erw [ff]
  exact b.printing.blurb M hd a j

lemma cross_film [Finite M] (v : Pair b.I) (K : Cut Pole) {D : C.R.Rect} (hd : b.Seated D)
    {s : Plan} {d e : Tw b.I} (m : b.slab D ≤ e) (j : d ≤ e)
    {G : Cut Pole} (fresh : apart K.val G.val)
    (eq : e = b.slab D + Twist.unary v.i G.val)
    {H B} (h : b.Caption (v.node K d) H) (a : b.Caption (v.node K e) B)
    (p : H.raw = C.specs.obj D)
    (ok : H.res B = eqToHom p ≫ (C.plain D).res B)
    {z : H.raw ⟶ H.raw}
    (r : Runs (X:=Post (b.studio M) v.i K) v s
      (h.printIso M).inv ((F).map z ≫ (h.printIso M).inv)) :
    Runs v s
      ((b.printing.rectangle M hd).hom ≫ atCut (b.studio M) (unaryCut v.i K) (b.slab D))
      ((F).map (eqToHom p.symm ≫ z ≫ eqToHom p) ≫
        (b.printing.rectangle M hd).hom ≫ atCut (b.studio M) (unaryCut v.i K) (b.slab D)) := by
  apply (b.studioDesk M).pull_runs v K fresh m eq
  have hi := (r.raise j).comp ((F).map (eqToHom p.symm))
  simp only [Category.assoc, ← v.climb K j, ← print_link M h a (v.rise K j),ok] at hi
  simpa only [Category.assoc,film_flash M v K hd m a,
    ← Functor.map_comp_assoc,eqToHom_trans_assoc, eqToHom_refl,Category.id_comp]
    using hi

end BSD.P3.Raw.Cabin

namespace BSD.P3.Raw.Cabin
open _root_.CategoryTheory CategoryTheory SharedCat P2 P4 P5 PF

open Ribbon

variable {C : Context} {b : Cabin C}

lemma pin_lin (i : b.I) (p : Pole) :
    b.engrave.lin (Twist.unary i p) = LegTwist.unary (b.k i) p := by
  rw [engrave_lin,← LegTwist.unary_eq_plain, LegTwist.extend_unary]

lemma pin_eng (i : b.I) (p) :
    b.engrave.cut (unaryCut i p) = LegTwist.pinCut (b.k i) p :=
  Subtype.ext (pin_lin ..)

lemma seam_eng (j i : b.I) (s : Cut Seam) :
    b.engrave.cut (seamCut j i s) = LegTwist.edgeCut (b.k j) (b.k i) s := by
  apply Subtype.ext
  change b.engrave.lin (Twist.pair _ _ s.val) = LegTwist.pair _ _ s.val
  rw [engrave_lin,← LegTwist.pair_eq_plain,LegTwist.extend_pair]

variable (v : Pair b.I) {d : Tw b.I} {K : Cut Pole}

lemma title_patch (p) :
    b.title (v.patch K p d) =
    (b.title (v.node K d)).cut (b.engrave.cut (v.cut p)) := rfl

variable {H : Ribbon}

/-- The three-way bridge: band at node d, frame at slab, common marked rise at e. -/
structure BasinView (v : Pair b.I) (H : Ribbon) (z : Zone)
    (d : Tw b.I) extends b.Caption (v.node z.mark d) (WX.reel C z H) where
  rise : ∃ e, d ≤ e ∧
    (∃ G : Cut Pole, apart z.mark.val G.val ∧
      e = b.slab (H.plate C z) + Twist.unary v.i G.val) ∧
    b.Caption (v.node z.mark e) (H.bridge C z.v z.k z.l)

lemma exists_view (h : H.Board C) (room : H.axes C ⊆ b.range)
    (i : b.k v.i = H.star.root) (z : Zone) (hd : b.Seated (H.plate C z)) :
    ∃ d, BasinView v H z d := by
  let a := H.frameCap z.v z.k z.l
  let q := Finsupp.single z.v (-z.k)
  let node p := b.slab (H.plate C z) + Twist.unary v.i (Pole.uniform p - Pole.uniform a)
  have key p : b.title (v.node z.mark (node p)) =
      ((H.wireData C).cellE p).cut ((H.wireData C).mark z.v z.k z.l) := by
    have h₀ : b.title ⟨[],b.slab (H.plate C z)⟩ = (H.wireData C).cellE a :=
      hd.caption.title.trans (h.valid.frameCap h.lit.leaves h.scalar ..).symm
    have hh := congrArg TCell.w h₀
    refine TCell.ext hh ?_ ?_
    · have ps : (H.wireData C).cell.ps = 0 := congrArg TCell.ps h₀.symm
      change b.engrave.cut (unaryCut v.i z.mark) ::ₘ 0 = _ ::ₘ (H.wireData C).cell.ps
      rw [pin_eng,i,ps]; rfl
    · have deg : b.engrave (b.slab (H.plate C z)) =
          H.twist + LegTwist.unary H.star.root (Pole.uniform a) := congrArg TCell.d h₀
      change b.engrave (node p) = H.twist + LegTwist.unary H.star.root (Pole.uniform p)
      dsimp only [node]
      rw [ TMap.add, pin_lin, i, deg, map_sub]
      abel
  refine ⟨node q, ⟨h.valid.dressB ..,room, ?_⟩,node (a ⊔ q), ?_,?_,
    h.valid.bridge ..,room,key _⟩
  · rw [key]
    refine TCell.ext rfl rfl ?_
    change H.twist + LegTwist.unary H.star.root (Pole.uniform (Finsupp.single _ _)) = _
    rw [Pole.uniform_single]; rfl
  · exact add_le_add le_rfl (Twist.unary_mono _ (sub_le_sub
      (Pole.uniform_le.mpr (le_sup_right (a:=a) (b:=q))) le_rfl))
  · refine ⟨⟨_,sub_nonneg.mpr (Pole.uniform_le.mpr (le_sup_left (a:=a) (b:=q)))⟩,?_, rfl⟩
    classical
    have e : (a ⊔ q) z.v = a z.v := by simp [a,q]
    rintro (x|t)
    · by_cases j : x.base = z.v
      · right; simp [j,e]
      left; simp [Zone.mark,stud,Pole.atBase_inl,j]
    · right; simp

lemma BasinView.pull {v : Pair b.I} {z : Zone} (c : BasinView v H z d)
    {M : ModuleCat.{0} ℤ} [Finite M] (h : H.Board C) (hd : b.Seated (H.plate C z))
    {s : Plan} {q : End (H.bandObj C z)}
    (r : Runs (X:=Post (b.studio M) v.i z.mark) v s
      (c.toCaption.printIso M).inv ((C.R.eval.obj M).map q ≫ (c.toCaption.printIso M).inv)) :
    Runs v s
      (((b.printing.screen M).read hd) ≫ atCut (b.studio M) (unaryCut v.i z.mark) _)
      ((C.R.eval.obj M).map (h.turn q) ≫
        ((b.printing.screen M).read hd) ≫ atCut (b.studio M) (unaryCut v.i z.mark) _) := by
  obtain ⟨_,j,⟨G,a,e⟩,w⟩ := c.rise
  exact cross_film M v z.mark hd ((le_add_of_nonneg_right
      (unaryCut _ G).property).trans_eq e.symm) j a e c.toCaption w (h.eq z)
      (h.plain_res z (h.valid.bridge ..) (.refl _)) r

end BSD.P3.Raw.Cabin

end OAI.NumberTheory.BirchSwinnertonDyer
