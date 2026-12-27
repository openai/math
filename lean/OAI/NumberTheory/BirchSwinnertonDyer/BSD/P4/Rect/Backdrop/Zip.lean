module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Igniter

/-!
# Descent for reading

The comparison of two routes to a packet is enough after cutoff and
pole increase paying all fees. We keep the normalized square on the
warm slots before applying to switch readings.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open _root_.CategoryTheory CategoryTheory Limits
open P3.Stars

open Filter Wide

namespace Backdrop
variable {C : Context}


abbrev surge {X Y : Wide (Place ℚ) (Log.Raw C.R.A)}
    (f : X ⟶ Y) {a b} (ha : X.High a) (hb : Y.High b) (al : f.Allows a b) :=
  (payQ C).map (f.onE ha hb al)


variable {D E G : Backdrop C} {A B : Primary}
variable {s t : Scene} {c d c' d' : ℝ} {a b a' b' : Caps}
variable {I J : Slab} {p : Packet} {n : ℕ}

section
variable (D A)
variable (hs : Here C s.face) (I)

abbrev tip (cc : c ≤ c') (aa : a ≤ a') (ha : (D.wide A s c).High a)
    (ha' : (D.wide A s c').High a') : D.qE A s c a ⟶ D.qE A s c' a' :=
  surge (C := C) (Ribbon.res C (D.deed A s c) (D.deed A s c')) ha ha'
    ((Ribbon.primary_le_fits (D.ribbon_valid hs) cc A).le aa)

theorem tip_eq (cc : c ≤ c') (aa : a ≤ a') (ha : (D.wide A s c).High a)
    (ha' : (D.wide A s c').High a') :
    D.tip A hs cc aa ha ha' =
      (payQ C).map ((D.wide A s c).inc ha aa) ≫ D.summit A hs cc (ha.mono aa) ha' :=
  (congrArg (payQ C).map
    ((Ribbon.res C (D.deed A s c) (D.deed A s c')).inc_onE ha aa ha'
      ((Ribbon.primary_le_fits (D.ribbon_valid hs) cc A).refl _)).symm).trans
    ((payQ C).map_comp ..)


theorem tip_spark (cc : c ≤ c') (aa : a ≤ a') (ha : (D.wide A s c).High a)
    (ha' : (D.wide A s c').High a') :
    D.tip A hs cc aa ha ha' ≫ D.spark A hs I c' a' = D.spark A hs I c a := by
  have g := D.glider A hs I
  rw [tip_eq,spark,spark,Category.assoc,← Category.assoc (D.summit ..),
    ← g.cut,Category.assoc (D.baton ..),ratchet_temper,← Category.assoc,
    ← D.baton_hoist A hs I ha aa,Category.assoc,hoist_temper _ _ _ _ aa]

end


private theorem surge_comm {X Y X' Y' : Wide (Place ℚ) (Log.Raw C.R.A)}
    {f : X ⟶ Y} {f' : X' ⟶ Y'} {i : X ⟶ X'} {j : Y ⟶ Y'}
    (e : i ≫ f' = f ≫ j)
    (ha : X.High a) (hb : Y.High b) (ha' : X'.High a') (hb' : Y'.High b')
    (u : f.Allows a b) (u' : f'.Allows a' b') (p : i.Allows a a') (q : j.Allows b b') :
    surge (C := C) i ha ha' p ≫ surge (C := C) f' ha' hb' u' =
      surge (C := C) f ha hb u ≫ surge (C := C) j hb hb' q := by
  unfold surge
  rw [← (payQ C).map_comp,← (payQ C).map_comp,Hom.onE_onE,Hom.onE_onE,Hom.congr_onE e]


private theorem despark
    {hs : Here C s.face} {ht : Here C t.face}
    {f : D.wide A s c ⟶ E.wide B t d} {f' : D.wide A s c' ⟶ E.wide B t d'}
    {ha : (D.wide A s c).High a} {hb : (E.wide B t d).High b}
    {ha' : (D.wide A s c').High a'} {hb' : (E.wide B t d').High b'}
    {al : f.Allows a b} {al' : f'.Allows a' b'}
    {dg : D ≤ G} {eg : E ≤ G}
    {h : Contact n (.step s I) p} {j : Contact n (.step t J) p} {l : Nat.Primes} {u v}
    (cc : c ≤ c') (dd : d ≤ d') (aa : a ≤ a') (bb : b ≤ b')
    (comm : Ribbon.res C (D.deed A s c) (D.deed A s c') ≫ f' =
      f ≫ Ribbon.res C (E.deed B t d) (E.deed B t d'))
    (eq : (fwd C l).map (surge (C := C) f' ha' hb' al' ≫ E.spark B ht J d' b') ≫
        flick B eg j l v =
      (fwd C l).map (D.spark A hs I c' a') ≫ flick A dg h l u) :
    (fwd C l).map (surge (C := C) f ha hb al ≫ E.spark B ht J d b) ≫
        flick B eg j l v =
      (fwd C l).map (D.spark A hs I c a) ≫ flick A dg h l u := by
  have sq : D.tip A hs cc aa ha ha' ≫ surge (C := C) f' ha' hb' al' =
      surge (C := C) f ha hb al ≫ E.tip B ht dd bb hb hb' :=
    surge_comm comm _ _ _ _ _ _ _ _
  rw [← E.tip_spark B J ht dd bb hb hb',← D.tip_spark A I hs cc aa ha ha',
    ← Category.assoc,← sq,Category.assoc,(fwd C l).map_comp,
    (fwd C l).map_comp (D.tip ..),Category.assoc,eq,Category.assoc]



/-- Comparing readings via row tests at any common endpoint.
Use the final packet thickness in the row test, not necessarily
equal to coefficient height. -/
theorem heat_switch (de : D ≤ E)
    (st : s.uniform ≤ t.uniform) (can : s.uniform.CanSwitch t.uniform c d)
    (ha : (D.wide A s c).High a) (hb : (E.wide A t d).High b)
    (al : (Ribbon.res C (D.deed A s c) (E.deed A t d)).Allows a b)
    (eg : E ≤ G) (h : Contact n (.step s I) p) (j : Contact n (.step t J) p)
    (hp : Here C p.face) (hs : Here C s.face) (ht : Here C t.face)
    (l u) (reach : ¬ n ≤ A.height → u = 0) :
    (fwd C l).map (surge (C := C) (Ribbon.res C (D.deed A s c) (E.deed A t d)) ha hb al ≫
        E.spark A ht J d b) ≫ flick A eg j l u =
      (fwd C l).map (D.spark A hs I c a) ≫ flick A (de.trans eg) h l u := by
  let c' := max c I.hi
  obtain ⟨d',dd,jd,can'⟩ := ((eventually_ge_atTop d).and ((eventually_ge_atTop J.hi).and
    (t.arithmetic_uniform.switch_eventually st c'))).exists
  let V := D.deed A s c'
  let W := E.deed A t d'
  obtain ⟨a',ha',ba⟩ := (V.wide C).exists_high_ge (a ⊔ 0)
  obtain ⟨b',hb',bb⟩ := (W.wide C).exists_high_ge (b ⊔ 0 ⊔ (V.switchFee W).pay a')
  obtain ⟨aa,an⟩ := sup_le_iff.mp ba
  obtain ⟨b0,fee⟩ := sup_le_iff.mp bb
  obtain ⟨bb,bn⟩ := sup_le_iff.mp b0
  have x := D.ribbon_valid hs
  have y := E.ribbon_valid ht
  have al' : (Ribbon.res C V W).Allows a' b' :=
    (Ribbon.primary_fits x y st de can' A).allows fee
  have cc : c ≤ c' := le_max_left ..
  exact despark cc dd aa bb
    ((Ribbon.primary_le_link x cc A).comm
      (Ribbon.primary_link x y st de can' A)
      (Ribbon.primary_link x y st de can A)
      (Ribbon.primary_le_link y dd A))
    (combustion A de st can' (le_max_right ..) jd an bn ha' hb' (.switch fee) al'
      eg h j hp hs ht l u reach)


theorem heat_amp (f : A ⟶ B)
    (ha : (D.wide A s c).High a) (hb : (D.wide B s c).High b)
    (al : (Ribbon.arrow C (D.deed A s c) (D.deed B s c) f.hom.matrix).Allows a b)
    (dg : D ≤ G) (h : Contact n (.step s I) p)
    (hp : Here C p.face) (hs : Here C s.face)
    (l : Nat.Primes) (u : Module.Dual ℚ_[l] (B.dR l)) (reach : ¬ n ≤ B.height → u = 0)
    (reach' : ¬ n ≤ A.height → u.comp (Primary.dRMap l f) = 0) :
    (fwd C l).map (surge (C := C)
        (Ribbon.arrow C (D.deed A s c) (D.deed B s c) f.hom.matrix) ha hb al ≫
        D.spark B hs I c b) ≫ flick B dg h l u =
      (fwd C l).map (D.spark A hs I c a) ≫ flick A dg h l (u.comp (Primary.dRMap l f)) := by
  let c' := max c I.hi
  obtain ⟨y,hy,r⟩ := (D.wide A s c').exists_high_ge (a ⊔ b ⊔ 0)
  obtain ⟨z,hz,e⟩ := (D.wide B s c').exists_high_ge y
  obtain ⟨ba,nn⟩ := sup_le_iff.mp (r.trans e)
  obtain ⟨aa,bb⟩ := sup_le_iff.mp ba
  have x := D.ribbon_valid hs
  have cc : c ≤ c' := le_max_left ..
  exact despark cc cc aa bb
    ((Ribbon.primary_le_link x cc A).naturality (Ribbon.primary_le_link x cc B)
      (Ribbon.primary_has x f.hom c) (Ribbon.primary_has x f.hom c') .rfl)
    (fuse f (le_max_right ..) nn (hy.mono e) hz
      ((Ribbon.primary_arrow_fits x f.hom c').refl z) dg h hp hs l u reach reach')



variable (A)

@[reassoc] theorem flick_plumb (dg : D ≤ G) {q}
    (h : Contact n q p) (hp : Here C p.face)
    (l u) :
    flick A (le_refl D) (n := n) (.refl q) l u ≫ (fwd C l).map (plumb dg h.spanway) =
      flick A dg h l u := by
  unfold flick
  split
  · rw [Category.assoc,← (fwd C l).map_comp,plumb_plumb _ _ _ _ hp]
  · exact zero_comp ..

@[reassoc] theorem haul_flick {P : Pool C}
    (dg : D ≤ G) {q}
    (h : Contact A.height q p) (hp : Here C p.face)
    (free : Free P (D.foot q.face ∪ G.foot p.face)) (le : n ≤ A.height)
    (l u) :
    (fwd C l).map (haul P dg A h) ≫ flick A (le_refl G) (n := n) (.refl p) l u =
      flick A dg (h.weaken le) l u := by
  rw [flick,flick,dite_eq_left le,dite_eq_left le,haul_row_assoc dg A h hp free,
    ← (fwd C l).map_comp,plumb_plumb _ _ _ _ hp]

end Backdrop
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
