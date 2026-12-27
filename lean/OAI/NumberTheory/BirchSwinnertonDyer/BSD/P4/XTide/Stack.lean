module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Expand
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XTide.Tables
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Shelf

/-!
# Rich books from prefix fillings
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XTide

universe v u₀
open CategoryTheory BSD.Bound Wide

variable {V : Type} [Nontrivial V] {v : V}
variable {C : Type u₀} [Category.{v} C] [Preadditive C]

open Depth DSeq BSD.P3.Vol

variable [CostCat C]

structure Stack (s : Scope) (X : XTide v C) {Y : Band C} (b : Y.Coords) where
  band (t : s.Time) (k l : ℤ) :
    ((X.X (s.val t)).band v).B k l ⟶ Y.B k l
  iso (t k l) : IsIso (band t k l)
  col (p : Page s X) : core p.obj ⟶ Y.LA
  compat {p p'} (e : p.Precedes p') : coreMap (Page.move e) ≫ col p' = col p
  lower (p) {k : ℤ} (hk : (k:ℝ) ≤ -p.a v) : (col p).Allows 0 k
  proj (p) {k : ℤ} (hk : (k:ℝ) ≤ -p.a v) (l : ℤ) :
    col p ≫ b.proj k l =
      coreMap ((X.X _).read v l p.high hk ≫ band p.t k l)

attribute [instance] Stack.iso
attribute [reassoc] Stack.compat Stack.proj

namespace Stack

section
variable {s : Scope} {X : XTide v C} {Y : Band C} {b : Y.Coords}
  (S : Stack s X b)

abbrev shelf (h : V → ℝ) : Shelf Y.LA :=
  ⟨_,Page.obj,S.col,Page.ht h⟩


lemma exact (p : Page s X) {Z} (g : Z ⟶ p.obj) (n : ℤ)
    (h : Read.Through n (fun j => g ≫ S.col p j ()) 0) :
    g ≫ (X.X _).read v n p.high le_rfl = 0 := by
  let k := ⌊-p.a v⌋
  have e : (k:ℝ) ≤ -p.a v := Int.floor_le _
  have l : (coreMap g ≫ S.col p).Allows 0 k := by
    intro j _ f _
    apply S.lower p e (x := ()) _ le_rfl
    intro z
    rw [coreMap_comp_apply,z,Limits.comp_zero] at f
    exact f rfl
  have z : (coreMap g ≫ S.col p) ≫ b.proj k n = 0 := by
    rw [b.proj_zero l]
    intro j _ f _
    by_contra! a
    rw [coreMap_comp_apply] at f
    exact f (h j a)
  rw [Category.assoc,S.proj p e,coreMap_comp] at z
  have := ((X.X p.cutoff).band v).mono_tr e n
  rw [← cancel_mono (((X.X p.cutoff).band v).tr e (le_refl (n:ℝ))),
    Limits.zero_comp, Category.assoc, Data.read_tr,
    ← cancel_mono (S.band p.t k n), Limits.zero_comp, Category.assoc]
  exact ent_congr z () ()


abbrev tailTable (d : ℤ) (hd : ∀ x, s.starts x → d ≤ x) :
    Table s X (Y.LA.tail d) where
  col p j := (S.col p ≫ Y.LA.proj (Y.LA.ge d)) j ()
  compat e j := by
    rw [← coreMap_comp_apply (u := ()), S.compat_assoc]
  exact p g n h := S.exact p g n fun j hj => by
    change g ≫ S.col p j () = 0
    by_cases e : Y.LA.ge d j
    · have := h ⟨j,e⟩ hj
      simpa only [Read.pre, comp_proj_apply] using! this
    · rw [(S.lower p (hd _ p.starts)).eq_zero le_rfl (not_le.mp e), Limits.comp_zero]

end

variable {w : V}

def Supported {s : Scope} {X : XTide v C} (w : V) (p : Page s X) : Prop :=
  ∀ x, x ≠ v → x ≠ w → p.a x = 0

variable {I : Type} {h : V → ℝ} {u : I → ℝ}
  {s : I → Scope} {X : I → XTide v C} {Y : I → Band C} {b : ∀ i, (Y i).Coords}
  {S : ∀ i, Stack (s i) (X i) (b i)}


structure Good (h : V → ℝ) (u : I → ℝ)
    (S : ∀ i, Stack (s i) (X i) (b i)) : Prop where
  tame : Tame (tameSys C) h u X
  coords : Band.Coords.Tame (tameSys C) u b
  control : Shelf.Control u fun i => (S i).shelf h
  choose {J : Type} {z : J → ℝ} (r : J → I) (mr : Poly z fun j => u (r j))
      {k l : J → ℤ} (mk : Moderate z fun j => k j) (ml : Moderate z fun j => l j) :
    ∃ t : ∀ j, (s (r j)).Time,
    (Poly z fun j => (s (r j)).val (t j)) ∧
    (tameSys C).GoodMap z fun j => inv ((S (r j)).band (t j) (k j) (l j))

namespace Good

variable (m : Good h u S)

lemma pacts (m : Good h u S) (i : I) (p : Page (s i) (X i)) :
    PActs ((S i).col p) := m.control.pacts i p


include m

/-- Joint prefix lift for ball filling, with support on two places. -/
lemma joint (hw : w ≠ v) {J : Type} {z : J → ℝ} (r : J → I)
    (mr : Poly z fun j => u (r j)) {k l : J → ℤ}
    (mk : Moderate z fun j => k j) (ml : Moderate z fun j => l j)
    (start : ∀ j, (s (r j)).starts (k j)) :
    ∃ (p : ∀ j, Page (s (r j)) (X (r j)))
      (g : ∀ j, (Y (r j)).LA ⟶ core (p j).obj),
    (Poly z fun j => (p j).ht h) ∧ (∀ j, Supported w (p j)) ∧
    DSeq.Tame (tameSys C) z g ∧
    ∀ j x (_hx : (Y (r j)).LA.mid (k j) (l j) x) y
      (_hy : (Y (r j)).LA.d y < l j),
      (g j ≫ (S (r j)).col (p j)) y x = Mat.id _ y x := by
  obtain ⟨t,mt,cheap⟩ := m.choose r mr mk ml
  have f : Frame.Tame _ _ _ (fun i => (X (r i)).frame ((s (r i)).val (t i))) := ((m.tame.reindex r).mono mr).frame mt
  let d j := ((X (r j)).X ((s (r j)).val (t j))).ceil
  let a j := Jetty.wide hw (k j) (l j) (d j)
  have price : Jetty.Price h z a := Jetty.price hw mk ml f.obj.here.ceil

  have high j : ((X (r j)).X ((s (r j)).val (t j))).High (a j).base :=
    Jetty.wide_deg ..
  let p j : Page (s (r j)) (X (r j)) :=
    ⟨t j,(a j).pole,(a j).high (high j), (a j).start ▸ start j⟩
  refine ⟨p,_,Page.ht_poly.mpr ⟨mt,price.pole⟩,fun _ => Jetty.support hw _ _ _,
    price.launch f (m.coords.test r mr) cheap high, fun j => ?_⟩
  exact (a j).launch_ball _ (high j) _ _ _
    ((S _).lower (p j) (a j).start.le)
    ((S _).proj (p j) (a j).start.le _)

lemma fills (hw : w ≠ v) (all : ∀ i x, (s i).starts x) :
    Shelf.Fills u (fun i => (S i).shelf h)
      (fun _ _ => True) (fun _ => Supported w) := by
  intro J z r mr n mn
  have mi : Moderate z (fun j => (n j : ℤ)) := by simpa
  obtain ⟨p,g,mp,supp,mg,hg⟩ := m.joint hw r mr mi.int_neg (mi.int_add (.const _ (1:ℤ)))
    (fun j => all _ _)
  refine ⟨p,g,mp,supp,mg,fun j x _ => hg j _ ?_⟩
  have : ((Y (r j)).LA.d x).natAbs ≤ n j := x.property
  constructor <;> omega


lemma fillsGE (hw : w ≠ v) {d : I → ℤ} (md : Moderate u fun i => d i)
    (start : ∀ i, (s i).starts (d i)) :
    Shelf.Fills u (fun i => (S i).shelf h)
      (fun i => (Y i).LA.ge (d i)) (fun _ => Supported w) := by
  intro J z r mr n mn
  have mi : Moderate z (fun j => (n j : ℤ)) := by simpa
  obtain ⟨p,g,mp,supp,mg,hg⟩ := m.joint hw r mr ((md.comp r).mono mr)
    (mi.int_add (.const _ (1:ℤ))) (fun j => start _)
  refine ⟨p,g,mp,supp,mg,fun j x hx => hg j _ ⟨hx,?_⟩⟩
  have : ((Y (r j)).LA.d x).natAbs ≤ n j := x.property
  omega


lemma rich (all : ∀ i x, (s i).starts x) :
    Read.Rich (weightSys C) u (fun i => ((S i).shelf h).book) :=
  m.control.rich (m.fills (other_ne v) all)

lemma rich_supp (all : ∀ i x, (s i).starts x) (hw : w ≠ v) :
    Read.Rich (weightSys C) u
      (fun i => (((S i).shelf h).select (Supported w)).book) :=
  m.control.select.rich (m.fills hw all).select

lemma rich_tail {d : I → ℤ} (md : Moderate u fun i => d i)
    (start : ∀ i, (s i).starts (d i)) :
    Read.Rich (weightSys C) u (fun i => (((S i).shelf h).tail (d i)).book) :=
  m.control.tail.rich (m.fillsGE (other_ne v) md start).tail

end Good
end Stack


/-- Coordinates on the analytic streams. In applications images of
the chosen arithmetic coordinates. -/
structure Playback (X : XTide v C) where
  atQ (q) : (X.X q).Coords
  betti : X.port.B.Coords

abbrev L (X : XTide v C) (q : ℝ) (w : V) := ((X.X q).band w).LA
abbrev B (X : XTide v C) := X.port.B.LA

namespace Playback

section
variable {X : XTide v C} (D : Playback X)

abbrev β (q : ℝ) : X.L q v ⟶ X.B :=
  (X.port.beta q).laurent ((D.atQ q).band v) D.betti

abbrev α {q r : ℝ} (h : q ≤ r) (w : V) : X.L q w ⟶ X.L r w :=
  ((X.inc h).localMap w).laurent ((D.atQ q).band w) ((D.atQ r).band w)

lemma β_drop (q) : (D.β q).Drop 0 := (X.port.fits q).laurent_drop ..
lemma α_drop {q r} (h : q ≤ r) (w : V) : (D.α h w).Drop 0 := (X.fits h w).laurent_drop ..

@[reassoc]
lemma α_β {q r} (h : q ≤ r) : D.α h v ≫ D.β r = D.β q := by simp [α,β]

variable {q r : ℝ} {a : Pole V}

abbrev expand (ha : (X.X q).High a) : core ((X.X q).E a) ⟶ X.L q v :=
  (D.atQ q).expand v ha

abbrev openCol (ha : (X.X q).High a) : core ((X.X q).E a) ⟶ X.B :=
  D.expand ha ≫ D.β q


@[reassoc] lemma expand_α (h : q ≤ r) (ha : (X.X q).High a) (hb : (X.X r).High a) :
    D.expand ha ≫ D.α h v = coreMap (X.alpha h ha hb) ≫ D.expand hb :=
  (D.atQ q).expand_laurent ..

@[reassoc] lemma α_openCol (h : q ≤ r) (ha : (X.X q).High a) (hb : (X.X r).High a) :
    coreMap (X.alpha h ha hb) ≫ D.openCol hb = D.openCol ha := by
  rw [openCol, ← D.expand_α_assoc,α_β]

lemma openCol_lower (ha : (X.X q).High a) {k : ℤ} (hk : (k:ℝ) ≤ -a v) :
    (D.openCol ha).Allows 0 k :=
  ((D.atQ q).expand_allows v ha hk).comp (((X.port.fits q).refl k).laurent ..)

lemma openCol_proj (ha : (X.X q).High a) {k : ℤ} (hk : (k:ℝ) ≤ -a v) (l : ℤ) :
    D.openCol ha ≫ D.betti.proj k l =
      coreMap ((X.X _).read v l ha hk ≫ X.port.betaBand q k l) := by
  rw [openCol,β,expand,Category.assoc,
    Band.Hom.col_laurent_proj _ _ _ ((X.port.fits q).refl k) ((X.port.fits q).refl l)
      ((D.atQ q).expand_allows v ha hk),
    Coords.expand_proj_assoc _ _ _ hk, coreMap_comp]

  rfl

abbrev single (q : ℝ) (range : Scope) : Scope :=
  {Scope.one q with starts := range.starts, mono := range.mono}

abbrev cofinal (r : ℝ) (range : Scope) : Scope :=
  {Scope.tail r 0 with starts := range.starts, mono := range.mono}

abbrev lStack (q : ℝ) (range : Scope) :
    Stack (single q range) X ((D.atQ q).band v) where
  band _ _ _ := 𝟙 _
  iso _ _ _ := by dsimp; infer_instance
  col p := D.expand p.high
  compat e := by
    rw [Page.move, Tide.alpha_refl, Category.comp_id]
    exact (D.atQ _).inc_expand ..
  lower p _ hk := (D.atQ q).expand_allows v p.high hk
  proj p _ hk l := by
    rw [Category.comp_id]
    exact (D.atQ q).expand_proj v p.high hk l

abbrev bStack (s : Scope) :
    Stack s X D.betti where
  band t k l := X.port.betaBand (s.val t) k l
  iso _ _ _ := by infer_instance
  col p := D.openCol p.high
  compat e := by
    rw [Page.move,← coreMap_comp,Category.assoc,α_openCol]
    exact (D.atQ _).inc_expand_assoc ..
  lower p := D.openCol_lower p.high
  proj p := D.openCol_proj p.high

end


variable {I : Type} {h : V → ℝ} {u q r : I → ℝ}
  {X : I → XTide v C}
  {D : ∀ i, Playback (X i)}

structure Good (h : V → ℝ) (u : I → ℝ) (D : ∀ i, Playback (X i)) : Prop where
  tame : Tame (tameSys C) h u X
  betti : Band.Coords.Tame (tameSys C) u (fun i => (D i).betti)
  coords {J : Type} {z : J → ℝ} (r : J → I) (mr : Poly z fun j => u (r j))
    {q} (mq : Poly z q) :
    Coords.Tame (tameSys C) h z fun j => (D (r j)).atQ (q j)

abbrev Nice (h : V → ℝ) {X : XTide v C} (D : Playback X) :=
  Good h (fun _ : Unit => 0) (fun _ => D)

namespace Good
variable (m : Good h u D)
include m

lemma test {J : Type} {z : J → ℝ} (r : J → I) (mr : Poly z fun j => u (r j)) :
    Good h z (fun j => D (r j)) :=
  ⟨(m.tame.reindex r).mono mr,m.betti.test r mr,
    fun _ mf => m.coords _ (mf.trans (mr.comp _))⟩

lemma point (i : I) : Nice h (D i) :=
  m.test (fun _ => i) (.const ..)

lemma coord (mq : Poly u q) :
    Coords.Tame (tameSys C) h u fun i => (D i).atQ (q i) :=
  m.coords id (.refl _) mq


lemma β (mq : Poly u q) : DSeq.Tame (tameSys C) u fun i => (D i).β (q i) :=
  (m.tame.beta mq).laurent ((m.coord mq).band (.const ..)) m.betti (.one ..)
    (fun i => (X i).port.fits _)

lemma α (mq : Poly u q) (mr : Poly u r) (hqr : q ≤ r) {w : I → V}
    (mw : Moderate u fun i => h (w i)) :
    DSeq.Tame (tameSys C) u fun i => (D i).α (hqr i) (w i) :=
  ((m.tame.inc mq mr hqr).localMap mw).laurent ((m.coord mq).band mw) ((m.coord mr).band mw)
    (.one ..) (fun i => (X i).fits _ _)

lemma expand (mq : Poly u q) {a} (ma : SmallPole h u a) (ha : High X q a) :
    DSeq.Tame (tameSys C) u fun i => (D i).expand (ha i) :=
  (m.coord mq).expand (.const ..) ma ha

lemma openCol (mq : Poly u q) {a} (ma : SmallPole h u a) (ha : High X q a) :
    DSeq.Tame (tameSys C) u fun i => (D i).openCol (ha i) :=
  (m.expand mq ma ha).comp (m.β mq)


lemma lStack (mq : Poly u q) (s : I → Scope) :
    Stack.Good h u fun i => (D i).lStack (q i) (s i) where
  tame := m.tame
  coords := (m.coord mq).band (.const ..)
  control :=
    ⟨((m.coord mq).band (.const ..)).LA,
     fun r mr p mp => (m.test r mr).expand (mr.trans (mq.comp _))
       (Page.ht_poly.mp mp).2 fun j => (p j).high⟩
  choose r mr k l mk ml := by
    refine ⟨fun _ => (),mr.trans (mq.comp _),?_⟩
    dsimp [Playback.lStack, single, Scope.one]
    simp only [IsIso.inv_id]
    exact .id

omit m in
private lemma short {x : I → ℝ} (mx : Moderate u x) (mr : Poly u r) :
    ∃ t, Poly u t ∧ r ≤ t ∧
      Poly u fun i => max (x i) 0 / Real.exp (t i) :=
  ⟨_,mr.max mx.ell,fun _ => le_max_left ..,
   (Poly.const u 1).of_le' fun i => by
    rw [abs_of_nonneg (div_nonneg (le_max_right ..) (Real.exp_pos _).le),
        div_le_one (Real.exp_pos _)]
    refine max_le (le_trans ?_ (Real.exp_le_exp.mpr (le_max_right ..))) (Real.exp_pos _).le
    rw [exp_ell]
    linarith [le_abs_self (x i)]⟩


lemma bStack (mr : Poly u r) (s : I → Scope) :
    Stack.Good h u fun i => (D i).bStack (cofinal (r i) (s i)) where
  tame := m.tame
  coords := m.betti
  control :=
    ⟨m.betti.LA,
     fun e me p mp => (m.test e me).openCol (Page.ht_poly.mp mp).1
       (Page.ht_poly.mp mp).2 fun j => (p j).high⟩
  choose e me k l mk ml := by
    obtain ⟨t,mt,rt,len⟩ := short (ml.sub mk) (me.trans (mr.comp e))
    exact ⟨fun i => ⟨t i,rt i⟩,mt,(m.tame e me).inv mt mk ml len⟩

end Good

namespace Nice

variable {X : XTide v C} {D : Playback X} (m : Nice h D)
include m

lemma βP (q) : PActs (D.β q) :=
  (m.β (.const _ q)).pacts () (D.β_drop q)

lemma αP {q r} (hqr : q ≤ r) (w : V) : PActs (D.α hqr w) :=
  (m.α (.const _ q) (.const _ r) (fun _ => hqr)
    (.const _ (h w))).pacts () (D.α_drop hqr w)


lemma expandP {q a} (ha : (X.X q).High a) : PActs (D.expand ha) :=
  (m.expand (.const _ q) (.const ..) (fun _ => ha)).pacts () ((D.atQ _).expand_drop ..)

lemma openP {q a} (ha : (X.X q).High a) : PActs (D.openCol ha) :=
  (m.expandP ha).comp (m.βP q)

end Nice
end Playback
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XTide
