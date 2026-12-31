module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodClosure
public import OAI.NumberTheory.Langlands.AF.Probe
import OAI.NumberTheory.Langlands.SbFactor

/-!
# Presenting good families by UI bundles
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Filter
open scoped Ac

variable {I : Type} {U : UFrame I} {R : I → Arith}
  {h : GoodClosed U R} {k : UIClosed U R}
  {X Y Z : GoodSeq h}
  {A B C : UISeq k}

namespace UISeq

def coord (f : Mor A B) (i : I) : Mor (bd A i).obj (bd B i).obj :=
  (k.sub.incl.map f).coord i

/-- Right exactness for a functor from UI families. -/
structure RightExact {D : Ac} [Abel D] (F : AF (UISeq k) D) : Prop where
  congr {A B : UISeq k} (f g : Mor A B) : (∀ᶠ i in U.f, coord f i = coord g i) → F.map f = F.map g
  ses {A B C : UISeq k} {f : Mor A B} {g : Mor B C} :
    (∀ᶠ i in U.f, ShortExactA (coord f i) (coord g i)) →
    ExactA (F.map f) (F.map g) ∧ (F.map g).Epic

structure Exact {D : Ac} [Abel D] (F : AF (UISeq k) D) : Prop extends RightExact F where
  mono {A B : UISeq k} {f : Mor A B} :
    (∀ᶠ i in U.f, (coord f i).Monic) → (F.map f).Monic

end UISeq

namespace GoodSeq

theorem ext {f g : Mor X Y} (he : ∀ i, coord f i = coord g i) : f = g :=
  have : h.sub.incl.map f = h.sub.incl.map g := Mor.pi_ext he
  this

variable {D : Ac} [Abel D] {F : AF (UISeq k) D}

abbrev inclusion (h : GoodClosed U R) (k : UIClosed U R) :=
  (h.ofBundle k).toAF



set_option backward.isDefEq.respectTransparency.types false in
theorem probe_congr (hF : UISeq.RightExact F) {T} (c : (inclusion h k).Probe F X T)
    {p q : Mor (inclusion h k A) X} (he : ∀ᶠ i in U.f, coord p i = coord q i) : c.leg p = c.leg q := by
  classical
  let s := UISeq.mor A A fun i => if coord p i = coord q i then aid _ else 0
  have cs (i) : UISeq.coord s i = if coord p i = coord q i then aid _ else 0 := rfl
  have hs : F.map s = aid _ := by
    rw [← F.map_aid]
    apply hF.congr
    filter_upwards [he] with i hi
    rw [cs, ite_eq_left hi]
    rfl
  have hz : (inclusion h k).map s ≫ₐ p = (inclusion h k).map s ≫ₐ q := by
    refine ext fun i => ?_
    change UISeq.coord s i ≫ₐ coord p i = UISeq.coord s i ≫ₐ coord q i
    rw [cs]
    split
    · rename_i e; rw [e]
    · simp
  simpa only [c.natural, hs, Mor.aid_seq] using congrArg c.leg hz

def Presentation (f : Mor A B) (g : Mor (inclusion h k B) X) : Prop :=
  ∀ᶠ i in U.f, ShortExactA (UISeq.coord f i) (coord g i)

set_option backward.isDefEq.respectTransparency.types false in
theorem exists_presentation (k : UIClosed U R) (X : GoodSeq h) :
    ∃ A B : UISeq k, ∃ (f : Mor A B) (g : Mor ((h.ofBundle k) B) X), Presentation f g := by
  obtain ⟨_,_,ha,hb,hp⟩ := X.2
  simp only [U.eventually_exists] at hp
  obtain ⟨f,g,hp⟩ := hp
  exact ⟨UISeq.of k ha, UISeq.of k hb, UISeq.mor _ _ f, mor _ _ g, hp⟩

namespace Presentation

variable [∀ i, Coherent (R i)] {f : Mor A B} {g : Mor (inclusion h k B) X}
  (hF : UISeq.RightExact F) (hg : Presentation f g)

include hg in
theorem pull (p : Mor (inclusion h k C) X) :
    ∃ L : UISeq k, ∃ (t : Mor A L) (q : Mor L C) (m : Mor L B),
      ∀ᶠ i in U.f, ShortPull (UISeq.coord f i) (coord g i) (coord p i)
        (UISeq.coord t i) (UISeq.coord q i) (UISeq.coord m i) := by
  obtain ⟨_,t,q,m,hw,hp⟩ := UIPull.of_ui (coord p) hg (UISeq.ui A) (UISeq.ui C)
  exact ⟨UISeq.of k hw, UISeq.mor _ _ t, UISeq.mor _ _ q, UISeq.mor _ _ m, hp⟩

include hF hg

theorem detects : AF.ProbeDetects F f g where
  kills c := by
    rw [← c.natural, ← c.zero]
    exact probe_congr hF c (hg.mono fun _ hi => hi.exact.seq_eq_zero)
  detects {T} c d hh {_} p := by
    obtain ⟨_,t,q,m,hp⟩ := hg.pull p
    apply (hF.ses (hp.mono fun _ hi => hi.top)).2.cancel.mp
    have he : ∀ᶠ i in U.f, coord ((inclusion h k).map q ≫ₐ p) i = coord ((inclusion h k).map m ≫ₐ g) i :=
      hp.mono fun _ hi => hi.right
    rw [← c.natural, ← d.natural, probe_congr hF c he, probe_congr hF d he,
      c.natural, d.natural, hh]


private theorem along {T} (z : Mor (F B) T) (hz : F.map f ≫ₐ z = 0) (p : Mor (inclusion h k C) X) :
    ∃ y : Mor (F C) T, ∀ {W : UISeq k} (u : Mor W C) (v : Mor W B),
      (∀ᶠ i in U.f, UISeq.coord u i ≫ₐ coord p i = UISeq.coord v i ≫ₐ coord g i) →
      F.map u ≫ₐ y = F.map v ≫ₐ z := by
  obtain ⟨L,t,q,m,hp⟩ := hg.pull p
  obtain ⟨he,hq⟩ := hF.ses (f := t) (g := q) (hp.mono fun _ hi => hi.top)
  have ht : F.map t ≫ₐ F.map m ≫ₐ z = 0 := by
    rw [← Mor.seq_assoc, ← F.map_seq, hF.congr (t ≫ₐ m) f (hp.mono fun _ hi => hi.left)]
    exact hz
  refine ⟨he.desc hq _ ht, ?_⟩
  intro W u v huv
  obtain ⟨a,ha⟩ := U.eventually_exists.mp ((hp.and huv).mono fun _ h' => h'.1.lift _ _ h'.2)
  let l := UISeq.mor W L a
  rw [← hF.congr (l ≫ₐ q) u (ha.mono fun _ => And.left),
    ← hF.congr (l ≫ₐ m) v (ha.mono fun _ => And.right), F.map_seq, F.map_seq,
    Mor.seq_assoc, Mor.seq_assoc, ExactA.seq_desc]

theorem probe : AF.ProbePresentation F f g where
  toProbeDetects := hg.detects hF
  extend z hz := by
    choose y hy using fun {C : UISeq k} => (along (C := C) hF hg z hz)
    have yg := hy g (aid B) (aid B) (.of_forall fun _ => rfl)
    rw [AF.map_aid, Mor.aid_seq, Mor.aid_seq] at yg
    refine ⟨⟨y, ?_⟩, yg⟩
    intro L M s p
    obtain ⟨_,t,q,m,hp⟩ := hg.pull ((inclusion h k).map s ≫ₐ p)
    apply (hF.ses (hp.mono fun _ hi => hi.top)).2.cancel.mp
    rw [hy _ q m (hp.mono fun _ hi => hi.right), ← Mor.seq_assoc, ← F.map_seq]
    refine (hy p _ m ?_).symm
    filter_upwards [hp] with i hi
    change (UISeq.coord q i ≫ₐ UISeq.coord s i) ≫ₐ _ = _
    erw [Mor.seq_assoc]
    exact hi.right

end Presentation

theorem exists_lan [∀ i, Coherent (R i)] (hF : UISeq.RightExact F) :
    Nonempty ((inclusion h k).ProbeLan F) :=
  AF.probeLan _ _ fun X =>
    let ⟨_,_,_,_,hp⟩ := exists_presentation k X
    (hp.probe hF).exists_universal

theorem inclusion_full : (inclusion h k).Full := fun _ _ a => ⟨a,rfl⟩

theorem inclusion_faithful : (inclusion h k).Faithful := fun _ _ => fun _ _ e => e

/-- Exactness property of a good model. -/
structure Exact (G : AF (GoodSeq h) D) : Prop where
  congr {X Y : GoodSeq h} {v v' : Mor X Y} :
    (∀ᶠ i in U.f, coord v i = coord v' i) → G.map v = G.map v'
  mono {X Y : GoodSeq h} {v : Mor X Y} :
    (∀ᶠ i in U.f, (coord v i).Monic) → (G.map v).Monic
  ses {X Y Z : GoodSeq h} {v : Mor X Y} {w : Mor Y Z} :
    (∀ᶠ i in U.f, ShortExactA (coord v i) (coord w i)) → ShortExactA (G.map v) (G.map w)

section

variable [∀ i, Coherent (R i)] (L : (inclusion h k).ProbeLan F) (hF : UISeq.Exact F)

include hF

theorem lan_short {f : Mor A B} {g : Mor (inclusion h k B) Y} (hg : Presentation f g) :
    ShortExactA (F.map f) ((L.c Y).leg g) :=
  let hp := hg.probe hF.toRightExact
  ⟨hF.mono (hg.mono fun _ hi => hi.monic), hp.exact (L.univ Y), hp.epic (L.univ Y)⟩

private theorem lan_sub {v : Mor X Y} (hv : ∀ᶠ i in U.f, (coord v i).Monic) :
    (L.ext.map v).Monic ∧
    ∀ {Z} (w : Mor Y Z), (∀ᶠ i in U.f, ShortExactA (coord v i) (coord w i)) →
      ShortExactA (L.ext.map v) (L.ext.map w) := by
  obtain ⟨M,N,f,g,hg⟩ := exists_presentation k Y
  obtain ⟨C,t,q,m,hc,hp⟩ := UIPull.of_mono hg (UISeq.ui M) (UISeq.ui N) hv X.2
  let W := UISeq.of k hc
  let t' := UISeq.mor M W t
  let q' := mor (inclusion h k W) X q
  let m' := UISeq.mor W N m
  have hpl : ShortPull (F.map f) ((L.c Y).leg g) (L.ext.map v)
      (F.map t') ((L.c X).leg q') (F.map m') :=
    { base := lan_short L hF hg
      top := lan_short L hF (hp.mono fun _ hi => hi.top)
      left := by
        rw [← F.map_seq]
        exact hF.congr _ _ (hp.mono fun _ hi => hi.left)
      right := by
        rw [L.nat, ← (L.c Y).natural]
        exact probe_congr hF.toRightExact _ (hp.mono fun _ hi => hi.right) }
  constructor
  · exact hpl.monic_base (hF.mono ((hp.and hv).mono fun _ hi => hi.1.monic hi.2))
  · intro Z w hw
    apply hpl.short_base
    rw [L.nat]
    exact lan_short L hF ((hp.and hw).mono fun _ hi => hi.1.short hi.2)


theorem lan_exact : Exact L.ext where
  mono hv := (lan_sub L hF hv).1
  ses he := (lan_sub L hF (he.mono fun _ hi => hi.monic)).2 _ he
  congr {X Y v v'} he := (L.univ X).jointly _ _ fun p => by
    rw [L.nat, L.nat]
    exact probe_congr hF.toRightExact _ (he.mono fun i hi =>
      congrArg (coord p i ≫ₐ ·) hi)
end

structure RightExact (G : AF (GoodSeq h) D) : Prop where
  congr {X Y : GoodSeq h} {v v' : Mor X Y} :
    (∀ᶠ i in U.f, coord v i = coord v' i) → G.map v = G.map v'
  ses {X Y Z : GoodSeq h} {v : Mor X Y} {w : Mor Y Z} :
    (∀ᶠ i in U.f, ShortExactA (coord v i) (coord w i)) →
      ExactA (G.map v) (G.map w) ∧ (G.map w).Epic

variable {G : AF (GoodSeq h) D}

theorem Exact.right (hG : Exact G) : RightExact G where
  congr := hG.congr
  ses he := ⟨(hG.ses he).exact,(hG.ses he).epic⟩

namespace RightExact

theorem seq {E : Ac} [Abel E] {K : AF D E}
    (hG : RightExact G) (hK : K.RightExact) : RightExact (G.seq K) where
  congr he := congrArg K.map (hG.congr he)
  ses he := hK (hG.ses he).1 (hG.ses he).2

theorem ui (hG : RightExact G) (k : UIClosed U R) :
    UISeq.RightExact ((inclusion h k).seq G) where
  congr f g he := hG.congr (v := (inclusion h k).map f) (v' := (inclusion h k).map g) he
  ses {_ _ _ f g} he := hG.ses (v := (inclusion h k).map f) (w := (inclusion h k).map g) he

variable [∀ i, Coherent (R i)]

theorem probed (hG : RightExact G) (k : UIClosed U R) : (inclusion h k).Probed G := by
  intro X
  obtain ⟨_,_,f,g,hg⟩ := exists_presentation k X
  have he := hG.ses (v := (inclusion h k).map f) (w := g) hg
  exact (hg.detects (hG.ui k)).universal _ he.1 he.2

theorem weak (hG : RightExact G) {v : Mor X Y} {w : Mor Y Z}
    (he : ∀ᶠ i in U.f, WeakShort (coord v i) (coord w i)) :
    ExactA (G.map v) (G.map w) ∧ (G.map w).Epic := by
  obtain ⟨hk, hr⟩ := Good.ker_range_weak X.2 he
  let K : GoodSeq h := ⟨_,hk⟩
  let X' : GoodSeq h := ⟨_,hr⟩
  let k := mor K X fun i => (coord v i).ker.incl
  let p := mor X X' fun i => (coord v i).factor
  let m := mor X' Y fun i => (coord v i).range.incl
  have : p ≫ₐ m = v := ext fun i => (coord v i).factor_incl
  have hp := (hG.ses (v := k) (w := p) (.of_forall fun i => (coord v i).short_factor)).2
  rw [← this, G.map_seq, ExactA.epi_seq hp]
  exact hG.ses (he.mono fun _ hi => hi.range)

theorem left (hG : RightExact G) (X : GoodSeq h) : RightExact ((tLeft X).seq G) where
  congr {_ _ v v'} he := hG.congr (v := (tLeft X).map v) (v' := (tLeft X).map v')
    (he.mono fun i hi => congrArg (tLeft (X.1 i)).map hi)
  ses {_ _ _ v w} he := hG.weak (v := (tLeft X).map v) (w := (tLeft X).map w)
    (he.mono fun i hi => WeakShort.tensor (X.1 i) hi)

end RightExact
end GoodSeq
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
