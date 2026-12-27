module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.Formula
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Designated
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PromoSplit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.Polish
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Studio.Studio
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TreeWireSplit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SpinControl

/-!
# Vertical splitting

Designated primary sequence. First the slot and high section sequence in a
layout; then the supported cheap splitting for a bounded axes family.
Lastly a diagonal selection of these splittings uniformly.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open _root_.CategoryTheory CategoryTheory Log BSD.Bound P2 SharedCat

attribute [local irreducible] Γ Γmap

namespace WX.Pose.Lays

variable {C : Context} {W : WX C} {p : W.Pose}
variable {X : W.α → Ribbon}
variable {M N O : Primary}
variable {c : W.α → ℝ}
variable (m : p.Lays (fun i => (X i).prim M (c i))) (n : p.Lays (fun i => (X i).prim N (c i)))
    (t : p.Lays (fun i => (X i).prim O (c i)))

private lemma air {I T D : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [Finite I] [Category* D] [Abelian D] {X Y : Sh I T D}
    (f : Sat X Y 0) (a : T) :
    (Γmap f.nat).app a = f.Γ.app a a (add_zero _).le := by rfl'

abbrev primSat (f : M.obj ⟶ N.obj) : Sat m.sys n.sys 0 :=
  m.unarySat n (fun _ => f.matrix)

variable [Nonempty W.α] (light : W.b.Light) (hc : Lin W.b.u c)
include light hc

lemma onE_primSat (f : M.obj ⟶ N.obj) (a : W.Cap) :
    m.OnE n a a
      (fun i => Ribbon.arrow C ((X i).prim M (c i)) ((X i).prim N (c i)) f.matrix)
      ((Γmap (m.primSat n f).nat).app (m.top a)) := by
  rw [air]
  exact (m.sail_arrow n light (.primary f hc) (fun _ => f.isEquivariant)).onE_of_le
    (show a ≤ a from le_rfl) (m.unary_top n le_rfl)

variable {f : M.obj ⟶ N.obj} {g : N.obj ⟶ O.obj}
variable (h : Coeff.Designated f g)
include h

omit [Nonempty W.α] in
lemma primSat_ses :
    IsSES (m.primSat n f).nat (n.primSat t g).nat :=
  ((Wrd.UnaryCtrl.primary f hc).works light p.root).has.ses_qslot
    ((Wrd.UnaryCtrl.primary g hc).works light p.root).has
    (W.ses_plus M N O h p.root hc light) m.solid n.solid t.solid


omit [Nonempty W.α] in
lemma primSat_ses_Γ (a : W.Cap) (ha : m.wireBox.High a) :
    IsSES ((Γmap (m.primSat n f).nat).app (m.top a))
      ((Γmap (n.primSat t g).nat).app (m.top a)) :=
  (m.primSat_ses n t light hc h).ses_Γ (m.records.valid.soundE ha).conc

end WX.Pose.Lays

namespace Ribbon

open Studio

structure Vane (C : Context) (M N O : Primary) where
  x : Ribbon
  c : ℝ
  a : Wide.Pole (Place ℚ)
  valid : x.Valid C
  hm : ((x.prim M c).wide C).High a
  hn : ((x.prim N c).wide C).High a
  ho : ((x.prim O c).wide C).High a

namespace Vane

variable {C : Context} {M N O : Primary} {I : Type}

section
variable (d : Vane C M N O)

abbrev base := d.x.axes C

abbrev l (f : M.obj ⟶ N.obj) :=
  (arrow C _ _ f.matrix).onE d.hm d.hn ((primary_arrow_fits d.valid f d.c).refl _)

abbrev p (g : N.obj ⟶ O.obj) :=
  (arrow C _ _ g.matrix).onE d.hn d.ho ((primary_arrow_fits d.valid g d.c).refl _)

end

variable {f : M.obj ⟶ N.obj} {g : N.obj ⟶ O.obj}
variable (h : Coeff.Designated f g)
include h
variable {u : I → ℝ} {D : I → Vane C M N O}

structure Fair (u : I → ℝ) (D : I → Vane C M N O) : Prop where
  ctrl : Ctrl C u (x ∘ D)
  hc : Lin u (c ∘ D)
  ha : Wide.PoleCtrl u (a ∘ D)
  small : Compact C (x ∘ D)

lemma grant (d : Fair u D) :
    Promo C (.basic u) (base ∘ D) (fun i => (D i).p g) ∧
    PromoSplits C (.basic u) (base ∘ D) (fun i => (D i).l f) (fun i => (D i).p g) := by
  have reg := (Promo.regional (C:=C) (b:=.basic u) (s:=base ∘ D)
    (f:=fun i => (D i).p g)).and
    (PromoSplits.regional (C:=C) (b:=.basic u) (s:=base ∘ D)
      (f:=fun i => (D i).l f) (g:=fun i => (D i).p g))
  refine reg.locally (d.small.local d.ctrl ?_)
  intro V r W _ _ S q lay
  have light : W.b.Light := Budget.light_basic _
  have hc := (d.hc.comp r).mono W.b.v_lin
  let A : W.Cap := ⟨_,(d.ha.comp r).mono W.b.v_lin⟩
  have m := lay.prim light M hc
  have n := lay.prim light N hc
  have t := lay.prim light O hc
  have hm := (m.records.high A).mpr fun i => (D (r i)).hm
  have hn := (n.records.high A).mpr fun i => (D (r i)).hn
  have ht := (t.records.high A).mpr fun i => (D (r i)).ho
  have lf := (m.onE_primSat n light hc f A).lifts hm hn
  have lg := (n.onE_primSat t light hc g A).lifts hn ht
  have cm := (m.strict light).strictE A hm
  have cn := (n.strict light).strictE A hn
  have ct := (t.strict light).strictE A ht
  exact ⟨Promo.vp S cn ct lg.hom, PromoSplits.vp S cm cn ct
    (lf.splits lg (m.primSat_ses_Γ n t light hc h A hm))⟩

omit h

def volume (d : Vane C M N O) :=
  max (Real.exp |d.c|) (Wide.height Place.sizeR d.a)

abbrev left (d : Vane C M N O) (f : M.obj ⟶ N.obj) :=
  Studio.select C d.x d.volume (fun r => d.l f ≫ r = 𝟙 _)

abbrev right (d : Vane C M N O) (g : N.obj ⟶ O.obj) :=
  Studio.select C d.x d.volume (fun s => s ≫ d.p g = 𝟙 _)

lemma Fair.reindex (d : Fair u D) {J : Type} {v : J → ℝ} (j : J → I)
    (e : Ctrl C v ((x ∘ D) ∘ j)) (b : ExpLin v ((volume ∘ D) ∘ j)) :
    Fair v (D ∘ j) where
  ctrl := e
  small := d.small.reindex j
  hc := b.ell.of_le' fun _ => by
    rw [← Real.exp_le_exp, exp_ell]
    exact le_add_of_nonneg_of_le zero_le_one ((le_max_left ..).trans (le_abs_self _))
  ha := b.of_le' fun _ => by
    rw [abs_of_nonneg (Wide.height_nonneg ..)]
    exact le_max_right ..

lemma fair (d : Vane C M N O) :
    Fair (fun _ : Unit => 0) (fun _ => d) :=
  ⟨.const _ d.valid,.const ..,.const ..,d.valid.compact⟩

include h

lemma chosen (d : Vane C M N O) :
    Wide.Splits (d.l f) (d.p g) ∧ d.l f ≫ d.left f = 𝟙 _ ∧ d.right g ≫ d.p g = 𝟙 _ := by
  obtain ⟨p,s⟩ := (grant h d.fair).2
  exact ⟨⟨p ()⟩,
    (Studio.spec (r:=d.x) (P:=fun r => d.l f ≫ r = 𝟙 _) ⟨_,s.1.over (), (p ()).i_r⟩ _).2,
    (Studio.spec (r:=d.x) (P:=fun r => r ≫ d.p g = 𝟙 _) ⟨_,s.2.over (), (p ()).s_p⟩ _).2⟩

def split (h : Coeff.Designated f g) (d : Vane C M N O) :
    Wide.Splitting (d.l f) (d.p g) :=
  let s := (d.chosen h).1.some
  Wide.Splitting.adjust _ _ (d.chosen h).2.1 (d.chosen h).2.2 s.zero
    fun f z => ⟨f ≫ s.r,(Category.assoc ..).trans (s.factor_i f z)⟩

lemma cheap (d : Fair u D) :
    Cheap C u (base ∘ D) (fun i => ((D i).split h).r) ∧
    Cheap C u (base ∘ D) (fun i => ((D i).split h).s) := by
  have vol : Moderate u (volume ∘ D) := (d.hc.abs.exp.max d.ha.expLin).moderate
  have hg := (grant h d).1
  have pg : Cheap C u (base ∘ D) (fun i => (D i).p g) := ⟨hg.over,hg.basic_map⟩
  have r : Cheap C u (base ∘ D) (fun i => (D i).left f) := by
    apply spec_cheap d.ctrl vol
    intro j v hx b
    obtain ⟨p,s⟩ := (grant h (d.reindex j hx b)).2
    exact ⟨_,⟨s.1.over,s.1.basic_map⟩,fun _ => (p _).i_r⟩
  have s : Cheap C u (base ∘ D) (fun i => (D i).right g) := by
    apply spec_cheap d.ctrl vol
    intro j v hx b
    obtain ⟨p,s⟩ := (grant h (d.reindex j hx b)).2
    exact ⟨_,⟨s.2.over,s.2.basic_map⟩,fun _ => (p _).s_p⟩
  refine ⟨(r.sub ((pg.comp s).comp r)).congr ?_,s⟩
  intro i
  change _ = (𝟙 _ - _) ≫ _
  rw [Preadditive.sub_comp, Category.id_comp]

lemma tame (d : Fair u D) :
    Wide.Splitting.Tame C.tame u (fun i => (D i).split h) :=
  ⟨(cheap h d).1.tame,(cheap h d).2.tame⟩

lemma over (d : Vane C M N O) :
    (d.split h).Over (C.inBlock d.base) :=
  ⟨(cheap h d.fair).1.over (),(cheap h d.fair).2.over ()⟩

end Vane
end Ribbon
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
