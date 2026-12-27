module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Outing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Commission
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Paths
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Light
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Broad.Broad

/-!
# Comparing prices: the short test

First transfer prices along the blank comparison: here the models
already exist before loosening budgets (`premium`). Then, for the
letter, test on short widths by comparing the two Betti readings.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall
open P2 P4 BSD.Bound Log _root_.CategoryTheory CategoryTheory SharedCat

namespace Ward
variable {W V : Store} {x : Obj W.O} {a b c d : Obj V.O}
  {u : Ward W x} {m : Ward V a} {n : Ward V b} {r : Ward V c} {s : Ward V d}

private lemma via_cast {F F' : W.S ⥤ V.S} [F.Additive] [F'.Additive]
    {G G' : W.T ⥤ V.T} [G.Additive] [G'.Additive]
    (h : u.Routed m F G) (k : u.Routed n F' G') (f : F = F') (g : G = G')
    (e : a = b) : m.PIso n (eqToIso e) := by
  subst b
  cases h.compare k f g
  exact same_refl _

private lemma core {i : a ≅ b} {j : c ≅ d} {k : a ≅ d}
    (p : m.PIso n i) (q : r.PIso s j) (h : m.PIso s k) {t : b ≅ c}
    (sq : i.hom ≫ t.hom ≫ j.hom = k.hom) :
    n.PIso r t := by
  have : i ≪≫ t ≪≫ j = k := Iso.ext sq
  subst k
  simpa using (p.symm.trans h).trans q.symm

end Ward

variable {α β I J K : Type} [Finite I] [LinearOrder I]
variable [Finite J] [LinearOrder J] [Finite K] [LinearOrder K]
variable {C : Context} {P : Primary} {a b : Budget α} {a' b' : Budget β}
variable {A : α → AxBlock ℝ I} {B : α → AxBlock ℝ J} {D : α → AxBlock ℝ K}
variable {x : I} {c : α → ℝ} {e : I ↪ K} {f : J ↪ K}
variable {w v : α → Wrd I}

namespace Lane
variable (l : Lane C a A b D)
omit [Finite I] [LinearOrder I] [Finite K] [LinearOrder K]

lemma routed {x} (n : Ward (booth C.R a A) x) :
    n.Routed (n.hike l.path) l.S l.T :=
  Ward.routed_strict _

private lemma cast (y : Obj (House C.R a A)) :
    (premium C.R b D ((Obj.change l.F).obj y)).PIso
      ((premium C.R a A y).hike l.path) (eqToIso (pivot l.fo y)) := by
  refine Ward.via_cast ((taut_routed l.F y).trans (premium_routed ..))
    ((premium_routed ..).trans (l.routed _)) l.fs ?_ _
  rw [← Functor.assoc, l.fo,Functor.assoc,l.ot]
  exact (Functor.assoc ..).symm

end Lane

namespace Outing
variable {u : Bill C P a A x c} {z : Bill C P b D (e x) c}
variable (t : Outing e u z)

private lemma paper_conc {d : OTb a.loose I} (h : u.Wide d) :
    Concentrated u.paper (d.reindex id a.loose_lin) := by
  have m : u.paperValid.margin = 0 := u.paperValid.ctrl.tab_short _ (fun _ => rfl)
  apply (C.model.frame u.paperValid).toInertia.inZero
  rw [m]
  exact (h.mono u.margin_nonneg).reindex id a.loose_lin

theorem blank_coat :
    u.ink.Coat t.path z.ink t.blank := by
  obtain ⟨σ,p,j⟩ := t.basis
  refine Dress.coat_high t.rays u.ink_pmat z.ink_pmat ?_
  refine (Atlas.wideWith_high _ u.margin).mono fun d h =>
    ⟨z.ink_frame.toInertia.inZero ((t.wide h).mono z.margin_nonneg),?_⟩
  let x := d.reindex id a.loose_lin
  let y := eqToIso (show t.τ d = (σ x).reindex id b.linLe_loose.lin from j.deg x)
  have rise : (z.ink.ward (t.τ d)).PIso (z.ink.ward _)
      ((Γ z.blank).mapIso y) := ⟨(z.ink.match_rise y.hom).paid,(z.ink.match_rise y.inv).paid⟩
  refine Ward.core ((Lane.cast t.toLane _).trans ((u.ink_premium x).hike t.path)) rise
    ((premium_pIso _ _ _ true (p.app x)).trans (z.ink_premium _)) ?_
  rewrite [Iso.trans_hom,Category.assoc]
  exact j.square x (paper_conc (u := u) h)

variable {r s : Register}

lemma pin_regular {ps} (h : OneCut ps) (hr : r.Keeps u) :
    QSlot.Regular (r.dress u).Y [ps] :=
  QSlot.regular_singleton.mpr (hr.pmat.toIsSheaf.reg (hr.frame.single h).ge)

omit [Finite I] [LinearOrder I] in
private lemma arch_one (x : I) (p : Cut (Ctrl a.loose.u ℝ)) : OneCut (iarch x p) := by
  rw [iarch_eq,archMark_eq]
  exact .unary ..

private lemma roll_reg (p) : QSlot.Regular u.ink.Y [iarch x p] :=
  QSlot.regular_singleton.mpr
    (u.ink_pmat.toIsSheaf.reg (u.ink_frame.single (arch_one x p)).ge)

private lemma detector (hr : r.Keeps u) {d} (hw : u.Wide d)
    (p : Cut (Ctrl a.loose.u ℝ)) (sl : Slate c p.val) (low : d.width x + u.rent ≤ p.val) :
    ((r.dress u).ward d).PSM (u.sheet d p) (u.post d p) := by
  have reg := pin_regular (arch_one x p) hr
  have next : (((r.dress u).slot _).ward d).PIso (u.sheet d p)
      ((Γiso (u.exitIso p (slate_poly sl))).app d) :=
    ⟨(hr.short p sl).1.app d,(hr.short p sl).2.app d⟩
  refine (((r.dress u).match_pi _ d).psm ?_).comp next.psm
  have span : (d - (iarch x p).val).width x ≤ -u.margin x := by
    rw [u.margin_x,iarch_eq,archMark_eq]
    simp [unaryCut]
    rwa [add_comm]
  have ge := hr.frame.toInertia.ge_one_of_width span
  have := (QSlot.regular_singleton.mp reg).mono_sections (d := d)
    (.of_iso (((CochainComplex.isGE_iff _ _).mp ge 0 (by decide)).isZero_homology)
      ((ΓzeroIso _).app _).symm)
  exact (hr.pmat.qslot reg).splitMono (hr.pmat.repr (hr.frame.toInertia.inZero hw)) _

theorem glance (hr : r.Keeps u) (hs : s.Keeps z)
    {d} (hw : u.Wide d) (sl : Slate c (d.width x)) :
    (((r.dress u).ward d).hike t.path).PIso ((s.dress z).ward (t.τ d)) (t.txn.app d) := by
  let p : Cut (Ctrl a.loose.u ℝ) :=
    ⟨_,add_nonneg ((u.margin_nonneg x).trans (hw.le_width x)) u.rent_nonneg⟩
  let q := overshoot t.rate p
  have small : Slate c p.val := sl.add (Slate.mult ..)
  have left := (detector hr hw p small le_rfl).hike t.path
  have right := detector hs (t.wide hw) q small (by rw [t.width]; exact le_rfl)
  obtain ⟨k,l,hk,hl,g⟩ := t.door p
  have sheet := (t.blank_coat.slot t.rays u.ink_pmat z.ink_pmat (roll_reg (u := u) p)
    (roll_reg (u := z) q) (t.arch p) hl).app d
  have sq : (Obj.change t.O).map (u.post d p) ≫ (l.app d).hom =
      (t.txn.app d).hom ≫ z.post (t.τ d) q := by
    unfold Draft.post
    rw [Functor.map_comp,Category.assoc,g.comm,hk.comm_assoc]
  exact (((left.comp sheet.psm).congr sq).of_comp' right).pIso

end Outing
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall
