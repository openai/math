module

public import OAI.NumberTheory.BSD.C09.Chart.WindowOps
public import OAI.NumberTheory.BSD.C11.A.Twin.Sheet
public import OAI.NumberTheory.BSD.C09.Chart.SubquotLink
import OAI.NumberTheory.BSD.C09.Chart.PiSheet

/-!
# One-way transport of degrees through column windows

* `Degree.Forward D E f`: regular cuts go to regular cuts
  with the same degree.
* `Degree.CallForward`: additionally calls between regular cuts
  are preserved.

Both also defined on columns along a link for an exact functor.
The window lemmas apply when *both* columns have window structures,
and one can choose these structures to use a smaller window domain.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD

namespace Degree

variable {L M N : Type*} [RankLat L] [RankLat M] [RankLat N]

structure Forward (D : Degree L) (E : Degree M) (f : L → M) : Prop where
  reg {x} (hx : D.reg x) : E.reg (f x)
  d {x} (hx : D.reg x) : E.d (f x) = D.d x

structure CallForward (D : Degree L) (E : Degree M) (f : L → M) : Prop
    extends D.Forward E f where
  callBetween {a b} (ha : D.reg a) (hb : D.reg b) (hab : a ≤ b) :
    E.callBetween (f a) (f b) = D.callBetween a b

variable {D : Degree L} {E : Degree M} {F : Degree N} {f : L → M} {g : M → N}

lemma Forward.extd (h : D.Forward E f) {x} (hx : D.reg x) :
    E.extd (f x) = D.extd x := by
  rw [E.extd_eq (h.reg hx), D.extd_eq hx, h.d hx]

lemma Forward.comp (hg : E.Forward F g) (hf : D.Forward E f) :
    D.Forward F (g ∘ f) where
  reg hx := hg.reg (hf.reg hx)
  d hx := (hg.d (hf.reg hx)).trans (hf.d hx)

lemma CallForward.comp (hg : E.CallForward F g) (hf : D.CallForward E f) (hm : Monotone f) :
    D.CallForward F (g ∘ f) where
  toForward := hg.toForward.comp hf.toForward
  callBetween ha hb hab :=
    (hg.callBetween (hf.reg ha) (hf.reg hb) (hm hab)).trans (hf.callBetween ha hb hab)

lemma callBetween_cover (hm : ∀ {x y}, f x ≤ f y ↔ x ≤ y)
    (hl : ∀ x y, len (f x) - len (f y) = len x - len y)
    (hr : ∀ {x}, E.reg (f x) ↔ D.reg x)
    (hd : ∀ {x y}, D.reg x → D.reg y → E.d (f x) - E.d (f y) = D.d x - D.d y)
    (hc : ∀ x, f ⊥ ≤ x → x ≤ f ⊤ → x ∈ Set.range f)
    {a b} (ha : D.reg a) (hab : a ≤ b) :
    E.callBetween (f a) (f b) = D.callBetween a b := by
  funext t
  apply le_antisymm
  · apply E.callBetween_le (hr.mpr ha) (hm.mpr hab)
    rintro x hx hlo hhi
    obtain ⟨x, rfl⟩ := hc x ((hm.mpr bot_le).trans hlo) (hhi.trans (hm.mpr le_top))
    rw [hd (hr.mp hx) ha, hl]
    exact D.le_callBetween (hr.mp hx) (hm.mp hlo) (hm.mp hhi) t
  · apply D.callBetween_le ha hab
    intro x hx hlo hhi
    rw [← hd hx ha, ← hl]
    exact E.le_callBetween (hr.mpr hx) (hm.mpr hlo) (hm.mpr hhi) t

lemma callForward_equiv (i : L ≃o M)
    (hl : ∀ x, len (i x) = len x)
    (h : ∀ x, E.extd (i x) = D.extd x) :
    D.CallForward E i := by
  have r {x} : E.reg (i x) ↔ D.reg x := by
    rw [← extd_ne_bot, ← extd_ne_bot, h]
  have d {x} (hx : D.reg x) : E.d (i x) = D.d x := WithBot.coe_eq_coe.mp (by
    rw [← E.extd_eq (r.mpr hx), ← D.extd_eq hx, h])
  refine ⟨⟨fun hx => r.mpr hx, fun hx => d hx⟩, fun ha _ hab => ?_⟩
  exact callBetween_cover (fun {_ _} => i.le_iff_le) (fun x y => by rw [hl, hl]) r
    (fun hx hy => by rw [d hx, d hy]) (fun x _ _ => i.surjective x) ha hab

end Degree

namespace Chart

variable {C : Stage} [C.Full] {P : Palette C} {R : P.Domain} {X : C.Obj}
variable (D : Chart P) (h : R ≤ D.domain) (w : R.Win X)

lemma window_callBetween {a b : X.Cut} (ha : (D.window h w).reg a) (hab : a ≤ b) :
    (D.window h w).callBetween a b =
      (D.d w.x).callBetween (w.q.pull a) (w.q.pull b) := by
  symm
  refine Degree.callBetween_cover w.q.pull_le_pull ?_ Iff.rfl ?_
    (fun x hlo hhi => ⟨_, w.q.pull_part_of hlo hhi⟩) ha hab
  · intro x y
    rw [← w.q.len_pull x, ← w.q.len_pull y, sub_sub_sub_cancel_right]
  · intro x y hx hy
    rw [D.d_window h w hx, D.d_window h w hy, sub_sub_sub_cancel_right]

lemma window_call :
    (D.window h w).call = (D.d w.x).callBetween (w.q.pull ⊥) (w.q.pull ⊤) :=
  D.window_callBetween h w (D.window h w).reg_bot bot_le

end Chart

end OAI.NumberTheory.BSD

open OAI.NumberTheory.BSD OAI.NumberTheory.BSD.Palette

variable {C K : Stage} {F : AddFun C K}
variable {X Y Z : C.Obj} {A B H : K.Obj}
variable {R : (sheets X).Domain} {T : (sheets A).Domain}
variable {l : F.Link X A} {k : F.Link Y B} {m : F.Link Z H}

namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Link

lemma sheet_cut_change (l : F.Link X A)
    (s : Sheet X) (t v : Sheet A) (e : s.idx ≃ t.idx) (i : s.idx ≃ v.idx) :
    (l.sheet s t e).cut = (v.perm t (i.symm.trans e)).cut ∘ (l.sheet s v i).cut := by
  funext U
  rw [Function.comp_apply, sheet, sheet, relink_cut, relink_cut]
  let u := Sheet.copies A s.idx
  change (u.perm t e).cut _ = (v.perm t (i.symm.trans e)).cut ((u.perm v i).cut _)
  rw [← Iso.trans_cut, ← Sheet.perm_trans, show i.trans (i.symm.trans e) = e by ext; simp]

variable [F.LExact] [F.RExact]

/-- Window presentations correspond along the carrier and target links. -/
def relWindow (l : F.Link X A) (k : F.Link Y B) (w : R.Win Y) (w' : T.Win B) : Prop :=
  ∃ e, (l.sheet w.x w'.x e).relSubquot k w.q w'.q

lemma relWindow.pair {w : R.Win Y} {v : R.Win Z} {w' : T.Win B} {v' : T.Win H}
    (hw : l.relWindow k w w') (hv : l.relWindow m v v') :
    l.relWindow (k.prod m) (w.pair v) (w'.pair v') := by
  obtain ⟨e, he⟩ := hw
  obtain ⟨i, hi⟩ := hv
  refine ⟨e.sumCongr i, ?_⟩
  change (l.sheet (Sheet.pair w.x v.x) (Sheet.pair w'.x v'.x)
    (e.sumCongr i)).relSubquot _ (w.pairQ v) (w'.pairQ v')
  rw [sheet_pair]
  exact (rel_refl _).subquot.trans (he.prod hi)

variable (l R T)

lemma rel_full (s : Sheet X) (t : Sheet A) (e : s.idx ≃ t.idx) :
    l.relWindow (l.sheet s t e) (.full R s) (.full T t) :=
  ⟨e, (l.sheet s t e).rel_subquot_refl⟩

lemma rel_full_one :
    l.relWindow l (.full R (Sheet.one X)) (.full T (Sheet.one A)) := by
  simpa only [sheet_one] using rel_full (R := R) (T := T) l (.one _) (.one _) (.refl _)

end OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Link

namespace OAI.NumberTheory.BSD

namespace Palette.Domain

def Forward (R : (sheets X).Domain) (T : (sheets A).Domain) (l : F.Link X A) : Prop :=
  ∀ (s : Sheet X) (t : Sheet A) (e : s.idx ≃ t.idx) (U : s.obj.Cut),
    R.reg s U → T.reg t ((l.sheet s t e).cut U)

namespace Forward

variable [F.LExact] [F.RExact]

/-- Push the presentation, using a chosen target sheet. -/
@[implicit_reducible] def windowOn (h : R.Forward T l) (k : F.Link Y B) (w : R.Win Y)
    (t : Sheet A) (e : (show Sheet X from w.x).idx ≃ t.idx) :
    T.Win B where
  x := t
  q := (l.sheet w.x t e).subquot k w.q
  bot := by rw [AddFun.Link.subquot_pull_bot]; exact h _ _ _ _ w.bot
  top := by rw [AddFun.Link.subquot_pull_top]; exact h _ _ _ _ w.top

@[implicit_reducible] def window (h : R.Forward T l) (k : F.Link Y B) (w : R.Win Y) :
    T.Win B :=
  h.windowOn k w (.copies _ _) (.refl _)

lemma rel (h : R.Forward T l) (k : F.Link Y B) (w : R.Win Y) :
    l.relWindow k w (h.window k w) :=
  ⟨.refl _, (l.sheet ..).rel_subquot k w.q⟩

end Forward
end Palette.Domain

variable [C.Full] [K.Full]

namespace ColumnChart

variable {D : ColumnChart X} {E : ColumnChart A}

lemma callForward_perm (D : ColumnChart X)
    (s t : Sheet X) (e : s.idx ≃ t.idx) :
    (D.d s).CallForward (D.d t) (s.perm t e).cut :=
  Degree.callForward_equiv _ (Iso.len_cut _) (D.valid.perm s t e)

/-- Regularity and degrees push on all sheets. -/
def Forward (D : ColumnChart X) (E : ColumnChart A) (l : F.Link X A) : Prop :=
  ∀ (s : Sheet X) (t : Sheet A) (e : s.idx ≃ t.idx),
    (D.d s).Forward (E.d t) (l.sheet s t e).cut

/-- Also interval calls push. -/
def CallForward (D : ColumnChart X) (E : ColumnChart A) (l : F.Link X A) : Prop :=
  ∀ (s : Sheet X) (t : Sheet A) (e : s.idx ≃ t.idx),
    (D.d s).CallForward (E.d t) (l.sheet s t e).cut

lemma CallForward.forward (h : D.CallForward E l) : D.Forward E l :=
  fun s t e => (h s t e).toForward

lemma Forward.domain (h : D.Forward E l) :
    D.chart.domain.Forward E.chart.domain l :=
  fun s t e _ hu => (h s t e).reg hu

lemma Forward.mk (h : ∀ s : Sheet X, ∃ (t : Sheet A) (e : s.idx ≃ t.idx),
    (D.d s).Forward (E.d t) (l.sheet s t e).cut) :
    D.Forward E l := by
  intro s t e
  obtain ⟨v, i, g⟩ := h s
  rw [l.sheet_cut_change s t v e i]
  exact (E.callForward_perm v t _).toForward.comp g

lemma CallForward.mk (h : ∀ s : Sheet X, ∃ (t : Sheet A) (e : s.idx ≃ t.idx),
    (D.d s).CallForward (E.d t) (l.sheet s t e).cut) :
    D.CallForward E l := by
  intro s t e
  obtain ⟨v, i, g⟩ := h s
  rw [l.sheet_cut_change s t v e i]
  exact (E.callForward_perm v t _).comp g (l.sheet s v i).cut_mono

variable [F.LExact] [F.RExact]
variable {w : R.Win Y} {v : R.Win Z} {w' : T.Win B} {v' : T.Win H}

namespace Forward

variable (h : D.Forward E l)
include h

section

variable (r : R ≤ D.chart.domain) (t : T ≤ E.chart.domain)

lemma window (hw : l.relWindow k w w') :
    (D.chart.window r w).Forward (E.chart.window t w') k.cut := by
  obtain ⟨e, he⟩ := hw
  have hs : (D.chart.d w.x).Forward (E.chart.d w'.x) (l.sheet w.x w'.x e).cut :=
    h w.x w'.x e
  have reg {x} (hx : (D.chart.window r w).reg x) :
      (E.chart.window t w').reg (k.cut x) := by
    rw [Chart.reg_window, ← (he.pull (k.rel_cut x)).eq]
    exact hs.reg hx
  refine ⟨reg, fun {x} hx => ?_⟩
  rw [E.chart.d_window t w' (reg hx), D.chart.d_window r w hx,
    ← (he.pull (k.rel_cut x)).eq, ← (he.pull k.rel_bot).eq,
    hs.d hx, hs.d (r _ _ w.bot)]

lemma windows (hw : l.relWindow k w w') :
    ((D.chart.windows r).d w.expr).Forward ((E.chart.windows t).d w'.expr) k.cut :=
  h.window r t hw

lemma paired (hw : l.relWindow k w w') (hv : l.relWindow m v v') :
    ((D.chart.windows r).paired w.expr v.expr).Forward
      ((E.chart.windows t).paired w'.expr v'.expr) (k.prod m).cut := by
  rw [Chart.windows_paired, Chart.windows_paired]
  exact h.window r t (hw.pair hv)

end

variable {r : R ≤ D.chart.domain} (t : T ≤ E.chart.domain)
variable {f : Y ⟶ₒ Z} {g : B ⟶ₒ H}

variable (r) in
lemma top (hw : l.relWindow k w w') :
    ((E.chart.windows t).d w'.expr).extd ⊤ = ((D.chart.windows r).d w.expr).extd ⊤ := by
  rw [← k.rel_top.eq]
  exact (h.windows r t hw).extd (Degree.reg_top _)

lemma integral (hw : l.relWindow k w w') (hv : l.relWindow m v v')
    (hfg : k.relHom m f g) (hf : (D.chart.windows r).Integral w.expr v.expr f) :
    (E.chart.windows t).Integral w'.expr v'.expr g := by
  rw [Chart.Integral, h.top r t hw, ← hfg.graph.eq,
    (h.paired r t hw hv).extd hf.rational]
  exact hf

lemma isom (hw : l.relWindow k w w') (hv : l.relWindow m v v')
    {f : Y ≅ₒ Z} {g : B ≅ₒ H} (hfg : k.relIso m f g)
    (hf : (D.chart.windows r).Isom w.expr v.expr f) :
    (E.chart.windows t).Isom w'.expr v'.expr g :=
  ⟨h.integral t hw hv hfg.hom hf.hom, h.integral t hv hw hfg.symm.hom hf.symm_hom⟩

lemma satMono (hw : l.relWindow k w w') (hv : l.relWindow m v v')
    (hfg : k.relHom m f g) (hf : (D.chart.windows r).SatMono w.expr v.expr f) :
    (E.chart.windows t).SatMono w'.expr v'.expr g where
  integral := h.integral t hw hv hfg hf.integral
  injective := hfg.injective hf.injective
  eq := by
    rw [h.top r t hw, ← hfg.range.eq,
      (h.windows r t hv).extd hf.integral.reg_range]
    exact hf.eq

lemma strictEpi (hw : l.relWindow k w w') (hv : l.relWindow m v v')
    (hfg : k.relHom m f g) (hf : (D.chart.windows r).StrictEpi w.expr v.expr f) :
    (E.chart.windows t).StrictEpi w'.expr v'.expr g where
  integral := h.integral t hw hv hfg hf.integral
  surjective := hfg.surjective hf.surjective
  eq := by
    rw [h.top r t hw, h.top r t hv, ← hfg.ker.eq,
      (h.windows r t hw).extd hf.integral.reg_ker]
    exact hf.eq

end Forward

namespace CallForward

variable (h : D.CallForward E l)
include h
variable (r : R ≤ D.chart.domain) (t : T ≤ E.chart.domain)

lemma window (hw : l.relWindow k w w') :
    (D.chart.window r w).CallForward (E.chart.window t w') k.cut := by
  have hf := h.forward.window r t hw
  refine ⟨hf, fun {a b} ha hb hab => ?_⟩
  obtain ⟨e, he⟩ := hw
  rw [Chart.window_callBetween _ _ _ (hf.reg ha) (k.cut_mono hab),
    Chart.window_callBetween _ _ _ ha hab,
    ← (he.pull (k.rel_cut a)).eq, ← (he.pull (k.rel_cut b)).eq]
  exact (h w.x w'.x e).callBetween ha hb (w.q.pull_mono hab)

lemma windows (hw : l.relWindow k w w') :
    ((D.chart.windows r).d w.expr).CallForward ((E.chart.windows t).d w'.expr) k.cut :=
  h.window r t hw

end CallForward
end ColumnChart
end OAI.NumberTheory.BSD
