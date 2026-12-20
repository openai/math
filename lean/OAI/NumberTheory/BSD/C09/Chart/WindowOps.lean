module

public import OAI.NumberTheory.BSD.C09.Chart.PaletteAPI
public import OAI.NumberTheory.BSD.C09.Chart.Subquot
public import OAI.NumberTheory.BSD.Cat.Form.ChartBase

/-!
# Windows on a palette

Enlarge a palette by taking all regular subquotients of objects in it.
Can use a common domain for multiple charts. The new degree subtracts
the value on the lower endpoint.

Usage conventions: `P.Window R X` (or `R.Win X`) is indexed by the underlying
object X, `R.palette.Expr` is sigma. Given `w : R.Win X`, use `w.expr` as a
palette expression, e.g. `(D.windows h).Integral w.expr v.expr f`. For the
degree use `D.window h w` which has predictable type.
Here `h : R ≤ D.domain`. For the default (full window palette) one
can use `D.win` and `D.wd`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj

variable {G : Stage} {P : Palette G}

namespace Palette

structure Domain (P : Palette G) where
  reg (x : P.Expr) : (P.obj x).Cut → Prop
  bot (x) : reg x ⊥
  top (x) : reg x ⊤
  pair {x y U V} : reg x U → reg y V → reg (P.pair x y) (P.pairCut x y U V)

lemma Domain.ext {R S : P.Domain} (h : ∀ x U, R.reg x U ↔ S.reg x U) : R = S := by
  have : R.reg = S.reg := funext fun _ => funext fun _ => propext (h ..)
  cases R; cases S; congr

instance : PartialOrder P.Domain where
  le R S := ∀ x U, R.reg x U → S.reg x U
  le_refl _ _ _ := id
  le_trans _ _ _ h k x U hU := k x U (h x U hU)
  le_antisymm _ _ h k := Domain.ext fun x U => ⟨h x U,k x U⟩

structure Window (P : Palette G) (R : P.Domain) (X : G.Obj) where
  x : P.Expr
  q : (P.obj x).Subquot X
  bot : R.reg x (q.pull ⊥)
  top : R.reg x (q.pull ⊤)

abbrev Domain.Win (R : P.Domain) := P.Window R

variable {R S : P.Domain} {X Y : G.Obj}

namespace Window
variable (w : P.Window R X) (v : P.Window R Y)

def Reg (U : X.Cut) : Prop := R.reg w.x (w.q.pull U)

@[simp] lemma reg_bot : w.Reg ⊥ := w.bot
@[simp] lemma reg_top : w.Reg ⊤ := w.top

@[implicit_reducible] def full (R : P.Domain) (x : P.Expr) : P.Window R (P.obj x) where
  x := x
  q := Subquot.refl _
  bot := by rw [Subquot.refl_pull]; exact R.bot _
  top := by rw [Subquot.refl_pull]; exact R.top _

@[implicit_reducible] def enlarge (h : R ≤ S) : P.Window S X where
  x := w.x
  q := w.q
  bot := h _ _ w.bot
  top := h _ _ w.top

def pairQ : (P.obj (P.pair w.x v.x)).Subquot (X ×ₒ Y) :=
  (Subquot.iso (P.pairIso _ _)).trans (w.q.prod v.q)

lemma pairQ_pull_prod (U : X.Cut) (V : Y.Cut) :
    (w.pairQ v).pull (U.prod V) = P.pairCut w.x v.x (w.q.pull U) (v.q.pull V) := by
  simp [pairQ, pairCut]

lemma pairQ_pull_bot :
    (w.pairQ v).pull ⊥ = P.pairCut w.x v.x (w.q.pull ⊥) (v.q.pull ⊥) := by
  rw [← pairQ_pull_prod]
  congr 1
  ext
  rw [Cut.mem_bot, Cut.mem_prod, Cut.mem_bot, Cut.mem_bot]
  exact Prod.ext_iff

lemma pairQ_pull_top :
    (w.pairQ v).pull ⊤ = P.pairCut w.x v.x (w.q.pull ⊤) (v.q.pull ⊤) := by
  rw [← pairQ_pull_prod]
  simp

@[implicit_reducible] def pair : P.Window R (X ×ₒ Y) where
  x := P.pair w.x v.x
  q := w.pairQ v
  bot := by rw [pairQ_pull_bot]; exact R.pair w.bot v.bot
  top := by rw [pairQ_pull_top]; exact R.pair w.top v.top

@[implicit_reducible] def restrict (q : X.Subquot Y)
    (hb : w.Reg (q.pull ⊥)) (ht : w.Reg (q.pull ⊤)) : P.Window R Y where
  x := w.x
  q := w.q.trans q
  bot := by rw [Subquot.trans_pull]; exact hb
  top := by rw [Subquot.trans_pull]; exact ht

@[implicit_reducible] def transport (e : Y ≅ₒ X) : P.Window R Y :=
  w.restrict (Subquot.iso e.symm) (by simp) (by simp)

@[implicit_reducible] def mono (f : Y ⟶ₒ X) (hf : Function.Injective f)
    (hr : w.Reg f.range) : P.Window R Y :=
  w.restrict (Subquot.mono f hf) (by simp) (by simpa)

@[implicit_reducible] def epi (f : X ⟶ₒ Y) (hf : Function.Surjective f)
    (hr : w.Reg f.ker) : P.Window R Y :=
  w.restrict (Subquot.epi f hf) (by simpa) (by simp)

@[implicit_reducible] def sub (U) (h : w.Reg U) : P.Window R U.sub :=
  w.mono U.incl U.incl_injective (by simpa)

@[implicit_reducible] def quot (U) (h : w.Reg U) : P.Window R U.quot :=
  w.epi U.proj U.proj_surjective (by simpa)

/-- The numerator of the window. -/
@[implicit_reducible] def span : P.Window R w.q.span where
  x := w.x
  q := Subquot.mono w.q.incl w.q.incl_injective
  bot := by rw [Subquot.mono_pull, Hom.map_bot]; exact R.bot _
  top := by
    rw [Subquot.mono_pull]
    simpa only [Subquot.pull, Hom.comap_top] using w.top

end Window

abbrev Domain.palette (R : P.Domain) : Palette G where
  Expr := Σ X, P.Window R X
  obj := Sigma.fst
  pair a b := ⟨_,a.2.pair b.2⟩
  pairIso _ _ := Iso.refl _

abbrev Window.expr (w : P.Window R X) : R.palette.Expr := ⟨X,w⟩

end Palette

open Palette
namespace Chart
variable [G.Full] (D : Chart P)

@[implicit_reducible] def domain : P.Domain where
  reg x := (D.d x).reg
  bot x := (D.d x).reg_bot
  top x := (D.d x).reg_top
  pair hx hy := (D.reg_pairCut ..).mpr ⟨hx,hy⟩

abbrev Win := D.domain.Win

variable {R : P.Domain} {X : G.Obj}

def window (h : R ≤ D.domain) (w : P.Window R X) : Degree X.Cut :=
  (D.d w.x).restrict w.q.pull (h _ _ w.bot) (h _ _ w.top) w.q.pull_inf w.q.pull_sup

abbrev wd (w : D.Win X) : Degree X.Cut := D.window le_rfl w

variable (h : R ≤ D.domain) (w : P.Window R X)

lemma reg_window (U) : (D.window h w).reg U ↔ (D.d w.x).reg (w.q.pull U) := Iff.rfl

lemma d_window {U} (hu : (D.d w.x).reg (w.q.pull U)) :
    (D.window h w).d U = (D.d w.x).d (w.q.pull U) - (D.d w.x).d (w.q.pull ⊥) :=
  (D.d w.x).d_restrict hu

lemma reg_wd (w : D.Win X) (U) : (D.wd w).reg U ↔ w.Reg U := Iff.rfl

end Chart
end OAI.NumberTheory.BSD

/-!
# Window chart

Axis, association, diagonal axioms for windows. Also paid-map descent:
a graph on windows, coming from a parent map, is evaluated on a relation
sup of a restricted graph and a vertical denominator, so its pole is
at most that of the parent.
-/

namespace OAI.NumberTheory.BSD
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj Palette
variable {G : Stage} {P : Palette G} {R : P.Domain} {X Y Z : G.Obj}

namespace Palette.Window
variable (w : R.Win X) (v : R.Win Y) (z : R.Win Z)

@[simp] lemma pair_x : (w.pair v).x = P.pair w.x v.x := rfl

lemma pair_r {a b} : (w.pair v).q.r a b ↔
    w.q.r (P.fst w.x v.x a) b.1 ∧ v.q.r (P.snd w.x v.x a) b.2 := by
  change (w.pairQ v).r a b ↔ _
  simp only [pairQ, Subquot.trans_r, Subquot.iso_r, exists_eq_left', Subquot.prod_r]
  rfl

@[simp] lemma pair_r_pack {a b c} : (w.pair v).q.r (P.pack _ _ a b) c ↔
    w.q.r a c.1 ∧ v.q.r b c.2 := by rw [pair_r, fst_pack, snd_pack]

lemma swap : (w.pair v).q.SqIso (v.pair w).q (P.swapIso _ _) (prodComm _ _) := by
  intro a b
  change P.obj (P.pair _ _) at a
  induction a using P.pairInduction
  rw [pair_r_pack, swapIso_pack, pair_r_pack]
  exact and_comm

lemma assoc : ((w.pair v).pair z).q.SqIso (w.pair (v.pair z)).q
    (P.assocIso _ _ _) (prodAssoc _ _ _) := by
  intro a b
  change P.obj (P.pair (P.pair _ _) _) at a
  induction a using P.pairInduction with
  | mk p _ =>
    induction p using P.pairInduction
    erw [pair_r_pack (w.pair v) z, pair_r_pack, assocIso_pack,
      pair_r_pack w (v.pair z), pair_r_pack]
    exact and_assoc

end Palette.Window

namespace Chart

variable [G.Full] (D : Chart P) (h : R ≤ D.domain)
variable (w : R.Win X) (v : R.Win Y)

lemma extd_window_add (U) :
    (D.window h w).extd U + (D.d w.x).extd (w.q.pull ⊥) =
    (D.d w.x).extd (w.q.pull U) := by
  by_cases hu : (D.d w.x).reg (w.q.pull U)
  · rw [(D.d w.x).extd_eq hu, (D.d w.x).extd_eq (h _ _ w.bot),
      (D.window h w).extd_eq ((D.reg_window ..).mpr hu), ← WithBot.coe_add,
      D.d_window h w hu, sub_add_cancel]
  · rw [(D.d w.x).extd_not hu,
      (D.window h w).extd_not (mt (D.reg_window ..).mp hu), WithBot.bot_add]

include h in
private lemma denom_ne : (D.d w.x).extd (w.q.pull ⊥) ≠ ⊥ :=
  (Degree.extd_ne_bot _).mpr (h _ _ w.bot)

lemma window_congr {e : P.obj w.x ≅ₒ P.obj v.x} {d : X ≅ₒ Y} (sq : w.q.SqIso v.q e d)
    (he : ∀ U, (D.d v.x).extd (e.cut U) = (D.d w.x).extd U)
    (U) : (D.window h v).extd (d.cut U) = (D.window h w).extd U := by
  have hb := he (w.q.pull ⊥)
  rw [sq.cut_pull, map_bot] at hb
  apply WithBot.add_right_cancel (denom_ne D h v)
  rw [extd_window_add, hb, extd_window_add, ← sq.cut_pull, he]

private lemma extd_window_pair_add (U) :
    (D.window h (w.pair v)).extd U + ((D.d w.x).extd (w.q.pull ⊥) +
      (D.d v.x).extd (v.q.pull ⊥)) =
    (D.paired w.x v.x).extd ((w.q.prod v.q).pull U) := by
  rw [← D.add, ← w.pairQ_pull_bot]
  change _ + (D.d (w.pair v).x).extd ((w.pair v).q.pull _) = _
  rw [D.extd_window_add]
  change (D.d (P.pair _ _)).extd ((w.pairQ v).pull _) = _
  rw [Window.pairQ, Subquot.trans_pull, Subquot.iso_pull]
  rfl

lemma extd_window_pair (U : X.Cut) (V : Y.Cut) :
    (D.window h (w.pair v)).extd (U.prod V) =
    (D.window h w).extd U + (D.window h v).extd V := by
  apply WithBot.add_right_cancel
    (WithBot.add_ne_bot.mpr ⟨denom_ne D h w,denom_ne D h v⟩)
  rw [extd_window_pair_add, Subquot.prod_pull_prod, paired_prod]
  symm
  rw [add_add_add_comm, extd_window_add, extd_window_add]

private lemma window_lower {f : P.obj w.x ⟶ₒ P.obj v.x} {g : X ⟶ₒ Y} {k : ℝ}
    (sq : w.q.Sq v.q f g) (hf : D.Paid w.x v.x f k) :
    (D.window h w).extd ⊤ ≤ (D.window h (w.pair v)).extd g.graph + k := by
  apply WithBot.le_of_add_le_add_right
    (WithBot.add_ne_bot.mpr ⟨denom_ne D h w,denom_ne D h v⟩)
  rw [← add_assoc, extd_window_add, add_right_comm _ (k : WithBot ℝ), extd_window_pair_add]
  have hi : f.graphOn (w.q.pull ⊤) ⊓ Cut.prod ⊥ (v.q.pull ⊥) = ⊥ := by
    apply bot_unique
    rintro ⟨a,b⟩
    simp only [Cut.mem_inf, Hom.mem_graphOn, Cut.mem_prod, Cut.mem_bot]
    rintro ⟨⟨-,rfl⟩,rfl,-⟩
    exact Prod.ext rfl (map_zero f)
  have hs := (D.paired w.x v.x).supermod_extd (f.graphOn (w.q.pull ⊤))
      (Cut.prod ⊥ (v.q.pull ⊥))
  rw [hi, ← sq.pull_graph, paired_prod, Degree.extd_bot, Degree.extd_bot,
    zero_add, zero_add] at hs
  apply le_trans (add_le_add (hf.extd_graphOn _) le_rfl)
  rw [add_right_comm]
  exact add_le_add hs le_rfl

/-- Graph upper bound before the pairing is known to be part of a chart. -/
lemma graph_upper {A : Degree X.Cut} {B : Degree Y.Cut} {C : Degree (X ×ₒ Y).Cut}
    (hp : ∀ (U : X.Cut) (V : Y.Cut), C.extd (U.prod V) = A.extd U + B.extd V)
    (g : X ⟶ₒ Y) :
    C.extd g.graph ≤ A.extd ⊤ := by
  have hi : g.graph ⊓ Cut.prod ⊥ ⊤ = ⊥ := by
    apply bot_unique
    rintro ⟨a,b⟩
    simp only [Cut.mem_inf, Hom.mem_graph, Cut.mem_prod, Cut.mem_bot]
    rintro ⟨rfl,rfl,-⟩
    exact Prod.ext rfl (map_zero g)
  have hs : g.graph ⊔ Cut.prod ⊥ ⊤ = Cut.prod ⊤ ⊤ := by
    refine le_antisymm (by simp) ?_
    rintro ⟨a,b⟩ -
    exact Cut.mem_sup.mpr ⟨(a,g a),rfl,(0,b - g a),⟨rfl,trivial⟩,
      Prod.ext (add_zero _) (add_sub_cancel ..)⟩
  have h := C.supermod_extd g.graph (Cut.prod ⊥ ⊤)
  rw [hi, hs, hp, hp, Degree.extd_bot, Degree.extd_bot, zero_add, zero_add] at h
  exact WithBot.le_of_add_le_add_right (by simp) h

lemma extd_window_diag :
    (D.window h (w.pair w)).extd X.id.graph = (D.window h w).extd ⊤ := by
  refine le_antisymm (graph_upper (D.extd_window_pair h w w) _) ?_
  simpa using window_lower D h w w (g := X.id) (fun _ _ hp => hp)
    (D.integral_id _).paid

omit [G.Full] in
private lemma rev (a b : R.palette.Expr) :
    (R.palette.pairIso a b).symm = Iso.refl (a.1 ×ₒ b.1) :=
  Iso.ext fun p => (Iso.refl _).symm_apply_apply p

def windows : Chart R.palette where
  d a := D.window h a.2
  add a b U V := by
    rw [pairCut, rev, Iso.cut_refl]
    exact D.extd_window_pair h a.2 b.2 U V
  diag a := by
    rw [graph, rev, Iso.cut_refl]
    exact D.extd_window_diag h a.2
  swap a b U := by
    rw [swapIso, rev]
    exact D.window_congr h _ _ (a.2.swap b.2) (D.swap _ _) U
  assoc a b c U := by
    rw [assocIso, rev, rev]
    exact D.window_congr h _ _ (a.2.assoc b.2 c.2) (D.assoc _ _ _) U

abbrev win : Chart D.domain.palette := D.windows le_rfl

lemma windows_d : (D.windows h).d w.expr = D.window h w := rfl

lemma windows_paired :
    (D.windows h).paired w.expr v.expr = D.window h (w.pair v) := by
  apply Degree.extd_ext
  intro U
  rw [paired, Degree.extd_pull, rev, Iso.cut_refl]
  rfl

variable {D}

lemma Paid.window {f : P.obj w.x ⟶ₒ P.obj v.x} {g : X ⟶ₒ Y} {k : ℝ}
    (hf : D.Paid w.x v.x f k) (sq : w.q.Sq v.q f g) :
    (D.windows h).Paid w.expr v.expr g k := by
  rw [Paid, windows_paired, windows_d]
  exact window_lower D h w v sq hf

lemma Integral.window {f : P.obj w.x ⟶ₒ P.obj v.x} {g : X ⟶ₒ Y}
    (hf : D.Integral w.x v.x f) (sq : w.q.Sq v.q f g) :
    (D.windows h).Integral w.expr v.expr g :=
  (hf.paid.window h w v sq).integral

lemma Isom.window {e : P.obj w.x ≅ₒ P.obj v.x} {d : X ≅ₒ Y}
    (he : D.Isom w.x v.x e) (sq : w.q.SqIso v.q e d) :
    (D.windows h).Isom w.expr v.expr d :=
  ⟨he.hom.window h w v sq.hom, he.symm_hom.window h v w sq.symm.hom⟩

lemma Closed.window (hc : D.Closed) : (D.window h w).Closed :=
  (hc _).restrict w.q.continuous_pull

lemma Closed.windows (hc : D.Closed) : (D.windows h).Closed :=
  fun a => hc.window h a.2

end Chart
end OAI.NumberTheory.BSD

/-!
# Using the window constructors

* `full` embeds the original palette; integrality and poles preserved
  and reflected.
* `transport` is an isometry.
* `mono` gives a saturated subobject; `epi` a strict quotient.
* `span` inserts the entire numerator with saturated inclusion and strict
  quotient maps.
-/

namespace OAI.NumberTheory.BSD
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj Palette

variable {G : Stage} {P : Palette G} {R : P.Domain} {X Y : G.Obj}

namespace Palette.Window
variable (w : R.Win X)

-- Be careful with `simp` on `w.x` due to occurrences as dependent arguments.

lemma full_q (x : P.Expr) : (full R x).q = Subquot.refl (P.obj x) := rfl

lemma restrict_q (q : X.Subquot Y) (hb ht) :
    (w.restrict q hb ht).q = w.q.trans q := rfl

@[simp] lemma restrict_reg (q : X.Subquot Y) (hb ht U) :
    (w.restrict q hb ht).Reg U ↔ w.Reg (q.pull U) := by
  change R.reg w.x ((w.q.trans q).pull U) ↔ _
  rw [Subquot.trans_pull]
  rfl

@[simp] lemma full_reg (x : P.Expr) (U) :
    (full R x).Reg U ↔ R.reg x U := by
  change R.reg x ((Subquot.refl _).pull U) ↔ _
  rw [Subquot.refl_pull]

@[simp] lemma mono_reg (f : Y ⟶ₒ X) (hf hr U) :
    (w.mono f hf hr).Reg U ↔ w.Reg (f.map U) := by
  simp [mono]

@[simp] lemma epi_reg (f : X ⟶ₒ Y) (hf hr U) :
    (w.epi f hf hr).Reg U ↔ w.Reg (f.comap U) := by
  simp [epi]

@[simp] lemma mono_r (f : Y ⟶ₒ X) (hf hr) {a y} :
    (w.mono f hf hr).q.r a y ↔ w.q.r a (f y) := by
  change (w.q.trans (Subquot.mono f hf)).r a y ↔ _
  simp [Subquot.trans_r]

lemma epi_r (f : X ⟶ₒ Y) (hf hr) {a y} :
    (w.epi f hf hr).q.r a y ↔ ∃ x, w.q.r a x ∧ f x = y := Iff.rfl

@[simp] lemma transport_r (e : Y ≅ₒ X) {a y} :
    (w.transport e).q.r a y ↔ w.q.r a (e y) := by
  change (w.q.trans (Subquot.iso e.symm)).r a y ↔ _
  have h (x) : e.symm x = y ↔ x = e y := by
    rw [← e.injective.eq_iff, e.apply_symm_apply]
  simp [Subquot.trans_r, h]

@[simp] lemma span_r {a x} :
    w.span.q.r a x ↔ w.q.incl x = a := Iff.rfl

lemma sqIso_transport (e : Y ≅ₒ X) :
    (w.transport e).q.SqIso w.q (Iso.refl _) e :=
  fun _ _ => transport_r w e

end Palette.Window

namespace Chart
variable [G.Full] (D : Chart P) (h : R ≤ D.domain)
variable (w : R.Win X)

lemma isom_transport (e : Y ≅ₒ X) :
    (D.windows h).Isom (w.transport e).expr w.expr e :=
  (D.isom_refl _).window h (w.transport e) w (w.sqIso_transport e)

lemma window_full (x : P.Expr) :
    D.window h (.full R x) = D.d x := by
  apply Degree.extd_ext
  intro U
  have hu := D.extd_window_add h (Window.full R x) U
  change _ + (D.d x).extd ((Subquot.refl _).pull _) =
    (D.d x).extd ((Subquot.refl _).pull _) at hu
  simpa using hu

lemma windows_paired_full (x y : P.Expr) :
    (D.windows h).paired (Window.full R x).expr (Window.full R y).expr = D.paired x y := by
  rw [windows_paired]
  let w := (Window.full R x).pair (Window.full R y)
  have hq : w.q = Subquot.iso (P.pairIso x y) := by
    apply Subquot.ext
    intro a b
    rw [Window.pair_r, Subquot.iso_r]
    exact Prod.ext_iff.symm
  apply Degree.extd_ext
  intro U
  have hu := D.extd_window_add h w U
  rw [hq] at hu
  simp only [Subquot.iso_pull, map_bot, Degree.extd_bot, add_zero] at hu
  exact hu

lemma paid_full {x y : P.Expr} {f k} :
    (D.windows h).Paid (Window.full R x).expr (Window.full R y).expr f k ↔
      D.Paid x y f k := by
  rw [Paid, Paid, windows_paired_full, windows_d, window_full]

lemma integral_full {x y : P.Expr} {f} :
    (D.windows h).Integral (Window.full R x).expr (Window.full R y).expr f ↔
      D.Integral x y f := by
  rw [← paid_zero_iff, paid_full, paid_zero_iff]

lemma restrict_extd (q : X.Subquot Y) (hb ht U) :
    (D.window h (w.restrict q hb ht)).extd U + (D.window h w).extd (q.pull ⊥) =
    (D.window h w).extd (q.pull U) := by
  apply WithBot.add_right_cancel (show (D.d w.x).extd (w.q.pull ⊥) ≠ ⊥ from
    (Degree.extd_ne_bot _).mpr (h _ _ w.bot))
  rw [add_assoc, D.extd_window_add, D.extd_window_add,
    ← Subquot.trans_pull, ← Subquot.trans_pull]
  exact D.extd_window_add h (w.restrict q hb ht) U

lemma satMono_mono (f : Y ⟶ₒ X) (hf hr) :
    (D.windows h).SatMono (w.mono f hf hr).expr w.expr f := by
  refine ⟨(D.integral_id _).window h (w.mono f hf hr) w ?_,hf,?_⟩
  · exact fun _ _ => (w.mono_r f hf hr).mp
  · unfold Window.mono
    rw [windows_d, windows_d]
    simpa using D.restrict_extd h w (Subquot.mono f hf) (by simp) (by simpa) ⊤

lemma strictEpi_epi (f : X ⟶ₒ Y) (hf hr) :
    (D.windows h).StrictEpi w.expr (w.epi f hf hr).expr f := by
  refine ⟨(D.integral_id _).window h w (w.epi f hf hr) ?_,hf,?_⟩
  · exact fun _ _ h0 => (w.epi_r f hf hr).mpr ⟨_,h0,rfl⟩
  · unfold Window.epi
    rw [windows_d, windows_d, add_comm]
    symm
    simpa using D.restrict_extd h w (Subquot.epi f hf) (by simpa) (by simp) ⊤

lemma satMono_sub (U) (hr) :
    (D.windows h).SatMono (w.sub U hr).expr w.expr U.incl := by
  unfold Window.sub
  exact D.satMono_mono h w _ _ _

lemma strictEpi_quot (U) (hr) :
    (D.windows h).StrictEpi w.expr (w.quot U hr).expr U.proj := by
  unfold Window.quot
  exact D.strictEpi_epi h w _ _ _

end Chart

namespace Palette.Window

lemma ext {w v : R.Win X} (hx : w.x = v.x) (hq : w.q ≍ v.q) : w = v := by
  cases w
  cases v
  cases hx
  cases hq
  rfl

variable (w : R.Win X)

lemma full_restrict :
    (full R w.x).restrict w.q (by simpa using w.bot) (by simpa using w.top) = w := by
  refine ext rfl ?_
  apply heq_of_eq
  change (Subquot.refl _).trans w.q = w.q
  apply Subquot.ext
  intros
  simp [Subquot.trans_r]

lemma span_eq : w.span =
    (full R w.x).mono w.q.incl w.q.incl_injective (by
      rw [full_reg]; simpa [Subquot.pull] using w.top) :=
  w.span.full_restrict.symm

lemma reg_span_ker : w.span.Reg w.q.proj.ker := by
  change R.reg w.x ((Subquot.mono _ w.q.incl_injective).pull _)
  rw [Subquot.mono_pull]
  exact w.bot

lemma span_epi :
    w.span.epi w.q.proj w.q.proj_surjective w.reg_span_ker = w := by
  refine ext rfl ?_
  exact heq_of_eq w.q.ofSpan_self

end Palette.Window

namespace Chart
variable [G.Full] (D : Chart P) (h : R ≤ D.domain) (w : R.Win X)

lemma satMono_span :
    (D.windows h).SatMono w.span.expr (Window.full R w.x).expr w.q.incl := by
  rw [w.span_eq]
  apply D.satMono_mono

lemma strictEpi_span :
    (D.windows h).StrictEpi w.span.expr w.expr w.q.proj := by
  have := D.strictEpi_epi h w.span w.q.proj w.q.proj_surjective w.reg_span_ker
  rwa [w.span_epi] at this

end Chart
end OAI.NumberTheory.BSD
