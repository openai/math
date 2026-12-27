module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Negative.Exposure
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Camera.Drop
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Emit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Up.UpSat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Towers
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spoke.Seam

/-!
# Installing the ledger at a rational local node

This is a station-free requirement, besides the compatibility with
the root place projection. See `Installation`. We also deduce
from that compatibility an evaluation criterion for cochains
and transports; the next files apply it for a station and implement
the absolute lift.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Absolute

open Common P2 Raw SharedCat Mobile
open scoped Cut Classical FastTower FastRoll

variable {C : P4.Context} {J : Finset ℝ} {p : Nat.Primes} {I : Type}
variable {s t : Faces J} {W : Coloring}

/-- Mode of local calculation. -/
inductive Mode
  | disc | laur

abbrev here (p : Nat.Primes) := Place.finite (ratPlace p)

@[reducible] def Mode.node (p : Nat.Primes) : Mode → Node
  | .disc => .disc p
  | .laur => .laur (here p)

@[reducible] def Mode.switch : Mode → Prop
  | .disc => False
  | .laur => True

/-- Set for the installation. -/
structure Bench (C : P4.Context) (J : Finset ℝ) (p : Nat.Primes) where
  mode : Mode
  alive : (J : Set ℝ) ⊆ C.model.axes

namespace Bench
variable (u : Bench C J p)

abbrev n := u.mode.node p
abbrev τ := u.mode.switch

lemma stage : Stars.Stage (u.n.base C.model.axes) (Phase.period p) (u.n.Ok C.model.axes) := by
  unfold n
  cases u.mode
  · exact .short _ (Phase.period_pos p)
  · exact .long _ (Phase.period_pos p)

/-- Concrete star geometry for lifting. -/
abbrev shop : Atelier J p where
  n := u.n
  live := C.model.axes
  alive := u.alive
  stage := u.stage
  seam a i := (a.val.spoke i).seam
  ok _ _ := ⟨P4.Spoke.seam_nonneg _,P4.Spoke.compact _⟩
  val a i z := ((show Wheel C u.n from a).valid.spoke i).apply z

abbrev allows := u.shop.Allows
abbrev Key := u.shop.Key

end Bench

/-- Root paint lying over the color in a tile, up to decomposition. -/
def Shown (n : Node) (a : Tile p W) (g : G) : Prop :=
  ∃ d ∈ n.dec, W.paint (g * d) = a.color

/-- Selector arrow for a root window. -/
def glint (n : Node) (M : FAb) (a : Tile p W) (i : ℝ) (x : Paint) : M ⟶ M :=
  if Shown n a (x i) then 𝟙 _ else 0

variable {u : Bench C J p} {M : FAb} {D : Sheet C}

/-- Regard as a raw wheel. -/
abbrev item (A : u.Key s) : Wheel C u.n := A.wheel

abbrev tray (D : Sheet C) (M : FAb) (A : u.Key s) :=
  (D.V (item A)).obj M

abbrev pass (D : Sheet C) (M : FAb) {A : u.Key s} {B : u.Key t} (h : item A ≤ item B) :
    tray D M A ⟶ tray D M B :=
  (Raw.move (le_refl D) le_rfl (a := item A) (b := item B) h).app M

variable [Fintype I]

abbrev Specimen (u : Bench C J p) (D : Sheet C) (M : FAb) (I : Type) [Fintype I] :=
  Negative J I p u.τ (D.W.obj M.obj)

/-- A calibrated example. -/
structure Installation (N : Specimen u D M I) where
  ok : N.Ok
  set : End M →* N.B.Op
  unit (f : End M) :
    N.unit.hom ≫ ((set f).roll u.τ).app blankRow N.D = D.W.map f.hom ≫ N.unit.hom
  chart {s : Faces J} (A : u.Key s) : N.camera.Chart A (tray D M A)
  unit_bar {s : Faces J} (A : u.Key s) :
    N.entry (N.full s) ≫ (chart A).bar = D.tap (item A) M
  bar_natural {s t : Faces J} {A : u.Key s} {B : u.Key t} (h : item A ≤ item B) :
    (chart A).bar ≫ pass D M h = N.r (N.full_mono h.1) ≫ (chart B).bar
  bar_op {s : Faces J} (A : u.Key s) (f : End M) :
    (chart A).bar ≫ (D.V (item A)).map f =
      ((set f).roll u.τ).app (N.full s) N.D ≫ (chart A).bar
  filter {s : Faces J} (A : u.Key s) {W : Coloring} (w : u.allows W) (a : ℝ → Tile p W) :
    D.act (item A) (glint u.n M (a (prong s)) (prong s)) ≫
      (chart A).proj (tag s a) = (chart A).proj (tag s a)

section
variable {n : Node} (w : n.Hue W.paint) (a : Tile p W)
include w

lemma shown_hue : n.Hue (Shown n a) := by
  have e : Shown n a = fun g => ∃ d ∈ n.dec, W.paint g * W.paint d = a.color := by
    funext g; simp only [Shown,map_mul]
  rw [e]; exact w.map (fun c => ∃ d ∈ n.dec, c * W.paint d = a.color)

omit w in
lemma shown_right (g : G) {d : G} (hd : d ∈ n.dec) :
    Shown n a g = Shown n a (g*d) := by
  apply propext
  constructor
  · rintro ⟨x,hx,h⟩
    exact ⟨d⁻¹*x,n.dec.mul_mem (n.dec.inv_mem hd) hx,by rwa [mul_assoc,mul_inv_cancel_left]⟩
  · rintro ⟨x,hx,h⟩
    exact ⟨d*x,n.dec.mul_mem hd hx,by rwa [← mul_assoc]⟩

lemma label_glint (M : FAb) {F : Finset ℝ} {i : ℝ} (hi : i ∈ F) :
    n.Label F (glint n M a i) := by
  have : n.Label F (fun x => Shown n a (x i)) := by
    refine ⟨(shown_hue w a).lc.comp_continuous (continuous_paint i),?_⟩
    rintro x y ⟨d,hd,h⟩
    exact (shown_right a _ hd).trans ((shown_hue w a).eq_of (h i hi))
  exact this.map (fun p => if p then 𝟙 _ else 0)
end

namespace Installation
variable {N : Specimen u D M I} (K : Installation N)

variable (A : u.Key s) (w : u.allows W) (a : ℝ → Tile p W)

attribute [reassoc] unit_bar bar_natural bar_op

include w

lemma act_proj {f g : Paint → (M ⟶ M)}
    (hf : u.n.Label s.val f) (hg : u.n.Label s.val g)
    (e : ∀ x, Raw.Good A.star x → Shown u.n (a (prong s)) (x (prong s)) → f x = g x) :
    D.act (item A) f ≫ (K.chart A).proj (tag s a) =
      D.act (item A) g ≫ (K.chart A).proj (tag s a) := by
  have h := label_glint w (a (prong s)) M (prong_mem s)
  rw [← K.filter A w a, D.act_act_assoc (item A) hf h, D.act_act_assoc (item A) hg h]
  congr 1
  refine D.act_ext (item A) (hf.zip h (· ≫ ·)) (hg.zip h (· ≫ ·)) (fun x hx => ?_)
  unfold glint
  split_ifs with hn
  · rw [e x hx hn]
  · rw [comp_zero,comp_zero]

lemma pulse_proj {f g : Paint → M.obj}
    (hf : u.n.Label s.val f) (hg : u.n.Label s.val g)
    (e : ∀ x, Raw.Good A.star x → Shown u.n (a (prong s)) (x (prong s)) → f x = g x) :
    D.pulse (item A) M f ≫ (K.chart A).proj (tag s a) =
      D.pulse (item A) M g ≫ (K.chart A).proj (tag s a) := by
  have h := label_glint w (a (prong s)) M (prong_mem s)
  rw [← K.filter A w a, D.pulse_act_assoc (item A) hf h, D.pulse_act_assoc (item A) hg h]
  congr 1
  refine D.pulse_ext (item A) (hf.zip h (fun x j => j.hom x))
    (hg.zip h (fun x j => j.hom x)) (fun x hx => ?_)
  unfold glint
  split_ifs with hn
  · rw [e x hx hn]
  · rfl

omit w in
@[reassoc] lemma bar_mark (g : End M) :
    (K.chart A).bar ≫ (D.V (item A)).map g = (K.chart A).mark (K.set g) := by
  rw [K.bar_op, Camera.Chart.mark]
  change _ = N.fire (K.set g) le_rfl ≫ _
  rw [Negative.fire,
    show N.r (le_refl (N.full s)) = 𝟙 _ from N.roll.tr_id ..,Category.comp_id]

lemma travel_proj {f : Paint → (M ⟶ M)}
    {B : u.Key t} {β : Tag p W s} (ha : β.Covers a) (h : item B ≤ item A)
    (hf : u.n.Label s.val f) (g : End M)
    (e : ∀ x, Raw.Good A.star x → Shown u.n (a (prong s)) (x (prong s)) → f x = g) :
    (K.chart B).Travels (K.chart A) h.1 β
      (pass D M h ≫ D.act (item A) f) (K.set g) := by
  have et : β = tag s a := Tag.ext (fun i hi =>
    (ha i hi).trans (Tag.covers s a i hi).symm)
  rw [Camera.Chart.Travels,et,Category.assoc,
    K.act_proj A w a hf (.const g) e,Sheet.act_const,
    K.bar_natural_assoc,K.bar_mark_assoc,Camera.Chart.mark,
    Category.assoc,N.camera.r_fire_assoc]

lemma emit_proj {X : ModuleCat.{0} ℤ} {f : Paint → (X ⟶ M.obj)}
    (hf : ∀ x, u.n.Label s.val (fun t => f t x))
    (x : X) (m : M.obj) (g : End M)
    (e : ∀ y, Raw.Good A.star y → Shown u.n (a (prong s)) (y (prong s)) → f y x = g.hom m) :
    EW.gen D.W x ≫ D.emit (item A) M f ≫ (K.chart A).proj (tag s a) =
      EW.gen D.W m ≫ N.entry (N.full s) ≫ (K.chart A).mark (K.set g) ≫
        (K.chart A).proj (tag s a) := by
  rw [D.gen_emit_assoc (item A) hf,
    K.pulse_proj A w a (hf x) (.const (g.hom m)) e, D.pulse_const,
    ← K.bar_mark_assoc, K.unit_bar_assoc, ← EW.gen_map, Category.assoc,
    Category.assoc,D.map_tap_assoc]

end Installation

end BSD.P3.Absolute

end OAI.NumberTheory.BirchSwinnertonDyer
