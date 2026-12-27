module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Motion.Ride
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ReadDress
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.PlotsRect
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TreeWirePlay



@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Motion.Exhibit
open _root_.CategoryTheory CategoryTheory Rect SharedCat

variable {B : Basin} {Ω : Set ℝ} {d J : Type} [Fintype d] [LinearOrder d]
    (e : Exhibit B Ω d J)

abbrev leaf (j) := (e.D j).leaf (e.std j)

abbrev lamp (j) := (e.leaf j).lampDress

def blank : Coupon e.z e.lamp where
  t := plainTray 1
  D := 0
  top := Desk.top_zero _
  voice := Desk.voice_one
  cuts _ h := (List.not_mem_nil h).elim
  valid j := (e.leaf j).valid_lampDress
  subset := e.live_all
  addr j := by
    let v := fun i => P2.Ctrl.const budget.u ((e.r j).base i)
    have a := (e.z.W.plots_of_eq (d := v) (fun _ => (e.leaf j).plain)
      (fun _ => e.live_all j) (fun _ => e.placed j)).addr ()
    have eq : e.z.boxAt (plainTray 1) 0 j = e.z.W.rectBox v :=
      WX.Box.ext rfl rfl (by
        change seat d ((e.r j).posn 0) = LegTwist.rectangle v
        rw [Desk.Scale.posn_def, map_zero, add_zero]
        exact seat_rect _)
    rw [eq]
    exact a

variable (P : Pen e.z)

abbrev paperTouch : Touch P e.paper :=
  e.blank.touch P

lemma inherit_scalar {C : Context} {X : Ribbon} {a : Cap} {w}
    (h : ((X.tag w).wide C).High a) :
    ((X.tag 1).wide C).High a := by
  rw [Ribbon.wide_high] at *
  have m : (X.tag 1).margin C = 0 := by simp [Ribbon.margin]
  refine LE.le.trans ?_ h
  exact sub_le_sub_right (add_le_add_left (m.le.trans ((X.tag w).margin_nonneg C)) _) _

variable {p : Site} {s : p.cfg.Plays} {a : PVec p.cfg} {c : ℝ}

abbrev simple (s : Rect.Scene) (j) := ((e.D j).loom s).tag 1

omit [LinearOrder d] in
lemma grant (hs : e.Has s) (j) : (e.leaf j).Grants (e.simple s j) :=
  ⟨((e.D j).loom_valid (e.here hs)).tag 1, rfl, rfl⟩

abbrev Lit (s : p.cfg.Plays) (a : PVec p.cfg) :=
  ∀ j, ((e.simple s j).wide B.toContext).High (e.pole s.val.root a j)

lemma lit {Y} (y : p.Admits Y) (hs : e.Has s) (ha : (bill B p).High s c a) :
    e.Lit s a :=
  fun j => inherit_scalar (w := e.tone s Y c j) ((e.car y hs ha).high j)

abbrev wagon (hs : e.Has s) (ha : e.Lit s a) :
    Mount e.z (e.pose hs) (e.simple s) (e.pole s.val.root a) :=
  (e.soloUnit hs).mount (e.moves_pole (e.r_focus hs) a) ha

omit [LinearOrder d] in
lemma pole_nn (nn : 0 ≤ a) (x) (j) : 0 ≤ e.pole x a j := by
  unfold pole
  rw [← (e.D j).toLens.pole_zero p.S x, Lens.pole_le_pole]
  exact nn

open scoped Entries

abbrev sparks (h : e.Lit s a) (nn : 0 ≤ a) :
    e.paper ⟶ cash (cargos B.toContext (e.simple s) (e.pole s.val.root a)) :=

  fun j => (payQ _).map (((e.leaf j).spark (e.simple s j)).app
    (h j) (((e.leaf j).spark_bound _).mono (e.pole_nn nn _ j)))

lemma ok_sparks (hs : e.Has s) (ha : e.Lit s a) (nn : 0 ≤ a) :
    (e.paperTouch P).OK ((e.wagon hs ha).touch P) (e.sparks ha nn) :=
  (e.blank.ok_res (e.wagon hs ha).toCoupon P (fun j =>
    (e.grant hs j).refines_E (e.pole_nn nn _ j))).of_eq (fun j =>
      congrArg (payQ _).map (P3.Raw.Sheet.spark_app (e.grant hs j)
        (ha j) (e.pole_nn nn _ j)).symm)

theorem ok_white {M} (W : Canvas.Swatch p M) (hs : e.Has s)
    (ha : (bill B p).High s c a) (nn : 0 ≤ a) :
    (e.paperTouch P).OK (e.light P W.unit hs ha) (e.white W hs ha nn) := by
  have lit := e.lit W.unit hs ha
  have r (j) := (Ribbon.unitIn_fits
    ((e.D j).loom_valid (e.here hs)) ((e.D j).cut s.val.root c)).refl
      (e.pole s.val.root a j)
  have inUnit := Mount.unary
    (u := fun _ => 1) (v := e.tone s .unit c) (X := fun j => (e.D j).loom s)
    (e.wagon hs lit) (e.car W.unit hs ha) P (f := fun _ => Ribbon.align .one .one)
    (fun j => Ribbon.unitIn_unary ((e.D j).cut s.val.root c))
    (fun _ => Ribbon.unit_eqv _) (fun _ => le_rfl) r
    (literalLogo d (Ribbon.align .one .one)) (fun _ => rfl)
  refine ((e.ok_sparks P hs lit nn).comp inUnit).of_eq (fun j => ?_)
  have spark := ((e.leaf j).spark_bound (e.simple s j)).mono (e.pole_nn nn s.val.root j)
  have b := spark.map (r j)
  have split := Wide.Global.map_app (lit j) ((e.car W.unit hs ha).high j) spark (r j)
  exact ((payQ _).map_comp _ _).symm.trans
    ((congrArg (payQ _).map split.symm).trans
      ((e.D j).white_app_integral (e.std j) W (e.high j hs ha) b).symm)

end BSD.P4.Motion.Exhibit

namespace BSD.P4.Motion
open _root_.CategoryTheory CategoryTheory

section
open Log
open scoped Entries

variable {C : Context} {d J : Type} [Fintype d] [LinearOrder d]
    {z : Plot C d J} {P : Pen z}
    {X Y Z : Sheets C J}
    {x : Touch P X} {y : Touch P Y} {w : Touch P Z}

lemma Touch.OK.ratio {f : X ⟶ Z} {g : Y ⟶ Z} (h : x.OK w f) (k : y.OK w g)
    {u : X ⟶ Y} (iso : ∀ j, IsoOver z.R (g j))
    (eq : ∀ j, u j ≫ g j = f j) : x.OK y u := by
  have inst (j) := (iso j).isIso
  have i : z.Admits (fun j => asIso (g j)) := ⟨k.over, fun j => (iso j).backwards⟩
  have kinv : w.OK y (fun j => inv (g j)) :=
    ⟨i.2, Seal.OK.inv (e := z.audible _ _ i) P.mirror.toScene k.wax⟩
  exact (h.comp kinv).of_eq (fun j => show f j ≫ inv (g j) = u j by simp [← eq j])

end

section
open Log

variable {C : Context} {W : WX C} {x y : W.Box} {X Y : W.α → Dress C}

lemma pay_iso (hx : x.Captures X) (hy : y.Captures Y) (r : x.Refines y)
    (iso : IsIso r.hom) (g : Glass C.R) (i) :
    IsoOver (g.live (W.support i)) (g.push.map ((X i).res (Y i))) := by
  let l := hx.lifts_res hy r
  have := l.vpIsIso
  let b := (g.pushVP W).map l.hom
  have : IsIso b := by unfold b; infer_instance
  change IsoOver _ ((VP.eval i).map b)
  refine ⟨inferInstance, b.over i, ?_⟩
  rw [← Functor.map_inv]
  exact (inv b).over i
end

structure Through {C : Context} (g : Glass C.R) (S : Subring g.K)
    (X Y Z : Dress C) (f : X.raw ⟶ Y.raw) : Prop where
  left : X.cell.Refines Z.cell
  right : Y.cell.Refines Z.cell
  iso : Log.IsoOver S (g.push.map (Y.res Z))
  ratio : f ≫ Y.res Z = X.res Z

section
variable {C : Context} {W : WX C} {x : W.WireBox} {X : W.α → TreeWire C}
    (h : x.Records X)

include h

lemma readCap (v : W.Plc) (k l : W.Depth) (a : W.Cap) :
    (x.readBox v k l a).Captures (fun i => (X i).readDress C (v i) (k i) (l i) (a i)) :=
  h.toShows.readDress h.valid (fun i => (h.wires i).1) v k l a

lemma through (g : Glass C.R) (v : W.Plc) (k l : W.Depth) (a : W.Cap)
    (hk : k ≤ -v.get a) (i) (ha : (X i).High (a i)) :
    Through g (g.live (W.support i))
      ((X i).dressE (a i)) ((X i).dressB (v i) (k i) (l i))
      ((X i).readDress C (v i) (k i) (l i) (a i))
      ((X i).wide.read (v i) (l i) ha (hk i)) := by
  let e := h.seesE a i ha
  let b := h.seesB v k l i
  let t := (readCap h v k l a).sees i
  let p := x.refines_readE v k l a
  let q := x.refines_readB v k l a
  refine ⟨e.refines t p, b.refines t q,
    pay_iso (h.capturesB ..) (readCap h ..) q (h.valid.iso_readB v l hk) _ _, ?_⟩
  rw [← h.send_read v l hk i ha, ← b.send_res t q, ← e.send_res t p]
  exact (e.send_comp b t _ _).symm.trans (congrArg _ (h.valid.read_sup v l hk))

end

open Rect P2 SharedCat
open scoped Entries

namespace Exhibit

variable {B : Basin} {Ω : Set ℝ} {d J : Type} [Fintype d] [LinearOrder d]
    (e : Exhibit B Ω d J) {s : Rect.Scene}

abbrev plc (v : Place ℚ) : Places budget.u := Places.const _ v
abbrev dep (l : ℝ) := Ctrl.const budget.u l

structure Beam where
  v : Place ℚ
  t : SharedCat.Cut ℝ
  l : J → ℝ
  scales (j) : l j = (e.r j).s * t.val

variable {e}

namespace Beam

variable (b : e.Beam) (h : e.Sight s) (j : J)

abbrev length (j) := dep (b.l j)
abbrev place := plc b.v
abbrev dur (j) := b.length j - 0

abbrev pole : Cap := Finsupp.single b.v b.t.val

omit [Fintype d] [LinearOrder d] in
lemma nn : 0 ≤ b.pole := Finsupp.single_nonneg.mpr b.t.2

omit [Fintype d] [LinearOrder d] in
lemma day : 0 ≤ b.dur j := sub_nonneg.mpr (fun _ =>
  show 0 ≤ b.l j from (b.scales j).symm ▸ mul_nonneg (e.r j).pos.le b.t.2)

abbrev pin : Cut (TT d) :=
  LegTwist.pinCut (e.root h)
    ⟨P2.Pole.uniform b.pole, by simpa [pole] using smul_nonneg b.t.2 (P2.Pole.atBase_nonneg b.v)⟩

lemma tooth : e.z.l.Tooth (b.pin h) := .pin (e.r_active h) _

lemma pin_eq :
    (e.z.l.posn j).cut (b.pin h) =
      e.z.W.pin (e.root h) b.place (b.dur j) := by
  apply Subtype.ext
  rw [WX.coe_pin, sup_eq_left.mpr (b.day j)]
  refine e.tack_lin (a := b.pole) j _ (fun _ => ?_)
  unfold dur pole
  rw [sub_zero, Places.single_apply, Finsupp.smul_single]
  exact congrArg _ (b.scales j)

variable {h} (r : e.Role h)

abbrev tray : Tray d :=
  ⟨r.voice, b.pin h :: e.spurs h⟩

variable {a : Cap} {A : J → Cap} (m : e.Moves a A)

include m in
lemma boxR :
    e.z.boxAt (b.tray r) (tack (e.root h) a) j =
      (r.lay j).wireBox.boxR b.place (cap (A j)) (b.dur j) := by
  show (e.z.boxAt r.tray _ _).cut ((e.z.l.posn j).cut (b.pin h)) = _
  rw [pin_eq, r.boxE m]
  rfl

lemma boxB :
    e.z.boxAt (b.tray r) (tack (e.root h) 0) j =
      (r.lay j).wireBox.boxB b.place 0 (b.length j) := by
  rw [b.boxR j r e.moves_zero]
  unfold WX.WireBox.boxB
  rw [neg_zero, Places.single_zero]
  rfl

include m in
lemma readBox (nn : 0 ≤ A j) :
    e.z.boxAt (b.tray r) (tack (e.root h) a) j =
      (r.lay j).wireBox.readBox b.place 0 (b.length j) (cap (A j)) := by
  rw [b.boxR j r m]
  unfold WX.WireBox.readBox
  have hh : 0 ≤ cap (A j) := fun _ => nn
  rw [neg_zero, Places.single_zero, sup_eq_left.mpr hh]

abbrev film (r : e.Role h) (j) :=
  ((r.cast j).wire B.toContext).dressB b.v 0 (b.l j)

abbrev castRead (A : J → Cap) (j) :=
  ((r.cast j).wire B.toContext).readDress B.toContext b.v 0 (b.l j) (A j)

@[instance_reducible]
def coupon (a : Cap) {X : J → Dress B.toContext}
    (hX : ∀ j, (e.z.boxAt (b.tray r) (tack (e.root h) a) j).Sees () (X j)) :
    Coupon e.z X where
  t := b.tray r
  D := tack (e.root h) a
  top := e.tack_top (e.r_active h) _
  voice := r.sing
  cuts c hc := by
    rcases List.mem_cons.mp hc with rfl | h'
    · exact (b.tooth h).notch
    · exact (e.spurs_tooth h c h').notch
  valid j := (hX j).valid
  subset j := (hX j).subset
  addr j := (hX j).addr

@[instance_reducible]
def stripe : Coupon e.z (b.film r) :=
  b.coupon r 0 (fun j => by
    rw [b.boxB j r]
    exact (r.lay j).records.seesB b.place 0 (b.length j) ())

@[instance_reducible]
def negative (m : e.Moves a A) (nn : ∀ j, 0 ≤ A j) : Coupon e.z (b.castRead r A) :=
  b.coupon r a (fun j => by
    rw [b.readBox j r m (nn j)]
    exact (readCap (r.lay j).records b.place 0 (b.length j) (cap (A j))).sees ())

variable (P : Pen e.z)

abbrev flood (hh : r.High A) (hk : ∀ j, 0 ≤ -(A j) b.v) :
    cash (cargos B.toContext r.cast A) ⟶ cash (b.film r) :=
  fun j => (payQ _).map (((r.cast j).wide B.toContext).read b.v (b.l j) (hh j) (hk j))

lemma ok_flood (hh : r.High A) (hk : ∀ j, 0 ≤ -(A j) b.v) (nn : ∀ j, 0 ≤ A j) :
    ((r.mount m hh).touch P).OK ((b.stripe r).touch P) (b.flood r hh hk) := by
  have w (j) := through (r.lay j).records (Glass.rat _) b.place 0 (b.length j)
    (cap (A j)) (fun _ => hk j) () (hh j)
  let n := b.negative r m nn
  exact ((r.mount m hh).ok_res n P (fun j => (w j).left)).ratio
    ((b.stripe r).ok_res n P (fun j => (w j).right)) (fun j => (w j).iso)
    (fun j => ((payQ _).map_comp _ _).symm.trans (congrArg _ (w j).ratio))

abbrev flare (h : e.Sight s) :
    e.paper ⟶ cash (b.film (e.soloUnit h)) :=
  fun j => (payQ _).map
    ((((e.leaf j).spark (e.simple s j)).view b.v).app ((e.leaf j).spark_depth _ _) (b.l j))

theorem ok_flare {p : Site} {s : p.cfg.Plays} (h : e.Has s) :
    (e.paperTouch P).OK ((b.stripe (e.soloUnit h)).touch P) (b.flare h) :=
  (e.blank.ok_res (b.stripe (e.soloUnit h)) P
      (fun j => (e.grant h j).refines_B _ _)).of_eq
    (fun j => congrArg (payQ _).map (P3.Raw.Sheet.spark_prefix (e.grant h j) _ _).symm)

end Beam
end Exhibit
end BSD.P4.Motion

end OAI.NumberTheory.BirchSwinnertonDyer
