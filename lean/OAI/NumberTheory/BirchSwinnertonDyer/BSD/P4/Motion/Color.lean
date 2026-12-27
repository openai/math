module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Motion.Paper
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Linear
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Macros
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ScaleVP
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.BandFormula
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Marking.Letterpress
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Msg.Plaque


/-!
## Single-tone films with rational calibration

A coupon arrow is given on one simple slot and admits one calibration
logo up to variable integers. These integers may depend on the plot
point without any uniform bound.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

namespace BSD.P4.Motion

open _root_.CategoryTheory CategoryTheory P2 SharedCat
open scoped Entries

variable {C : Context} {d J : Type} [Fintype d] [LinearOrder d]
    {z : Plot C d J}

/-- A physical box calibration. Intended when source and target have
the same cuts. -/
def Negative {W : WX C} (i : W.α) (S : ℕ → Prop) (L : ℕ → Logo W.I)
    (x y : W.Box) (X Y : Dress C)
    (φ : X.rawG (Glass.rat _) ⟶ Y.rawG (Glass.rat _)) : Prop :=
  ∀ (hx : x.Sees i X) (hy : ({y with ps := x.ps} : W.Box).Sees i Y),
    ∃ (n : ℕ) (a : W.T) (f : Active.SatOp W x.w y.w x.ps a) (h : x.d + a ≤ y.d),
      0 < n ∧ S n ∧
      (Glass.rat _).push.map (hx.send hy (f.Γ.app _ _ h)) = n • φ ∧
      ∀ m, S m → Branded i (L (m * n)) (m • f)

private lemma divides {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {D : Type*} [Category* D] [Preadditive D] [Linear ℚ D]
    {X Y : T ⥤ D} {a} (f : Sat X Y a) (n : ℕ) (h : 0 < n) :
    ∃ g : Sat X Y a, n • g = f := by
  refine ⟨{
    app := fun _ _ e => (n : ℚ)⁻¹ • f.app _ _ e
    pre := fun _ _ => by rw [Linear.comp_smul, f.pre]
    post := fun _ _ => by rw [Linear.smul_comp, f.post]
  }, Sat.ext fun x y e => ?_⟩
  rw [Sat.nsmul_app, ← Nat.cast_smul_eq_nsmul ℚ]
  exact smul_inv_smul₀ (Nat.cast_pos.mpr h).ne' _

private lemma send_nsmul {W : WX C} {i : W.α} {x y : W.Box} {X Y}
    {g : Glass C.R} (hx : x.SeesG g i X) (hy : y.SeesG g i Y) (f) (n : ℕ) :
    hx.send hy (n • f) = n • hx.send hy f := by
  unfold WX.Box.SeesG.send
  rw [Functor.map_nsmul]
  exact map_nsmul (AddMonoidHom.mk' _ (hx.see.send_add hy.see)) _ _

private lemma cancel {X Y : Dress C} {n : ℕ} (h : 0 < n)
    {f g : X.rawG (Glass.rat _) ⟶ Y.rawG (Glass.rat _)}
    (e : n • f = n • g) : f = g :=
  by
    rw [← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ] at e
    exact smul_right_injective _ (Nat.cast_pos.mpr h).ne' e

namespace Plot.Wagon
variable {x y : Tray d} (w : z.Wagon x y) {n : J → ℕ} (pos : ∀ i, 0 < n i)
include pos

open scoped ObjLinear in
private lemma root (i) :
    ∃ g, n i • g = w.bus.sat i :=
  divides (w.bus.sat i) (n i) (pos i)

@[instance_reducible] private def split : z.l.Bus x y where
  fee := w.fee
  sat i := (w.root pos i).choose

private lemma split_sat (i) : n i • (w.split pos).sat i = w.bus.sat i :=
  (w.root pos i).choose_spec

variable {x y : Wrd d} {ps : List (Cut (TT d))} (w : z.Wagon ⟨x, ps⟩ ⟨y, ps⟩)

private lemma print (i) (m n') (h : m * n i = n') :
    z.Prints (m • w.sat i) (n' • (w.split pos).sat i) := by
  rw [← h, mul_smul, split_sat]
  exact (w.rel i).nsmul m

private lemma warm (L : ℕ → Logo d)
    (h : ∀ i j, Branded (W := z.W) () (L (n j * n i)) (n j • w.sat i)) :
    z.Calibrated (w.split pos) := by
  intro i j
  obtain ⟨k, m, a, b, c⟩ := h i j
  have h' := h j i
  rw [Nat.mul_comm] at h'
  obtain ⟨l, r, a', b', c'⟩ := h'
  exact ⟨_, mul_pos (pos j) (pos i), _,
    ⟨k, _, m, w.print pos i _ _ rfl, a⟩,
    ⟨l, _, r, w.print pos j _ _ (Nat.mul_comm ..), a'⟩, parallel_through b b',
    fun v => (c v).trans (c' v).symm⟩

end Plot.Wagon

private lemma Coupon.flame {X Y : J → Dress C} (x : Coupon z X) (y : Coupon z Y)
    (p : Pen z) {n : J → ℕ} (pos : ∀ i, 0 < n i)
    {w : z.Wagon x.t y.t} (h : w.Paid x.D y.D)
    {φ : cash X ⟶ cash Y}
    (eq : ∀ i, (Glass.rat _).push.map (x.collect y h i) = n i • φ i)
    (safe : p.press.Safe (show (w.split pos).Paid _ _ from h)) :
    (x.touch p).OK (y.touch p) φ := by
  refine x.bill y _ (fun i => ?_) safe
  apply cancel (pos i)
  rw [← send_nsmul]
  erw [← Sat.nsmul_app, ← Sat.Γ_nsmul, w.split_sat]
  exact ((x.sees i).send_more _ _ (x.fare_skip y h i)).symm.trans (eq i)

private lemma Coupon.negative {X Y : J → Dress C} (x : Coupon z X) (y : Coupon z Y)
    (p : Pen z) (same : x.t.ps = y.t.ps) (s : z.Simple x.t.ps)
    {φ : cash X ⟶ cash Y} (S) (L)
    (t : ∀ i, Negative () S L (x.box i) (y.box i) (X i) (Y i) (φ i)) :
    (x.touch p).OK (y.touch p) φ := by
  rcases x with ⟨⟨v, ps⟩, D, tx, vx, cx, a, b, c⟩
  rcases y with ⟨⟨w, qs⟩, E, ty, vy, cy, d', e, l⟩
  change ps = qs at same
  subst qs
  let x : Coupon z X := ⟨⟨v, ps⟩, D, tx, vx, cx, a, b, c⟩
  let y : Coupon z Y := ⟨⟨w, ps⟩, E, ty, vy, cy, d', e, l⟩
  choose n fee f hp pos good eq br using fun i => t i (x.sees i) (y.sees i)
  let W : z.Wagon ⟨v, ps⟩ ⟨w, ps⟩ := ⟨fee, f⟩
  exact Coupon.flame x y p pos (w := W) (φ := φ) hp eq
    (p.primitive s (D := D) (E := E) (W.warm pos L (fun i j => br i (n j) (good j))) hp)

namespace Exhibit

variable {B : Basin} {Ω : Set ℝ} {e : Exhibit B Ω d J}
    {s : Rect.Scene} {h : e.Sight s}

/-- A pose with no leaves. -/
abbrev Alone (h : e.Sight s) := (e.pose h).nodes = []

lemma alone_single {p : Rect.Site} (x) (h : e.Has (p.cfg.single x)) :
    Alone h := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun i hi => ?_
  have eq : i = e.root h := e.k.injective ((Finset.mem_singleton.mp
    ((e.k_face h).mpr (.inr (((e.pose h).mem_leaves i).mpr hi)))).trans (e.k_root h).symm)
  subst i
  exact (List.nodup_cons.mp (e.pose h).nodup).1 hi

namespace Beam

variable (b : e.Beam) (x y : e.Role h)

abbrev reel (i) := (x.lay i).wireBox.boxB b.place 0 (b.length i)

/-- The film is OK if each band arrow is realized by an integral
letter up to scaling, with common logo. -/
lemma ok_reel (p : Pen e.z) (r : Alone h)
    {φ : cash (b.film x) ⟶ cash (b.film y)} (S) (L)
    (t : ∀ i, Negative () S L (b.reel x i) (b.reel y i)
      (b.film x i) (b.film y i) (φ i)) :
    ((b.stripe x).touch p).OK ((b.stripe y).touch p) φ := by
  have simple : e.z.Simple (b.pin h :: e.spurs h) := by
    rw [spurs, r]
    exact Plot.single (b.tooth h)
  refine Coupon.negative (b.stripe x) (b.stripe y) p rfl simple S L (fun i => ?_)
  have h' := t i
  unfold reel at h'
  rw [← b.boxB, ← b.boxB] at h'
  exact h'

end Beam

open Rect
namespace Beam

variable {p : Site} {s : p.cfg.Plays} (hs : e.Has s)
    {Y : Primary} (M : Marking Y) (c : ℝ) (b : e.Beam)

abbrev ribbon (e : Exhibit B Ω d J) (s : Rect.Scene) (i) := (e.D i).loom s
abbrev time (e : Exhibit B Ω d J) (s : Rect.Scene) (c : ℝ) (i) := (e.D i).cut s.root c

abbrev paperStroke (s : p.cfg.Plays) (i) :=
  M.stroke (e.leaf i) (ribbon e s i) (time e s c i) b.v

omit [LinearOrder d] in
include hs in
lemma depth (i) : (b.paperStroke M c s i).Depth 0 :=
  M.stroke_depth (e.leaf i) ((e.D i).loom_valid (e.here hs)) _ _

abbrev streak : e.paper ⟶ cash (b.film (e.solo hs M.E c)) :=
  fun i => (b.paperStroke M c s i).app (b.depth hs M c i) (b.l i)

abbrev Gloss (P : Pen e.z) :=
  (e.paperTouch P).OK ((b.stripe (e.solo hs M.E c)).touch P) (b.streak hs M c)

private abbrev band' (s : p.cfg.Plays) (k : J → ℝ) : Sheets B.toContext J :=
  fun i => (((e.D i).play M.E s c).wideQ B.toContext |>.band b.v).B (k i) (b.l i)

private lemma wash {P : Pen e.z} (u : b.Gloss hs M c P)
    (w : p.Admits M.E) {a} (ha : (bill B p).High s c a) (nn : 0 ≤ a)
    {k : J → ℝ} (e0 : ∀ i, k i = 0) (le : ∀ i, k i ≤ -(e.pole s.val.root a i) b.v)
    (dep : ∀ i, (b.paperStroke M c s i).Depth (k i)) :
    ∃ t : Touch P (band' M c b s k),
      (e.paperTouch P).OK t (fun i => (b.paperStroke M c s i).app (dep i) (b.l i)) ∧
      (e.light P w hs ha).OK t (fun i => (payQ _).map (((e.D i).w M.E s c).read _ _
        ((e.car w hs ha).high i) (le i))) := by
  have ek : k = fun _ => 0 := funext e0
  subst k
  exact ⟨(b.stripe (e.solo hs M.E c)).touch P, u, b.ok_flood (e.solo hs M.E c)
    (e.moves_pole (e.r_focus hs) a) P (e.car w hs ha).high le (e.pole_nn nn _)⟩

end Beam

/-- Color criterion, to apply on singleton scenes. -/
lemma ok_color (P : Pen e.z) {p : Site} {M} (W : Canvas.Swatch p M) (m)
    {s} (hs : e.Has s) (c)
    (g : ∀ b : e.Beam, b.Gloss hs (W.mark m) c P)
    {a} (ha : (bill B p).High s c a) (nn : 0 ≤ a)
    {v l} (hl : 0 < l) (hv : 0 ≤ -a v) :
    ∃ t, (e.paperTouch P).OK t (e.color W m hs c v l) ∧
      (e.light P (W.extra m) hs ha).OK t (e.expand (W.extra m) hs ha hv l) := by
  let b : e.Beam := {
    v := v.val
    t := ⟨l, hl.le⟩
    l i := (e.D i).depth s.val.root l
    scales i := by rw [(e.D i).toLens.depth_eq, e.factor i (e.r_focus hs)]
  }
  exact b.wash hs (W.mark m) c (g b) (W.extra m) ha nn
    (fun i => (e.D i).toLens.depth_zero s.val.root) (fun i => (e.D i).under hv _)
    (fun i => (e.D i).color_depth (e.std i) W m (e.here hs) c v)

end Exhibit
end BSD.P4.Motion

end

/-!
## Stroke calibration
-/

noncomputable section

namespace BSD.P4.Motion
open _root_.CategoryTheory CategoryTheory P2 SharedCat
open scoped Entries

section Finite
open Fax

def inkLogo (m : Msg) {d : Type} (j : d) (p : Nat.Primes) (n : ℕ) : Logo d where
  p := p
  key := m.key j (dur 0 0)
  rows := _
  cols := _
  mark g := m.column p n (g j)

variable {C : Context} {W : WX C} {i : W.α} {p : Nat.Primes}
    {m : Msg} {j : W.I} {s : Cut ℝ}

lemma q_keys : (TMap.ofHom (W.dial.eval i)).cut (m.q W j s) =
    LegTwist.pinCut j (WKey.duration (.finite m.p) s) := by
  unfold Msg.q
  apply Subtype.ext
  simp

lemma plaque_brand (i : W.α) (e : p ≠ m.p) {c n ps} {f}
    (h : m.Plaque W j s c n ps f) (cuts : ps = [m.q W j s]) :
    Branded i (inkLogo m j p n) f := by
  refine ⟨m.key j s, m.op j s c n, ?_, .pin, fun _ => heq_of_eq (m.op_mat ..)⟩
  change Active.Horizontal W i p _ _ _
  refine ⟨h.src, h.tgt, ?_, ?_, m.op_single j s c n, ?_, fun k => ?_, fun _ => h.rel _ e⟩
  · exact (WKey.wfAt_pin ..).mpr (by simpa using e.symm)
  · rw [cuts, List.map_cons, q_keys]; rfl
  · rw [m.op_cost]; simp
  · rw [cuts, m.scuts_pin]
    exact (m.op_single j s c n).admits (h.ready _ e)

variable {Y : Primary} (M : Marking Y)

attribute [local irreducible] Sat.Γ Sat.instSMulNat
lemma negative_bleach [Subsingleton W.α] {r : W.Pose}
    (alone : r.nodes = []) (q : Nat.Primes) (e : p ≠ q)
    (X : Ribbon) (c k l)
    (x : r.Lays (fun _ => X.tag 1)) (y : r.Lays (fun _ => X.prim (M.msg q).A c)) (i : W.α) :
    Negative i (fun _ => True) (inkLogo (M.msg q) r.root p)
      (x.wireBox.boxB (W.snow q) (W.layer k) (W.layer l))
      (y.wireBox.boxB (W.snow q) (W.layer k) (W.layer l))
      (((X.tag 1).wire C).dressB (.finite q) k l)
      (((X.prim (M.msg q).A c).wire C).dressB (.finite q) k l)
      (M.bleach C q X c k l) := by
  let : Nonempty W.α := ⟨i⟩
  obtain ⟨d, pos, ⟨D⟩⟩ := clears_pos ((M.msg q).drops W r.root k l c)
  have ps : (M.msg q).ps k l x = [(M.msg q).q W r.root (dur k l)] := by
    rw [Msg.q_pin, Msg.ps, WX.Pose.Lays.frost, x.box_ps, alone]; rfl
  intro hx hy
  have g := (D.shutter x y i).trans (M.bleach_dab C q X c k l x y D i)
  have b (n) := plaque_brand i e ((D.plaque x y).nsmul n) ps
  exact ⟨d, 0, D.slot x y,
    x.same_top y ((W.snow q).single (-(W.layer k))), pos, trivial,
    g, fun n _ => b n⟩

end Finite

open Rect
variable {B : Basin} {Ω : Set ℝ} {d J : Type} [Fintype d] [LinearOrder d]
    {e : Exhibit B Ω d J}
    {p : Site} {s : p.cfg.Plays} (h : e.Has s)
    {Y : Primary} (M : Marking Y) (c : ℝ) (b : e.Beam)

open Exhibit Exhibit.Beam

abbrev aim (v : Place ℚ) : e.Beam := { b with v }

lemma finite (q : Nat.Primes) (P : Pen e.z) (r : Alone h) :
    (aim b (.finite q)).Gloss h M c P := by
  obtain ⟨l, ne⟩ := exists_ne q
  let a := aim b (.finite q)
  let φ : cash (a.film (e.soloUnit h)) ⟶ cash (a.film (e.solo h M.E c)) :=
    fun i => M.bleach B.toContext q (ribbon e s i) (time e s c i) 0 (b.l i)
  have : Subsingleton e.z.W.α := e.z.singleton
  have ok := a.ok_reel (e.soloUnit h) (e.solo h M.E c) P r (φ := φ)
    (fun _ => True) (inkLogo (M.msg q) (e.root h) l)
    (fun i => negative_bleach M (r := e.pose h) r q ne
      (ribbon e s i) (time e s c i) 0 (b.l i)
      ((e.soloUnit h).lay i) ((e.solo h M.E c).lay i) ())
  exact ((a.ok_flare P h).comp ok).of_eq (fun i => (M.stroke_bleach
    (e.leaf i) ((e.D i).loom_valid (e.here h)) (time e s c i) q le_rfl (b.l i)).symm)

end BSD.P4.Motion

namespace BSD.P4.Motion
open _root_.CategoryTheory CategoryTheory P2 SharedCat
open scoped Entries
open Wide Ribbon

variable {C : Context} {W : WX C}
local notation "north" => Place.infinite ratInf

section

variable {Y : Primary} (M : Marking Y) (C) (X : Ribbon) (c : ℝ)

abbrev rise : (X.tag 1).arch C ⟶ (X.prim M.E c).arch C :=
  (arrow C _ (X.betti M.E.obj) M.s).localMap north ≫ bres C _ _

lemma stroke_rise (D : P3.Raw.Sheet C) :
    M.stroke D X c north =
      (((D.spark (X.tag 1)).view north).map (rise C M X c)).toQ := by
  rw [M.stroke_arch, Marking.inkAt, Marking.ink, Marking.globalInk,
    Global.map_view, Band.Local.map_map]

variable (h : X.Valid C)
include h

lemma rise_level (k) : (rise C M X c).Allows k k :=
  ((M.fits_s h north).refl k).comp ((bettiIn_fits h M.E c).refl k)

abbrev up (l) :=
  C.Q.map ((rise C M X c).app (rise_level C M X c h 0) (rise_level C M X c h l))

lemma stroke_app (D : P3.Raw.Sheet C) (l) :
    (M.stroke D X c north).app (M.stroke_depth D h ..) l =
      C.Q.map (((D.spark (X.tag 1)).view north).app (D.spark_depth ..) l) ≫ up C M X c h l := by
  have k := D.spark_depth (X.tag 1) north
  refine (Band.Local.congr_app (stroke_rise C M X c D) _ l).trans ?_
  refine (Band.Local.push_app C.Q _ (k.map (rise_level C M X c h 0)) l).trans ?_
  rw [Band.Local.map_app k (rise_level C M X c h 0) (rise_level C M X c h l)]
  exact C.Q.map_comp ..

end

section

variable {p : W.Pose} {X : W.α → Ribbon}
variable {x y z : W.α → Wrd Unit}
    (tx : p.Lays (fun i => (X i).tag (x i)))
    (ty : p.Lays (fun i => (X i).tag (y i)))
    (tz : p.Lays (fun i => (X i).tag (z i)))

abbrev span (p : W.Pose) (k l : W.Depth) : Gate W.b W.I :=
  .arch p.root (W.span (l - k))

variable (k l : W.Depth)

lemma span_cuts (alone : p.nodes = []) :
    (span p k l).cuts W.dial = tx.frost W.north (l - k) := by
  unfold span WX.Pose.Lays.frost
  rw [W.span_cuts, tx.box_ps, alone]
  rfl

attribute [local irreducible] Γ Γmap

lemma double (alone : p.nodes = []) (f : p.FaceOp x y) (g : p.FaceOp y z)
    (hf : W.station.Works (span p k l) 0 f)
    (hg : W.station.Works (span p k l) 0 g) :
    tx.frostB tz W.north k l (fun i => (f i).comp (g i)) =
      tx.frostB ty W.north k l f ≫ ty.frostB tz W.north k l g := by
  have a := hf.has
  have b := hg.has
  rw [span_cuts tx k l alone] at a b
  unfold WX.Pose.Lays.frostB WX.Pose.Lays.frostR WX.Pose.Lays.frostSat WX.realize
  erw [a.eval_comp' b (add_zero _).le, Sat.Γ_relax, Sat.Γ_comp, Sat.relax_app]
  exact Sat.comp_app _ _ (tx.same_top ty _) (ty.same_top tz _)

attribute [local irreducible] Sat.Γ

lemma negative_of_frost (alone : p.nodes = []) (i : W.α) (f : p.FaceOp x y)
    (hf : W.station.Works (span p k l) 0 f)
    (m) (on : tx.ScribeB ty W.north k l k l m (tx.frostB ty W.north k l f))
    (L : Logo W.I)
    (par : ((span p k l).key i).Parallel L.key)
    (mat : ∀ z, HEq ((f i).mat L.p z) (L.mark z)) :
    Negative i (· = 1) (fun _ => L)
      (tx.wireBox.boxB W.north k l)
      (ty.wireBox.boxB W.north k l)
      ((((X i).tag (x i)).wire C).dressB north (k i) (l i))
      ((((X i).tag (y i)).wire C).dressB north (k i) (l i))
      (C.Q.map ((m i).app (on.start i) (on.stop i))) := by
  have hor := hf.horizontal (i := i) L.p
  erw [span_cuts tx k l alone] at hor
  intro _ _
  refine ⟨1, 0, tx.frostSat ty W.north (l - k) f,
    tx.same_top ty (W.north.single (-k)), one_pos, rfl, ?_, ?_⟩
  · rw [one_smul]; exact congrArg C.Q.map (on.lifts i)
  · rintro _ rfl
    rw [one_smul]
    exact ⟨_, _, hor, par, mat⟩

end

section

variable {Y : Primary} (M : Marking Y) {p : W.Pose}

def archLogo {d : Type} (j : d) : Logo d where
  p := default
  key := .pin j north ⟨0, le_rfl⟩
  rows := M.E.obj.ι
  cols := Shape.one
  mark z := M.E.obj.act _ (ArchSector.ofRep (z j)).gal⁻¹ * M.s.castInt _

lemma unary :
    Wrd.Unary 1 (Wrd.ins (.plus (.template M.E.obj)) () 0) M.s :=
  .kIn (B := .template _) (Coeff.kTrivial_template _) _ .one _

attribute [local irreducible] Γ Γmap

lemma negative_arch
    (alone : p.nodes = []) (X : Ribbon) (c : ℝ) (l : W.Depth)
    (h : X.Valid C)
    (x : p.Lays (fun _ => X.tag 1))
    (y : p.Lays (fun _ => X.betti M.E.obj))
    (z : p.Lays (fun _ => X.prim M.E c))
    (short : W.FlashShort (fun _ => c) (l - 0)) (i : W.α) :
    Negative i (· = 1) (fun _ => archLogo M p.root)
      (x.wireBox.boxB W.north 0 l)
      (z.wireBox.boxB W.north 0 l)
      (((X.tag 1).wire C).dressB north 0 (l i))
      (((X.prim M.E c).wire C).dressB north 0 (l i))
      (up C M X c h (l i)) := by
  let : Nonempty W.α := ⟨i⟩
  have u := (unary M).ctrl W.b.u
  have a := x.onB_arrow y z.primary_light u W.north (fun _ => M.equivariant_s) 0 l
  have b := z.onB_bettiIn y 0 l short

  have f := (u.works z.primary_light p.root).of_glob
    (Gate.wf_arch p.root (W.span (l - 0)))
  have g := W.works_prismIn z.primary_light M.E p.root z.primary_lin (W.span (l - 0)) short

  have ab := a.comp b
  erw [← double x y z 0 l alone _ _ f g] at ab
  refine negative_of_frost x z 0 l alone i _ ((f.comp g).relax (add_zero _).le)
    (fun _ => rise C M X c) ab (archLogo M p.root) .pin (fun k => ?_)
  apply heq_of_eq
  erw [WOp.mat_comp, WOp.mat_prismIn]
  rfl

end

open Rect
variable {B : Basin} {Ω : Set ℝ} {d J : Type} [Fintype d] [LinearOrder d]
    {e : Exhibit B Ω d J}
    {p : Site} {s : p.cfg.Plays} (h : e.Has s)
    {Y : Primary} (M : Marking Y) (c : ℝ) (b : e.Beam)

open Exhibit Exhibit.Beam

lemma arch (P : Pen e.z) (r : Alone h) :
    (aim b north).Gloss h M c P := by
  let a := aim b north
  have v (i) := (e.D i).loom_valid (e.here h)
  let φ : cash (a.film (e.soloUnit h)) ⟶ cash (a.film (e.solo h M.E c)) :=
    fun i => up B.toContext M (ribbon e s i) (time e s c i) (v i) (b.l i)
  have ok := a.ok_reel (e.soloUnit h) (e.solo h M.E c) P r (φ := φ)
    (· = 1) (fun _ => archLogo M (e.root h))
    (fun i => negative_arch M (p := e.pose h) r
      (ribbon e s i) (time e s c i) (b.length i) (v i)
      ((e.soloUnit h).lay i) (e.lay h i _) ((e.solo h M.E c).lay i)
      (Bound.Poly.const _ (max (b.l i - 0) 0 / Real.exp (time e s c i))) ())
  exact ((a.ok_flare P h).comp ok).of_eq (fun i =>
    (stroke_app _ M _ (time e s c i) (v i) (e.leaf i) (b.l i)).symm)

public lemma gloss (P : Pen e.z) (r : Alone h) : b.Gloss h M c P := by
  change (aim b b.v).Gloss ..
  cases b.v with
  | finite q => exact finite h M c b q P r
  | infinite v =>
    rw [Subsingleton.elim v ratInf]
    exact arch h M c b P r

end BSD.P4.Motion

end
end OAI.NumberTheory.BirchSwinnertonDyer
