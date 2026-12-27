module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Motion.Membership
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LegUnpin


/-! ## Display sleeves

A position displays a book when it is reached by a billed family
of invertible maps from a plain high address. In particular a
position at any leg twist displays such a book by the exact
satin peel; no needs on leg slot operations for motions.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

namespace BSD.P4.Motion

open _root_.CategoryTheory CategoryTheory Limits P3.Global
open P2 hiding Cell
open SharedCat hiding Cell

variable {C : Context} {d : Type} [Fintype d] [LinearOrder d]
  {x y : Address d} {w v : Wrd d}

namespace Panel

abbrev Posn (d : Type) := Cell d → Local d
abbrev coord (C : Context) (x : Address d) : Posn d := fun q => here (pageAt C x q)
abbrev air (d : Type) : Forms d := fun _ => []

variable (p : Panel C d)

abbrev view (w : Wrd d) (P : Forms d) (a : Posn d) : Samples (Cell d) p.M :=
  fun q => p.print.obj ((p.song (wPlot w q) (P q)).obj (a q))

abbrev bare (w : Wrd d) := p.view w (air d)

abbrev curtain (w : Wrd d) (P : Forms d) (a : Posn d) :
    p.bare w a ⟶ p.view w P a := fun _ => p.print.map (p.play _ _ _)

abbrev raise (w : Wrd d) {a b : Posn d} (h : a ≤ b) :
    p.bare w a ⟶ p.bare w b :=
  fun q => p.print.map ((p.song (wPlot w q) []).map (homOfLE (h q)))

structure Billed (w v : Wrd d) (P : Forms d) (a b : Posn d) where
  fee : Posn d
  op : ∀ q, p.QOp (wPlot w q) (wPlot v q) (P q) (fee q)
  pair (q q') : p.Badge (op q) (op q')
  paid (q) : a q + fee q ≤ b q

variable {P : Forms d} {a b c : Posn d}

namespace Billed
variable {p}

abbrev arrow (f : p.Billed w v P a b) : p.view w P a ⟶ p.view v P b :=
  fun q => p.print.map ((f.op q).Γ.app _ _ (f.paid q))

abbrev up (f : p.Billed w v P a b) (h : b ≤ c) : p.Billed w v P a c :=
  ⟨f.fee, f.op, f.pair, fun q => (f.paid q).trans (h q)⟩

lemma post (f : p.Billed w v (air d) a b) (h : b ≤ c) :
    f.arrow ≫ p.raise v h = (f.up h).arrow := by
  funext q
  exact (p.print.map_comp _ _).symm.trans
    (congrArg _ ((f.op q).Γ.post (f.paid q) (homOfLE (h q))))

abbrev reel (f : p.Billed x.w y.w P (coord C x) (coord C y)) : p.Reel x y P :=
  ⟨fun q => ⟨_, f.op q, f.paid q⟩, f.pair⟩

end Billed

abbrev rising (w : Wrd d) (h : a ≤ b) : p.Billed w w (air d) a b where
  fee _ := 0
  op q := p.self (wPlot w q)
  pair _ _ := (p.selfGain _).badge (p.selfGain _) rfl
  paid q := by rw [add_zero]; exact h q

lemma rising_arrow (w : Wrd d) (h : a ≤ b) :
    (p.rising w h).arrow = p.raise w h :=
  funext fun q => congrArg _ (p.self_app _ _ _ ((p.rising w h).paid q))

def Sleeve (w : Wrd d) (a : Posn d) : Prop :=
  ∃ x : Address d, Tall C x ∧
    ∃ f : p.Billed x.w w (air d) (coord C x) a, IsIso f.arrow

lemma Sleeve.flat (h : Tall C x) (e : a = coord C x) : p.Sleeve x.w a := by
  subst a
  refine ⟨x, h, p.rising x.w le_rfl, ?_⟩
  rw [rising_arrow]
  refine Entries.iso _ fun q => p.print.map_isIso ((p.song _ []).map (𝟙 _))

end Panel

open Panel

namespace Loom

open scoped Entries
variable [Nonempty d] {p : Panel C d} {L : Loom C} {a b : Posn d}

abbrev showAt {h : Tall C x} (hx : L.Listed p h) (e : a = coord C x) :
    Seal (L.desk p) (p.bare x.w a) :=
  e.symm ▸ (L.trim p hx)

variable {h : Tall C x} {k : Tall C y}
  (hx : L.Listed p h) (hy : L.Listed p k)
  (e : a = coord C x) (e' : b = coord C y)

lemma ok_billed (f : p.Billed x.w y.w (air d) a b) :
    (showAt hx e).OK (showAt hy e') f.arrow := by
  subst a b
  exact (L.ok p).mpr (L.plain_ok h k f.reel)

lemma sleeve (ha : p.Sleeve y.w a) (l : a ≤ b) (m : ∀ q, Mono (p.raise y.w l q)) :
    ∃ s, Seal.OK s (showAt hy e') (p.raise y.w l) := by
  subst b
  obtain ⟨u, t, f, i⟩ := ha
  have ok := L.plain_ok t k (f.up l).reel
  have comp : (L.label p t).OK (L.label p k) (f.arrow ≫ p.raise y.w l) :=
    ok.of_eq (f.post l).symm
  have r : L.Listed p t := by
    refine via comp (fun q => ?_) hy
    have : IsIso (f.arrow q) := (Pi.eval _ q).map_isIso f.arrow
    exact mono_comp (f.arrow q) (p.raise y.w l q)
  refine ⟨(L.trim p r).via (asIso f.arrow), ?_⟩
  have d : (L.trim p r).OK (showAt hy rfl) (f.arrow ≫ p.raise y.w l) :=
    (L.ok p).mpr comp
  exact (((L.trim p r).via_inv (asIso f.arrow)).comp d).of_eq (IsIso.inv_hom_id_assoc ..)

end Loom

namespace Panel
variable {p : Panel C d}
variable {r : Nat.Primes} {u v : Wrd d} {a b A B : Local d}

lemma Badge.app {ps} {f : p.QOp u v ps a} {g : p.QOp u v ps b}
    (h : p.Badge f g) (a1 : A + a ≤ B) (b1 : A + b ≤ B) :
    f.app A B a1 = g.app A B b1 :=
  congrArg (fun x : p.QOp u v ps (B - A) => x.app A B (by simp))
    (h.eq p.rational (le_sub_iff_add_le'.mpr a1) (le_sub_iff_add_le'.mpr b1))

lemma Stamp.loop {f : p.QOp u v [] a} {g : p.QOp v u [] b}
    (s : p.Stamp r f) (t : p.Stamp r g)
    (h : ∀ z, t.m.mat r z * s.m.mat r z = 1)
    (h1 : A + a ≤ B) (h2 : B + b ≤ A) :
    f.app A B h1 ≫ g.app B A h2 = 𝟙 _ := by
  have b : p.Badge (f.comp g) (p.self u) := by
    refine Badge.make (s.comp t (by rw [s.glob, t.glob]) rfl)
      ((p.selfGain u).stamp r) (by rw [Stamp.glob, Stamp.glob]; exact .glob) ?_
    intro z
    erw [WOp.mat_comp, h]
    exact ((p.selfGain u).one ..).symm
  rw [← Sat.comp_app]
  · rw [b.app _ (add_zero A).le, self, Sat.id_app]
    exact (p.QL u []).map_id _
  · rw [← add_assoc]; exact (add_le_add_left h1 _).trans h2

variable (p)

abbrev fromWorks {k : Gate budget d} {m : p.W.α → WOp u v} (_ : p.WorksOp k a m) :
    p.QOp u v (p.keysOf k) a :=
  press (p.W.station.eval (p.keysOf k) a m)

abbrev printWorks {k : Gate budget d} {m : p.W.α → WOp u v}
    (h : p.WorksOp k a m) (r : Nat.Primes) : p.Stamp r (p.fromWorks h) :=
  ⟨k.key (), _, m (), prints_press _, h.horizontal _⟩

open Leg

variable (s : Coat budget d) (w : Wrd d)

abbrev knot (s : Coat budget d) (w : Wrd d) :=
  s.onWord (fun _ => w) ()

abbrev peelWorks : p.WorksOp (x := knot s w) (y := w) .glob s.fee (s.peel fun _ => w) :=
  p.W.works_peel s (p.valid w)
abbrev wrapWorks : p.WorksOp (x := w) (y := knot s w) .glob (-s.fee) (s.wrap fun _ => w) :=
  p.W.works_wrap s (p.valid w)

abbrev peel : p.QOp (knot s w) w [] s.fee :=
  by let f := p.fromWorks (p.peelWorks s w); exact f
abbrev wrap : p.QOp w (knot s w) [] (-s.fee) :=
  by let f := p.fromWorks (p.wrapWorks s w); exact f

lemma peel_iso (e : A + s.fee = B) : IsIso ((p.peel s w).Γ.app _ _ e.le) := by
  let i := p.printWorks (p.peelWorks s w) default
  let j := p.printWorks (p.wrapWorks s w) default
  have e' : B + -s.fee ≤ A := by simp [← e]
  have : IsIso ((p.peel s w).app _ _ e.le) := by
    refine ⟨(p.wrap s w).app _ _ e', i.loop j ?_ _ _, j.loop i ?_ _ _⟩ <;> intro z

    all_goals
      dsimp only [i, j, printWorks]
      erw [Coat.mat_peel, Coat.mat_wrap, Satin.perm_mul_perm]
      simp
  rw [Sat.Γ_app]
  exact (sections d _).map_isIso ((p.peel s w).app A B e.le)

def claw (r : Nat.Primes) (a b : Shape) : Matrix a (a.prod b) ℤ_[r] :=
  Matrix.of (fun i j => if i = j.1 then 1 else 0)

structure Toile (r : Nat.Primes) (b : Shape) (w v : Wrd d) (A B : Local d) where
  fee : Local d
  f : p.QOp w v [] fee
  paid : A + fee ≤ B
  iso : IsIso (f.Γ.app A B paid)
  ticket : p.Stamp r f
  mark : ∀ z, HEq (ticket.m.mat r z) (claw r v.ι b)

variable (r : Nat.Primes)

def peeled {b : Shape} {v : Wrd d} (e : knot s w = v)
    (i : (s.satin ()).word.ι = b) (h : A + s.fee = B) :
    p.Toile r b v w A B := by
  subst v b
  refine ⟨_, p.peel s w, h.le, p.peel_iso s w h, p.printWorks (p.peelWorks s w) r, ?_⟩
  intro z
  rw [heq_iff_eq]
  ext i j
  exact Satin.perm_apply _ _ _ _

lemma sleeve_cast (b : Shape) (w v : Wrd d)
    (D : Plain d) (h : Tall C ⟨w, D⟩) (a : Posn d)
    (c : ∀ q, p.Toile r b (wPlot w q) (wPlot v q) (coord C ⟨w, D⟩ q) (a q)) :
    p.Sleeve v a := by
  let f : p.Billed w v (air d) (coord C ⟨w, D⟩) a :=
    ⟨_, fun q => (c q).f, fun i j => Badge.make (c i).ticket (c j).ticket
      (by rw [Stamp.glob, Stamp.glob]; exact .glob)
      (fun z => ((c i).mark z).trans ((c j).mark z).symm), fun q => (c q).paid⟩
  refine ⟨_, h, f, Entries.iso _ (fun q => ?_)⟩
  let := (c q).iso
  exact p.print.map_isIso ((c q).f.Γ.app _ _ (c q).paid)

end Panel

namespace Panel

open Leg
variable {I : Type}

def dye (z : ℝ) : Satin I → Satin I
 | .one => .one
 | .pair i a b => .pair i (a + z) (b + z)
 | .mul s t => .mul (dye z s) (dye z t)

lemma word_dye (z) (s : Satin I) : (dye z s).word = s.word.shift z := by
  induction s with
  | mul _ _ h k => rw [dye, Satin.word_mul, h, k]; rfl
  | _ => rfl

lemma legs_dye (z) (s : Satin I) (i) : (dye z s).legs i = shift z (s.legs i) := by
  classical
  induction s with
  | one => simp [dye]
  | pair j => simp [dye, Pi.single_apply]; split <;> simp
  | mul => simp [dye, *]

def scarf (s : Satin d) (q : Cell d) : Coat budget d where
  legs i := ClosedLeg.const (Log.Budget.light_finite _) (shift (Real.log q.side) (s.legs i))
  satin _ := dye (Real.log q.side) s
  eq _ := funext (legs_dye _ s)
  good := .const (Log.Budget.light_finite _) _

lemma sleeve_satin (p : Panel C d) (w) (s : Satin d) (D : Plain d)
    (h : Tall C ⟨s.layer w, D⟩)
    (b : Posn d)
    (e : ∀ q, coord C ⟨s.layer w, D⟩ q + (scarf s q).fee = b q) :
    p.Sleeve w b := by
  refine p.sleeve_cast default s.word.ι (s.layer w) w D h b ?_
  intro q
  refine p.peeled (scarf s q) (wPlot w q) default ?_ ?_ (e q)
  · exact congrArg ((wPlot w q)*·) (word_dye ..)
  · exact (congrArg WW.ι (word_dye (Real.log q.side) s)).trans (by rfl)

end Panel
namespace Panel

variable (p : Panel C d) {x : Address d} {w : Wrd d}

abbrev counter (C : Context) (d : Type) := desk C (d := d) Set.univ

abbrev scale (C : Context) (q : Cell d) : (counter C d).Scale where
  s := q.side
  pos := q.side_pos
  base i := (Motion.arc q i).pole C.R.b
  active _ _ := arc_width ..
  spectator i h := (h (Set.mem_univ i)).elim

abbrev mobile := p.line (scale C)

abbrev seatAt (C : Context) (D : TT d) : Posn d :=
  fun q => seat d ((scale C q).posn D)

abbrev house (C : Context) (w : Wrd d) (D : TT d) : Address d :=
  ⟨w, (counter C d).home D⟩

variable {D E : TT d}

omit [Fintype d] [LinearOrder d] in
lemma plant_home (C : Context) (D : TT d) (q : Cell d) :
    plant C.R.b q ((counter C d).home D) = ((scale C q).posn D).twist := by
  erw [Desk.home, plant_add, plant_hub, Desk.Scale.twist]
  rfl

omit [Fintype d] [LinearOrder d] in
lemma seat_coord (C : Context) (w : Wrd d) (h : D.leg = 0) :
    seatAt C D = coord C (house C w D) := by
  funext q
  refine congrArg (seat d) (LegTwist.ext (plant_home C D q).symm ?_)
  funext i
  simp [Desk.Scale.leg, h]

open Leg LegTwist

omit [LinearOrder d] in
lemma scarf_coord (C : Context) (w : Wrd d) (D : TT d) (q : Cell d) :
    coord C (house C w D) q + (scarf (Satin.decode D.leg) q).fee = seatAt C D q := by
  refine LegTwist.ext ?_ (funext fun j => ClosedLeg.ext (funext fun k => ?_))
  · rw [twist_add, Coat.twist_fee, add_zero]
    exact congrArg (Twist.const · budget.u) (plant_home C D q)
  · change (0 : Leg) + shift _ _ = ((scale C q).posn D).leg j
    rw [zero_add, Satin.legs_decode, Desk.Scale.leg]

lemma sleeve_clear (hs : Sparse D.twist.seam) (k : p.mobile.Clear w D) :
    p.Sleeve w (seatAt C D) := by
  let s := Satin.decode D.leg
  refine sleeve_satin p w s _ (k.room rfl hs ?_) _ (scarf_coord C (s.layer w) D)
  intro i
  simp only [s, Satin.layer, WW.margin_mul, Satin.margin_decode]
  exact add_le_add le_rfl (Leg.margin_le _ _)

omit [LinearOrder d] in
lemma tall {w : Wrd d} (hs : Sparse D.twist.seam) (h : D.leg = 0)
    (k : (counter C d).Clear w D) : Tall C (house C w D) :=
  k.room rfl hs ((counter C d).tax_plain _ h).symm.le

omit [LinearOrder d] in
lemma tall_top (h : (counter C d).Top D) (k : (counter C d).Clear w D) :
    Tall C (house C w D) := tall (by simp [h.seam]) h.leg k

omit [LinearOrder d] in
lemma tall_tooth (h : (counter C d).Top D)
    {P} (hP : (counter C d).Tooth P) (k : (counter C d).Clear w (D - P.val)) :
    Tall C (house C w (D - P.val)) :=
  tall (by simpa [h.seam] using hP.sparse) (by simp [h.leg, hP.plain]) k

lemma notches (h : p.mobile.Top D) {P} (hP : p.mobile.Notch P)
    (k : p.mobile.Clear w (D - P.val)) :
    p.Sleeve w (seatAt C (D - P.val)) := by
  apply p.sleeve_clear _ k
  rcases hP with hp|⟨i, _, l, _, e⟩
  · simpa [h.seam] using hp.sparse
  · simp [e, h.seam]
variable {A : Set d}

abbrev point (s : (desk C A).Scale) := s.posn.trans (seat d)

omit [Fintype d] [LinearOrder d] in
lemma point_plain (s : (desk C A).Scale) {P : Cut (TT d)} (h : P.val.leg = 0) :
    ((point s).cut P).val.leg = 0 :=
  seat_plain (s.dilation P.val) (funext fun i =>
    show Leg.shift _ (P.val.leg i) = 0 from by simp [h])

omit [Fintype d] [LinearOrder d] in
lemma seat_leg (i : d) (l : Leg) :
    seat d (oneLeg i l) =
      oneLeg i (ClosedLeg.const (Log.Budget.light_finite _) l) := by
  refine LegTwist.ext ?_ (funext fun j => ClosedLeg.ext (funext fun k => ?_))
  · change Twist.const _ _ = 0
    simp
  · change (oneLeg i l : TT d).leg j = _
    simp
    split <;> rfl

lemma reg_notch (w : Wrd d) (s : (desk C A).Scale) {P}
    (h : (desk C A).Notch P) : QSlot.Reg (p.rX w) ((point s).cut P) := by
  rcases h with hp | ⟨i, _, u, hu, e⟩
  · exact p.regular _ _ (point_plain s hp.plain)
  let l : Cut p.W.L := ⟨ClosedLeg.const (Log.Budget.light_finite budget)
    (Leg.shift (Real.log s.s) u), map_nonneg _ (map_nonneg _ hu)⟩
  have : (point s).cut P = legCut i l := by
    refine Subtype.ext ?_
    change seat d (s.dilation P.val) = _
    rw [e, s.oneLeg_dil, seat_leg]
    rfl
  rw [this]
  exact p.W.loose_rat.reg_leg (p.valid w) i l

omit [LinearOrder d] [Fintype d] in
lemma seatAt_le (C : Context) (h : D ≤ E) : seatAt C D ≤ seatAt C E :=
  fun q => (point (scale C q)).monotone h

lemma notch_mono (w : Wrd d) {P} (h : p.mobile.Notch P) (D) (q) :
    Mono (p.raise w (seatAt_le C (sub_le_self D P.2)) q) := by
  have m := (p.reg_notch (wPlot w q) (scale C q) h).sections.mono_map
    (homOfLE (seatAt_le C (sub_le_self D P.2) q)) (sub_le_iff_le_add.mp
      ((point (scale C q)).sub D P.val).symm.le)
  exact p.print.map_mono ((Γ (p.rX (wPlot w q))).map _)

end Panel

namespace Loom

open scoped Entries
variable [Nonempty d] (L : Loom C) (p : Panel C d)
  {D E : TT d} (hw : p.mobile.Voice w)
  (hd : p.mobile.Top D) (h : p.mobile.Clear w D)

include hw in
lemma listed : L.Listed p (tall_top hd h) := by
  have s : ((counter C d).home D).seam = 0 := by simp [hd.seam]
  rcases hw with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩
  · exact L.many p _ s _
  · exact L.plus p _ rfl _ _ s _

abbrev write : Seal (L.desk p) (p.mobile.sheet w D) :=
  showAt (L.listed p hw hd h) (seat_coord C w hd.leg)

def press : p.mobile.Press (L.desk p) where
  mirror := L.desk_mirror p
  field := L.write p
  lift {w D E} hw hd h he k e := by
    change (L.write p hw hd h).OK (L.write p hw he k) (p.raise w (seatAt_le C e))
    rw [← rising_arrow]
    exact ok_billed (L.listed p hw hd h) (L.listed p hw he k)
      (seat_coord C w hd.leg) (seat_coord C w he.leg) _
  notch hw hd h _ hp hk := sleeve (L.listed p hw hd h) (seat_coord C _ hd.leg)
    (p.notches hd hp hk) (seatAt_le C (sub_le_self _ (Subtype.property _))) (p.notch_mono _ hp _)

end Loom
end BSD.P4.Motion

end

/-! ## Both placements have the pen -/

@[expose] public noncomputable section

namespace BSD.P4.Motion

open _root_.CategoryTheory CategoryTheory Limits P3.Global Panel
open P2 hiding Cell
open SharedCat hiding Cell
open scoped Entries

variable {C : Context} {d I : Type} [Fintype d] [LinearOrder d]
  {w v : Wrd d} {ps : List (Cut (TT d))} {D E : TT d}

namespace Stage

variable (s : Stage C d I)

abbrev plot : Plot C d (Pages I) where
  toPanel := s.toPanel
  A := s.A
  r := s.scale

lemma level {f : s.lineup.Bus ⟨w, ps⟩ ⟨v, ps⟩} (h : s.plot.Calibrated f) :
    s.Level f :=
  fun i j _ _ hi hj => (h i j).app hi hj

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

abbrev pen : Pen s.plot where
  Cat := Audience.Crowd s.M (Page.Split (I := I) (P := Pole))
  F := Audience.view s.M Page.Split
  press := s.press
  primitive {_ _ _} _ {_} hf {_ _} hp := s.safe (s.level hf) hp

end Stage

namespace Panel

variable (p : Panel C d) {x y : Address d}

/-- A wall loose either unconstrained or single plain slot. -/
def Seamless (C : Context) (x y : Address d) (P : Forms d) :=
  P = air d ∨ ∃ R : Cut (Plain d), x.Clear C.model.cost R.val ∧
    y.Clear C.model.cost R.val ∧ P = tooth R

lemma drop_air (x : Address d) :
    p.wallDrop x (air d) = 𝟙 _ := by
  funext q
  change p.drop _ [] = 𝟙 _
  erw [drop, play, QSlot.π_nil, Γmap_id]
  exact p.print.map_id _

abbrev plot : Plot C d (Cell d) where
  toPanel := p
  A := Set.univ
  r := scale C

abbrev edge (P : Cut (TT d)) : Cut (Plain d) := ⟨P.val.twist, P.2.1⟩

variable {p}

lemma clear_edge {P} (h : p.mobile.Tooth P)
    (k : p.mobile.High ⟨w, [P]⟩ D) :
    (house C w D).Clear C.model.cost (edge P).val := by
  refine ⟨⟨tall_top k.top k.clear.self, ?_⟩, (Desk.home_seam.trans k.top.seam), k.voice.plus⟩
  have : (house C w D).lower (edge P).val = house C w (D - P.val) :=
    congrArg (Address.mk w) (add_sub_assoc ..)
  rw [this]
  exact tall_tooth k.top h (k.clear.of_mem List.mem_cons_self)

lemma seamless (h : p.plot.Simple ps)
    (hx : p.mobile.High ⟨w, ps⟩ D) (hy : p.mobile.High ⟨v, ps⟩ E) :
    Seamless C (house C w D) (house C v E) (fun q => p.mobile.cuts q ps) := by
  rcases h with rfl | ⟨P, h, rfl⟩
  · exact .inl rfl
  refine .inr ⟨_, clear_edge h hx, clear_edge h hy, ?_⟩
  funext q
  refine congrArg (fun c => [c]) (Subtype.ext ?_)
  change seat d ((scale C q).dilation P.val) = seat d (LegTwist.plain (q.side • _))
  rw [← Desk.Scale.plain_dil (scale C q)]
  exact congrArg (seat d) (congrArg _ (LegTwist.ext rfl h.plain))

end Panel
namespace Loom

variable [Nonempty d] {x y : Address d} {p : Panel C d} {L : Loom C}

lemma paid_slot {h : Tall C x} {k : Tall C y} {a b : Posn d} {P}
    (hx : L.Listed p h) (hy : L.Listed p k)
    (e : a = coord C x) (e' : b = coord C y)
    (u : Seamless C x y P)
    (f : p.Billed x.w y.w P a b)
    {s} (g : (showAt hy e').OK s (p.curtain y.w P b)) :
    (showAt hx e).OK s (p.curtain x.w P a ≫ f.arrow) := by
  subst a b
  rw [L.ok p] at g ⊢

  change (L.label p k).OK _ (p.wallDrop y P) at g
  change (L.label p h).OK _ (p.wallDrop x P ≫ f.reel.arrow)
  rcases u with rfl | ⟨_, h', k', rfl⟩
  · refine ((L.plain_ok h k f.reel).comp g).of_eq ?_
    erw [drop_air, drop_air, Category.id_comp, Category.comp_id]
  · exact L.pitch_ok h' k' f.reel g

variable (L)

lemma simple (h : p.plot.Simple ps)
    {f : p.mobile.Bus ⟨w, ps⟩ ⟨v, ps⟩} (hf : p.plot.Calibrated f)
    (hx : p.mobile.High ⟨w, ps⟩ D) (hy : p.mobile.High ⟨v, ps⟩ E)
    (hp : f.Paid D E) :
    ((L.press p).high hx).OK ((L.press p).high hy) (f.read hp) :=
  (L.press p).ok_of_release hx
    (paid_slot (L.listed p hx.voice hx.top hx.clear.self)
      (L.listed p hy.voice hy.top hy.clear.self)
      (seat_coord C w hx.top.leg) (seat_coord C v hy.top.leg)
      (seamless h hx hy) ⟨_, f.sat, hf, hp⟩ ((L.press p).release hy))

variable (p)

abbrev pen : Pen p.plot where
  Cat := (L.kit p).Sub
  F := (L.kit p).ground
  press := L.press p
  primitive {_ _ _} h {_} hf {_ _} _ :=
    Filter.Eventually.of_forall (fun _ _ hx hy => L.simple h hf hx hy _)

end Loom
end BSD.P4.Motion

end
end OAI.NumberTheory.BirchSwinnertonDyer
