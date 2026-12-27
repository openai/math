module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Hop
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Link

/-!
# Reading after transport

On each stamp the ink fixes the letter acting on the chosen lane.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
open _root_.CategoryTheory CategoryTheory P2 SharedCat Msg Node Tile

variable {C : Context} {W : WX C} {m : Msg} {ℓ : Nat.Primes}
  {b : m.Bind ℓ} {R : Reel W b} {n : ℕ}
variable {i j : W.I} {E : Cut Seam} {t : W.T}
open Postal
variable {K J d e : Cut ℝ} {c cut : ℝ}

private lemma Tile.Up.span {x y z : Tile W} (h : x.Up y) (k : y.Up z) {w}
    (a : h.Iso w) (b : k.Iso w) : (h.via k).Iso w := by
  unfold Iso at *
  rw [← h.turn.ink_trans k.turn]
  infer_instance

structure Tile.Up.Invertible {x y : Tile W} (a : x.Up y) (w) : Prop where
  iso : a.Iso w

private structure Sheet.Turn.Inv {p q : Sheet W} {t u}
    (a : p.Turn t q u) (w) : Prop where
  iso : IsIso (a.ink w)

private lemma Tile.Up.inv {x y : Tile W} (a : x.Up y) {w}
    (k : a.turn.Inv w) : a.Invertible w := ⟨k.iso⟩

private lemma Sheet.Turn.inv {p : Sheet W} {t u} (a : p.Turn t p u)
    {i : W.I} {x y} (d : apart x.val y.val) (h : monoCut i x ∈ p.ps)
    (e : t + (monoCut i y).val = u) (w) : a.Inv w :=
  ⟨a.fresh i d h e w⟩

private lemma Tile.Up.Invertible.via {x y z : Tile W} {h : x.Up y} {k : y.Up z} {w}
    (a : h.Invertible w) (b : k.Invertible w) : (h.via k).Invertible w :=
  ⟨Tile.Up.span h k a.iso b.iso⟩

namespace Route

variable [Subsingleton W.α] (r : Route i j E)

private lemma invert_board [Nonempty W.α] (l : Live i j E t) (m : Msg) (K c) :
    (r.board (t := t) m K).Invertible (m.word i c) :=
  ⟨r.activate l m K (m.centered ..)⟩

private lemma invert_boost {u} (l : t ≤ u) {s : Cut Pole}
    (g : apart (m.depthCut K).val s.val)
    (eq : t + (monoCut i s).val = u) (w) :
    (r.boost (m := m) (K := K) l).Invertible w :=
  Tile.Up.inv _ (Sheet.Turn.inv (r.boost (m := m) l).turn g (.tail _ (.head _)) eq w)

end Route

private lemma Node.read_meet {v p : Page (R.v n).sense} {t u : STw (R.v n).p W.I}
    (ex : m.Ear v j) (ey : m.Ear v i)
    (x : (Node.mk (R := R) (n := n) v t).Val (m.word j c))
    (y : (Node.mk (R := R) (n := n) v u).Val (m.word i cut))
    (g : v.Edge p) (tu : t ≤ u)
    (r s : m.Ch ℓ)
    (e : R.head.trace ey y r ≫ (g.turn u).hom 1 =
         R.head.trace ex x s ≫ ((g.turn t).trans (.up _ tu)).hom 1) :
    Meet (recd y r) (recd x s) ⟨p,u⟩ := by
  change (Node.mk (R := R) (n := n) v t).Hears j at ex
  change (Node.mk (R := R) (n := n) v u).Hears i at ey
  rw [Hears.trace ex x,Hears.trace ey y]
  exact ⟨g.turn _, (g.turn _).trans (.up _ tu), e⟩

abbrev Sheet.post (p : Sheet W) (t : W.T) : Tile W := ⟨p,t⟩

def Delivered (p : Sheet W) (t u : W.T) {w v} (a : WOp w v)
    (x : ((p.post t).node R n).Val w) (y : ((p.post u).node R n).Val v) : Prop :=
  ∃ fee, x ≫ (p.page (R.v n)).sendUp ((R.v n).tw W.dial t) ((R.v n).tw W.dial u) (a.eval _ _) fee = y

lemma deliver {p : Sheet W} {t u : W.T} {w v} {a : WOp w v} {cost} (h : p.Has cost a)
    (l : t + cost ≤ u) {x : (p.post t).col R w} (wx : Wrote x) :
    ∃ y : (p.post u).col R v, Wrote y ∧
      ∀ n, Delivered p t u a (here n x) (here n y) :=
  ⟨_,wx.comp (Sheet.lift_sendUp h l),fun _ => ⟨_,rfl⟩⟩

def DeliveredBetween {w v} (a : WOp w v) :
    ∀ (t u : Tile W), t.sh = u.sh →
      (t.node R n).Val w → (u.node R n).Val v → Prop
  | ⟨p,t⟩,⟨_,u⟩,rfl => Delivered p t u a

lemma bridge_delivery {t u : Tile W} {w v} {a : WOp w v} {cost}
    (e : t.sh = u.sh) (h : t.sh.Has cost a) (l : t.t + cost ≤ u.t)
    {x : t.col R w} (wx : Wrote x) :
    ∃ y : u.col R v, Wrote y ∧ ∀ n, DeliveredBetween a t u e (here n x) (here n y) := by
  rcases t with ⟨p,t⟩
  rcases u with ⟨q,u⟩
  obtain rfl : p = q := e
  exact deliver h l wx

namespace Hop

variable (a : Hop m E e K c d J cut)

abbrev charge : Cut Pole := ⟨_,a.pay.nonneg⟩

section Sense
variable {I : Type}

abbrev op (i j : I) : WOp (m.word j c) (m.word i cut) :=
  (WAtom.tran m.A i j cut c E true a.charge.val).op

-- Local through a packet restriction v.Edge p
variable [Finite I] [LinearOrder I] {R₀ : Realization} [R₀.World] {S : Sense R₀ ℓ I}
    {i j : I} {v p : Page S}

open Bind.Head

@[reassoc] private lemma restrict (h : (a.op i j).Heard S v.ps)
    (g : v.Edge p) (t u : STw ℓ I) (l) :
    v.sendUp t u ((a.op i j).eval S _) l ≫ (g.turn u).hom _ =
      (g.turn t).hom _ ≫ p.sendUp t u ((a.op i j).eval S _) l := by
  simp only [Page.sendUp, Page.Turn.hom, QSlot.Step.hom_eq_res, ← Functor.map_comp]
  exact congrArg _ (h.res_eval g t u l).symm

private lemma character (H : b.Head)
    (ne : i ≠ j)
    (ear : m.Ear v j) (listen : m.Ear v i)
    (k : S.Killed v.ps (LegTwist.edgeCut i j E)) (g : v.Edge p)
    {P A} (acc : S.Accurate P p.ps A)
    (ki : P (m.key i 0)) (kj : P (m.key j 0)) (ke : P (.edge i j E))
    {X t u} (tu : t ≤ u)
    (x : X ⟶ v.sec t (m.word j c))
    (y : X ⟶ v.sec u (m.word i cut))
    (fee)
    (h : x ≫ v.sendUp t u ((a.op i j).eval S _) fee = y)
    {B : b.Lane} (dom : B.Dom (H.trace ear x))
    (r s : m.Ch ℓ)
    (label : ∀ g, A g →
      (r * m.act ℓ (H.path (g j) (g i)) * B.P).map (red S) = (s * B.P).map (red S)) :
    H.trace listen y r ≫ (g.turn u).hom 1 =
      H.trace ear x s ≫ ((g.turn t).trans (.up p tu)).hom 1 := by
  have hear : (a.op i j).Heard S v.ps :=
    heard_atom ((WOp.tran_avail ne a.forward a.pay).ready S) (Sense.listens_edge.mpr k)
  have price : 0 ≤ (a.op i j).cost := by
    simp [op,-map_add]
    apply map_nonneg; exact a.charge.2
  have d : B.Dom (H.trace (ear.edge g) (x ≫ (g.turn t).hom _)) := by
    intro r hr
    rw [trace_apply,Category.assoc,H.turn _ _ ear (ear.edge g), ← Category.assoc,
      ← trace_apply _ ear, dom _ hr, Limits.zero_comp]
  have z := H.transfer t c (ear.edge g) (listen.edge g) acc kj ki
    ((a.op i j).eval S _) (.eval (hear.res g) (by simpa [op]))
    (map_nonneg _ price) fee (.up p tu) _ d r s label
  rw [trace_apply,Category.assoc, ← H.turn _ _ listen (listen.edge g),
    ← h, Category.assoc,a.restrict_assoc hear g t u fee,
    ← Category.assoc,z, Category.assoc,H.turn_assoc _ _ ear (ear.edge g),Page.Turn.hom_trans,
    ← Category.assoc,trace_apply]

end Sense

abbrev sent (i : W.I) (t : W.T) :=
  a.late i t + (monoCut i a.extra).val

variable [Subsingleton W.α] (r : Route i j E) (t : W.T)

abbrev roof := r.booth m (a.sent i t) (J+d)

lemma has :
    (r.joint m (J+d)).Has (monoCut i a.charge) (a.op i j) :=
  r.has m _ a.forward a.pay

omit [Subsingleton W.α] in
lemma total (i : W.I) :
    a.seed i t + (monoCut i a.charge).val = a.sent i t := by
  have k : (monoCut i a.charge).val =
      m.drift i a.fare.val + (monoCut i a.extra).val := by
    simp only [monoCut,drift,bump,LegTwist.coe_pinCut, ← map_add]
  rw [seed,sent,late,k, ← add_assoc,add_assoc t]
  rw [drift, ← bump_add, ← clk_add,a.sum]

omit [Subsingleton W.α] in
lemma seed_le (i : W.I) : a.seed i t ≤ a.sent i t := by
  rw [← a.total]
  exact le_add_of_nonneg_right (monoCut ..).2

omit [Subsingleton W.α] in
lemma late_le (i : W.I) : a.late i t ≤ a.sent i t :=
  le_add_of_nonneg_right (monoCut ..).2

lemma rise : (a.dock r t).Up (a.roof r t) :=
  r.boost (a.seed_le t _)

def Reached
    (x : ((a.dock r t).node R n).Val (m.word j c))
    (y : ((a.roof r t).node R n).Val (m.word i cut)) :=
  DeliveredBetween (a.op i j) (a.dock r t) (a.roof r t) rfl x y

lemma freight {x : (a.dock r t).col R (m.word j c)} (wx : Wrote x) :
    ∃ y : (a.roof r t).col R (m.word i cut), Wrote y ∧
      ∀ n, a.Reached r t (here n x) (here n y) :=
  bridge_delivery (t := a.dock r t) (u := a.roof r t) rfl (a.has r) (a.total t i).le wx

open StampBoard
omit [Subsingleton W.α] in
include r in

private lemma readStamp {X Y : Tile W} {eq : X.sh = Y.sh}
    {x y} (h : DeliveredBetween (a.op i j) (R := R) (n := n) X Y eq x y)
    (ex : (X.node R n).Hears j) (ey : (Y.node R n).Hears i)
    (k : (R.det n).Killed (X.node R n).pg.ps (LegTwist.edgeCut i j E))
    (tu : X.t ≤ Y.t)
    (tuned : R.Tuned) {B : b.Lane}
    (dom : B.Dom (recd x))
    {w s k₀} (le : s.E ≤ E) (mark : b.Mark n s k₀)
    (g : (X.node R n).pg.Edge (s.page (R.det n) i j w))
    {row} (hr : B.ok row) :
    Meet (recd y row) (recd x (row * b.run k₀))
      (R.clip n i j Y.t w s) := by
  rcases X with ⟨p,t'⟩
  rcases Y with ⟨q,u⟩
  obtain rfl : p = q := eq
  obtain ⟨fee,h⟩ := h
  rw [ex.trace] at dom
  have l := (R.tw n).monotone tu
  exact Node.read_meet
    (v := p.page (R.v n)) (p := s.page (R.det n) i j w) (t := R.tw n t') (u := R.tw n u)
    ex ey x y g l _ _ (
    a.character (ℓ := (R.v n).p) (S := (R.v n).sense)
      (v := p.page (R.v n)) (p := s.page (R.det n) i j w) (t := R.tw n t') (u := R.tw n u)
      R.head r.ne ex ey k g (accurate r le (t := u))
      (root ..) (leaf ..) (fit le) l x y fee h dom _ _
      (fun _ hg => tuned.read mark hg hr))

lemma note (tuned : R.Tuned)
    {x y} (reach : a.Reached r t (R := R) (n := n) x y) {B : b.Lane}
    (dom : B.Dom (recd x))
    {s k} (le : s.E ≤ E) (mark : b.Mark n s k)
    {row} (hr : B.ok row) :
    Meet (recd y row) (recd x (row * b.run k))
      (R.clip n i j (a.sent i t) (J+d) s) := by
  exact a.readStamp r (X := a.dock r t) (Y := a.roof r t) (eq := rfl) reach
    (r.hears_j a.hold) r.hears_i (r.killed m _ _) (a.seed_le t i)
    tuned dom le mark (r.page le) hr

lemma finalUp : (m.sag i t d J).Up (a.roof r t) :=
  (r.board m _).via (r.boost (a.late_le t i))

variable {t}

private lemma finalIso [Nonempty W.α] (live : Live i j E t) :
    (a.finalUp r t).Invertible (m.word i cut) := by
  exact (r.invert_board (t := a.late i t) (live.drift m d.val) m (J+d) cut).via
    (r.invert_boost (a.late_le t i) (a.off _) rfl _)

variable {B : b.Lane}
  {x : ((a.dock r t).node R n).Val (m.word j c)}
  {z : ((a.roof r t).node R n).Val (m.word i cut)}
  {f : (R.win n j t K).RowVals}

private lemma bend (tuned : R.Tuned) (reach : a.Reached r t x z)
    (start : a.Begun r t B f x) (clean : ∀ row : m.Ch ℓ, row * B.P = 0 → f row = 0)
    (y : (R.sag n i t d J).Val (m.word i cut))
    (hy : (a.finalUp r t).see.go y = z) :
    Bend E B f (recd y) := by
  have dom : B.Dom (recd x) := by
    intro row hr
    obtain ⟨_,h⟩ := (start row (B.ann hr)).symm.van_zero (clean row hr)
    simpa using h
  intro s k le mark row hr
  have h := a.note r t tuned reach dom le mark hr
  have earlyLift : t ≤ a.late i t :=
    le_add_of_nonneg_right (bump_pos _ _ d.2)
  apply Meet.cancel (Reel.bump (a.late_le t i))
    (fresh_clip _ (a.off _) rfl)
    (r.clip_left le)
    ((m.boost earlyLift).see.via (r.clip_right le a.hold))
  exact (((a.finalUp r t).see.meet_recd m.hears r.hears_i hy row).up (r.to_clip le)).trans
    (h.trans (((start _ (B.shift hr k)).up
      ((a.rise r t).see.via (r.to_clip le))).symm))

include a in
lemma passage [Nonempty W.α] (freq : Frequency b i j E t) (tuned : R.Tuned) :
    Passage R i j E t e K c d J cut := by
  have r := freq.route
  intro x wx
  obtain ⟨p,wp,begin⟩ := a.prep r t wx
  obtain ⟨q,wq,cross⟩ := a.freight r t wp
  obtain ⟨y,wy,rfl⟩ := (a.finalUp r t).undo (a.finalIso r freq.toLive).iso wq
  refine ⟨y,wy,fun n B f st => ?_⟩
  exact (a.bend r tuned (cross n) (begin n B f st)
    (fun _ hr => st.zero hr) (here n y) ((a.finalUp r t).here_go y n).symm).curve freq a.hold st

end Hop
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
