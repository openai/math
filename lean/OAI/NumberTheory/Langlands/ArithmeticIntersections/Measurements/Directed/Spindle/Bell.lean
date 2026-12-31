module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Harbor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Skipper
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Lighthouse

/-! Local deck recipe for simultaneous extraction.

See permission `Harbor.Rings` needed on flat racks: vertical observations
must converge to the uncolored call on sent arrows.
Then using the dry pigment and CellRules one gets a full local deck
(`Harbor.bell`) satisfying also continuity as this world varies
(if the evaluation is continuous; the observations can vary freely),
`Mix.Law`'s agreement and domination. The structural isometries and
cleanliness of wire matrices are transferred from the generic deck via a
single implication `spray` on integral arrows. The other wire laws also
follow by transfer, here via canvas agreement of change-of-seat calls
(arbitrary pairs of configurations fit in one product of apartments). -/

open OAI.CategoryTheory.Langlands

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
open scoped Ac
open Arith Filter

variable {I : Type} {c : Clock I} {A S : Arith}

variable {J : Ribbon A.B} {p : Passage c.U (ebb A c) S} {F : Frame c S.B}

variable {W : Set A.Place} {N : Type}
variable [Full A] [Full S] [BandAPI A] {b : Spring J p F}

namespace Harbor

variable {v : A.Place} [v.Central] {w : S.Place} [w.Central]
  [∀ i, (lock c v i).Central]
  [SlopeTensor A] [∀ i, SlopeTensor (ebb A c i)]
  (h : Harbor b v w)
  [GoodModelAPI]

section
omit [Full A] [Full S]
variable {X Y : Arbor c (localKit v)}

theorem sends_zero (he : X.energy = Y.energy) :
    h.send X Y 0 = 0 := by
  have t : SafeMap X Y 0 := ⟨he, 0, Eventually.of_forall (fun _ =>
    (localKit v).pays_free _ ((localKit v).free_zero ..))⟩
  simpa using h.add t t

theorem sends_neg {f} (hf : SafeMap X Y f) :
    h.send X Y (-f) = - h.send X Y f :=
  eq_neg_of_add_eq_zero_left (by
    rw [← h.add ⟨hf.1, hf.2.neg⟩ hf, neg_add_cancel, h.sends_zero hf.1])

theorem sends_id (X : Arbor c (localKit v)) :
    h.send X X (fun _ => aid _) = aid _ := by
  apply h.send_of_maps
  refine (h.br.LMaps_aid (b.over X)).congr ?_
  apply Eventually.of_forall
  intro i
  rw [raft]
  erw [← v.atL.map_aid ((X : Tree c A).obj i), Ribbon.Tie.wet_map,
    Ribbon.Tie.nor_aid, AF.map_aid, Wheel.id]
  rfl

end

variable (s : Skipper b W N) (o : Observation I v.L) (e : w.Eval)

open Classical in
def bell : Deck I v.L (RayStar N) where
  obs := o
  call x y f :=
    if hx : x.Valid c.timer (localKit v) then
      if hy : y.Valid c.timer (localKit v) then
        w.cellCall e _ _ (s.dry0 x hx) (s.dry0 y hy) (h.send (node x hx) (node y hy) f)
      else 0
    else 0

theorem ding {x y} (hx : x.Valid c.timer (localKit v)) (hy : y.Valid c.timer (localKit v)) (f) :
    (h.bell s o e).call x y f =
      w.cellCall e _ _ (s.dry0 x hx) (s.dry0 y hy) (h.send (node x hx) (node y hy) f) := by
  unfold bell; dsimp only
  rw [dite_eq_left hx, dite_eq_left hy]

theorem dong {K : Type} {x y : Rack I v.L K}
    (hx : x.Valid c.timer (localKit v)) (hy : y.Valid c.timer (localKit v)) (q u f) :
    (h.bell s o e).call (x.place q u) (y.place q u) f =
      w.cellCall e _ _ (s.dry x hx u) (s.dry y hy u) (h.send (node x hx) (node y hy) f) := by
  rw [ding _ _ _ _ (x := x.place q u) (y := y.place q u) hx hy]
  exact congrArg₂ (fun X Y => w.cellCall e _ _ X Y (h.send (node x hx) (node y hy) f))
    (s.dry_place x hx q u) (s.dry_place y hy q u)

theorem paintless : (h.bell s o e).Paintless c.timer (localKit v) where
  paint hf p z := by
    rw [Deck.park, Deck.park, h.dong s o e hf.src hf.tgt, h.dong s o e hf.src hf.tgt]

variable [SlopeTensor S] [CellAPI S]

theorem joint : (h.bell s o e).Joint c.timer (localKit v) where
  convex := by
    intro K x y f hf a
    simp_rw [Deck.row, Deck.park, h.dong s o e hf.src hf.tgt]
    exact (CellAPI.cell w).convex e (s.canvas_lay x hf.src a) (s.canvas_lay y hf.tgt a) _

theorem ding_flat {x y f} (hf : Safe c.timer (localKit v) x y f)
    (fx : x.Flat) (fy : y.Flat) :
    (h.bell s o e).call x y f = w.singCall e (h.send (node x hf.src) (node y hf.tgt) f) := by
  erw [h.ding s o e hf.src hf.tgt, s.dry_flat x _ fx, s.dry_flat y _ fy]
  exact (CellAPI.cell w).flat ..

variable [Nontrivial N]

theorem shape {x y f} (hf : Safe c.timer (localKit v) x y f) :
    Place.CallShape ((h.bell s o e).call x y f) := by
  rw [h.ding s o e hf.src hf.tgt]
  exact (CellAPI.cell w).shape _ (s.paintable ..) (s.paintable ..) _

theorem continuous {Ω : Type} [TopologicalSpace Ω]
    (e : Ω → w.Eval) (he : Continuous e) (o : Ω → Observation I v.L)
    {x y f} (hf : Safe c.timer (localKit v) x y f) (z : ℝ) :
    Continuous (fun i => (h.bell s (o i) (e i)).call x y f z) := by
  simp_rw [h.ding s _ _ hf.src hf.tgt]
  exact ((CellAPI.cell w).cont (s.paintable ..) (s.paintable ..) _ z).comp he

end Harbor

theorem Skipper.test [SingAPI S.G] (s : Skipper b W N) {K : Type} {x y : Rack I (A.boundCat W) K}
    (hx : x.Valid c.timer (genKit W)) (hy : y.Valid c.timer (genKit W)) (u f t) :
    s.deck.call (x.place (fun _ => 0) u) (y.place (fun _ => 0) u) f t = 0 ↔
      (s.gush.send (node x hx) (node y hy) f).ScoreCost (s.dry x hx u) (s.dry y hy u) t :=
  s.ink.place_zero_iff _ _ hx hy f t

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle

end
end

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
open scoped Ac
open Arith Filter

variable {I : Type} {c : Clock I} {A S : Arith}

variable {J : Ribbon A.B} {p : Passage c.U (ebb A c) S} {F : Frame c S.B}

variable {W : Set A.Place} {N : Type}
variable [Full A] [Full S] [BandAPI A] {b : Spring J p F}

private theorem twin_call (s : Skipper b W N)
    {K : Type} (x : Rack I (A.boundCat W) K) (hx : x.Valid c.timer (genKit W))
    (u u' : K → RayStar N) :
    s.deck.call (x.place (fun _ => 0) u) (x.place (fun _ => 0) u') (fun _ => aid _) =
      singCall (s.dry x hx u) (s.dry x hx u') (aid _) := by
  unfold Skipper.deck
  rw [s.ink.call (A := x.place (fun _ => 0) u) (B := x.place (fun _ => 0) u') hx hx]
  unfold Ink.law
  rw [s.ink.paint_place _ _ x hx, s.ink.paint_place _ _ x hx]
  erw [s.gush.law.id (node x hx)]
  rfl

theorem nSafe {C : Ac.{0}} [Tensor C] {H : Type} {k : Kit C} {x y : Rack I C H} {f}
    (hf : Safe c.timer k x y f) : SafeMap (node _ hf.src) (node _ hf.tgt) f :=
  ⟨hf.balance, hf.temp⟩

namespace Harbor

open Probability.Langlands

variable {v : A.Place} [v.Central] {w : S.Place} [w.Central]
  [∀ i, (lock c v i).Central]
  [SlopeTensor A] [∀ i, SlopeTensor (ebb A c i)]
  (h : Harbor b v w)
  [GoodModelAPI]

variable (s : Skipper b W N) (o : Observation I v.L) (e : w.Eval)

variable [Nontrivial N] [SlopeTensor S] [CellAPI S]

theorem spray [SingAPI S.G] :
    Spray c.timer s.deck (h.bell s o e) := by
  intro x y hx hy eq f hc
  have cost := (s.test hx hy id _ _).mp hc
  erw [s.gush.integral (X := node x hx) (Y := node y hy) f eq] at cost
  unfold Deck.clean
  erw [h.ding s o e hx hy]
  erw [h.integral (node x hx) (node y hy) f]
  exact (CellAPI.cell w).dom _ (s.paintable ..) (s.paintable ..) cost

theorem chime {K : Type} (x : Rack I v.L K) (hx : x.Valid c.timer (localKit v))
    (u u' : K → RayStar N) :
    (h.bell s o e).call (x.place id u) (x.place id u') (fun _ => aid _) =
      s.deck.call (x.place (fun _ => 0) u) (x.place (fun _ => 0) u') (fun _ => aid _) := by
  obtain ⟨G, g, ⟨z, ez⟩, z', ez'⟩ := s.canvas_two x hx u u'
  rw [h.ding s o e (x := x.place id u) (y := x.place id u') hx hx]
  erw [s.dry_place x hx id u, s.dry_place x hx id u', h.sends_id (node x hx)]
  rw [←ez, ←ez', (CellAPI.cell w).changeColor e g, ez, ez']
  exact (twin_call s x hx u u').symm

theorem wire [SingAPI S.G] {d}
    (wg : s.deck.WireLaw c.timer (genKit W) d) :
    (h.bell s o e).WireLaw c.timer (localKit v) d where
  matrix hx hy := Spray.matrix (h.spray s o e) wg hx hy
  change {X a} hx x y t :=
    (congrFun (h.chime s o e (.hor X a ()) hx (fun _ => x) (fun _ => y)) t).trans
      (wg.change hx x y t)
  exchange {X a} hx x y t :=
    (congrFun (h.chime s o e (.pair (.hor X a true) (.hor X a false)) ⟨hx, hx⟩
      (fun z => if z then x else y) (fun z => if z then y else x)) t).trans (wg.exchange hx x y t)

open scoped _root_.Topology
open MeasureTheory

def Rings : Prop :=
  ∀ {x y : Rack I v.L (RayStar N)} {f} (hf : Safe c.timer (localKit v) x y f)
    (_ : x.Flat) (_ : y.Flat) (r : ℝ),
    Tendsto (fun j =>
      let i := o.proj j
      Real.exp (-x.energy i) / c.n i *
        callPayoff ((o.read j).law (x.dress i) (y.dress i) (f i)) (c.n i * r))
      o.fl (𝓝 (w.singCall e (h.send (node x hf.src) (node y hf.tgt) f) r))

omit [∀ i, (lock c v i).Central] [∀ i, SlopeTensor (ebb A c i)] [GoodModelAPI]
 [Nontrivial N] [SlopeTensor S] [CellAPI S] in
private theorem local_mass {x : Rack I v.L (RayStar N)} (hx : x.Valid c.timer (localKit v)) :
    (s.berth x hx).rank = x.mass c.timer (localKit v) :=
  s.mass (node x hx)

theorem law [SingAPI S.G] (lg : s.deck.Law c.timer (genKit W))
    (lo : o.Law c.timer (localKit v)) (r : h.Rings (N := N) o e) :
    (h.bell s o e).Law c.timer (localKit v) where
  observation := lo
  nonneg hf := (h.shape s o e hf).nonneg
  anti hf := (h.shape s o e hf).anti
  continuous hf := (h.shape s o e hf).continuous
  tendsto hf := (h.shape s o e hf).tendsto
  convex hf := (h.shape s o e hf).convex
  cong hf _ eq := by
    rw [h.ding s o e hf.src hf.tgt, h.ding s o e hf.src hf.tgt, h.congr (nSafe hf) eq]
  add hf hg t := by
    simp only [h.ding s o e hf.src hf.tgt]
    rw [h.add (nSafe hf) (nSafe hg)]
    exact (CellAPI.cell w).add e (s.paintable ..) (s.paintable ..) _ _ t
  seq hf hg r t := by
    rw [h.ding s o e hf.src hg.tgt, h.ding s o e hf.src hf.tgt, h.ding s o e hg.src hg.tgt,
      h.seq (nSafe hf) (nSafe hg)]
    exact (CellAPI.cell w).seq e (s.paintable ..) (s.paintable ..) (s.paintable ..) _ _ _ _
  zero hf t := by
    rw [h.ding s o e hf.src hf.tgt, h.sends_zero (X := node _ hf.src) (Y := node _ hf.tgt) hf.balance]
    exact (CellAPI.cell w).zero e (s.paintable ..) (s.paintable ..) _
  neg hf := by
    simp only [h.ding s o e hf.src hf.tgt, h.sends_neg
      (nSafe hf)]
    exact (CellAPI.cell w).neg e (s.paintable ..) (s.paintable ..) _
  id hx t := by
    rw [h.ding s o e hx hx, h.sends_id, ← local_mass s hx]
    exact (CellAPI.cell w).id e (s.paintable ..) _
  assoc := Spray.assoc (h.spray s o e) lg
  braid := Spray.braid (h.spray s o e) lg
  lunit := Spray.lunit (h.spray s o e) lg
  runit := Spray.runit (h.spray s o e) lg
  fuse_wire := Spray.fuse_wire (h.spray s o e) lg
  scan hf fx fy z := by
    rw [h.ding_flat s o e hf fx fy]
    exact r hf fx fy z
  spectator hf hd x := by
    rw [h.ding s o e (hf.src.pair hd) (hf.tgt.pair hd),
      h.ding s o e hf.src hf.tgt, ← local_mass s hd]
    erw [h.tensor (nSafe hf) (safeId (node _ hd)), h.sends_id]
    exact (CellAPI.cell w).spectator e (s.paintable _ hf.src id)
      (s.paintable _ hf.tgt id) (s.paintable _ hd id) _ _
  tensor hf hg _ _ q r := by
    rw [h.ding s o e hf.src hf.tgt] at q
    rw [h.ding s o e hg.src hg.tgt] at r
    rw [h.ding s o e (hf.src.pair hg.src) (hf.tgt.pair hg.tgt)]
    erw [h.tensor (nSafe hf) (nSafe hg)]
    exact (CellAPI.cell w).tensor e (s.paintable _ hf.src id)
      (s.paintable _ hf.tgt id) (s.paintable _ hg.src id) (s.paintable _ hg.tgt id) q r

end Harbor

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle

end
end

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
open scoped Ac
open Arith Filter

variable {I : Type} {c : Clock I} {A S : Arith}

variable {J : Ribbon A.B} {p : Passage c.U (ebb A c) S} {F : Frame c S.B}

variable {W : Set A.Place} {N : Type}
variable [Full A] [Full S] [BandAPI A] {b : Spring J p F}

variable [SingAPI S.G]

theorem Skipper.bare_test (s : Skipper b W N) {K : Type} {x y : Rack I (A.boundCat W) K}
    (hx : x.Valid c.timer (genKit W)) (hy : y.Valid c.timer (genKit W))
    (bx : x.Bare) (by' : y.Bare) (u f t) :
    s.deck.call (x.place id u) (y.place id u) f t = 0 ↔
      (s.gush.send (node x hx) (node y hy) f).ScoreCost (s.dry x hx u) (s.dry y hy u) t := by
  rw [Skipper.deck, Ink.place_zero_iff _ _ _ hx hy]
  unfold Ink.Vanishes
  rw [Ink.paint_bare (s.ink.pull id u) (s.ink.pull (fun _ => 0) u) rfl x hx bx,
    Ink.paint_bare (s.ink.pull id u) (s.ink.pull (fun _ => 0) u) rfl y hy by']
  rfl

set_option backward.isDefEq.respectTransparency.types false in
omit [SingAPI S.G] in
private theorem recent (s : Skipper b W N) {X Y : Arbor c (genKit W)} {f}
    (hf : SafeMap X Y f) (free : ∀ᶠ i in c.timer.fl, (genKit W).Free (f i)) :
    ∃ g, S.gen.map (X := b.bed X) (Y := b.bed Y) g = s.gush.send X Y f := by
  obtain ⟨g, hg⟩ := @eventuallyWitness I
    (fun i => @Mor A.B ((X : Tree c A).obj i) ((Y : Tree c A).obj i)) (fun _ => ⟨0⟩) _ _
    (free.mono fun _ h => genKit_free.mp h)
  have hc := s.gush.cong hf (g := fun i => (high W).map (g i)) (hg.mono fun _ hi => hi.symm)
  exact ⟨_, ((s.gush.integral g hf.1).symm).trans hc.symm⟩

namespace Harbor

variable {v : A.Place} [v.Central] {w : S.Place} [w.Central]
  [∀ i, (lock c v i).Central]
  [SlopeTensor A] [∀ i, SlopeTensor (ebb A c i)]
  (h : Harbor b v w)
  [GoodModelAPI]

variable (s : Skipper b W N) (o : Observation I v.L) (e : w.Eval)

variable [Nontrivial N] [SlopeTensor S] [CellAPI S]

variable [p.PairTwistRules] {K : Type}
  {x y : Rack I (A.boundCat W) K} {f : Arr x.obj y.obj}

theorem agree (hv : v ∈ W) (hf : Safe c.timer (genKit W) x y f)
    (bx : x.Bare) (by' : y.Bare) (free : ∀ᶠ i in c.timer.fl, (genKit W).Free (f i))
    (u t) :
    s.deck.call (x.place id u) (y.place id u) f t = 0 ↔
    (h.bell s o e).call (x.place id u) (y.place id u)
      (fun i => (v.showT hv).map (f i)) t = 0 := by
  obtain ⟨g, hg⟩ := recent s (nSafe hf) free
  have l := (h.lit hv s.sound (nSafe hf)).2
  rw [s.bare_test hf.src hf.tgt bx by']
  erw [h.dong s o e hf.src hf.tgt, ← l, ← hg]
  erw [w.showing_map (s.berth x hf.src) (s.berth y hf.tgt) g]
  exact ((CellAPI.cell w).agree e (s.paintable x hf.src u) (s.paintable y hf.tgt u)
    (s.bare _ hf.src bx) (s.bare _ hf.tgt by') g t).symm

theorem dom (hv : v ∈ W) (hf : Safe c.timer (genKit W) x y f)
    (hb : ∀ᶠ i in c.timer.fl, v.HasBound ((v.showT hv).map (f i)) 0)
    (u t)
    (k : s.deck.call (x.place (fun _ => 0) u) (y.place (fun _ => 0) u) f t = 0) :
    (h.bell s o e).call (x.place id u) (y.place id u)
      (fun i => (v.showT hv).map (f i)) t = 0 := by
  have cost := (s.test hf.src hf.tgt u _ _).mp k
  obtain ⟨m, l⟩ := h.lit hv s.sound (nSafe hf)
  have bd := h.bound (t := 0) (lit_safe hv (nSafe hf))
    (hb.mono fun _ hi => by rw [mul_zero]; exact hi)
  erw [h.dong s o e hf.src hf.tgt, ← l]
  rw [← l] at bd
  exact (CellAPI.cell w).rendering e (s.paintable x hf.src u)
    (s.paintable y hf.tgt u) m bd cost

end Harbor

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle

end
end
