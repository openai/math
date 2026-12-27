module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Motion.Ride
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Motion.Splinters
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mobility
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CastStage


/-! ## Dispatch mobility

For the leap between two stepped (or stepped to plated) slots, the
movement already covers its horizontal fee. We can thus use the simple
bore criterion in rational Glass, without concerns of clearing at an
enlarged pole bound. The dispatch logo sees only the root change (if any).
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

namespace BSD.P4.Motion

open _root_.CategoryTheory CategoryTheory P2 SharedCat QSlot
open scoped Entries

variable {C : Context} {W : WX C}

abbrev diamond (C : Context) := Glass.rat C.R

def Avatar (i : W.α) (L : Logo W.I)
    {x y : Active.Word W} {ks b}
    (f : Sat (W.stage (diamond C) ks x) (W.stage (diamond C) ks y) b) : Prop :=
  ∃ g : Active.SatOp W x y ks b, Branded i L g ∧
    (W.window (diamond C) ks x).Rel (W.window _ ks y) g f

def Slip (i : W.α) (L : Logo W.I) (ks : List (Cut W.T))
    (x y : W.Box) (X Y : Dress C)
    (φ : X.rawG (diamond C) ⟶ Y.rawG (diamond C)) :=
  ∀ (hx : x.SeesG (diamond C) i X) (hy : y.SeesG (diamond C) i Y),
    ∃ (b : W.T) (f : Sat (x.slotG (diamond C)) (y.slotG _) b)
      (g : Sat (W.stage (diamond C) ks x.w) (W.stage _ ks y.w) b)
      (r : Restr (W.XG (diamond C) y.w) ks y.ps)
      (h : x.d + b ≤ y.d),
      Bore f g r ∧ Avatar i L g ∧
      hx.send hy (f.Γ.app _ _ h) = φ

section
variable {I T : Type*}
  [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  {E : Type*} [Category* E] [Abelian E]
  {X Y : Sh I T E} {ps qs ks : List (Cut T)} {b : T}

lemma bore_flex {F : Sat (QSlot X qs) (QSlot Y qs) b}
    {G : Sat (QSlot X ks) (QSlot Y ks) b}
    {r : Restr X ks qs} {s : Restr Y ks qs} (h : G.descend r s = F) :
    Bore F G s := by
  subst F
  intro U V a _
  rw [← π_res_app _ _ _ r, Category.assoc, Sat.res_descend]

lemma bore_ship {F : Sat (QSlot X qs) (QSlot Y qs) b}
    {G : Sat (QSlot X ks) (QSlot Y ks) b}
    {r : Restr X ks qs} {s : Restr Y ks qs} (h : G.descend r s = F)
    (t : Restr X ps qs) :
    Bore (F.prepend (QSlot.res _ _ _ t)) G s := by
  subst F
  intro U V a _
  rw [Sat.prepend_app, ← Category.assoc]
  rw [π_res_app, ← π_res_app _ _ _ r, Category.assoc, Sat.res_descend]
end

lemma avatar_eval {i : W.α} {L : Logo W.I} {x y : Active.Word W}
    {k : Gate W.b W.I} {b : W.T} {f : ∀ j, WOp (x j) (y j)}
    (h : W.station.Works k b f)
    (key : (k.key i).Parallel L.key)
    (mat : ∀ z, HEq ((f i).mat L.p z) (L.mark z)) :
    Avatar i L (W.evalG (diamond C) (k.cuts W.dial) b f) :=
  ⟨_, ⟨_, _, h.horizontal _, key, mat⟩, W.rel_evalG _ _ _ _⟩

open Rect
section
variable {i : W.α} {x y : W.I} {ps qs : List (Cut W.T)}
    {D E : Backdrop C} {p q : Packet}
    {Y : Primary}
    (h : W.Anchor i D Y.height p ps x) (k : W.Anchor i E Y.height q qs y)
    {c d : ℝ} {a : Rect.Caps} {s t : W.T}

lemma slip_move {w} (e : Leap Y.height p q c d w) (α : Contact Y.height p q) (base : D ≤ E)
    (hs : W.Deck i D p 0 s) (ht : W.Deck i E q (w.cost Y) t) :
    Slip i (moveLogo Y x y) (h.courier k e).cuts
      ((W.shelf ps (W.voice Y x c)).box s)
      ((W.shelf qs (W.voice Y y d)).box t) _ _
      (h.sentDispatch Y k e α base hs ht) := by
  intro _ _
  let F := h.courier k e
  have a := F.works Y
  have desc := WX.evalG_descend (diamond C) a.has
    (k.orderly (F.src Y)) (k.orderly (F.tgt Y)) (h.gate_restr k e α)
  refine ⟨_, _, _, _, _, bore_ship desc _, ?_, rfl⟩

  refine avatar_eval a (gate_key F.ctrl ..) (fun z => ?_)
  rw [F.mat]
  rfl

def flexLogo (d : Type) (Y : Primary) : Logo d where
  p := default
  key := .glob
  rows := (symbol Y).ι
  cols := (symbol Y).ι
  mark _ := 1

lemma slip_flex (g : c ≤ d) (hs : W.Deck i D p a s) :
    Slip i (flexLogo W.I Y) []
      ((W.shelf ps (W.voice Y x c)).box s)
      ((W.shelf ps (W.voice Y x d)).box s) _ _
      (h.sentFlex Y hs c d) := by
  intro _ _
  have wr := W.flex_works (x := x) Y h.light g
  have lay (z) := h.orderly (W.voice_ok Y x z h.light)
  have sq := WX.evalG_descend (diamond C) wr.has (lay _) (lay _) (W.station.restr_nil)
  refine ⟨_, _, _, _, (add_zero _).le, bore_flex sq, avatar_eval wr .glob (fun _ => ?_), ?_⟩
  · erw [WOp.mat_cutoff]
    rfl
  · rw [Sat.Γ_app]
    rfl
end

variable {d J : Type} [Fintype d] [LinearOrder d] {z : Plot C d J}

lemma Coupon.slip {X Y : J → Dress C} (x : Coupon z X) (y : Coupon z Y)
    (p : Pen z) {ks} (s : z.Simple ks) (L : Logo d)
    {φ : cash X ⟶ cash Y}
    (t : ∀ j, Slip () L (z.l.cuts j ks) (x.box j) (y.box j) (X j) (Y j) (φ j)) :
    (x.touch p).OK (y.touch p) φ := by
  choose b F G r h bore av eq using fun j =>
    t j ((x.capQ j).sees ()) ((y.capQ j).sees ())
  let f : z.l.Bus x.t y.t := ⟨b, F⟩
  let g : z.l.Bus ⟨x.t.w, ks⟩ ⟨y.t.w, ks⟩ := ⟨b, G⟩
  have hg : z.Calibrated g := by
    intro i j
    obtain ⟨u, ⟨k, m, hm, hk, h⟩, a⟩ := av i
    obtain ⟨v, ⟨l, n, hn, hl, h'⟩, a'⟩ := av j
    exact Panel.Badge.make ⟨k, u, m, a, hm⟩ ⟨l, v, n, a', hn⟩
      (parallel_through hk hl)
      (fun z => (h z).trans (h' z).symm)
  let τ : z.l.Transfer y.t.w ks y.t.ps :=
    ⟨fun j => QSlot.res _ _ _ (r j), fun _ => QSlot.π_res ..⟩
  have pay : f.Paid x.D y.D := h
  exact x.bill y pay eq
    (p.route (f := f) s τ hg bore pay h x.voice y.voice x.top y.top)

end BSD.P4.Motion

end

/-! ## Racks

A rack specifies the list of cuts of a packet being scaled. The coupon
and slot deck witnesses for each position on the rack -- homogeneous
cutoff and cap -- follow. This file proves that all pole arrows and
sent cutoff rises on the rack are mobile.
-/

@[expose] public noncomputable section

namespace BSD.P4.Motion.Exhibit
open _root_.CategoryTheory CategoryTheory Rect P2 SharedCat
open scoped Entries

variable {B : Basin} {Ω : Set ℝ} {d J : Type} [Fintype d] [LinearOrder d]
    (e : Exhibit B Ω d J)

abbrev jump (j : J) := Real.log (e.r j).s

structure Bias where
  c : ℝ
  atJ : J → ℝ
  rise (j) : atJ j = c + e.jump j

structure Coil where
  c : Cap
  atJ : J → Cap
  move : e.Moves c atJ

abbrev still : e.Coil := ⟨0, fun _ => 0, e.moves_zero⟩
abbrev atBias (r : ℝ) : e.Bias := ⟨r, fun _ => _, fun _ => rfl⟩
abbrev atCoil (r : Cap) : e.Coil := ⟨r, fun _ => _, fun _ => rfl⟩

structure Rack (Y : Primary) where
  q : Packet
  p : J → Packet
  view (j) : ((p j).face : Set ℝ) ⊆ e.focus
  slab (j) : (p j).slab = q.slab.plus (e.jump j)
  x : d
  active : x ∈ e.A
  root : e.k x = q.root
  ps : List (Cut (TT d))
  notches : ∀ c ∈ ps, e.z.l.Notch c

  anchor (j) : e.z.W.Anchor () (e.D j) Y.height (p j) (e.z.l.cuts j ps) x

namespace Rack
variable {e} {Y : Primary} (r : e.Rack Y) (a : e.Bias) (b : e.Coil) (j : J)

lemma root_eq : (r.p j).root = r.q.root :=
  (r.anchor j).root.symm.trans r.root

abbrev hi : e.Bias :=
  ⟨r.q.slab.hi, fun j => (r.p j).slab.hi, fun j => congrArg Slab.hi (r.slab j)⟩

abbrev lo : e.Bias :=
  ⟨r.q.slab.bottom, fun j => (r.p j).slab.bottom, fun j => by simp [r.slab]⟩

include r in
lemma bed : e.z.W.stamp () (e.z.l.posn j 0) = (e.D j).rect := by
  have h : e.Sight (P3.Stars.Aster.single (e.k r.x)) := by
    simp [Sight, P3.Stars.Aster.single, r.active]
  rw [e.at_zero h j 1]
  let P : Packet := .step ((e.D j).star (P3.Stars.Aster.single (e.k r.x))) r.q.slab
  have h' : e.z.W.Deck () (e.D j) P 0 _ :=
    (e.lay h j 1).legging_deck () r.q.slab 0
  rw [map_zero, add_zero] at h'
  exact (e.z.W.deck_zero ..).mp h'

abbrev tray : Tray d := ⟨.ins (.plus Y) r.x a.c, r.ps⟩

abbrev level := e.z.l.posn j (tack r.x b.c)

lemma deck : e.z.W.Deck () (e.D j) (r.p j) (b.atJ j) (r.level b j) := by
  unfold level
  rw [← zero_add (tack r.x b.c), (e.z.l.posn j).add,
    e.tack_lin (b := cap (b.atJ j)) j _ (fun _ => b.move j)]
  exact (r.anchor j).deck_pole (r.bed j) _ rfl

abbrev booth :=
  (e.z.W.shelf (e.z.l.cuts j r.ps) (e.z.W.voice Y r.x (a.atJ j))).box (r.level b j)
abbrev cloth :=
  (e.D j).cuff Y (r.p j) (a.atJ j) (b.atJ j)

lemma box :
    e.z.boxAt (r.tray a) (tack r.x b.c) j = r.booth a b j := by
  unfold booth
  rw [a.rise]
  rfl

lemma sees :
    (e.z.boxAt (r.tray a) (tack r.x b.c) j).Sees () (r.cloth a b j) := by
  rw [box]
  exact (r.anchor j).cuff (.clear _) (r.deck b j) _ _

@[instance_reducible] def ticket : Coupon e.z (r.cloth a b) where
  t := r.tray a
  D := tack r.x b.c
  top := e.tack_top r.active _
  voice := Desk.voice_ins r.active _ _
  cuts := r.notches
  valid j := (r.sees a b j).valid
  subset j := (r.sees a b j).subset
  addr j := (r.sees a b j).addr

lemma box_ticket : (r.ticket a b).box j = r.booth a b j := r.box ..

abbrev casefile := cash (r.cloth a b)

variable {a b} {c : e.Bias} {k : e.Coil} (P : Pen e.z)

abbrev lift (a : e.Bias) (b k : e.Coil) : r.casefile a b ⟶ r.casefile a k :=
  res _ _
abbrev flex (a c : e.Bias) (b : e.Coil) : r.casefile a b ⟶ r.casefile c b :=
  fun j => (r.anchor j).sentFlex Y (r.deck b j) (a.atJ j) (c.atJ j)

abbrev light (a : e.Bias) (b : e.Coil) : Touch P (r.casefile a b) :=
  (r.ticket a b).touch P

lemma ok_lift (g : ∀ j, b.atJ j ≤ k.atJ j) :
    (r.light P a b).OK (r.light P a k) (r.lift a b k) :=
  Coupon.ok_res _ _ P (fun j => (e.D j).cuff_refines _ _ _ (g j))

lemma ok_flex (g : ∀ j, a.atJ j ≤ c.atJ j) :
    (r.light P a b).OK (r.light P c b) (r.flex a c b) := by
  refine Coupon.slip _ _ P (ks := []) (.inl rfl) (flexLogo d Y) (fun j => ?_)
  rw [box_ticket, box_ticket]
  exact slip_flex (Y := Y) (r.anchor j) (g j) (r.deck b j)

abbrev packet : Sheets B.toContext J :=
  fun j => (e.D j).K Y (r.p j)

abbrev exit (a : e.Bias) (b : e.Coil) : r.casefile a b ⟶ r.packet :=
  fun j => (e.D j).vent Y (r.p j) (a.atJ j) (b.atJ j)

lemma halo :
    B.toContext.inBlockQ (B.toContext.halo ((e.D j).foot (r.p j).face)) ≤ e.z.R :=
  B.toContext.inBlockQ_mono
    (B.toContext.halo_mono (Set.union_subset ((r.view j).trans e.focus_s)
      ((e.live_all j).trans e.axes_s)))

lemma feet : B.toContext.inBlockQ ((e.D j).foot (r.p j).face) ≤ e.z.R :=
  (B.toContext.inBlockQ_mono (B.toContext.subset_halo _)).trans (r.halo j)

lemma lift_exit (g : ∀ j, b.atJ j ≤ k.atJ j) :
    r.lift a b k ≫ r.exit a k = r.exit a b :=
  funext fun j => (e.D j).res_vent _ _ _ (g j)

variable {V : Sheets B.toContext J} {t : Touch P V}
    {f : r.packet ⟶ V}

lemma advance (g : ∀ j, b.atJ j ≤ k.atJ j) :
    (r.light P a b).OK t (r.exit a b ≫ f) ↔
      (r.light P a k).OK t (r.exit a k ≫ f) := by
  rw [← lift_exit _ g, Category.assoc]
  refine ⟨fun h => (r.ok_lift P g).drop h (fun _ => rfl) (fun m => ?_),
    (r.ok_lift P g).comp⟩
  have q : IsoOver (r.lift a b k m) e.z.R :=
    ((e.D m).isoOver_cuff Y (r.anchor m).here _ (g m)).mono (r.feet m)
  have := q.iso
  exact ⟨_, q.back, IsIso.inv_hom_id _⟩

omit [Fintype d] [LinearOrder d] in
lemma coil_mono (g : b.c ≤ k.c) (j : J) : b.atJ j ≤ k.atJ j := by
  rw [b.move j, k.move j]
  exact smul_le_smul_of_nonneg_left g (e.r j).pos.le

lemma extend (h : (r.light P a b).OK t (r.exit a b ≫ f)) (k) :
    (r.light P a k).OK t (r.exit a k ≫ f) := by
  obtain ⟨m, x, y⟩ := exists_ge_ge b.c k.c
  exact (r.advance P (coil_mono (k := e.atCoil m) y)).mpr
    ((r.advance P (coil_mono x)).mp h)

def Opens (a : e.Bias) : Prop :=
  ∃ t : Touch P r.packet,
    ∀ b, (r.light P a b).OK t (r.exit a b)

lemma opens (h : ∃ t, (r.light P a b).OK t (r.exit a b)) : r.Opens P a := by
  obtain ⟨t, ht⟩ := h
  refine ⟨t, fun k => ?_⟩
  simpa only [Category.comp_id] using r.extend P (b := b) (a := a) (t := t)
    (f := 𝟙 _) (by simpa only [Category.comp_id]) k

def Past (a : e.Bias) : Prop :=
  ∀ j, (r.p j).slab.hi ≤ a.atJ j

lemma past (g : r.q.slab.hi ≤ a.c) : r.Past a := by
  intro j
  rw [r.slab, a.rise]
  exact add_le_add g le_rfl

def Solo := ∀ j, ∃ s I, r.p j = .step s I

lemma solo_opens (u : r.Solo) (g : r.Past a) : r.Opens P a := by
  apply opens (b := e.still)
  have hlt (j) : r.lo.atJ j ≤ a.atJ j := (r.p j).slab.bottom_hi.trans (g j)
  refine Touch.cokernel (fun _ : Unit => r.light P r.lo e.still)
    (fun _ => r.ok_flex P hlt) (fun j => ?_)
  obtain ⟨_, z, s, t, e₁, e₂, hs, ht⟩ :=
    (r.anchor j).vent_sequence Y (u j) (r.deck e.still j) (g j)
  refine ⟨Log.Proj.Hom.overMono (r.halo j) ((e.D j).vent_over _ _ _ _), fun _ => z, s, fun _ => t,
    Log.Proj.Hom.overMono (r.feet j) hs, fun _ => Log.Proj.Hom.overMono (r.feet j) ht, e₁, ?_⟩
  rw [Fintype.sum_unique]
  exact e₂

end Rack
namespace Rack

variable {e} {Y : Primary} (r s : e.Rack Y) (a c : e.Bias)

structure Jump where
  w : Spoke
  leap : Leap Y.height r.q s.q a.c c.c w

open Filter in
lemma jumps : ∀ᶠ t in atTop, Nonempty (Jump r s a (e.atBias t)) := by
  obtain ⟨t, w, _, g⟩ := r.q.leap Y.height s.q a.c 0
  filter_upwards [Filter.eventually_ge_atTop t] with _ h
  exact ⟨w, { g with
    same k := ⟨(g.same k).1, (g.same k).2.trans h⟩
    move k := ⟨(g.move k).1.mono le_rfl h, (g.move k).2⟩ }⟩

abbrev Meets := ∀ j, Contact Y.height (r.p j) (s.p j)

namespace Jump
variable {r s a c} (g : Jump r s a c) (j : J)

abbrev plume : Spoke := fun x => (g.w x).scale (e.jump j) (e.jump j)

lemma zoom : Spoke.Zoom (e.r j).s g.w (g.plume j) :=
  ⟨(e.r j).pos, fun x t => by simp [plume, jump, Real.exp_log (e.r j).pos]⟩

lemma arc : Leap Y.height (r.p j) (s.p j) (a.atJ j) (c.atJ j) (g.plume j) := by
  rw [a.rise, c.rise]
  exact g.leap.zoom (by rw [Real.exp_log (e.r j).pos]; exact g.zoom j)
    (r.root_eq j) (s.root_eq j) (r.slab j) (s.slab j)

abbrev due : e.Coil :=
  ⟨g.w.cost Y, fun j => (g.plume j).cost Y, fun j => (g.zoom j).cost Y⟩

abbrev mail := (r.anchor j).courier (s.anchor j) (g.arc j)

open LegTwist in
lemma gate : ∃ ks, e.z.Simple ks ∧ ∀ i,
    e.z.l.cuts i ks = (g.mail i).cuts := by
  by_cases h : r.x = s.x
  · refine ⟨[], .inl rfl, fun i => ?_⟩
    have eq : (g.mail i).gate = .glob := by
      unfold WX.Courier.gate
      simp [h]
    rw [WX.Courier.cuts, eq]; rfl
  refine ⟨[edgeCut r.x s.x g.w.seamCut], Plot.single (Desk.Tooth.edge r.active s.active _),
    fun i => ?_⟩
  rw [(g.mail i).cuts_move h]
  refine congrArg (fun x => [x]) (Subtype.ext ?_)

  change (e.z.l.posn i).lin (pair r.x s.x g.w.seam) = pair _ _ _
  rw [e.lin_pair, ← (g.zoom i).seam]
  rfl

variable (h : r.Meets s)
abbrev send : r.casefile a e.still ⟶ s.casefile c g.due :=
  fun i => (r.anchor i).sentDispatch Y (s.anchor i) (g.arc i) (h i) le_rfl
    (r.deck e.still i) (s.deck g.due i)

variable (P : Pen e.z)
lemma ok_send : (r.light P a e.still).OK (s.light P c g.due) (g.send h) := by
  obtain ⟨ks, u, k⟩ := g.gate
  refine Coupon.slip _ _ P u (moveLogo Y r.x s.x) (fun i => ?_)
  rw [box_ticket, box_ticket, k]
  exact slip_move (Y := Y) (r.anchor i) (s.anchor i) (g.arc i) (h i) le_rfl
    (r.deck e.still i) (s.deck g.due i)
end Jump

variable {r s a c}

abbrev dart (h : r.Meets s) : r.packet ⟶ s.packet :=
  fun i => Backdrop.fly le_rfl Y (h i)

/-- Carry the target seal backwards through the leap. -/
lemma Jump.carry (g : Jump r s a c) (h : r.Meets s) (P : Pen e.z)
    (pa : r.Past a) (pc : s.Past c) (ready : s.Opens P c) :
    ∃ t, ∀ b, (r.light P a b).OK t (r.exit a b ≫ dart h) := by
  obtain ⟨t, k⟩ := ready
  refine ⟨t, r.extend P ((g.ok_send h P).comp (k g.due) |>.of_eq (fun i => ?_))⟩
  exact ((r.anchor i).vent_fly Y (s.anchor i) (g.arc i) (h i) le_rfl
    (r.deck e.still i) (s.deck g.due i) (pa i) (pc i)).symm

open Filter in
def OpensLate (s : e.Rack Y) (P : Pen e.z) : Prop :=
  ∀ᶠ t in atTop, s.Opens P (e.atBias t)

lemma carry {P : Pen e.z} (ready : s.OpensLate P)
    (h : r.Meets s) (pa : r.Past a) (b : e.Coil) :
    ∃ t, (r.light P a b).OK t (r.exit a b ≫ dart h) := by
  obtain ⟨_, ⟨g⟩, k, late⟩ :=
    ((jumps r s a).and (ready.and (Filter.eventually_ge_atTop s.q.slab.hi))).exists
  obtain ⟨t, u⟩ := g.carry h P pa (s.past late) k
  exact ⟨t, u b⟩

end Rack
end BSD.P4.Motion.Exhibit

end
end OAI.NumberTheory.BirchSwinnertonDyer
