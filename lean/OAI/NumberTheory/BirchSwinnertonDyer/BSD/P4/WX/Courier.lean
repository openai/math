module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Vault
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Anchor.Shelter
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spoke.Ctrl.Ticket
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WardReach
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WardContact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Works

/-!
# Carrying via a spoke

A direct paid operation on a leg slot (for use with
`Rect.Leap`) using the same payloads as ribbon switch.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.WX

open Rect P2 SharedCat _root_.CategoryTheory CategoryTheory

variable {C : Context} (W : WX C)

structure Courier (x y : W.I) (c d : ℝ) (w : Spoke) : Prop where
  light : W.b.Light
  valid : w.Valid
  same : x = y → w = 0 ∧ c ≤ d
  move : x ≠ y → w.CanSwitch c d

namespace Courier

variable {W} {x y : W.I} {c d : ℝ} {w : Spoke}
variable (f : W.Courier x y c d w)


include f in
theorem ctrl : Spoke.Ctrl W.b.u (fun _ => w) :=
  Spoke.Ctrl.const _ f.valid

abbrev gate := f.ctrl.gate x y

abbrev cuts := f.gate.cuts W.dial

@[simp] theorem gate_same (f : W.Courier x x c d w) : f.gate = .glob := f.ctrl.gate_same _

theorem gate_move (n : x ≠ y) :
    f.gate = .edge x y f.ctrl.seamCut :=
  f.ctrl.gate_move n

theorem cuts_move (n : x ≠ y) :
    f.cuts = [LegTwist.edgeCut x y f.ctrl.seamCut] := by
  rw [cuts,f.gate_move n,Gate.cuts_edge]
  rfl


variable (Y : Primary)

/-- Pocket twist needed for payment, as pole at target. -/
def fee (_ : W.Courier x y c d w) (Y : Primary) : W.T :=
  W.pole y (Ctrl.const _ (w.cost Y))

theorem nonneg : 0 ≤ f.fee Y :=
  map_nonneg _ (fun _ => f.valid.cost_nonneg Y)

abbrev payload (_ : W.Courier x y c d w) (Y : Primary) (i : W.α) :
    WOp (W.voice Y x c i) (W.voice Y y d i) :=
  (w.go x y (.ins (.plus Y) () c) (.ins (.plus Y) () d)).op

theorem mat (i) (p) (g) :
    (f.payload Y i).mat p g = Y.obj.act p (g y / g x) := by
  erw [payload,w.mat_go]
  change (Ribbon.align Y.obj.ι Y.obj.ι).castInt _ * _ = _
  rw [Ribbon.align_self,Matrix.castInt_one,Matrix.one_mul]
  rfl



include f in
theorem src : W.Valid (W.voice Y x c) :=
  W.voice_ok _ _ _ f.light

include f in
theorem tgt : W.Valid (W.voice Y y d) :=
  W.voice_ok _ _ _ f.light

theorem works :
    W.station.Works f.gate (f.fee Y) (f.payload Y) :=
  f.ctrl.works_go (W := W)
    (.const _ (.ins (.plus Y) () c)) (.const _ (.ins (.plus Y) () d)) (.inl f.light)
    (fun e _ => ⟨(f.same e).1,.ins ((f.same e).2)⟩)
    (fun n _ => .ins (f.move n))

variable {ps qs : List (Cut W.T)}

theorem has (h : W.Orderly qs) (k : W.station.Restr f.cuts qs) :
    W.station.Has qs (f.fee Y) (f.payload Y) :=
  (f.works Y).has.res (h (f.src Y)) (h (f.tgt Y)) k

abbrev carry (g : Glass C.R) (qs) :
    Sat (W.stage g qs (W.voice Y x c)) (W.stage g qs (W.voice Y y d)) (f.fee Y) :=
  W.evalG g qs (f.fee Y) (f.payload Y)

/-- Shipped Sat operation: restriction then carrier. -/
abbrev ship (g : Glass C.R) (h : W.Orderly qs) (r : W.station.Restr ps qs) :
    Sat (W.stage g ps (W.voice Y x c)) (W.stage g qs (W.voice Y y d)) (f.fee Y) :=
  (f.carry Y g qs).prepend (QSlot.res _ _ _ (h.restrG r (f.src Y) g))

end Courier


namespace Anchor
variable {n : ℕ}

variable {W} {i : W.α} {x y : W.I} {c d : ℝ} {w : Spoke}
variable {D E : Backdrop C} {p q : Packet} {ps qs : List (Cut W.T)}
variable (h : W.Anchor i D n p ps x) (k : W.Anchor i E n q qs y)
include h k

theorem roots : x = y ↔ p.root = q.root :=
  (W.k i).injective.eq_iff.symm.trans (by rw [h.root,k.root])

theorem courier (e : Leap n p q c d w) :
    W.Courier x y c d w :=
  ⟨h.light,e.valid,fun s => e.same ((h.roots k).mp s),
    fun n => (e.move ((h.roots k).not.mp n)).1⟩

theorem gate_restr (e : Leap n p q c d w) (a : Contact n p q) :
    W.station.Restr (h.courier k e).cuts qs := by
  by_cases ne : x = y
  · subst y
    rw [Courier.cuts, Courier.gate_same, Gate.cuts_glob]
    exact W.station.restr_nil
  rw [Courier.cuts_move _ ne]
  have both : W.station.Restr [legBand n h.light x p.slab, legBand n k.light y q.slab] qs :=
    (Station.restr_append (ps := [_]) (qs := [_])).mpr ⟨h.restr_leg.trans (h.contact k a.spanway),
      k.restr_leg⟩
  refine (W.restr_thick ne _ _ _ ?_).trans both
  intro j
  exact ⟨_,_,_,_,n,n,p.slab.bottom_hi,q.slab.bottom_hi,rfl,rfl,
    (e.move ((h.roots k).not.mp ne)).2⟩


theorem leap_fee (e : Leap n p q c d w) (base : D ≤ E) (Y : Primary)
    {s t} (hs : W.Deck i D p 0 s) (ht : W.Deck i E q (w.cost Y) t) :
    s + (h.courier k e).fee Y ≤ t := by
  apply h.stamp_mono
  rw [(W.stamp i).add, (W.deck_zero i D).mp hs, Courier.fee, stamp_pole,
    k.root, ht]
  exact add_le_add (Backdrop.rect_mono base) le_rfl


abbrev dispatch (e : Leap n p q c d w) (a : Contact n p q) (Y) (g) :=
  (h.courier k e).ship Y g k.orderly (h.contact k a.spanway)

end Anchor
end BSD.P4.WX

namespace BSD.P4.WX

open Rect P2 SharedCat _root_.CategoryTheory CategoryTheory

variable {C : Context} (W : WX C) (g : Glass C.R)

abbrev flexOp (Y : Primary) (x : W.I) (c d : ℝ) (i : W.α) :
    WOp (W.voice Y x c i) (W.voice Y x d i) :=
  WOp.cutoff (.plus Y) x c d

abbrev flex (ps : List (Cut W.T)) (Y : Primary) (x : W.I) (c d : ℝ) :
    W.stage g ps (W.voice Y x c) ⟶ W.stage g ps (W.voice Y x d) :=
  W.evalG0 g ps (W.flexOp Y x c d)

abbrev flexAt (ps : List (Cut W.T)) (Y : Primary) (x : W.I) (c d : ℝ) (s : W.T) :=
  (Γmap (W.flex g ps Y x c d)).app s

variable {W} {x : W.I} {c d : ℝ} {w : Spoke} (Y : Primary)

theorem Courier.fee_same (f : W.Courier x x c d w) :
    f.fee Y = 0 := by
  obtain ⟨rfl,-⟩ := f.same rfl
  simp [fee]

theorem Courier.payload_same (f : W.Courier x x c d w) :
    f.payload Y = W.flexOp Y x c d := by
  funext i
  rw [payload,w.go_same]
  have e : Ribbon.align (Wrd.ins (.plus Y) () c).ι (Wrd.ins (.plus Y) () d).ι = 1 :=
    Ribbon.align_self Y.obj.ι
  rw [e]; rfl


variable (W)

theorem flex_works (b : W.b.Light) (le : c ≤ d) :
    W.station.Works .glob 0 (W.flexOp Y x c d) := by
  have f : W.Courier x x c d 0 := ⟨b,Spoke.valid_zero,fun _ => ⟨rfl,le⟩,fun n => (n rfl).elim⟩
  simpa only [f.payload_same, f.gate_same, f.fee_same] using f.works Y

theorem flex_has {ps : List (Cut W.T)} (b : W.b.Light) (h : W.Orderly ps) (le : c ≤ d) :
    W.station.Has ps 0 (W.flexOp Y x c d) :=
  (W.flex_works Y b le).has.qslot (h (W.voice_ok _ _ _ b)) (h (W.voice_ok _ _ _ b))

end BSD.P4.WX

end OAI.NumberTheory.BirchSwinnertonDyer
