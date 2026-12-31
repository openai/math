module
public import OAI.Geometry.PlaneColoring.Pipes.Polish
public import OAI.Geometry.PlaneColoring.Book.Place
public import OAI.Geometry.PlaneColoring.Cover.PersistenceAndRecurrence
import OAI.Geometry.PlaneColoring.Pipes.ArrayPlan
import OAI.Geometry.PlaneColoring.Pipes.Case.Rules
import OAI.Geometry.PlaneColoring.Pipes.Score.Naturality
import OAI.Geometry.PlaneColoring.Regal.MeshFacts

/-!
Interpreting the polish exclusions.

For a placed ticket, the selected pattern is actual in a suitable
view. Transform the score accordingly and embed those angles in a
Wave mesh: the SAT assumptions in the query then hold.
-/

open OAI.Tactic

noncomputable section
namespace OAI.Geometry.PlaneColoring.Pipes.Polish
open Book Fan Regal

variable {H : Cover} {s : Score H}

section Actual

lemma reached (t : Ticket) (h : Hint) :
    (t.square.corner (idx h t.square)).reached := by
  unfold idx
  split
  · assumption
  · unfold Ticket.square; split <;> rfl

def second (h : Hint) : Bool := if h.same then h.first else !h.first

lemma order_pair (v : View s) (A : Bool → Ang) (h : Hint) :
    order h (v.pair (A false) (A true)) =
      v.pair (A h.first) (A (second h)) := by
  unfold order
  have e : (if h.first then (v.pair (A false) (A true)).swap else v.pair (A false) (A true)) =
      v.pair (A h.first) (A (!h.first)) := by
    cases h.first
    · rfl
    · exact (v.pair_swap ..).symm
  rw [e]
  unfold repeatOrNot second
  split
  · simp [View.pair, View.gap_self]
  · rfl

variable [Sound]

lemma spin_stab (h : Hint) (t : Ty) : (spin h t).stab t := by
  unfold spin
  split
  · assumption
  · exact Sound.stab_iff.mpr ⟨GI.valid_zero, by rw [Sound.frame_zero, Sig.turn_one]⟩

variable [Census s]

def Actual (s : Score H) [Census s] (w : Pattern) : Prop :=
  ∃ (v : View s) (x y : Ang),
    w.toPair = v.pair x y ∧
    (w.triple → ∃ on, w.tail = (v.next x on).pipe y)

lemma augment_actual {z : Place} {sq : Square} (m : Match s z sq) (i : Book.Ix)
    (h : Hint) (v : View s) (vx : v.x = z.pos i)
    (into : GI) (vf : v.f.frame = into.frame * z.f.frame) :
    Actual s (augment h (v.pair (z.dir i h.first) (z.dir i (second h))) into
      (sq.corner (otherIx i h.first))) := by
  let j := otherIx i h.first
  let x := z.dir i h.first
  let y := z.dir i (second h)
  refine ⟨v, x, y, rfl, ?_⟩
  simp only [augment, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true]
  rintro ⟨⟨⟨-,same⟩,on⟩,r⟩
  change (v.pipe x).on = true at on
  let u := m.view j r
  have loc : u.x = (v.next x on).x := by
    rw [View.x_next, m.x, vx, Place.pos_other]
  have frame : u.delta (v.next x on) =
      (v.pipe x).g.inv.comp (into.comp (sq.corner j).g) := by
    apply Sound.frame_inj (View.valid_delta ..) (Sound.valid_comp ..)
    rw [View.frame_delta, View.f_next, m.f]
    simp [vf, mul_assoc]
  have e : y = z.dir j (!h.first) := by
    rw [Place.dir_parallel]
    simp [y, second, same]
  refine ⟨on, ?_⟩
  change ((v.pipe x).g.inv.comp (into.comp (sq.corner j).g)).q _ = _
  rw [← frame, ← m.pipe j r, ← e]
  exact View.pipe_delta _ _ loc _

lemma select_actual {z : Place} {t : Ticket}
    (m : Match s z t.square) (h : Hint) :
    Actual s (select h t.square) := by
  let i := idx h t.square
  have r := reached t h
  let g := spin h (t.square.corner i).ty
  have stab : g.stab (m.view i r).ty := by rw [m.ty]; exact spin_stab ..
  simp only [select]
  rw [← m.pair i r, order_pair, ← View.pair_turn _ g stab]
  apply augment_actual m
  · rw [View.x_turn, m.x]
  · rw [View.f_turn, m.f]; simp [g, i, mul_assoc]

end Actual

section Port
open Layer

lemma port_read [Sound] (p : Pipe) {g : GI} (hg : g.frame.rev = false)
    {r : Port} (hf : r.field < 5) {a b : C} (ha : a < 6) (hb : b < 6) :
    (see (p.turn g.frame⁻¹)).bit (r.peg a b) ↔
      (see p).bit (r.peg (pc g a) (pc g b)) := by
  unfold Port.peg
  split
  · rw [see_on, see_on, Pipe.turn_on]
  split
  · rw [see_hot, see_hot]
    simp only [Pipe.turn, Half.turn, Pipes.Frame.side, Pipes.Frame.rev_inv, hg, Bool.xor_false]
  split
  · exact Mux.mono_mux p hf hg (Mux.maps_pc g ha)
  · exact Mux.binary_mux p _ hg (Mux.maps_pc g ha) (Mux.maps_pc g hb)

end Port

variable [H.Good] [H.HasParity]

def sig (s : Score H) (p : Plan) : PolishSig p.stage where
  toWireSig := Wire.sig p s
  seen _ v d g q :=
    g.frame.rev = false ∧ q.valid ∧
    ∀ i, (Wire.read p s i v d).turn g.frame⁻¹ = q.decode

lemma rules [Sound] (s : Score H) (p : Plan) :
    Rules (sig s p) where
  wire := Wire.rules p s
  rigid_seen _ _ _ _ := fun _ _ => Iff.rfl
  pin v d g _ f _ _ _ _ step hf ha hb pin := by
    intro i h
    have sign := Case.pin_sign ((Wire.pair_twins p s i step).turn g.frame⁻¹) (h.2.2 i) (.leaf h.2.1) pin
    have sign' := Mux.sign_imp (port_read (Wire.pair p s i v d f) h.1 hf ha hb) sign
    cases f <;> exact sign'

@[expose] public def Verified : Prop :=
  ∀ {st} (x : PolishSig st), Rules x → Query x

variable [Sound] [Census s]

lemma seen (v : View s) {p : Plan} (pt : p.base = v.f.frame.pt v.x)
    {a : Ang} {d : D} (ang : ∀ i, (p.angle i d : Ang) = v.f.frame.sgn a)
    (i : p.stage.Slot) :
    (sig (s.turn v.f.frame) p).seen i rootV d 0 (v.pipe a) := by
  refine ⟨rfl, v.pipe_valid _, fun j => ?_⟩
  rw [Wire.read, MeshFacts.point_root, pt, ang, Score.turn_pipe, View.pipe_decode]
  rw [Sound.frame_zero, inv_one, Pipe.turn_one]

lemma seen_tail (v : View s) {p : Plan} (pt : p.base = v.f.frame.pt v.x)
    {x y : Ang} {d : D} (hx : ∀ i, (p.angle i 0 : Ang) = v.f.frame.sgn x)
    (hy : ∀ i, (p.angle i d : Ang) = v.f.frame.sgn y)
    (ok : (0 : D).ok p.lot) (on : (v.pipe x).on)
    (i : p.stage.Slot) :
    (sig (s.turn v.f.frame) p).seen i (rootV.step 0) d (v.pipe x).g ((v.next x on).pipe y) := by
  refine ⟨Sound.rev_g _, View.pipe_valid .., fun j => ?_⟩
  have safe : rootV.safe := by unfold V.safe V.safeAt SafeCoeff; decide
  rw [Wire.read, MeshFacts.point_step j ⟨safe,ok⟩, MeshFacts.point_root, pt, hx, hy,
    ← Pipes.Frame.pt_add_dir, Score.turn_pipe, View.pipe_decode, View.x_next, View.f_next,
    Sound.frame_comp, Sound.frame_inv, Pipe.turn_mul]

lemma exclude (verified : Verified) {k : FiniteModel.Row} (hk : k < 3640)
    (a : Actual s (target k)) : False := by
  obtain ⟨v, x, y, e, t⟩ := a
  let g := v.f.frame
  have ang : (target k).d = gapI (gap (g.sgn x) (g.sgn y)) := by
    rw [e, gap_sgn]; rfl
  obtain ⟨p, l, i, pt, hx, hy⟩ :=
    ArrayPlan.exists_plan true (g.pt v.x) ((target k).d.setWidth 24) ang
  have hx' : (target k).p = v.pipe x := by rw [e]; rfl
  have hy' : (target k).q = v.pipe y := by rw [e]; rfl
  have ban := verified _ (rules (s.turn g) p) k hk trivial l i p.home
  dsimp only at ban
  rw [hx', hy'] at ban
  rcases ban with n | n | ⟨h,n⟩
  · exact n (seen v pt hx _)
  · exact n (seen v pt hy _)
  · obtain ⟨on, r⟩ := t h
    rw [r] at n
    exact n (seen_tail v pt hx hy
      (by rw [l]; exact (ArrayPlan.zero_fixed ..).1) on _)

omit [Sound] in
lemma exists_index (r : Ticket.Row) (hr : r < Ticket.rawN) (n : ¬r < Ticket.postN) :
    ∃ k : FiniteModel.Row, k < 3640 ∧ index k = r := by
  let i := r.toNat - Ticket.postN.toNat
  have lt : i < 3640 := by
    have : Ticket.rawN.toNat = Ticket.postN.toNat + 3640 := rfl
    change r.toNat < _ at hr
    omega
  refine ⟨BitVec.ofNat 32 i, ?_, BitVec.eq_of_toNat_eq ?_⟩
  · rw [BitVec.lt_def, BitVec.toNat_ofNat]
    change i % _ < 3640
    omega
  · unfold index
    rw [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have := r.isLt
    change ¬ r.toNat < Ticket.postN.toNat at n
    omega

public theorem post (verified : Verified) {z : Place} {r : Ticket.Row}
    (hr : r < Ticket.rawN) (m : Match s z (Ticket.read r).square) :
    r < Ticket.postN := by
  by_contra n
  obtain ⟨k, lt, rfl⟩ := exists_index r hr n
  exact exclude verified lt (select_actual m _)

end OAI.Geometry.PlaneColoring.Pipes.Polish
