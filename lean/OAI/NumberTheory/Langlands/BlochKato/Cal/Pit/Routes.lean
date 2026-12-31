module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Booking

/-!
# Routing through bookings

Now combine LR identities, aliasing, and crossed-emission lemmas.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal.Pit
open _root_.Filter Grant

variable {μ : Mission} {K : Keyboard μ} {B : Bank K}
  {J H : Hoop K} {a b : Beat}

namespace Booking

variable (s : Booking B J) (l : a.Step b)
include s l

lemma pulse (r e) :
    J.Plays (tiny home) ((B.first r e).player a) ((B.target r).player b)
      (Pit.pulse μ _ e) := by
  let G := Pit.pulse μ (rank μ r) e
  refine ((B.first r e).cross (B.target r) l (s.shift.receives a.toMark)
    s.shift.w (s.shift.bridges a.toMark) (J.toned B G) ?_).weaken a.toMark.tiny
  have hp (i) (u : Active s.shift.w i) :=
    (s.shift.notes i u).priced.pow e
  let x k j := rpm (s.shift.f k j) ^ e
  refine Cup.correct l ((Cup.column l none none (Quotes.left _)).scale
    (y := fun k j => claim (x k j)) (fun i u => (hp i u).claims)) ?_
  intro i u
  exact ((s.shift.off.follows G u).mm
    (s.shift.seen.follows (primary r (μ.d+e : ℕ)) u)).err
    ((s.shift.seen.follows (primary r μ.d) u).smul (hp i u).aliasing)
    (.of_forall fun _ => by rw [Nat.cast_add]; exact pulse_id ..)

lemma chirp (r) {e} (d : μ.d ≤ e) :
    J.Plays (tiny home) ((B.first r e).player a) ((B.target none).player b)
      (Pit.chirp r e) := by
  let G := Pit.chirp r e
  refine ((B.first r e).cross (B.target none) l (s.shift.receives a.toMark)
    s.shift.w (s.shift.bridges a.toMark) (J.toned B G) ?_).weaken a.toMark.tiny
  have hp (i) (u : Active s.shift.w i) :=
    (s.shift.notes i u).trace r d
  let x k j := bill (s.shift.f k j) r e
  refine Cup.correct l ((Cup.column l none none (Quotes.left _)).scale
    (y := fun k j => claim (x k j)) (fun i u => (hp i u).claims)) ?_
  intro i u
  exact ((s.shift.off.follows G u).mm
    (s.shift.seen.follows (primary r (μ.d+e : ℕ)) u)).err
    ((s.shift.seen.follows (primary none μ.d) u).smul (hp i u).aliasing)
    (.of_forall fun _ => by rw [Nat.cast_add]; exact chirp_id ..)

end Booking

lemma BridgeShow.runs (s : BridgeShow B J) (l : a.Step b)
    (r) {e} (d : μ.d * rank μ r ≤ e) {z} (h : Wheel z) :
    Sounds (cheap a.t) ((B.aid r).player a) ((B.target r).player b) J.band
      (fun k c => play (z k • J.ink (brush r e) k c)) := by
  let G := brush r e
  have hz := Small.wheel B.pit.L h
  refine ((B.aid r).cross_doubled (B.target r) l (s.receives a.toMark)
    s.w (s.bridges a.toMark) (J.toned B G) ?_ hz).congr
    (.of_forall fun _ _ _ => by rw [map_natCast,Nat.cast_smul_eq_nsmul])
  let C := primary r μ.d
  let slot (m) := (s.third r m).choose
  let ticket (m) := (s.third r m).choose_spec.some
  let x m k j := C.amount (e+μ.d) μ.d (s.f k j) (s.f k j)⁻¹ m
  have hp (i) (u : Active s.w i) (m) : Priced (fun k => x m k (i k)) :=
    (s.notes i u).amount C .back (Nat.add_le_add_right d _) m
  refine Cup.correct l (Cup.sum fun m =>
    (Cup.column l (slot m) none (ticket m).quotes).scale
      (y := fun k j => claim (x m k j)) (fun i u => (hp i u m).claims)) ?_
  intro i u
  exact ((s.axis.follows G u).mm (s.seen.follows C u)).err
    (Tracks.sum fun m => ((ticket m).seen.follows C u).smul (hp i u m).aliasing)
    (.of_forall fun _ => axis_id _ _ _ d)

lemma Booking.brush (s : Booking B J)
    {d : Double} (l : d.b.Step b) (r) {e} (h : μ.d * rank μ r ≤ e) :
    J.Plays (tiny home) ((B.second r e).player d) ((B.target r).player b)
      (Pit.brush r e) := by
  let G := Pit.brush r e
  let Q k j := s.vertical.ink G k (s.third.c k j)
  refine ((B.second r e).cross (B.target r) l (s.shift.receives d.toMark)
    s.shift.w (s.shift.bridges d.toMark) (J.toned B G) (Q := Q)
    (fun _ z => s.third.quotes
      ((s.axis.runs l r h z).weaken (small_le d.before.le))) ?_).weaken d.toMark.tiny
  intro i u
  exact ((s.shift.off.follows G u).mm
    (s.shift.seen.follows (burin r e) u)).err
    (s.third.seen.follows G u) (.of_forall fun _ => brush_id ..)

lemma Beat.Step.trans {c} (s : a.Step b) (l : b.Step c) : a.Step c :=
  ⟨s.time.trans l.time,s.level.trans l.level,s.rank.trans l.rank⟩

namespace Prelude
variable (s : Prelude B H)

abbrev multiplier (N : ℕ) (k j) := (s.p k j).val ^ N

lemma modest (N) : Reprise.Modest (F := B.pit) s.w (s.multiplier N) := by
  intro i e
  filter_upwards [s.size N i e, s.flag i e] with k p f
  unfold multiplier
  rw [Nat.cast_pow,Nat.cast_pow]
  refine ⟨IsUnit.pow _ ?_,p⟩
  have u := Flag.rpm_unit (s.f k (i k))
  rw [f.rpm_prime] at u
  simpa using u.map (bib _ _)

lemma wheel (N) {i} (e : Active s.w i) : Wheel (fun k => s.multiplier N k (i k)) := by
  filter_upwards [s.modest N i e, home.grow.eventually (eventually_ge_atTop 1)] with k p l
  exact p.2.trans (Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le l (by norm_num)))

include s in
lemma carrier {n} (x : Box K n) (hx : Thin (nodes x)) (r) (l : a.Step b)
    (inflect : Inflect B.pit x ((B.target r).player b))
    (G : Glyph μ (rank μ r) n) {e : ℕ} (tw : G.c = -(e : ℤ))
    (on : ∀ J, Booking B J → J.Plays (tiny home) x ((B.target r).player a) G) :
    H.Plays longPay x ((B.target r).player b) G := by
  let N := G.total e
  let y := B.target r
  refine Reprise.play_out s.mild hx (y.lease b).thin (y.lease a).thin
    (X := H.ink G) (Reprise.descend (y.issue b).stretch (s.modest N) ?_)
  let ticket (m) := (s.third G.r m).choose_spec.2.some
  let xtra (m) k j := G.amount N e (s.f k j) (s.f k j) m
  have paid (m) (i) (u : Active s.w i) : Priced (fun k => xtra m k (i k)) :=
    (s.notes i u).amount G .face le_rfl m
  refine Reprise.correct inflect (Reprise.sum fun m =>
    Reprise.shift y l (ticket m).quotes
      (X := (s.third G.r m).choose.ink G)
      ((on _ (s.third G.r m).choose_spec.1.some).weaken (long_tiny 0.39))
      (z := fun k j => claim (xtra m k j))
      (fun i u => (paid m i u).claims)) ?_
  intro i u
  exact ((s.seen.follows G u).wheel (s.wheel N u)).err
    (Tracks.sum fun m => ((ticket m).seen.follows G u).smul (paid m i u).aliasing)
    ((s.flag i u).mono fun _ f => G.flag_id _ _ f tw)

include s

lemma pulse (r e) {c : Beat} (l : c.Step a) (t : a.Step b) :
    H.Plays longPay ((B.first r e).player c) ((B.target r).player b)
      (Pit.pulse μ _ e) :=
  s.carrier _ ((B.first r e).lease c).thin r t
    (fun _ h => ((B.first r e).blank (B.target r) (l.trans t) h).weaken (long_tiny _))
    _ (e := e) rfl (fun _ h => h.pulse l r e)

lemma chirp (r) {e} (d : μ.d ≤ e) {c : Beat} (l : c.Step a) (t : a.Step b) :
    H.Plays longPay ((B.first r e).player c) ((B.target none).player b)
      (Pit.chirp r e) :=
  s.carrier _ ((B.first r e).lease c).thin none t
    (fun _ h => ((B.first r e).blank (B.target none) (l.trans t) h).weaken (long_tiny _))
    _ (e := e) rfl (fun _ h => h.chirp l r d)

lemma brush (r) {e} (d : μ.d * rank μ r ≤ e)
    {c : Double} (l : c.b.Step a) (t : a.Step b) :
    H.Plays longPay ((B.second r e).player c) ((B.target r).player b)
      (Pit.brush r e) :=
  s.carrier _ ((B.second r e).lease c).thin r t
    (fun _ h => (Echo.blank (a := c) (B.second r e) (B.target r)
      (l.trans t) h).weaken (long_tiny _))
    _ (e := e) rfl (fun _ h => h.brush l r d)

end Prelude

end OAI.NumberTheory.Langlands.BlochKato.Cal.Pit
