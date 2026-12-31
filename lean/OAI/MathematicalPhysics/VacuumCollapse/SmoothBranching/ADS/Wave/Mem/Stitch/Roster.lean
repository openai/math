module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Stitch.Money
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFOffice

/-!
# Two localized visitors

ADS mixed row argument (hcell), AF estimates on testers (`Office`).

* `Roster`: two localized arrows and two streamers in outlying
  configuration.
* `Spool.ticket_small`: large-mixer localization and price with two mixed
  arrows fixed, angular averaging with price gain twice.
* `Spool.skip`: obtaining all off-diagonal prices, since for
  small mixers the patch tests simply give zero.
* `Spool.form_face`: on-diagonal one-center formula for the
  small-mixer part.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Stitch

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc Pack
open scoped ComplexConjugate

variable [Zoom] {r m : ℝ} {ℓ : K}

open Hunt

/-! ## Pairs of probes -/

section
variable {A : Form} {x z : Rad}

/-- The probes here leave two radiation slots open. -/
abbrev TestPair := Rad → Rad → KC

structure Testable (B : TestPair) : Prop where
  left {d} : RadNice d → Probe (fun c => B c d)
  right {c} : RadNice c → Probe (fun d => B c d)
  add_left {c c' d} : RadNice c → RadNice c' → RadNice d →
    B (c+c') d = B c d + B c' d
  add_right {c d d'} : RadNice c → RadNice d → RadNice d' →
    B c (d+d') = B c d + B c d'
  lifts {X R : Type} [Reps X R] {U : Set X} {c d : X → Rad} :
    Gang c U → Gang d U → LiftsOn (fun a => B (c a) (d a)) U

theorem testable [Rack] (g : BoxCore A) (hx : RadNice x) (hz : RadNice z) (o : Socket) :
    Testable (o.order A x z) := by
  cases o <;> unfold Socket.order
  · exact ⟨probe3 g hx hz,probe4 g hx hz,
      fun c c' d => (g.third hx hz d).add c c',
      fun c => (g.fourth hx hz c).add,
      lifts_form g (.const hx) (.const hz)⟩
  · exact ⟨probe2 g hx hz,fun c => probe4 g hx c hz,
      fun c c' d => (g.snd hx hz d).add c c',
      fun c => (g.fourth hx c hz).add,
      fun c d => lifts_form g (.const hx) c (.const hz) d⟩
  · exact ⟨fun d => probe2 g hx d hz,fun c => probe3 g hx c hz,
      fun c c' d => (g.snd hx d hz).add c c',
      fun c => (g.third hx c hz).add,
      fun c d => lifts_form g (.const hx) c d (.const hz)⟩

theorem socket_scale (g : BoxCore A) (hx : RadNice x) (hz : RadNice z)
    {c d : Rad} (hc : RadNice c) (hd : RadNice d) (o : Socket) (k : K) :
    o.order A (k • x) (k • z) (k • c) (k • d) =
      (k*k*(k*k)) • o.order A x z c d := by
  cases o
  exacts [scale_four g hx hz hc hd ..,scale_four g hx hc hz hd ..,scale_four g hx hc hd hz ..]

end

variable {s t : Streamer}

theorem streamer_sum (s : Streamer) (ℓ : K) :
    s.packet ℓ = (s.leaf 0).packet ℓ + (s.leaf 1).packet ℓ :=
  Fin.sum_univ_two (fun i => (s.leaf i).packet ℓ)

theorem streamer_nice (h : ∀ i, RadNice ((s.leaf i).packet ℓ)) : RadNice (s.packet ℓ) := by
  rw [streamer_sum]; exact nice_add (h _) (h _)

/-- The narrow arrow including the center phase. -/
def card (ℓ : K) (c : Leaf) (α : K) : Arrow :=
  ⟨c.post α,c.hel,stamp ℓ c.g α • c.tile ℓ α thread⟩

theorem card_signal (ℓ : K) (c : Leaf) (α : K) :
    (card ℓ c α).signal ℓ = stripN ℓ c α :=
  Post.vector_smul ..

namespace Testable

variable {B : TestPair} (g : Testable B)
include g

theorem streamer (hs : ∀ i, RadNice ((s.leaf i).packet ℓ))
    (ht : ∀ j, RadNice ((t.leaf j).packet ℓ)) :
    B (s.packet ℓ) (t.packet ℓ) = ∑ i, ∑ j, B ((s.leaf i).packet ℓ) ((t.leaf j).packet ℓ) := by
  rw [streamer_sum,g.add_left (hs _) (hs _) (streamer_nice ht),streamer_sum]
  simp only [Fin.sum_univ_two,g.add_right (hs _) (ht _) (ht _)]

def paper (B : TestPair) (ℓ : K) (c d : Leaf) (v : Spin) :=
  B ((card ℓ c v.1).signal ℓ) ((card ℓ d v.2).signal ℓ)

variable {c d : Leaf} (hc : Window r m ℓ c) (hd : Window r m ℓ d)
include hc hd

theorem paper_lifts : Lifts (paper B ℓ c d) := by
  unfold paper
  simp only [card_signal]
  exact g.lifts ((hc.narrow _).comp (.fst .id) (Set.mapsTo_univ ..))
    ((hd.narrow _).comp (.snd .id) (Set.mapsTo_univ ..))

theorem paper_avg : B (c.packet ℓ) (d.packet ℓ) = (fan ℓ)^2 • avg (paper B ℓ c d) := by
  rw [hc.expand (g.left hd.packet),sq,mul_smul,avg,← integralZ_smul (μ := circleZ)]
  refine sweep_congr (fun α => ?_)
  simp only [paper,card_signal]
  exact hd.expand (g.right (hc.niceN α))

theorem paper_zero (e : ∀ v, paper B ℓ c d v = 0) :
    B (c.packet ℓ) (d.packet ℓ) = 0 := by
  rw [g.paper_avg hc hd,funext e,avg_const,smul_zero]

theorem center (loc : ∀ α β, paper B ℓ c d (α,β) ≠ 0 → LocalTo r m α β) :
    B (c.packet ℓ) (d.packet ℓ) =
      sweep ℓ (fun α => B (stripN ℓ c α) (stripB m ℓ d α)) := by
  refine (hc.expand (g.left hd.packet)).trans (sweep_congr fun α =>
    hd.fill (g.right (hc.niceN α)) (fun β h => loc α β ?_))
  simpa only [paper,card_signal] using h

end Testable

/-! ## Roster -/

variable {x z : Arrow} {i j : Fin 2} {A : Form}

structure Roster (r m : ℝ) (ℓ : K) (x z : Arrow) (s t : Streamer) : Prop where
  xOk : x.Easy m
  zOk : z.Easy m
  left : s.Easy r m ℓ
  right : t.Easy r m ℓ
  far : Outlying m x.post z.post s t

theorem Roster.turn (h : Roster r m ℓ x z s t) : Roster r m ℓ z x s t :=
  have g := h.far
  have b := g.split
  ⟨h.zOk,h.xOk,h.left,h.right,⟨b.bc,b.ac,b.bd,b.ad,b.cd,
    b.frame.2.1,b.frame.1,b.frame.2.2⟩,g.zs,g.zt,g.xs,g.xt⟩

theorem split_mono {a b c d : Line} {n : ℝ} (h : SplitTwo m a b c d) (e : m ≤ n) :
    SplitTwo n a b c d :=
  ⟨Low.mono h.ac e,Low.mono h.bc e,Low.mono h.ad e,Low.mono h.bd e,
   h.cd.imp_right (fun a => Low.mono a e),h.frame⟩

theorem arrow_easy_mono {n : ℝ} (h : x.Easy m) (e : m ≤ n) : x.Easy n :=
  ⟨⟨h.1.1.mono e,h.1.2.mono e e⟩,h.2.mono (neg_le_neg e)⟩

def tryPair (ℓ : K) (o : Socket) (A : Form) (x z : Arrow) : TestPair :=
  o.order A (x.signal ℓ) (z.signal ℓ)

def ticket (ℓ : K) (o : Socket) (A : Form) (x z : Arrow) (s t : Streamer) :=
  tryPair ℓ o A x z (s.packet ℓ) (t.packet ℓ)

def stub (ℓ : K) (o : Socket) (A : Form) (x z : Arrow) (s t : Streamer) (i j : Fin 2) :=
  tryPair ℓ o A x z ((s.leaf i).packet ℓ) ((t.leaf j).packet ℓ)

namespace Spool

variable (l : Spool r m ℓ)
include l

theorem small_ge : m ≤ smallW m := by price [l.active]

variable [Rack]

theorem card_easy {c : Leaf} (h : c.Easy r m ℓ) (α : K) :
    (card ℓ c α).Easy (smallW m) := by
  have d := l.dart_n h.toMild α
  refine ⟨⟨d.1,d.2.const_smul (stamp ..)⟩,fun u => ?_⟩
  simp only [card,Pi.smul_apply,Leaf.tile,stamp,chirp,smul_eq_mul]
  zprice [l.active,thread_price u.1,h.amp (α+ℓ*u.1) u.2]

theorem arrow_nice (h : x.Easy m) : RadNice (x.signal ℓ) :=
  l.arrow (arrow_easy_mono h l.small_ge).1

theorem streamer_window (h : s.Easy r m ℓ) (i : Fin 2) : Window r m ℓ (s.leaf i) :=
  l.window (h.leaf i).toMild

theorem streamer (h : s.Easy r m ℓ) : RadNice (s.packet ℓ) :=
  streamer_nice (fun i => (l.streamer_window h i).packet)

variable (h : Roster r m ℓ x z s t)
include h

theorem try_test (g : BoxCore A) (o : Socket) : Testable (tryPair ℓ o A x z) :=
  testable g (l.arrow_nice h.xOk) (l.arrow_nice h.zOk) o

theorem stubs (g : BoxCore A) (o : Socket) :
    ticket ℓ o A x z s t = ∑ i, ∑ j, stub ℓ o A x z s t i j :=
  (l.try_test h g o).streamer (fun _ => (l.streamer_window h.left _).packet)
    (fun _ => (l.streamer_window h.right _).packet)

end Spool

/-! ## Large mixer -/

theorem Hot.product {w v : K → K} (h : Hot w) (g : Hot v) :
    Weight (fun z => w z.1 * v z.2) where
  pos _ := mul_pos (h.pos _) (g.pos _)
  lifts := (LiftsOn.id.fst.post h.lifts).mul (LiftsOn.id.snd.post g.lifts)
  avg_price := by
    simp only [avg, integralZ_const_mul,integralZ_mul_const]
    zprice [h.total,g.total]

def tourist (ℓ α β : K) (v : Spin) := hot ℓ (v.1-α) * hot ℓ (v.2-β)

theorem ready {n : ℝ} (h : x.Easy n) : Ready n (dyeReal (mon n) x) := by
  refine ⟨mild_scale h.1 _,show Price _ (mon n • x.tile) from ?_⟩
  zprice [h.2]

abbrev nearFee (r m : ℝ) := r - 10^8 * smallW m

def largeRate (r m : ℝ) := 3*r - tick m 20

namespace Spool

variable (l : Spool r m ℓ)
include l

theorem tourist_price {α β : K} {v : Spin}
    (hx : Price (nearFee r m) (wrapAngle (v.1-α)))
    (hy : Price (nearFee r m) (wrapAngle (v.2-β))) :
    Price (2 * nearFee r m) (tourist ℓ α β v)⁻¹ := by
  unfold tourist hot; rw [mul_inv,inv_inv,inv_inv]
  zprice [hx,hy,l.price,l.active]

variable [Rack] (h : Roster r m ℓ x z s t) (o : Socket)
include h

theorem stub_large (i j : Fin 2) :
    Price (largeRate r m) (stub ℓ o (coarse r m) x z s t i j) := by
  obtain ⟨P,Q,w⟩ := l.small_rays.two_mixed (by price [l.active]) o
    (A := x.post) (B := z.post) (split_mono h.far.split l.small_ge)
  have wt : Weight (tourist ℓ P.α Q.α) := (l.hot_at _).product (l.hot_at _)
  have a := l.streamer_window h.left i
  have b := l.streamer_window h.right j
  have f := boxCore_coarse r m
  have g := l.try_test h f o
  suffices e : Price (largeRate r m + 2*r) (avg
      (Testable.paper (tryPair ℓ o (coarse r m) x z) ℓ (s.leaf i) (t.leaf j))) by
    rw [stub,g.paper_avg a b,fan]
    zprice [l.price,e]
  refine wt.bound (g.paper_lifts a b) (fun v => ?_)
  let c := card ℓ (s.leaf i) v.1
  let d := card ℓ (t.leaf j) v.2
  have hc : c.Easy _ := l.card_easy (h.left.leaf i) v.1
  have hd : d.Easy _ := l.card_easy (h.right.leaf j) v.2
  have hx := arrow_easy_mono h.xOk l.small_ge
  have hz := arrow_easy_mono h.zOk l.small_ge
  change Price _ (_ • o.order (coarse r m) (x.signal ℓ) (z.signal ℓ) (c.signal ℓ) (d.signal ℓ))
  by_cases ne : o.order (coarse r m) (x.signal ℓ) (z.signal ℓ) (c.signal ℓ) (d.signal ℓ) = 0
  · rw [ne,smul_zero]; zprice []
  obtain ⟨u,vv⟩ := (w (by rfl) (by rfl) (by rfl) (by rfl) hx.1 hz.1 hc.1 hd.1).1 ne
  have hp := l.tourist_price (v := v) u.1 vv.1
  have p := (w (by rfl) (by rfl) (by rfl) (by rfl) (ready hx).mild (ready hz).mild (ready hc).mild (ready hd).mild).2
    (ready hx).price (ready hz).price (ready hc).price (ready hd).price
  rw [signal_scale,signal_scale,signal_scale,signal_scale,
    ← show coarse r m = wide_box (knife r m) from rfl,
    socket_scale f (l.arrow hx.1) (l.arrow hz.1) (l.arrow hc.1) (l.arrow hd.1)] at p
  unfold largeRate; zprice [p,hp,l.active]

theorem ticket_small : Price (largeRate r m) (ticket ℓ o (coarse r m) x z s t) := by
  rw [l.stubs h (boxCore_coarse ..)]
  exact Price.sum (fun i _ => Price.sum (fun j _ => l.stub_large h o i j))

theorem ticket_fine (k : Fabric) :
    Price (largeRate r m) (ticket ℓ o k.box x z s t - ticket ℓ o (fine k r m) x z s t) := by
  cases k with
  | flat =>
    have e : ticket ℓ o (fine .flat r m) x z s t =
        ticket ℓ o Fabric.flat.box x z s t - ticket ℓ o (coarse r m) x z s t := by cases o <;> rfl
    rw [e,sub_sub_cancel]
    exact l.ticket_small h o
  | through =>
    rw [show fine .through r m = Fabric.through.box from rfl,sub_self]; zprice []

end Spool

/-! ## Enforced pairing for small mixer -/

theorem fabric_core [Rack] (k : Fabric) : BoxCore k.box := by
  cases k
  exacts [boxCore_afO 0,through_laws.core]

structure Visit (r m : ℝ) (x z : Arrow) (s t : Streamer) (o : Socket) (α β : K) : Prop where
  socket : o = .third
  near : Near (oblique r m) x.post z.post
  loc : LocalTo r m α β
  freq : High m (s.f α - t.f α)

abbrev slipForm (r m : ℝ) (ℓ : K) (k : Fabric) (x z : Arrow) (o : Socket) :=
  tryPair ℓ o (fine k r m) x z

namespace Spool

variable (l : Spool r m ℓ)
include l

theorem oblique_le : oblique r m ≤ closeW r m := by
  unfold oblique; price [l.active]

theorem stream_gap (hs : s.Easy r m ℓ) (i : Fin 2) (α : K) :
    High m (s.f α - (s.leaf i).f α) :=
  (hs.gap i α).high (by price [l.room,l.active])

variable [Rack] {α β : K}

theorem meet_stream (hs : s.Easy r m ℓ) {P : Post}
    (near : Near (closeW r m) P ((s.leaf i).post α)) :
    High m (P.f - s.f P.α) := by
  rw [← sub_sub_sub_cancel_right _ _ ((s.leaf i).f α)]
  refine (near.2.high (by price [l.active,l.room])).sub ?_
  rw [← sub_add_sub_cancel _ ((s.leaf i).f P.α)]
  exact (l.stream_gap hs i P.α).add ((freq_lip (hs.leaf i).toMild near.1).high
    (by price [l.active,l.room]))

variable (h : Roster r m ℓ x z s t)
include h

theorem visit {k : Fabric} {o : Socket}
    (ne : Testable.paper (slipForm r m ℓ k x z o) ℓ (s.leaf i) (t.leaf j) (α,β) ≠ 0) :
    Visit r m x z s t o α β := by
  have a := (arrow_easy_mono h.xOk l.small_ge).1
  have b := (arrow_easy_mono h.zOk l.small_ge).1
  have c := (l.card_easy (h.left.leaf i) α).1
  have d := (l.card_easy (h.right.leaf j) β).1
  obtain ⟨u,v,w⟩ := h.far.split.frame
  cases o with
  | second =>
    have e := l.fine_near (f := k) a b c d (u.trans w.symm) ne
    exact False.elim (h.far.xs (l.meet_stream h.left (i := i) (α := α) e))
  | fourth =>
    have e := l.fine_near (f := k) a c d b u ne
    exact False.elim (h.far.xt (l.meet_stream h.right (i := j) (α := β) e))
  | third =>
    have e := l.fine_near (f := k) a c b d (u.trans v.symm) ne
    have f := l.fine_near (f := k) c a d b w (l.ne_flip a c b d (boxCore_fine ..) ne)
    refine ⟨rfl,⟨e.1.mono l.oblique_le,e.2.mono l.oblique_le⟩,localTo_of f.1,?_⟩
    rw [← sub_add_sub_cancel _ ((s.leaf i).f α)]
    exact (l.stream_gap h.left i α).add (l.meet_stream h.right (i := j) (α := β) f)

theorem skip_rate (k : Fabric) (o : Socket)
    (no : ∀ α β, ¬ Visit r m x z s t o α β) :
    Price (3*r-floss m) (ticket ℓ o k.box x z s t) := by
  have e := l.ticket_fine h o k
  have f := boxCore_fine k r m
  have zero : ticket ℓ o (fine k r m) x z s t = 0 := by
    rw [l.stubs h f]
    exact Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun j _ =>
      (l.try_test h f o).paper_zero (l.streamer_window h.left i)
        (l.streamer_window h.right j) (fun p =>
          not_ne_iff.mp (fun ne => no _ _ (l.visit h ne)))))
  rw [zero,sub_zero] at e
  exact e.mono (by unfold largeRate floss; price [l.active])

/-- One-center formula for either helicity in each streamer. -/
theorem form_face (k : Fabric) (i j : Fin 2) :
    stub ℓ .third (fine k r m) x z s t i j =
      sweep ℓ (fun α => fine k r m (x.signal ℓ) (stripN ℓ (s.leaf i) α) (z.signal ℓ)
        (stripB m ℓ (t.leaf j) α)) :=
  (l.try_test h (boxCore_fine ..) .third).center (l.streamer_window h.left i)
    (l.streamer_window h.right j) (fun _ _ ne => (l.visit h ne).loc)

theorem skip (k : Fabric) :
    Price (3*r-floss m) (k.box (s.packet ℓ) (x.signal ℓ) (z.signal ℓ) (t.packet ℓ)) ∧
    Price (3*r-floss m) (k.box (s.packet ℓ) (t.packet ℓ) (z.signal ℓ) (x.signal ℓ)) ∧
    ((¬ Near (oblique r m) x.post z.post ∨ (∀ ψ, Low m (s.f ψ - t.f ψ))) →
      Price (3*r-floss m) (k.box (x.signal ℓ) (s.packet ℓ) (z.signal ℓ) (t.packet ℓ))) := by
  have a := l.arrow_nice h.xOk
  have b := l.arrow_nice h.zOk
  have c := l.streamer h.left
  have d := l.streamer h.right
  have f := fabric_core k
  refine ⟨?_,?_,fun g => ?_⟩
  · rw [f.swap c a b d]
    exact l.skip_rate h k .fourth (fun _ _ v => by cases v.socket)
  · rw [← price_conj_iff,f.herm c d b a]
    exact l.skip_rate h.turn k .second (fun _ _ v => by cases v.socket)
  · exact l.skip_rate h k .third
      (fun α _ v => g.elim (· v.near) (fun n => n α v.freq))

end Spool

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Stitch
