module
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterCoeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthProfileOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Gate.Pocket
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Master.Performance
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.CircuitBuild
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Far.Factory
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Far.Shapes
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterScreenAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarRegAPI

/-!
# Realizing performances by circuit gates

* A `Ticket` names a socket and also carries the Tx (applied to
  the indicated stream by the supplying gate). Thus `Delivers`
  a stream = `Emits` the stream, transported.
* A `Station` realizes one physical gate with tickets and uniform
  `Tariff` (price/time/gain schedule). We give local conditions
  ensuring gate validity (`Good`) and, at one output, a faithful
  performance (`Cast`, with `Cast.delivers`).
* Concrete station builders `Star` (sum) and `Harp` (grid);
  for the former essentially an arbitrary light palette.
* Ideal jets used in `Forest` for the three sync layers
  (`Harp`, `Harp`, `Star`). Use the rectangle trick in the third
  layer ("scratch") to synchronize variations.
* `Studio`: templates and matrix choices, positive-at-zero
  ideal seed and sync stage profiles, test function.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Master

set_option autoImplicit false

@[expose] public section
noncomputable section

open Gauge
open Ep (K)
variable {n : ℕ}

/-! ## Tickets, tariffs; the physical gate -/

/-- Socket + transport. -/
structure Ticket where
  sock : Socket
  tx : Tx

/-- Internal supply socket; bank, strong. -/
def house (id : Addr) (p : ℝ) (cut : Bool := false) : Socket :=
  ⟨id, .bank, true, p, !cut, cut⟩

/-- Valid ticket of given price. Standard linear part as
everywhere in this construction. -/
structure Ticket.Fit (t : ℋ Ticket) (p : ℋ ℝ) : Prop where
  tx : TxValid t.tx
  fixed : ∃ A : Mat 3, Ev (t.tx.A = A)
  sock : Ev (t.sock.zone = .bank ∧ t.sock.price = p)

namespace Ticket

theorem Fit.make {t : ℋ Ticket} {p : ℋ ℝ} {A : Mat 3}
    (ht : Ev (t.sock.zone = .bank ∧ t.sock.price = p))
    (hok : Ev t.tx.Ok) (he : Ev (t.tx.A = A)) (hd : K.Bd 0 t.tx.d) : Fit t p :=
  ⟨⟨hok, (K.const_bd A).congr (by evt [he]; rw [he]),
      (K.const_bd A.inv).congr (by evt [he]; rw [he]), hd⟩,
    ⟨A, he⟩, ht⟩

theorem Fit.congr {t u : ℋ Ticket} {p q : ℋ ℝ} (h : Fit t p) (e : Ev (t = u)) (f : Ev (p = q)) :
    Fit u q where
  tx := h.tx.congr (by evt [e]; rw [e])
  fixed := by obtain ⟨A, hA⟩ := h.fixed; exact ⟨A, by evt [hA, e]; rwa [← e]⟩
  sock := by evt [h.sock, e, f] with h e f; rwa [← e, ← f]

end Ticket

/-- One schedule across all rows. `before`, `afterLag` are the lags
from cut input up to gate inputs, respectively gate outputs
(including following Tx). -/
structure Tariff (n : ℕ) where
  before : ℤ
  afterLag : ℤ
  input : Fin n → ℝ
  output : ℝ
  gain : ℝ

namespace Tariff

def shift (t : Tariff n) := t.afterLag - t.before

/-- Designed for pricing and timing in Master. `price` is used to
price higher harmonics. -/
structure Fair [Epoch] [Cur] (t : Tariff n) : Prop where
  lower : Ep.b ≤ t.output
  upper : t.output ≤ Ep.s ^ 2
  delay : 1 ≤ Ep.delay t.shift ∧ Ep.delay t.shift ≤ 2.05 * Ep.b
  price (i : Fin n) : t.output / 3 + Ep.b / 10 ≤ t.input i
  slack : t.output + Ep.delay t.shift ≤ (∑ i, t.input i) + rowSlack
  gain : t.gain = K.val ^ (1 - Ep.a + t.output + Ep.delay t.shift - ∑ i, t.input i)

structure Legal [Epoch] (t : ℋ (Tariff n)) : Prop where
  fair : Ev t.Fair
  mag : K.Mag 0 t.gain

theorem Legal.pos [Epoch] {t : ℋ (Tariff n)} (h : Legal t) : Ev (0 < t.gain) := by
  evt [h.fair] with h
  rw [h.gain]
  exact Real.rpow_pos_of_pos K.pos _

end Tariff

theorem sm_mono {m n : ℋ ℕ} (h : Small n) (le : Ev (m ≤ n)) : Small m := by
  refine Scale.Bd.mono_left h ?_
  evt [le]
  simpa using le

theorem sm_add {m n : ℋ ℕ} (h : Small m) (k : Small n) : Small (m+n) :=
  (Scale.Bd.add h k).congr (Ev.all (Nat.cast_add ..).symm)

theorem sm_mul {m n : ℋ ℕ} (h : Small m) (k : Small n) : Small (m*n) :=
  ((Scale.Bd.mul h k).mono (zero_add _).le).congr (Ev.all (Nat.cast_mul ..).symm)

/-- Blueprint for one gate. Wiring by `take`, `give`; routing to
rows by `leaf`, `out`; circuit labels/chirps applied at `ins` and
`outs`. There may be more output ports than we're actually using:
`links` marks those we're wiring onward (`give` only used there). -/
structure Station (n : ℕ) where
  addr : Addr
  fee : Tariff n
  ins : Finset Addr
  outs : Finset Addr
  keys : Finset Addr
  isSum : Bool
  leaf : Addr → Fin n → Addr
  out : Addr → Addr
  take : Addr → Ticket
  links : Finset Addr
  give : Addr → Ticket
  label : Addr → Label
  chirp : Addr → Chirp

namespace Station
section
variable (s : Station n)

def gate : Gate where
  addr := s.addr
  zone := .bank
  detect := false
  ins := s.ins
  outs := s.outs
  consumes a := (s.take a).sock
  emits b := if b ∈ s.links then .link (s.give b).sock s.fee.shift else .free
  label := s.label
  chirp := s.chirp
  tx b := (s.give b).tx
  recipe := ⟨s.isSum, s.keys, fun k => ⟨_, s.leaf k, s.out k⟩⟩

def obs (k : Addr) : Collision n := s.gate.collision k

def pool (u : Addr → Stream) : Performance.Pool n Stream :=
  fun k i => u (s.leaf k i)

def perf (p : Palette n) : Performance n := ⟨p, s.obs, s.fee.gain⟩

def render (p : Palette n) (u : Addr → Stream) : Stream :=
  (s.perf p).render (s.pool u)

structure Cover : Prop where
  ins (a : Addr) (_ : a ∈ s.ins) : ∃ k ∈ s.keys, ∃ i, s.leaf k i = a
  outs (b : Addr) (_ : b ∈ s.outs) : ∃ k ∈ s.keys, s.out k = b
  links : s.links ⊆ s.outs

def Pay : Prop := ∀ k ∈ s.keys, ∀ i,
  let w := (s.take (s.leaf k i)).sock
  w.zone = .bank ∧ w.strong ∧ w.price = s.fee.input i

structure Paid [Epoch] [Cur] : Prop extends Cover s where
  pay : s.Pay
  fair : s.fee.Fair
  gives (b : Addr) (_ : b ∈ s.links) :
    (s.give b).sock.zone = .bank ∧ (s.give b).sock.price = s.fee.output

theorem no_print (a : Addr) : ¬ s.gate.Printing a := by
  rintro ⟨_, _, e⟩
  simp only [gate] at e
  split at e <;> contradiction

variable {s} {b k : Addr}

theorem sends (hb : b ∈ s.links) : s.gate.sends b = (s.give b).sock := by
  simp [Gate.sends, gate, hb]

theorem shift (hb : b ∈ s.links) : s.gate.shift b = s.fee.shift := by
  simp [Gate.shift, gate, hb]

set_option backward.isDefEq.respectTransparency.types false in
theorem Cover.gate_links (h : s.Cover) : s.gate.links = s.links := by
  ext b
  by_cases hb : b ∈ s.links
  · simp only [Gate.links, Finset.mem_filter, sends hb, shift hb, hb, iff_true]
    exact ⟨h.links hb, by simp [gate, hb]⟩
  · simp only [Gate.links, Finset.mem_filter, hb, iff_false]
    rintro ⟨_, h⟩
    simp [gate, hb] at h

theorem Cover.gate_give (h : s.Cover) :
    s.gate.give = s.links.val.map (fun b => (s.give b).sock) := by
  rw [Gate.give, h.gate_links]
  exact Multiset.map_congr rfl (fun _ hb => sends hb)

theorem Cover.ports_count (hc : s.Cover) :
    s.gate.ports.card ≤ s.keys.card * (n+1) := by
  let f : Addr × Option (Fin n) → Addr := fun (k, i) => i.elim (s.out k) (s.leaf k)
  let D := s.keys ×ˢ (Finset.univ : Finset (Option (Fin n)))
  have sub : s.gate.ports ⊆ D.image f := by
    intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · obtain ⟨k, hk, i, rfl⟩ := hc.ins a ha
      exact Finset.mem_image.mpr ⟨(k, some i), Finset.mem_product.mpr ⟨hk, Finset.mem_univ _⟩, rfl⟩
    · obtain ⟨k, hk, rfl⟩ := hc.outs a ha
      exact Finset.mem_image.mpr ⟨(k, none), Finset.mem_product.mpr ⟨hk, Finset.mem_univ _⟩, rfl⟩
  simpa [D] using (Finset.card_le_card sub).trans Finset.card_image_le

theorem Pay.price (h : s.Pay) (hk : k ∈ s.keys) :
    s.gate.rowInputs k = ∑ i, s.fee.input i :=
  Finset.sum_congr rfl fun _ _ => (h k hk _).2.2

namespace Paid
variable [Epoch] [Cur] (h : s.Paid)
include h

theorem price (hb : b ∈ s.links) : (s.gate.sends b).price = s.fee.output :=
  (sends hb).symm ▸ (h.gives _ hb).2

theorem gain (hk : k ∈ s.keys) (hb : s.out k ∈ s.links) : s.gate.gain k = s.fee.gain := by
  rw [h.fair.gain, Gate.gain, Gate.gainExp]
  change K.val ^ (_ + (s.gate.sends (s.out k)).price +
    Ep.delay (s.gate.shift (s.out k)) - _) = _
  rw [h.price hb, shift hb, h.pay.price hk]

theorem discipline : s.gate.Discipline where
  input a ha := by
    obtain ⟨k, hk, i, rfl⟩ := h.ins a ha
    obtain ⟨hz, hs, -⟩ := h.pay k hk i
    change (s.take _).sock.Accept .bank
    exact ⟨by rw [hz]; trivial, fun _ => hs, fun _ => hz, by simp [hs]⟩
  output b hb := by
    rw [h.gate_links] at hb
    exact ⟨by rw [sends hb]; exact (h.gives _ hb).1,
      fun _ => .inl (.inl rfl), fun _ => rfl,
      by rw [h.price hb]; exact h.fair.lower,
      by rw [h.price hb]; exact h.fair.upper,
      fun _ => by rw [h.price hb]; exact h.fair.lower⟩
  detect h := by contradiction
  detector_weak h := by contradiction
  prints a i hp := (s.no_print a ⟨i, hp⟩).elim
  print_unique a _ hp := (s.no_print a hp).elim
  printer_weak a hp := (s.no_print a hp).elim
  pump h := (h rfl).elim
  row_weak h := (h rfl).elim
  delay b hb := by
    rw [h.gate_links] at hb
    rw [shift hb]; exact h.fair.delay
  price k hk b hb _ := by
    rw [h.gate_links] at hb
    rw [h.price hb, shift hb, h.pay.price hk]
    exact h.fair.slack

end Paid
end

/-- Layout certificate. Clean gate, coalescing (`cv`),
with ticketing and schedule in order. -/
structure Good [Epoch] (s : ℋ (Station n)) (P : Collision n) : Prop where
  legal : Tariff.Legal s.fee
  cover : Ev s.Cover
  pay : Ev s.Pay
  fit (b : ℋ Addr) (_ : Ev (b ∈ s.links)) : Ticket.Fit (s.give b) s.fee.output
  clear : Far.Clear K s.gate.recipe s.ins s.outs s.label
  limit : P.Ok
  cv (k : ℋ Addr) (_ : Ev (k ∈ s.keys)) : Cv (s.obs k) P
  chirp (a : ℋ Addr) (_ : Ev (a ∈ s.gate.ports)) : K.Bd 0 (s.chirp a)
  size : Small s.keys.card

namespace Good
variable [Epoch] {s : ℋ (Station n)} {P : Collision n} (h : Good s P)
include h

theorem near (k : ℋ Addr) (hk : Ev (k ∈ s.keys)) : Near (s.obs k) P := by
  refine ⟨h.limit, ?_, h.cv k hk⟩
  evt [h.clear.collisions_ok, hk] with h hk
  exact h k hk

theorem leaf (k : ℋ Addr) (hk : Ev (k ∈ s.keys)) (i : Fin n) :
    Ev (s.leaf k i ∈ s.ins) := by
  evt [h.clear.wf, hk] with h hk
  exact (h.row k hk).in_mem i

theorem paid : Ev s.Paid := by
  have g : Ev (∀ b ∈ s.links,
      (s.give b).sock.zone = .bank ∧ (s.give b).sock.price = s.fee.output) :=
    Ev.forall_iff.mpr fun b => Ev.imp_iff.mpr fun hb => (h.fit b hb).sock
  evt [h.cover, h.pay, h.legal.fair, g] with h i j g
  exact ⟨h, i, j, g⟩

theorem room : ∃ C : ℝ, 0 < C ∧ Ev (∃ d, s.gate.Room C d) := by
  obtain ⟨C, hC, d, hd, fit⟩ := Gate.Pocket.around Finset.univ P.atLeg (by
    rintro (_|i) _
    · exact h.limit.out
    · exact h.limit.leaf i)
  refine ⟨C, hC, ?_⟩
  have all : Ev (∀ k ∈ s.keys, ∀ i, Gate.Pocket d C ((s.obs k).atLeg i)) := by
    refine Ev.forall_iff.mpr fun k => Ev.imp_iff.mpr fun hk => Ev.forall_finite.mpr fun i => ?_
    have e := (h.cv k hk).post (Collision.continuous_atLeg i).continuousAt
    exact e.eventually (fit i (Finset.mem_univ i))
  evt [all, h.cover] with all h
  refine ⟨d, Gate.Pocket.room hd s.no_print (fun a ha => ?_)⟩
  rcases Finset.mem_union.mp ha with ha | ha
  · obtain ⟨k, hk, i, rfl⟩ := h.ins _ ha
    exact all _ hk (some i)
  · obtain ⟨k, hk, rfl⟩ := h.outs _ ha
    exact all _ hk none

theorem chirpBound (d : ℝ) (hd : 0 ≤ d) (a : ℋ Addr) (ha : Ev (a ∈ s.gate.ports)) :
    ChirpBound d (s.gate.chirp a) := by
  obtain ⟨x, y, z⟩ := (Chirp.bd_iff d _).mp ((h.chirp a ha).mono hd)
  exact ⟨x, y, z⟩

/-- Gate validity in circuit specification. -/
theorem valid : GateValid s.gate where
  discipline := by evt [h.paid] with h; exact h.discipline
  clear := h.clear
  room := h.room
  ports := sm_mono (sm_mul h.size (Small.const (n+1)))
    (by evt [h.cover] with h; exact h.ports_count)
  keys := h.size
  chirp := h.chirpBound _ (Epoch.tiny_pos _).le
  slow _ := h.chirpBound _ le_rfl
  tx b hb := (h.fit b (by evt [h.cover, hb] with h hb; rwa [← h.gate_links])).tx

end Good
end Station

/-! ## Delivery through one gate -/

theorem bd0 {E : Type} [Norm E] {x : ℋ E} : K.Bd 0 x ↔ K.g.Dom x 1 := by
  simp only [Scale.bd_iff_dom, Real.rpow_zero]

theorem slow_strip {g x : ℋ ℝ} (hg : K.Lo 0 g) (hx : ordinary.Dom (g * x) 1) :
    K.g.Dom x 1 := by
  have h : K.g.Dom (1 : ℋ ℝ) g := by
    simpa only [Real.rpow_zero] using hg.dom.trans (Dom.refl.norm)
  simpa only [one_mul] using (h.mul_right x).trans hx.of_ordinary

namespace Palette.Light
variable {p : ℋ (Palette n)} {g : ℋ ℝ} (h : Palette.Light p g) (hg : K.Lo 0 g)
include h hg

theorem small : Small p.keys.card :=
  bd0.mpr (slow_strip hg h.count)

theorem mild (k : ℋ Addr) (hk : Ev (k ∈ p.keys)) : Atom.Mild K.g (p.row k) :=
  ⟨slow_strip hg (h.single 1 k hk)⟩

end Palette.Light

/-- For `Rated`: lossless central step on rapid data. Here we
don't need gain to balance number of terms: "lossless"
here allows K^o(1) losses. -/
theorem central_rapid {Q : ℋ (Collision n)} (hQ : Shape K.g Q)
    {a : ℋ (Atom n)} (ha : Atom.Mild K.g a)
    {t : ℋ Ticket} {p : ℋ ℝ} (ht : Ticket.Fit t p)
    {d : ℝ} (hd : 0 ≤ d) {x : ℋ (Fin n → Signal)}
    (hx : ∀ i : Fin n, K.Rapid d 0 (x i)) :
    K.Rapid d 0 (t.tx.send (Q.scatter a.phase x)) := by
  obtain ⟨A, hA⟩ := ht.fixed
  have hc := ((K.const_bd (1 : ℝ)).mono hd).dom
  apply rapid_of_decay
  intro m r
  have hx' := fun i => rapid_decay hd (hx i) m (r+2)
  have scatter := (hQ.decay (a := fun _ => _) hc (.all a.affine) (by omega) hx').1
  apply ((Lens.of_fixed ht.tx.ok hA K.g).decay hc
    (scatter.lower le_rfl (show r ≤ r+2 by omega))).mono
  simpa only [neg_zero, Real.rpow_zero, Finset.prod_const_one, mul_one] using
    (wgt_limited ha.v m).mul (wgt_limited (bd0.mp ht.tx.offset) r)

variable [Epoch]

/-- Central propagation, including Tx. -/
def Delivers (l : ℋ Layout) (t : ℋ Ticket) (lag : ℋ ℤ) (u : ℋ Stream) :=
  ∀ x : ℋ Sheet, (Xall 0).O x 1 → Emits l x t.sock lag (t.tx.send (u.f x))

/-- Fed by a delivery if join, by a cut input if cut. -/
structure Fed (l : ℋ Layout) (t : ℋ Ticket) (lag : ℋ ℤ) (u : ℋ Stream) : Prop where
  join (_ : Ev (t.sock.cut = false)) : Delivers l t lag u
  cut (_ : Ev (t.sock.cut = true)) :
    Ev (lag = 0 ∧ ∀ x, t.tx.send (u.f x) = x t.sock)

namespace Delivers
variable {l : ℋ Layout} {t t' : ℋ Ticket} {i i' : ℋ ℤ} {u u' : ℋ Stream}

theorem congr (h : Delivers l t i u) (ht : Ev (t = t')) (hi : Ev (i = i')) (hu : Ev (u = u')) :
    Delivers l t' i' u' := by
  intro x hx
  exact (h x hx).congr (by evt [ht, hi, hu]; simp [ht, hi, hu])

theorem fed (h : Delivers l t i u) (hc : Ev (t.sock.cut = false)) : Fed l t i u where
  join _ := h
  cut h := by evt [h, hc]; simp [hc] at h

end Delivers

namespace Station

structure Match (s : Station n) (b : Addr) (p : Palette n) : Prop where
  keys : p.keys = Master.keys s.gate b
  tx (k : Addr) (_ : k ∈ p.keys) (i : Fin n) : (s.take (s.leaf k i)).tx = (p.row k).tx i
  phase (k : Addr) (_ : k ∈ p.keys) : s.gate.mismatch k = (p.row k).phase

/-- Cast well at one output: a light performance matching the
physical rows there (if link). -/
structure Cast (s : ℋ (Station n)) (b : ℋ Addr) (p : ℋ (Palette n)) (P : Collision n) (A : Mat 3) :
    Prop extends Good s P where
  casting : Ev (s.Match b p)
  ok : Ev (p.Ok A)
  light : Palette.Light p s.fee.gain

namespace Cast
variable {s : ℋ (Station n)} {b : ℋ Addr} {p : ℋ (Palette n)} {P : Collision n} {A : Mat 3}
  (h : Cast s b p P A) {k : ℋ Addr}
include h

theorem key (hk : Ev (k ∈ p.keys)) : Ev (k ∈ s.keys) ∧ Ev (s.out k = b) := by
  apply Ev.and_iff.mp
  evt [h.casting, hk] with h hk
  rw [h.keys] at hk
  exact Finset.mem_filter.mp hk

theorem input (hk : Ev (k ∈ p.keys)) (i : Fin n) : Ev (s.leaf k i ∈ s.ins) :=
  h.leaf k (h.key hk).1 i

theorem performance : Performance.Clear (s.perf p) P A :=
  ⟨h.ok, h.light, h.legal.pos, fun k hk => h.near k (h.key hk).1⟩

theorem tame {u : ℋ (Addr → Stream)}
    (hu : ∀ a : ℋ Addr, Ev (a ∈ s.ins) → Stream.Tame (u a)) :
    Stream.Tame (s.render p u) :=
  h.performance.tame fun _ hk i => hu _ (h.input hk i)

theorem central (hk : Ev (k ∈ p.keys)) : Ev (∀ v,
    s.gate.central k v =
      (s.give b).tx.send ((s.obs k).scatter (p.row k).phase (v ∘ s.leaf k))) := by
  evt [hk, (h.key hk).2, h.casting] with hk e m
  intro v
  rw [Gate.central, ← e, m.phase k hk]
  rfl

variable (hb : Ev (b ∈ s.links))
include hb

theorem gain (hk : Ev (k ∈ p.keys)) : Ev (s.gate.gain k = s.fee.gain) := by
  obtain ⟨i, e⟩ := h.key hk
  evt [i, e, h.paid, hb] with i e h hb
  exact h.gain i (e.symm ▸ hb)

theorem rated : Rated s.gate b := by
  have eq : Ev (p.keys = Master.keys s.gate b) := by evt [h.casting] with m; exact m.keys
  have g (k : ℋ Addr) (hk : Ev (k ∈ p.keys)) : K.Bd 0 (s.gate.gain k) :=
    h.legal.mag.1.congr (by evt [h.gain hb hk] with e; exact e.symm)
  refine ⟨?_, fun k hk => g k (by evt [eq, hk]; rwa [eq]), ?_⟩
  · intro d hd v hv
    have r : K.Rapid d 0 (∑ k ∈ p.keys, s.gate.gain k • s.gate.central k v) := by
      apply Scale.Rapid.hsum_zero (h.light.small h.legal.mag.2)
      intro k hk
      refine Scale.Rapid.smul_zero ?_ (g k hk)
      have e := central_rapid (x := v ∘ s.leaf k)
        ((h.near k (h.key hk).1).shape.gauge _)
        (h.light.mild h.legal.mag.2 k hk)
        (h.fit b hb) hd fun i => hv _ (h.input hk i)
      exact e.congr (by evt [h.central hk] with r; exact (r v).symm)
    exact r.congr (by evt [eq]; rw [applyStep, eq])
  · evt [h.paid, hb] with h hb
    intro a ha
    obtain ⟨k, hk, i, rfl⟩ := h.ins _ ha
    rw [h.price hb]
    exact (h.fair.price i).trans_eq (h.pay k hk i).2.2.symm

variable {u : ℋ (Addr → Stream)}
  (hu : ∀ a : ℋ Addr, Ev (a ∈ s.ins) → Stream.Tame (u a))
include hu

/-- Agreement of two calculations, circuit-central vs performance. -/
theorem exact_step {x : ℋ Sheet} (hx : (Xall 0).O x 1) :
    Ev (applyStep s.gate b (fun a => (s.take a).tx.send ((u a).f x)) =
      (s.give b).tx.send ((s.render p u).f x)) := by
  let v : ℋ (Addr → Signal) := fun a => (s.take a).tx.send ((u a).f x)
  let f : ℋ (Performance.Pool n Signal) := fun k i => (u (s.leaf k i)).f x
  let L : ℋ (Signal →ₗ[ℝ] Signal) := transmit (s.give b).tx
  have E : Ev (∀ k ∈ p.keys, s.gate.gain k • s.gate.central k v =
      L (s.fee.gain • (p.row k).raw (s.obs k) (f k))) := by
    refine Ev.forall_iff.mpr fun k => Ev.imp_iff.mpr fun hk => ?_
    have bounds (i : Fin n) : (Xm 0).O (f k i) 1 :=
      Op.Regular.value ((hu _ (h.input hk i)).reg 0) hx
    have r := (Atom.bound (h.performance.row k hk) (h.performance.near k hk).shape bounds).2
    change Ev ((p.row k).raw (s.obs k) (f k) = (s.obs k).scatter (p.row k).phase _) at r
    evt [hk, h.gain hb hk, h.central hk, h.casting, r] with hk g c h r
    have e : v ∘ s.leaf k = (p.row k).send (f k) := by
      funext i; dsimp only [Function.comp_apply, v]; rw [h.tx k hk i]; rfl
    rw [map_smul, g, c, e, r]; rfl
  evt [E, h.casting] with E h
  change applyStep s.gate b v = L _
  rw [applyStep, ← h.keys, render, Performance.render_f, Performance.play, map_sum]
  exact Finset.sum_congr rfl E

/-- Delivery through this gate, via the exact central step even
though it's also a performance (so controlled in Xₘ and smooth
norms rather than just K powers). -/
theorem delivers {l : ℋ Layout} (hl : Ev (s.gate ∈ l))
    (hf : ∀ a : ℋ Addr, Ev (a ∈ s.ins) → Fed l (s.take a) s.fee.before (u a)) :
    Delivers l (s.give b) s.fee.afterLag (s.render p u) := by
  intro x hx
  have link : Ev (b ∈ s.gate.links) := by evt [h.cover, hb] with h hb; rwa [h.gate_links]
  refine (Emits.gate s.gate b s.fee.before (fun a => (s.take a).tx.send ((u a).f x))
    hl link (h.rated hb) ?_ ?_).congr ?_
  · intro a ha
    obtain ⟨hi, hc⟩ := Ev.and_iff.mp ha
    evt [(hf a hi).cut hc] with e
    exact ⟨e.1, e.2 x⟩
  · intro a ha
    obtain ⟨hi, hc⟩ := Ev.and_iff.mp ha
    exact (hf a hi).join hc x hx
  · evt [hb, h.exact_step hb hu hx] with hb step
    exact ⟨sends hb, by rw [shift hb, Tariff.shift]; omega, step⟩

end Cast
end Station

/-! ### Coalescence tolerance -/

section
omit [Epoch]

def tol [Cur] : ℝ := (Ep.slow 1 : ℝ)⁻¹

theorem slow_large (i : ℕ) (c : ℝ) : Ev (c < (Ep.slow i : ℝ)) := by
  obtain ⟨m, hm⟩ := exists_nat_gt c
  evt [Ep.le_slow i (fun _ => m)] with h
  exact hm.trans_le (Nat.cast_le.mpr h)

theorem slow_small (i : ℕ) : Small (Ep.slow i) :=
  Ep.slow_bd (i+1) fun f => f (Fin.last _)

theorem tol_pos : Ev (0 < tol) := by
  evt [slow_large 1 0] with h; exact inv_pos.mpr h

theorem tol_lo : K.Lo 0 tol := by
  have ne : Ev ((Ep.slow 1 : ℝ) ≠ 0) := by evt [slow_large 1 0] with h; exact h.ne'
  simpa only [neg_zero, tol] using Scale.Bd.inv (slow_small 1) ne

theorem cv_tol {E : Type} [PseudoMetricSpace E] {x : ℋ E} {a : E}
    (h : Ev (dist x a ≤ tol)) : Cv x a := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have : Ev (dist x a < ε) := by
    evt [h, slow_large 1 ε⁻¹] with h k
    exact h.trans_lt ((inv_lt_comm₀ ((inv_pos.mpr hε).trans k) hε).mpr k)
  exact this

end

/-! ## The sum station -/

/-- Build a station from a palette: star gate with shared output;
independent upstream tickets per row per leg, IDs via `id`.
(It will be up to the layout compiler to ensure socket-freshness
etc.) -/
structure Star (n : ℕ) where
  addr : Addr
  fee : Tariff n
  palette : Palette n
  id : Addr → Addr
  ticket : Ticket

namespace Star

variable [NeZero n]

def role (n : ℕ) [NeZero n] (a : Addr) : Fin n :=
  Fin.ofNat _ (a.headD 0 - 1)

section
variable (s : Star n)

def shape : Far.StarGate n := .shared s.palette.keys none

def take (a : Addr) : Ticket :=
  let i := role n a
  ⟨house (s.id a) (s.fee.input i), (s.palette.row a.tail).tx i⟩

def label [Cur] (P : Collision n) := s.shape.copies P [] tol

def phase (k : Addr) : Quad4 :=
  ⟨(s.palette.row k).c, (s.palette.row k).v, 0⟩

def station [Cur] (P : Collision n) : Station n where
  addr := s.addr
  fee := s.fee
  ins := s.shape.ins
  outs := s.shape.outs
  keys := s.palette.keys
  isSum := true
  leaf := s.shape.leaf
  out := s.shape.out
  take := s.take
  links := {[]}
  give _ := s.ticket
  label := s.label P
  chirp := s.shape.chirps (s.label P) s.phase

def gate [Cur] (P : Collision n) := (s.station P).gate

def render [Cur] (P : Collision n) (u : Addr → Stream) :=
  (s.station P).render s.palette u

def turn [Cur] (P : Collision n) (a : Addr) : Turn :=
  ⟨s.gate P, a, []⟩

omit [Epoch]

omit [NeZero n] in
@[simp] theorem out (k : Addr) : s.shape.out k = [] := rfl

omit [NeZero n] in
@[simp] theorem tail (k : Addr) (i : Fin n) : (s.shape.leaf k i).tail = k := rfl

@[simp] theorem index (k : Addr) (i : Fin n) : role n (s.shape.leaf k i) = i := by
  exact Fin.ext (Nat.mod_eq_of_lt i.isLt)

omit [NeZero n] in
theorem mem_tail {a : Addr} (ha : a ∈ s.shape.ins) : a.tail ∈ s.palette.keys := by
  obtain ⟨k, hk, i, rfl⟩ := s.shape.mem_ins.mp ha
  exact hk

theorem recover {a : Addr} (ha : a ∈ s.shape.ins) :
    s.shape.leaf a.tail (role n a) = a := by
  obtain ⟨k, _, i, rfl⟩ := s.shape.mem_ins.mp ha
  rw [index, tail]

variable [Cur] (P : Collision n)

theorem cover (hne : s.palette.keys.Nonempty) : (s.station P).Cover where
  ins _ := s.shape.mem_ins.mp
  outs _ := s.shape.mem_outs.mp
  links := Finset.singleton_subset_iff.mpr
    (s.shape.mem_outs.mpr (by obtain ⟨k, hk⟩ := hne; exact ⟨k, hk, rfl⟩))

theorem pay : (s.station P).Pay := fun k _ i =>
  ⟨rfl, rfl, congrArg s.fee.input (s.index k i)⟩

theorem casting (hok : ∀ k ∈ s.palette.keys, ((s.station P).obs k).Ok) :
    (s.station P).Match [] s.palette where
  keys := (Finset.filter_true_of_mem (fun _ _ => rfl)).symm
  tx k _ i := congrArg (s.palette.row k).tx (s.index k i)
  phase k hk := by
    refine (s.shape.mismatch_chirps (s.label P) s.phase hk hok).trans ?_
    funext z
    simp [Quad4.eval, phase, Atom.phase]

end

/-- Direct conditions ensuring station goodness and casting, given generic model. -/
structure Ready (s : ℋ (Star n)) (A : Mat 3) : Prop where
  fit : Ticket.Fit s.ticket s.fee.output
  legal : Tariff.Legal s.fee
  ok : Ev (s.palette.Ok A)
  light : Palette.Light s.palette s.fee.gain

namespace Ready
variable {s : ℋ (Star n)} {A : Mat 3} (h : Ready s A)
include h

omit [NeZero n] in
theorem size : Small s.palette.keys.card :=
  h.light.small h.legal.mag.2

theorem input (a : ℋ Addr) (ha : Ev (a ∈ s.shape.ins)) :
    Ticket.Fit (s.take a) (s.fee.input (role n a)) ∧ Ev ((s.take a).tx.A = A) := by
  have k : Ev (a.tail ∈ s.palette.keys) := by evt [ha]; exact s.mem_tail ha
  obtain ⟨ok, e⟩ : Ev (s.take a).tx.Ok ∧ Ev ((s.take a).tx.A = A) := by
    apply Ev.and_iff.mp
    evt [h.ok, k] with p k; exact p.2 _ k _
  refine ⟨.make (.all ⟨rfl, rfl⟩) ok e ?_, e⟩
  obtain ⟨i, hi⟩ := Ev.exists_const (role n a)
  exact (bd0.mpr ((h.light.mild h.legal.mag.2 a.tail k).d i)).congr
    (by evt [hi]; rw [← hi]; rfl)

variable {P : Collision n} (hp : P.Generic)
include hp

/-- Station certificate. -/
theorem cast : Station.Cast (s.station P) [] s.palette P A := by
  have c : Far.Clear K s.shape.recipe s.shape.ins s.shape.outs (s.label P) :=
    Far.StarGate.clear_copies hp [] tol_pos tol_lo h.size
      (.all (by simp [shape, Far.StarGate.shared]))
  refine {
    legal := h.legal
    pay := .all (s.pay P)
    fit := fun _ _ => h.fit
    clear := c
    limit := hp.toOk
    size := h.size
    ok := h.ok
    light := h.light
    cover := ?_
    cv := ?_
    chirp := ?_
    casting := ?_ }
  · evt [h.ok] with ok; exact s.cover P ok.1
  · intro k hk
    apply cv_tol
    evt [tol_pos, hk] with ht hk
    exact s.shape.dist_copies P [] ht.le k hk
  · intro a _
    refine Far.StarGate.chirps_bd s.shape (s.label P) s.phase ?_ ?_ a
    · intro k hk
      exact c.collision (leaf := s.shape.leaf k) (out := s.shape.out k) hk (.all rfl)
    · intro k hk
      have m := h.light.mild h.legal.mag.2 k hk
      exact (Quad4.bd_iff ..).mpr ⟨bd0.mpr m.c, bd0.mpr m.v, K.const_bd 0⟩
  · evt [c.collisions_ok] with hok; exact s.casting P hok

theorem valid : GateValid (s.gate P) := (h.cast hp).valid

theorem give : Ev ((s.gate P).give = {s.ticket.sock}) := by
  evt [(h.cast hp).cover] with hc
  rw [gate, hc.gate_give]
  rfl

theorem sends :
    Ev ([] ∈ (s.gate P).links ∧ (s.gate P).sends [] = s.ticket.sock) := by
  evt [(h.cast hp).cover] with hc
  have hb : [] ∈ (s.station P).links := Finset.mem_singleton_self _
  rw [gate, hc.gate_links]
  exact ⟨hb, Station.sends hb⟩

theorem behind {l : ℋ Layout} (hl : Ev (s.gate P ∈ l)) {Q : (ℋ Turn) → Prop}
    (hq : ∀ a : ℋ Addr, Ev (a ∈ s.shape.ins) → Q (s.turn P a)) :
    Behind l s.ticket.sock Q :=
  ⟨s.gate P, [], Ev.and_iff.mpr ⟨hl, h.sends hp⟩, hq⟩

variable {u : ℋ (Addr → Stream)}
  (hu : ∀ a : ℋ Addr, Ev (a ∈ s.shape.ins) → Stream.Tame (u a))
include hu

theorem tame : Stream.Tame (s.render P u) := (h.cast hp).tame hu

theorem delivers {l : ℋ Layout} (hl : Ev (s.gate P ∈ l))
    (hf : ∀ a : ℋ Addr, Ev (a ∈ s.shape.ins) → Fed l (s.take a) s.fee.before (u a)) :
    Delivers l s.ticket s.fee.afterLag (s.render P u) :=
  (h.cast hp).delivers (.all (Finset.mem_singleton_self _)) hu hl hf

theorem smooth (hf : ∀ a : ℋ Addr, Ev (a ∈ s.shape.ins) → Stream.Smooth (u a)) :
    Stream.Smooth (s.render P u) := by
  apply (h.cast hp).performance.smooth
  · exact fun _ hk i => hu _ ((h.cast hp).input hk i)
  · exact fun _ hk i => hf _ ((h.cast hp).input hk i)

end Ready

namespace Ready

variable {s : ℋ (Star 3)} {A : Mat 3} (h : Ready s A) {P : Collision 3} (hp : P.Generic)
include h hp

theorem gap (a : ℋ Addr) (ha : Ev (a ∈ s.shape.ins)) : TurnGap (s.turn P a) := by
  have hb : Ev ([] ∈ s.shape.outs) := by
    evt [(h.cast hp).cover] with hc; exact hc.links (Finset.mem_singleton_self _)
  exact Far.StarGate.pairGap_copies (s := s.shape) hp [] tol_pos tol_lo h.size (.all rfl) ha hb

theorem echoes (a : ℋ Addr) (ha : Ev (a ∈ s.shape.ins)) : Echoes (s.turn P a).step P := by
  have hk : Ev (a.tail ∈ s.palette.keys) := by evt [ha]; exact s.mem_tail ha
  obtain ⟨i, e⟩ := Ev.exists_const (role 3 a)
  refine (((h.cast hp).near a.tail hk).echoes i).congr ?_
  evt [e, ha]
  change Far.Step.mk (s.label P (s.shape.leaf a.tail i)) _ = _
  rw [← e, s.recover ha]
  rfl

theorem preSmooth (hg : Ev (s.fee.gain = 1)) {u : ℋ (Addr → Stream)} {l : List Template}
    (ht : ∀ a : ℋ Addr, Ev (a ∈ s.shape.ins) → Stream.Tame (u a))
    (hr : ∀ a : ℋ Addr, Ev (a ∈ s.shape.ins) → Stream.PreSmooth (u a) ((P, A) :: l)) :
    Stream.PreSmooth (s.render P u) l := by
  apply (h.cast hp).performance.preSmooth hg
  · exact fun _ hk i => ht _ ((h.cast hp).input hk i)
  · exact fun _ hk i => hr _ ((h.cast hp).input hk i)

end Ready
end Star

/-! ## Synchronous tariffs, tones -/

/-- Unit gain; constant price. -/
structure Metro where
  price : ℝ
  start : ℤ
  finish : ℤ

def Metro.fee (d : Metro) : Tariff 3 :=
  ⟨d.start, d.finish, fun _ => d.price, d.price, 1⟩

/-- Pattern for one row: common matrix, no translations, constant phase. -/
structure Tone where
  A : Mat 3
  c : ℝ

section
omit [Epoch]

theorem unit_one : UnitMatrix (Mat.one 3) := ⟨rfl, Mat.det_one⟩

namespace UnitMatrix
variable {A : Mat 3} (h : UnitMatrix A)
include h

theorem ok : (linearTx A).Ok := by simp [Tx.Ok, linearTx, h.1, h.2, Mat.IsRot]

theorem coeff (i : Hel) : (linearTx A).coeff i = 1 := by
  have e : (⟨Mat.one 2 0 0, Mat.one 2 1 0⟩ : ℂ) = 1 := rfl
  simp [Tx.coeff, linearTx, h.2, e]

theorem sends (f : Signal) (y : X 3) :
    (linearTx A).send f y = f (A.inv.mv y) := by
  funext i
  rw [Tx.send, h.coeff]
  simp [Tx.back, linearTx]

theorem fit {s : ℋ Socket} {p : ℋ ℝ} (hs : Ev (s.zone = .bank ∧ s.price = p)) :
    Ticket.Fit ⟨s, linearTx A⟩ p :=
  .make (A := A) hs (.all h.ok) (.all rfl) (K.const_bd 0)

end UnitMatrix

@[simp] theorem sends_one (f : Signal) : (linearTx (Mat.one 3)).send f = f := by
  funext y; rw [unit_one.sends]; simp

namespace Tone
variable (t : Tone)

def atom : Atom 3 := ⟨fun _ => linearTx t.A, t.c, 0⟩

def opposite : Tone := { t with c := t.c + Real.pi }

theorem ok (h : UnitMatrix t.A) : t.atom.Ok t.A := fun _ => ⟨h.ok, rfl⟩

def single (k : Addr) : Palette 3 := ⟨{k}, fun _ => t.atom⟩

theorem light_single (k : ℋ Addr) : Palette.Light (t.single k) 1 := by
  intro m
  simpa [single] using (Dom.const (G := ordinary) (t.atom.cost m))

end Tone
end

/-! ## The grid station -/

/-- Grid: cell (i,j) plays one cubic row, on three inputs:
xᵢ, yⱼ, common. Route onward just the desired cells (`links`).
A common `Tone` suffices. -/
structure Harp where
  addr : Addr
  indices : Finset ℕ
  meter : Metro
  id : Addr → Addr
  cut : Bool
  links : Finset Addr
  give : Addr → Ticket

namespace Harp
open Far.Grid

section
omit [Epoch]
variable (s : Harp) (t : Tone)

def note : Chirp := ⟨-t.c, 0, 0⟩

def chirp (a : Addr) : Chirp := if a = [] then note t else 0

def take (a : Addr) : Ticket :=
  ⟨house (s.id a) s.meter.price s.cut, linearTx t.A⟩

def station [Cur] : Station 3 where
  addr := s.addr
  fee := s.meter.fee
  ins := ins s.indices
  outs := outs s.indices
  keys := Far.Grid.keys s.indices
  isSum := false
  leaf k := (row (k.headD 0) (k.tail.headD 0)).leaf
  out k := out (k.headD 0) (k.tail.headD 0)
  take := s.take t
  links := s.links
  give := s.give
  label := labels s.indices tol
  chirp := chirp t

def gate [Cur] := (s.station t).gate

def render [Cur] (i j : ℕ) (u : Addr → Stream) :=
  (s.station t).render (t.single (key i j)) u

theorem phase (i j : ℕ) (L : Addr → Label) :
    (row i j).mismatch L (chirp t) = t.atom.phase := by
  funext z
  unfold Far.Row.mismatch row
  dsimp only
  have ev (y) : (note t).eval y = -t.c := by simp [Chirp.eval, note]
  simp [out, xPort, yPort, Fin.sum_univ_three, Far.sign,
    chirp, ev, Tone.atom, Atom.phase]

variable [Cur]

theorem cover (hne : s.indices.Nonempty) (hl : s.links ⊆ outs s.indices) :
    (s.station t).Cover where
  ins a ha := by
    obtain ⟨j, hj⟩ := hne
    rcases (mem_ins _).mp ha with rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact ⟨_, key_mem _ hj hj, 2, rfl⟩
    · exact ⟨_, key_mem _ hi hj, 0, rfl⟩
    · exact ⟨_, key_mem _ hj hi, 1, rfl⟩
  outs b hb := by
    obtain ⟨i, hi, j, hj, rfl⟩ := (mem_outs _).mp hb
    exact ⟨_, key_mem _ hi hj, rfl⟩
  links := hl

theorem casting {i j : ℕ} (hi : i ∈ s.indices) (hj : j ∈ s.indices) :
    (s.station t).Match (out i j) (t.single (key i j)) where
  keys := by
    change {key i j} = Finset.filter _ _
    ext k
    rw [Finset.mem_singleton, Finset.mem_filter]
    constructor
    · rintro rfl
      exact ⟨key_mem _ hi hj, rfl⟩
    · rintro ⟨hk, e⟩
      obtain ⟨i', _, j', _, rfl⟩ := (mem_keys _).mp hk
      exact key_eq.mpr (out_eq.mp e)
  tx _ _ _ := rfl
  phase k hk := phase t _ _ _

end

structure Ready (s : ℋ Harp) : Prop where
  legal : Tariff.Legal s.meter.fee
  indices : Ev s.indices.Nonempty
  size : Small s.indices.card
  links : Ev (s.links ⊆ outs s.indices)
  fit (b : ℋ Addr) (_ : Ev (b ∈ s.links)) : Ticket.Fit (s.give b) s.meter.price

namespace Ready
variable {s : ℋ Harp} (h : Ready s) (t : Tone)
include h

theorem good : Station.Good (s.station t) model where
  legal := h.legal
  cover := by evt [h.indices, h.links] with hn hl; exact s.cover t hn hl
  pay := .all (fun _ _ _ => ⟨rfl, rfl, rfl⟩)
  fit := h.fit
  clear := clear_labels tol_pos tol_lo h.size
  limit := model_ok
  cv k hk := by
    apply cv_tol
    evt [hk, tol_pos] with hk ht
    obtain ⟨i, hi, j, hj, e⟩ := (mem_keys _).mp hk
    rw [← e]
    exact dist_labels ht.le hi hj
  chirp a _ := by
    change K.Bd 0 (chirp t a)
    by_cases e : Ev (a = [])
    · exact (K.const_bd (note t)).congr (by evt [e]; simp [chirp, e])
    · exact (K.const_bd 0).congr (by evt [Ev.not_iff.mpr e] with e; simp [chirp, e])
  size := sm_mono (sm_mul h.size h.size) (.all (card_keys _))

theorem valid : GateValid (s.gate t) := (h.good t).valid

theorem give : Ev ((s.gate t).give = s.links.val.map (fun b => (s.give b).sock)) := by
  evt [(h.good t).cover] with c; exact c.gate_give

variable {t} (ht : UnitMatrix t.A) {i j : ℋ ℕ}
  (ij : Ev (i ∈ s.indices ∧ j ∈ s.indices))
include ht ij

theorem cast : Station.Cast (s.station t) (out i j) (t.single (key i j)) model t.A where
  toGood := h.good t
  casting := by evt [ij]; exact s.casting t ij.1 ij.2
  ok := .all ⟨Finset.singleton_nonempty _, fun _ _ => t.ok ht⟩
  light := t.light_single _

variable {u : ℋ (Addr → Stream)}
  (hu : ∀ a : ℋ Addr, Ev (a ∈ ins s.indices) → Stream.Tame (u a))
include hu

theorem tame : Stream.Tame (s.render t i j u) :=
  (h.cast ht ij).tame hu

theorem delivers {l : ℋ Layout} (hl : Ev (s.gate t ∈ l)) (hb : Ev (out i j ∈ s.links))
    (hf : ∀ a : ℋ Addr, Ev (a ∈ ins s.indices) → Fed l (s.take t a) s.meter.start (u a)) :
    Delivers l (s.give (out i j)) s.meter.finish (s.render t i j u) :=
  (h.cast ht ij).delivers hb hu hl hf

theorem preSmooth {l : List Template}
    (hr : ∀ a : ℋ Addr, Ev (a ∈ ins s.indices) → Stream.PreSmooth (u a) ((model, t.A) :: l)) :
    Stream.PreSmooth (s.render t i j u) l := by
  apply (h.cast ht ij).performance.preSmooth (.all rfl)
  · exact fun _ hk i => hu _ ((h.cast ht ij).input hk i)
  · exact fun _ hk i => hr _ ((h.cast ht ij).input hk i)

end Ready
end Harp

/-! ## Synchronous performance

The ideal output jet in a grid row. Also the three scratch rows
of a sum station: taking the rectangle combination, we get exactly
one row on the combined jet. This gives our replacement for the sync averaging in Master.2.
-/

namespace Tone
open Performance Far.Grid
omit [Epoch]
variable (t : Tone) (P : Collision 3)

theorem opposite_raw (f : Fin 3 → Signal) :
    t.opposite.atom.raw P f = -(t.atom.raw P f) := by
  funext y ho
  simp only [Pi.neg_apply, Atom.raw_apply, ← Finset.sum_neg_distrib, ← map_neg]
  refine Finset.sum_congr rfl fun hv _ => ?_
  congr 1
  funext s
  rw [show t.opposite.atom.send f = t.atom.send f by rfl]
  simp [density, opposite, atom, Atom.phase, mul_add, Complex.exp_add,
    mul_comm Complex.I (Real.pi : ℂ)]

/-- Single ideal base row. -/
def strike (b : Signal) : Signal := t.atom.raw P (fun _ => b)

/-- Its differential. -/
def delta (b : Signal) : (Fin 3 → Signal) →ₗ[ℝ] Signal :=
  ∑ i, ((t.atom.raw P).toLinearMap (fun _ => b) i).comp (LinearMap.proj i)

theorem delta_apply (b : Signal) (v : Fin 3 → Signal) :
    t.delta P b v = ∑ i, t.atom.raw P (insertAt (fun _ => b) v i) := by
  rw [delta, LinearMap.sum_apply]
  rfl

/-- Variations after a grid stage (ideal calculation, common input
at base). -/
def table (b : Signal) (v : Addr → Signal) (i j : ℕ) : Signal :=
  t.delta model b (v ∘ (row i j).leaf)

/-- Rectangle trick. -/
theorem rectangle (b : Signal) (v : Addr → Signal) (i : ℕ) :
    t.table b v 0 i + t.table b v i 0 - t.table b v i i = t.table b v 0 0 := by
  rw [table, table, table, table, ← map_add, ← map_sub]
  congr 1
  funext j
  fin_cases j <;> simp [row]

def notePerf (k : Addr) : Performance 3 := ⟨t.single k, fun _ => P, 1⟩

theorem single_play (k : Addr) (f : Pool 3 Signal) :
    (t.notePerf P k).play f = t.atom.raw P (f k) := by
  simp [play, notePerf, single]

variable {P t}

theorem schwartz_raw (hp : P.Ok) (ht : UnitMatrix t.A) {f : ℋ (Fin 3 → Signal)}
    (hf : ∀ i : Fin 3, Schwartz (f i)) : Schwartz (t.atom.raw P f) := by
  have h : Clear (t.notePerf P []) P t.A :=
    ⟨.all ⟨Finset.singleton_nonempty _, fun _ _ => t.ok ht⟩, t.light_single _,
      .all one_pos, fun _ _ => .fixed hp⟩
  exact (h.schwartz (x := fun _ => f) (fun _ _ => hf)).congr (.all (t.single_play ..))

theorem schwartz_strike (hp : P.Ok) (ht : UnitMatrix t.A) {b : ℋ Signal}
    (hb : Schwartz b) : Schwartz (t.strike P b) :=
  schwartz_raw hp ht (fun _ => hb)

theorem schwartz_delta (hp : P.Ok) (ht : UnitMatrix t.A) {b : ℋ Signal} (hb : Schwartz b)
    {v : ℋ (Fin 3 → Signal)} (hv : ∀ i : Fin 3, Schwartz (v i)) : Schwartz (t.delta P b v) := by
  simp only [delta_apply]
  exact (Models.sum fun i =>
    (schwartz_raw hp ht (insert_hyper (fun _ => hb) hv i)).models).left

end Tone

namespace Harp.Ready
open Performance Far.Grid
variable {s : ℋ Harp} {t : Tone} {i j : ℋ ℕ}

theorem attains (h : Ready s) (ht : UnitMatrix t.A) (ij : Ev (i ∈ s.indices ∧ j ∈ s.indices))
    {x v : ℋ Sheet} {b : ℋ Signal} (d : ℋ (Addr → Signal)) {u : ℋ (Addr → Stream)}
    (hu : ∀ a : ℋ Addr, Ev (a ∈ ins s.indices) → Attains (u a) x v b (d a)) :
    Attains (s.render t i j u) x v (t.strike model b) (t.table b d i j) := by
  have c := h.cast ht ij
  apply Attains.congr
    (c.performance.attains (fun k => d ∘ (s.station t).leaf k)
      (fun k hk l => hu _ (c.input hk l))) (.all rfl)
  · evt []; exact t.single_play model (key i j) _
  · evt []
    rw [Tone.table, Tone.delta_apply]
    exact Finset.sum_congr rfl fun l _ => t.single_play model (key i j) _

end Harp.Ready

namespace Tone
open Performance
omit [Epoch]
variable (t : Tone)

/-- Palette for the last sync stage: three rows, signs +,+,-. -/
def scratch : Palette 3 where
  keys := {[0], [1], [2]}
  row k := if k = [2] then t.opposite.atom else t.atom

theorem ok_scratch (h : UnitMatrix t.A) : t.scratch.Ok t.A := by
  refine ⟨by simp [scratch], fun k _ => ?_⟩
  dsimp only [scratch]
  split
  · exact t.opposite.ok h
  · exact t.ok h

theorem light_scratch : Palette.Light t.scratch 1 := fun _ => Dom.const _

variable (P : Collision 3)

def scratchPerf : Performance 3 := ⟨t.scratch, fun _ => P, 1⟩

theorem scratch_play (f : Pool 3 Signal) :
    (t.scratchPerf P).play f =
      t.atom.raw P (f [0]) + t.atom.raw P (f [1]) - t.atom.raw P (f [2]) := by
  simp [play, scratchPerf, scratch, t.opposite_raw, sub_eq_add_neg, add_assoc]

theorem scratch_strike (b : Signal) :
    (t.scratchPerf P).play (fun _ _ => b) = t.strike P b := by
  rw [scratch_play, add_sub_cancel_right]; rfl

theorem scratch_delta (b : Signal) (d : Pool 3 Signal) :
    (∑ i, (t.scratchPerf P).play (fun k => insertAt (fun _ => b) (d k) i)) =
      t.delta P b (d [0] + d [1] - d [2]) := by
  rw [map_sub, map_add]
  simp only [delta_apply, scratch_play, Finset.sum_sub_distrib, Finset.sum_add_distrib]

/-- Scratch combination acts on variations as if **one** row,
on the combination of variations by (+,+,−). -/
theorem scratch_attains {p : ℋ (Performance 3)}
    (hc : Clear p P t.A) (hp : Ev (p.toPalette = t.scratch ∧ p.gain = 1))
    {x v : ℋ Sheet} {b : ℋ Signal} (d : ℋ (Pool 3 Signal)) {u : ℋ (Pool 3 Stream)}
    (hu : ∀ k : ℋ Addr, Ev (k ∈ p.keys) → ∀ i : Fin 3, Attains (u k i) x v b (d k i)) :
    Attains (p.render u) x v (t.strike P b) (t.delta P b (d [0] + d [1] - d [2])) := by
  have he : Ev (p.flat P = t.scratchPerf P) := by
    evt [hp]; simp [flat, scratchPerf, hp]
  apply Attains.congr (hc.attains d hu) (.all rfl)
  · evt [he]; rw [he, scratch_strike]
  · evt [he]; simp only [he, scratch_delta]

end Tone

/-! ## Standard synchronization kit

Fixed collision templates and transversality. Choice of phases:
starting from nonnegative bump input, positive at the origin,
the sync outputs remain nonnegative and positive at the origin
(at ideal coalescence).
-/

omit [Epoch]
open MeasureTheory
open scoped ComplexOrder ContDiff

/-- Equality to a pure positive signal with a nonzero central value
is only needed in the ideal base calculation. -/
structure Glint (b : Signal) : Prop where
  rapid : Schwartz b
  pure : Pure b
  nonneg (y : X 3) : 0 ≤ b y .pos
  pos : 0 < b 0 .pos

theorem Glint.cont {b : Signal} (h : Glint b) : Continuous (fun y => b y .pos) := by
  have : Continuous b := Ev.const_iff.mp (h.rapid.xm 0).decay.continuous
  exact (continuous_apply _).comp this

private theorem complex_pos {α : Type} [MeasurableSpace α] [TopologicalSpace α] [Zero α]
    {μ : Measure α} [μ.IsOpenPosMeasure]
    {f : α → ℂ} (hc : Continuous f) (hi : Integrable f μ) (hf : ∀ x, 0 ≤ f x) (h0 : 0 < f 0) :
    0 < ∫ x, f x ∂μ := by
  have h := Complex.nonneg_iff.mp (integral_nonneg (μ := μ) hf)
  refine Complex.pos_iff.mpr ⟨?_, h.2⟩
  change 0 < RCLike.re (∫ x, f x ∂μ)
  rw [← integral_re hi]
  exact integral_pos_of_integrable_nonneg_nonzero (Complex.continuous_re.comp hc) hi.re
    (fun x => (Complex.nonneg_iff.mp (hf x)).1) ((Complex.pos_iff.mp h0).1.ne')

namespace Tone

def calibrated (P : Collision 3) (A : Mat 3) : Tone :=
  ⟨A, -(P.coeff (fun _ => .pos) .pos).arg⟩

private theorem calibrate (z : ℂ) :
    z * Complex.exp (Complex.I * ((-z.arg : ℝ) : ℂ)) = ‖z‖ := by
  conv_lhs => lhs; rw [← Complex.norm_mul_exp_arg_mul_I z]
  rw [mul_assoc, ← Complex.exp_add, Complex.ofReal_neg,
    mul_neg, mul_comm Complex.I, add_neg_cancel, Complex.exp_zero, mul_one]

/-- Calibrate so one ideal sync stage propagates the glint. -/
theorem glint {P : Collision 3} (hp : P.Ok) {A : Mat 3} (ha : UnitMatrix A)
    {b : Signal} (hb : Glint b) : Glint ((calibrated P A).strike P b) := by
  let t := calibrated P A
  let f : Fin 3 → Signal := fun _ => b
  have hok := Ev.all (t.ok ha)
  let hv : Fin 3 → Hel := fun _ => .pos
  have hi : AbsInt P t.atom.phase (t.atom.send f) :=
    Ev.const_iff.mp ((Near.fixed hp).shape.xm (.all t.atom.affine)
      (fun i => (Atom.lenses hok i _).xm (hb.rapid.xm 0))).2
  let r := t.atom.rad P f hv .pos
  have eq (y : X 3) : t.strike P b y .pos = ∫ s, r y s := by
    unfold strike
    rw [Atom.raw_apply, Finset.sum_eq_single hv]
    · exact Hamel.integral_eq (hi hv .pos y)
    · intro h _ ne
      rw [Hamel.integral_eq (hi h .pos y)]
      simp [density, Atom.factor_zero t.atom P f (fun _ => hb.pure) _ h ne]
    · simp
  have hr (y s) : r y s = ‖P.coeff hv .pos‖ * ∏ i,
      Far.signAct i (b (A.inv.mv ((P.leaf i).proj.mv (P.out.rayAt y s))) .pos) := by
    simp only [r, Atom.rad, density, t, calibrated, Atom.phase, atom,
      zero_dotProduct, add_zero, hv, calibrate, Collision.factor,
      Atom.send, f, ha.sends]
  have nn (y s) : 0 ≤ r y s := by
    rw [hr]
    refine mul_nonneg (Complex.nonneg_iff.mpr ⟨norm_nonneg _, rfl⟩)
      (Finset.prod_nonneg fun i _ => ?_)
    unfold Far.signAct
    split
    · exact star_nonneg_iff.mpr (hb.nonneg _)
    · exact hb.nonneg _
  refine show Glint (t.strike P b) from
    ⟨schwartz_strike hp ha hb.rapid,
      Atom.pure_raw _ _ _ hp (fun _ => hb.pure),
      fun y => by rw [eq]; exact integral_nonneg (nn y), ?_⟩
  rw [eq]
  have hc : Continuous (r 0) := Ev.const_iff.mp
    (Atom.rad_cont hok (fun _ => hb.rapid) hv .pos 0)
  refine complex_pos hc (hi hv .pos 0) (nn 0) ?_
  rw [hr]
  refine mul_pos (Complex.pos_iff.mpr ⟨norm_pos_iff.mpr (hp.coeff_cubic _), rfl⟩)
    (Finset.prod_pos fun i _ => ?_)
  unfold Far.signAct
  split
  · apply star_pos_iff.mpr
    simpa [Label.rayAt] using hb.pos
  · simpa [Label.rayAt] using hb.pos

end Tone

def positive (f : X 3 → ℂ) : Signal := fun y => Pi.single .pos (f y)

theorem positive_pos (f : X 3 → ℂ) (y : X 3) : positive f y .pos = f y :=
  Pi.single_eq_same _ _

theorem positive_pure (f : X 3 → ℂ) : Pure (positive f) := fun _ => by simp [positive]

theorem positive_rapid {f : ℋ (X 3 → ℂ)} (hf : ordinary.Rapid f 1) :
    Schwartz (positive f) :=
  rapid_iff.mpr fun y n => (rapid_iff.mp hf y n).clm
    (ContinuousLinearMap.single ℝ (fun _ : Hel => ℂ) .pos)

def hump : ContDiffBump (0 : X 3) := ⟨1, 2, one_pos, one_lt_two⟩

def bump (y : X 3) : ℂ := hump y

theorem bump_test (c : ℂ) : ordinary.Rapid (fun y => c * bump y) 1 := by
  let L : ℝ →L[ℝ] ℂ := c • Complex.ofRealCLM
  refine rapid_iff.mpr fun y n => ?_
  simp only [one_mul]
  exact (sym_compact hump.contDiff hump.hasCompactSupport y n).clm L

theorem glint_seed : Glint (positive bump) := by
  have r : ordinary.Rapid bump 1 := by simpa only [one_mul] using bump_test 1
  refine ⟨positive_rapid r, positive_pure _, fun y => ?_, ?_⟩
  · rw [positive_pos]
    exact Complex.nonneg_iff.mpr ⟨hump.nonneg, rfl⟩
  · rw [positive_pos, bump, hump.one_of_mem_closedBall
      (Metric.mem_closedBall_self hump.rIn_pos.le), Complex.ofReal_one]
    exact one_pos

def tuned (b : Signal) (y : X 3) : ℂ := (probe bump b)⁻¹ * bump y

theorem tuned_rapid (b : Signal) : ordinary.Rapid (tuned b) 1 := bump_test _

theorem Glint.probe_tuned {b : Signal} (h : Glint b) : probe (tuned b) b = 1 := by
  have e : HasCompactSupport bump :=
    hump.hasCompactSupport.comp_left Complex.ofReal_zero
  have hc : Continuous (fun y => bump y * b y .pos) :=
    (Complex.continuous_ofReal.comp hump.continuous).mul h.cont
  have h0 : 0 < probe bump b :=
    complex_pos hc (hc.integrable_of_hasCompactSupport e.mul_right)
      (fun y => mul_nonneg (positive_pos bump y ▸ glint_seed.nonneg y) (h.nonneg y))
      (mul_pos (positive_pos bump 0 ▸ glint_seed.pos) h.pos)
  simpa only [probe, tuned, mul_assoc, integral_const_mul] using inv_mul_cancel₀ h0.ne'

/-! ### Fixed choices -/

open Far.Grid

/-- Templates (besides the fixed model used by grids). `smoothing`
for the sync triple, `guard` for the last saturation triple; use
the same two transversality matrices. -/
structure Kit where
  cub : Collision 3
  quart : Collision 4
  U : Mat 3
  V : Mat 3
  cub_generic : cub.Generic
  quart_generic : quart.Generic
  quart_nonzero : quart.coeff (fun _ => .pos) .pos ≠ 0
  unitU : UnitMatrix U
  unitV : UnitMatrix V
  smoothing : Weaves model model cub U V
  guard : Weaves cub cub cub U V

open Topology in
private theorem quart_exists : ∃ P : Collision 4, P.Generic ∧ P.coeff (fun _ => .pos) .pos ≠ 0 := by
  obtain ⟨P, hp, hn⟩ := Collision.exists_quartic
  let f (Q : Collision 4) := Q.coeff (fun _ => .pos) .pos
  have c : ContinuousAt f P :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hp.coeff_continuous _) _
  obtain ⟨ε, hε, d⟩ := Metric.eventually_nhds_iff.mp (c.eventually_ne (hn .pos))
  obtain ⟨Q, hQ, h⟩ := Far.dense_generic hp hε
  exact ⟨Q, hQ, d h⟩

theorem kit_exists : Nonempty Kit := by
  classical
  obtain ⟨P, hp⟩ := Far.exists_cubic
  obtain ⟨Q, hq, hn⟩ := quart_exists
  let s := Finset.univ.image (spoke P) ∪ Finset.univ.image (spoke model)
  have l (i) : spoke P i ∈ s :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have r (i) : spoke model i ∈ s :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have ok : ∀ p ∈ s, p.Ok := by
    simp only [s, Finset.mem_union, Finset.mem_image]
    rintro _ (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩)
    · exact spoke_ok hp.toOk _
    · exact spoke_ok model_ok _
  obtain ⟨U, V, hU, hV, h⟩ := Far.exists_transv s ok
  exact ⟨P, Q, U, V, hp, hq, hn, hU, hV,
    ⟨model_ok, model_ok, hp.toOk, fun i j k => h _ (r i) _ (r j) _ (l k) _ _ rfl rfl⟩,
    ⟨hp.toOk, hp.toOk, hp.toOk, fun i j k => h _ (l i) _ (l j) _ (l k) _ _ rfl rfl⟩⟩

namespace Studio

def kit : Kit := Classical.choice kit_exists

def one : Tone := .calibrated model (Mat.one 3)
def two : Tone := .calibrated model kit.U
def three : Tone := .calibrated kit.cub kit.V

def seed := positive bump
def stage1 := one.strike model seed
def stage2 := two.strike model stage1
def base := three.strike kit.cub stage2
def test := tuned base

theorem seed_ok : Glint seed := glint_seed

theorem unit1 : UnitMatrix one.A := unit_one
theorem unit2 : UnitMatrix two.A := kit.unitU
theorem unit3 : UnitMatrix three.A := kit.unitV

theorem stage1_ok : Glint stage1 := Tone.glint model_ok unit1 seed_ok
theorem stage2_ok : Glint stage2 := Tone.glint model_ok unit2 stage1_ok
theorem base_ok : Glint base := Tone.glint kit.cub_generic.toOk unit3 stage2_ok

theorem probe_base : probe test base = 1 := base_ok.probe_tuned

theorem test_rapid : ordinary.Rapid test 1 := tuned_rapid _

theorem cub_nonzero : kit.cub.coeff (fun _ => .pos) .pos ≠ 0 :=
  kit.cub_generic.toOk.coeff_cubic _

end Studio

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Master
