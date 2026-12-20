module

public import OAI.NumberTheory.BSD.RADCOM.C14.Shelf.Input
public import OAI.NumberTheory.BSD.RADCOM.C14.Shelf.Quote

/-!
# The seed play

Broker c comes from the price rule for load c. We produce candidate plays
and prove their structural properties. Estimates will come separately.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Shelf.Board
open Sheet Atlas Crash OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness
open Addr

variable {W : Coh} [W.Metric] {R ι κ : Type} [AddCommGroup R] [Fintype R]
  [Fintype ι] [Fintype κ]
variable [W.Strict] [BackAPI]
variable {M : Type 1} [RankLat M] {p : Param} {L : Lodge W R}
  {v : W.Place} {t : Torch W R ι κ} {ρ err : ℝ}
  (b : Board M p L v t ρ err)


def extraSlot (c : Load) : ℕ := (Infinite.exists_notMem_finset c.s).choose
def extra (c : Load) : Addr := desk (extraSlot c) c

def broker (c : Load) : Broker b.atlas L.rel (b.price c) where
  good := b.good c
  patch := {extra c}
  office := b.atlas.port (extra c)
  loc := b.atlas.loc_port _

omit [BackAPI] in
theorem extraSlot_notMem (c : Load) : extraSlot c ∉ c.s :=
  (Infinite.exists_notMem_finset c.s).choose_spec

theorem patch_packet (c d : Load) : Disjoint (b.broker c).patch (d.s.image packet) := by
  simp [broker, extra]

theorem patch_pad (c j) : Disjoint (b.broker c).patch (pad j) := by
  simp [broker, extra, pad]

variable [W.TensorCompat]
  {c d : Load}

theorem ticket_play (c d : Load) :
    ∃ y A e f, (b.broker c).Ticket (d.s.image packet) A e f (b.tag d) y := by
  obtain ⟨_, _, _, a, off, tag⟩ := b.offer_tag d
  exact ⟨_, _, _, _, a, b.patch_packet c d, off, tag, rfl⟩

theorem exists_play (c : Load) :
    ∃ y, (b.broker c).Quote (b.tag c) y ∧ len y = 0 ∧ Capped y ∧
      ∃ s : Finset ℕ, b.blk.On (zone s \ fresh c.s) y := by
  obtain ⟨_, _, _, _, h⟩ := b.ticket_play c c
  refine ⟨_, h.quoted, ?_, ?_, insert (extraSlot c) c.s, ?_⟩
  · rw [(b.broker c).tariff.mean h.quoted]
    simp [tag_mean]
  · rw [← h.out]
    exact h.stage.capped_send h.test.host h.test.simple
  · rw [← h.out]
    refine h.stage.block_on ?_ h.test.host
    intro i hi
    rcases Finset.mem_union.mp hi with a|a
    · have e := Finset.mem_singleton.mp a
      rw [e]
      simp [extra, rail, zone, fresh]
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp a
      simp [rail, zone, fresh, hj]

theorem exists_baseline (c : Load) :
    ∃ y, (b.broker c).Quote (fun _ => 0) y ∧
      ∃ s : Finset ℕ, Disjoint c.s s ∧ b.blk.On (zone s) y := by
  obtain ⟨y, _, _, _, h⟩ := b.ticket_play c 0
  refine ⟨y, ?_, {extraSlot c}, by simp [extraSlot_notMem], ?_⟩
  · rw [← funext (b.tag_zero)]
    exact h.quoted
  · rw [← h.out]
    refine h.stage.block_on ?_ h.test.host
    simp [broker, extra, zone, rail]

theorem play_ok {y} (q : (b.broker c).Quote (b.tag c) y) (j) (hj : j ∈ c.s) :
    b.OK j (dil (c.w j)⁻¹ y) := by
  obtain ⟨w, d, eq, dj, ec⟩ := Load.split_one hj
  have rest : d.Sub c := ec ▸ Load.Sub.right dj
  have sc : c.w j = w.w j := by rw [ec, ← (Load.Sub.left dj).eq (Load.mem_single eq)]
  obtain ⟨A, e, f, loc, bid, x⟩ := b.bid_tag rest
  let g r := (c.w j * t.gen.size⁻¹) • t.tag r
  have away : Disjoint (d.s.image packet) (pad j) := by
    have nj := Finset.disjoint_left.mp dj (Load.mem_single eq)
    simp [pad, nj]
  have left := (Finset.disjoint_union_right.mp away).1
  have l := b.loc_left j
  let Q := b.broker c
  let y₀ := (b.price c).eval (A * L.pkt) (fun r => f r * g r)
  have o : Offer L.rel L.pkt g := b.torch.tags.toOffer.smul _
  have tick : Q.Ticket (d.s.image packet ∪ {packet j}) (A * L.pkt) (e * b.left j)
      (fun r => f r * g r) (b.tag c)
      (b.atlas.send (Q.office * (e * b.left j)) y₀) := by
    refine ⟨loc.mul l left,
      Finset.disjoint_union_right.mpr ⟨b.patch_packet c d,
        (Finset.disjoint_union_right.mp (b.patch_pad c j)).1⟩,
      bid.toOffer.tensor o, ?_, rfl⟩
    intro r
    rw [loc.send_mul l left (bid.test r).host (o.test r).host, x,
      show b.atlas.send (b.left j) (g r) = b.tag w r by
        unfold g; rw [sc, b.single_send eq],
      ec, b.tag_add dj, cadd_comm]
  refine ⟨_, _, _, (beta p t * (c.w j)⁻¹) • y₀,
    Q.loc.mul loc (b.patch_packet c d),
    Finset.disjoint_union_left.mpr ⟨b.patch_pad c j, away⟩, b.ready c hj bid, ?_⟩
  have ty : y₀.host = W.H ((b.price c).aux * (A * L.pkt)) := tick.test.host
  rw [mul_assoc, tick.stage.send_smul ty, Q.tariff.unique tick.quoted q,
    dil_dil b.beta_bounds.1 (inv_pos.mpr (c.pos hj)).le]

theorem quote_root {y} (q : (b.broker c).Quote (b.tag c) y) (d : Load) :
    (b.broker c).Quote (fun r => cadd (b.tag c r) (b.gen d)) (cadd y (b.gen d)) := by
  obtain ⟨_, _, _, _, h⟩ := b.ticket_play c c
  obtain ⟨_, _, _, loc, test, gen⟩ := b.test_gen d
  rw [← (b.broker c).tariff.unique h.quoted q, ← gen]
  refine (h.tensor loc ?_ ?_ test).quoted
  · simp [Finset.disjoint_left]
  · simp [broker, extra]

theorem quote_hit {x y} (q : (b.broker c).Quote x y) (s : Finset ℕ) (i) :
    (b.broker c).Quote (fun r => run (b.hit s i) (x r)) (run (b.hit s i) y) := by
  induction s using Finset.induction_on with
  | empty => simpa only [hit_empty, run_one] using q
  | @insert j s hj ih =>
    rw [b.hit_insert hj]
    simp only [run_mul]
    exact ih.spin (b.loc_pair j) (b.loc_next j i) (b.patch_pad c j)

end OAI.NumberTheory.BSD.RADCOM.C14.Shelf.Board
