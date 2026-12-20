module

public import OAI.NumberTheory.BSD.RADCOM.C14.Shelf.Hit
public import OAI.NumberTheory.BSD.RADCOM.C14.Shelf.Meld
import OAI.NumberTheory.BSD.RADCOM.C14.Atlas.FlipExist

/-! The board supports the crash game. -/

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


abbrev gen (c : Load) : F M := meld c b.singleGen

def arena : Arena ι M where
  blk := b.blk
  gen := b.gen
  ok := b.OK
  hit := b.hit

theorem single_fresh (j) : b.blk.On (fresh {j}) (b.singleGen j) :=
  ((b.loc_right j).block_on (by simp [rail, fresh]) b.torch.test.host).dil _

theorem gen_local : Local b.blk b.singleGen :=
  fun j => (b.single_fresh j).mono (fresh_sub _)

theorem single_mean (j) : len (b.singleGen j) = 0 := by
  rw [singleGen, len_dil (inv_pos.mpr b.size_pos).le, (b.loc_right j).len_send b.torch.test.host,
    b.torch.mean, mul_zero]

theorem single_size (j) : size (b.singleGen j) = 1 := by
  rw [singleGen, size_dil (inv_pos.mpr b.size_pos).le,
    (b.loc_right j).size_send b.torch.test.host, inv_mul_cancel₀ b.size_pos.ne']

theorem single_cap (j) : Capped (b.singleGen j) :=
  ((b.loc_right j).capped_send b.torch.test.host b.torch.test.simple).dil _

theorem gen_mean (c : Load) : len (b.gen c) = 0 := meld_center b.single_mean _

theorem gen_on (c : Load) : b.blk.On (fresh c.s) (b.gen c) :=
  meld_on (fun j hj => (b.single_fresh j).mono (fresh_mono (Set.singleton_subset_iff.mpr hj)))

section Swap

variable {b} {π : Equiv.Perm ℕ} (F : b.atlas.Flip (reland π))

theorem flip_left (j) : F.next (b.left j) = b.left (π j) := F.port _
theorem flip_right (j) : F.next (b.right j) = b.right (π j) := F.port _

theorem flip_gen (j) : run F.act (b.singleGen j) = b.singleGen (π j) := by
  unfold singleGen
  rw [run_dil, run, F.send (b.loc_right j) b.torch.test.host, flip_right]

theorem flip_ok {j y} (h : b.OK j y) : b.OK (π j) (run F.act y) := by
  obtain ⟨_, _, _, _, h⟩ := h
  refine ⟨_, _, _, _, F.loc h.loc, ?_, h.cheap, ?_⟩
  · have e : pad (π j) = (pad j).image (reland π) := by simp [pad, reland]
    rw [e]
    exact (Finset.disjoint_image F.inv.injective).mpr h.away
  · rw [← run_dil, ← h.image, run, F.send h.stage h.host,
      F.mul h.loc (b.loc_left j) h.away_left, flip_left]

theorem flip_pair (j) : F.next (b.pairChart j) = b.pairChart (π j) := by
  unfold pairChart
  rw [F.mul (b.loc_left j) (b.loc_right j) (sides j), flip_left, flip_right]

theorem flip_single (j i) : F.act * b.singleHit j i = b.singleHit (π j) i * F.act := by
  unfold singleHit
  rw [F.act_spin (b.loc_pair j) (b.loc_next j i), next, F.pre, flip_pair]
  rfl

theorem flip_hit (s i) : F.act * b.hit s i = b.hit (s.map π.toEmbedding) i * F.act := by
  induction s using Finset.induction_on with
  | empty => simp [hit_empty]
  | @insert j s hj ih =>
    have n : π j ∉ s.map π.toEmbedding := by simpa
    rw [Finset.map_insert, show π.toEmbedding j = π j from rfl,
      b.hit_insert hj, b.hit_insert n, ← mul_assoc,
      flip_single, mul_assoc, ih, ← mul_assoc]

omit [BackAPI] in
theorem rail_reland (π : Equiv.Perm ℕ) (a : Addr) :
    rail (reland π a) = relabel π (rail a) := by
  cases a <;> simp [rail, reland, relabel]

theorem flip_switch : b.arena.Switch π F.act where
  inv y := by rw [← run_mul, F.act_act, run_one]
  on h := F.on (fun a ha => ⟨_, ha, (rail_reland π a).symm⟩) h
  gen c := b.gen_local.meld_perm π _ (flip_gen F) c
  ok := flip_ok F
  hit s i y := by
    rw [← run_mul, ← run_mul]
    exact congrArg (fun r => run r y) (flip_hit F s i)

end Swap

theorem sound [W.TensorCompat] [Coh.BackLocal] : b.arena.Sound where
  gen_center := b.gen_mean
  gen_size := b.gen_local.meld_unit b.single_mean b.single_size
  gen_cap := meld_capped b.single_cap
  gen_on := b.gen_on
  gen_scale := meld_scale b.singleGen
  gen_add := b.gen_local.meld_add
  hit_on := b.hit_on
  hit_fix := b.hit_fix
  hit_comm := b.hit_comm
  hit_union := b.hit_union
  ok_chord := OK.mix
  ok_hit := b.hit_ok
  switch := by
    intro π hp
    have inv : Function.Involutive (reland π) := by
      intro a
      cases a <;> simp [reland, hp.invol]
    obtain ⟨F⟩ := b.atlas.flip_exists (reland π) inv (by intro a; cases a <;> rfl)
    exact ⟨_, flip_switch F⟩

end OAI.NumberTheory.BSD.RADCOM.C14.Shelf.Board
