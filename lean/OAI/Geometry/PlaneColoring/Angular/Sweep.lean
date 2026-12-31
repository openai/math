module

public import OAI.Geometry.PlaneColoring.Angular.SweepGraph
public import OAI.Geometry.PlaneColoring.Angular.IntervalInterpolation
public import OAI.Geometry.PlaneColoring.Angular.GapCells

/-! The sweep reachability theorem. -/

open OAI.Tactic

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Angular
open Pipes Book SIMD
open Set

variable {H : Cover} {s : Score H}
variable {K A M : Type}

theorem Params.ptones_rot (p : Params K A M) (k : K) (i : EndId) (t : Tune) (side : Bool)
    {j : SlotId} (hj : j.valid) :
    (p.ptones k i t side).rot j = p.ptones k i (t.rot j) side := by
  apply Six.ext
  intro j' hj'
  rw [ptones, ptones, Six.get_rot _ _ hj', Six.get_of _ (SlotId.plus_valid hj hj'),
      Six.get_of _ hj', Six.get_rot _ _ hj']

namespace Setup

variable (w : Setup s K A M)

/-- Shift argument from view to ambient frame. -/
theorem shift_view (c : w.Config) {i : EndId} (hi : w.used (w.key c) i)
    (a : Ang) {j : SlotId} (hj : j.valid) :
    shift (w.view c i).f a (j.reflect (w.rev (w.key c) i)) =
      shift (w.ambient c) a j := by
  rw [w.rev_ok c _ hi, Bool.xor_comm, shift_reflect _ _ _ hj]

theorem rot_tune (c : w.Config) {i : EndId} (hi : w.used (w.key c) i)
    (a : Ang) {j : SlotId} (hj : j.valid) :
    (tune (w.view c i) a).rot (j.reflect (w.rev (w.key c) i)) =
      tune (w.view c i) (shift (w.ambient c) a j) := by
  rw [tune_rot _ _ (SlotId.reflect_valid _ hj), w.shift_view c hi _ hj]

def raw (c : w.Config) (i : EndId) (b : Ang) (side : Bool) : PKey :=
  ⟨w.ptones (w.key c) i (tune (w.view c i) b) side,
   w.cells (w.key c) (w.zone (w.key c) (w.read c b)) side⟩

theorem pkey_right (c : w.Config) (i : EndId) (a b : Ang) :
    w.pkey (w.key c) i (w.parc c i a b) true = w.raw c i b true := by
  simp [Params.pkey, parc, raw]

theorem pkey_one (c : w.Config) (i : EndId) (a b : Ang) (h : diff (w.ambient c) a b = 1)
    (side : Bool) :
    w.pkey (w.key c) i (w.parc c i a b) side = w.raw c i b side := by
  simp [Params.pkey, PArc.seed, parc, h, raw]

theorem pkey_left_seed (c : w.Config) {i : EndId} (hi : w.used (w.key c) i)
    (a : Ang) :
    w.pkey (w.key c) i (w.parc c i a a) false =
      w.raw c i (shift (w.ambient c) a 1) false := by
  have one : (1 : SlotId).valid := rfl
  rw [raw, ← w.rot_tune c hi _ one, w.zone_shift _ _ one,
      ← Params.ptones_rot _ _ _ _ _ (SlotId.reflect_valid _ one)]
  simp [Params.pkey, PArc.seed, parc, diff_self]
  cases w.rev (w.key c) i <;> rfl

variable [SweepHypotheses s]

theorem regular_tone (c : w.Config) {i : EndId} (hi : w.used (w.key c) i) (j : SlotId) :
    RegularKey s (w.ambient c).rev (fun b side =>
      tone ((w.view c i).pipe (shift (w.view c i).f b j)) (side ^^ w.rev (w.key c) i)) := by
  rw [w.rev_ok c _ hi]
  exact (SweepHypotheses.regular (w.ambient c).rev (w.view c i) j).map Signed.tone

theorem regular_stones (c : w.Config) :
    RegularKey s (w.ambient c).rev (fun b side => w.stones (w.key c) (w.read c b) side) := by
  have reg (i : EndId) : RegularKey s (w.ambient c).rev (fun b side =>
      if w.used (w.key c) i
      then tone (w.pipe (w.key c) i (w.read c b)) (side ^^ w.rev (w.key c) i)
      else 0) := by
    by_cases hi : w.used (w.key c) i
    · simp only [hi, ↓reduceIte, w.pipe_ok _ _ _ hi]
      simpa only [shift_zero] using w.regular_tone c hi 0
    · simp only [hi]
      exact .const _
  have : Finite EndId := Finite.of_surjective BitVec.ofFin (fun x => ⟨x.toFin, rfl⟩)
  exact (RegularKey.pi reg).map Four.of

theorem regular_skey (c : w.Config) (a : Ang) :
    RegularKey s (w.ambient c).rev
      (fun b side => w.skey (w.key c) (w.sarc c a b) side) :=
  ((w.regular_stones c).pair
    ((w.regular_cells c).pair (regular_cell s (w.ambient c) a))).map
      (fun x => SKey.mk x.1 x.2.1 x.2.2)

theorem regular_ptones (c : w.Config) {i : EndId} (hi : w.used (w.key c) i) :
    RegularKey s (w.ambient c).rev
      (fun b side => w.ptones (w.key c) i (tune (w.view c i) b) side) := by
  have : Finite SlotId := Finite.of_surjective BitVec.ofFin (fun x => ⟨x.toFin, rfl⟩)
  exact (RegularKey.pi (w.regular_tone c hi)).map Six.of

theorem regular_raw (c : w.Config) {i : EndId} (hi : w.used (w.key c) i) :
    RegularKey s (w.ambient c).rev (w.raw c i) :=
  ((w.regular_ptones c hi).pair (w.regular_cells c)).map (fun x => PKey.mk x.1 x.2)

variable {w} {k : K} {col : Column A} {i : EndId}

theorem Serial.reach {r : SArc A} (hr : w.Serial k col r) (forward side : Bool) :
    w.SReach k col forward (w.skey k r side) := by
  obtain ⟨c, a, b, rfl, ha, rfl⟩ := hr
  obtain ⟨x, hx, rfl⟩ := go_exists (w.ambient c) a b
  refine Reach.of_walk (fun x => w.sarc c a (go (w.ambient c) a x))
    ((w.regular_skey c a).interpolating a) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
    ?_ hx forward side
  · exact fun _ _ => ⟨_, _, _, rfl, ha, rfl⟩
  · simp [go_zero, SArc.seed, sarc, diff_self]
  · rw [go_zero, go_six]

theorem Parallel.reach {r : PArc} (hr : w.Parallel k col i r) (forward side : Bool) :
    w.PReach k col i forward (w.pkey k i r side) := by
  obtain ⟨hi, hd, c, a, b, rfl, ha, rfl⟩ := hr
  obtain ⟨x, hx, rfl⟩ : ∃ x ∈ Ico (0:ℝ) 1, b = go (w.ambient c) a x := by
    rcases hd with h|h
    · exact ⟨0, ⟨le_rfl, zero_lt_one⟩, by rw [go_zero]; exact (diff_zero _ _ _).mp h⟩
    · obtain ⟨x, hx, rfl⟩ := (diff_one (w.ambient c) a b).mp h
      exact ⟨x, ⟨hx.1.le, hx.2⟩, rfl⟩
  refine Reach.of_walk (fun x => w.parc c i a (go (w.ambient c) a x))
    ((w.regular_raw c hi).interpolating a) ?_ ?_ ?_ ?_ ?_ hx forward side
  · intro t ht
    refine ⟨hi, ?_, _, _, _, rfl, ha, rfl⟩
    rcases ht.1.lt_or_eq with h|h
    · exact .inr ((diff_one ..).mpr ⟨_, ⟨h, ht.2⟩, rfl⟩)
    · rw [← h, go_zero]
      exact .inl (diff_self ..)
  · simp [go_zero, PArc.seed, parc, diff_self]
  · exact fun _ ht => w.pkey_one _ _ _ _ ((diff_one ..).mpr ⟨_, ht, rfl⟩) _
  · exact fun _ _ => w.pkey_right ..
  · rw [go_zero, go_one, w.pkey_left_seed _ hi]

end Setup
end OAI.Geometry.PlaneColoring.Angular
