module

public import OAI.Geometry.PlaneColoring.Angular.Sweep

/-!
# Quiet padding for angular sweeps

Given a reading and a choice of side, we have nearby readings in adjacent
open cells with quiet pipes realizing all tones on that side. Thus each
reachable key of either sweep graph has a quiet loop at that key. Quiet
loops come with (partial or complete) reconstruction of the arc from the
key alone.
-/

open OAI.Tactic

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Angular
open Pipes Book SIMD
open Filter _root_.Topology

def quiet (q : Q) : Bool := !q.on && q.l == q.r

theorem pad_iff (q : Q) (t : Tone) :
    pad q t ↔ quiet q ∧ (∀ side, tone q side = t) ∧ q = hush q.ty t := by
  simp [pad, quiet, and_assoc]

def allEnds (f : EndId → Bool) : Bool := f 0 && f 1 && f 2 && f 3

theorem allEnds_iff (f : EndId → Bool) : allEnds f ↔ ∀ i, f i := by
  simp only [allEnds, Bool.and_eq_true]
  refine ⟨?_, fun h => ⟨⟨⟨h _, h _⟩, h _⟩, h _⟩⟩
  rintro ⟨⟨⟨_, _⟩, _⟩, _⟩ i
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
  rcases this with rfl|rfl|rfl|rfl <;> assumption

variable {H : Cover} {s : Score H}
variable {K A M : Type}

def Params.soft (p : Params K A M) (k : K) (x : A) : Bool :=
  p.isOpenZone k (p.zone k x) && allEnds fun i => !p.used k i || quiet (p.pipe k i x)

namespace Setup
variable (w : Setup s K A M)

structure SoftStep (c : w.Config) (a b : Ang) (side : Bool) (y : Ang) : Prop where
  gap : diff (w.ambient c) a y = openGap (cell (diff (w.ambient c) a b) side)
  zone : w.zone (w.key c) (w.read c y) =
    w.openZone (w.key c) (w.cells (w.key c) (w.zone (w.key c) (w.read c b)) side)
  slot (i) (hi : w.used (w.key c) i) (j) (hj : SlotId.valid j) :
    pad ((tune (w.view c i) y).get j) ((w.raw c i b side).tones.get j)

theorem soften [SweepHypotheses s] (c : w.Config) (a b : Ang) (side : Bool) :
    ∃ᶠ e in 𝓝[>] (0:ℝ), w.SoftStep c a b side (nudge b (side ^^ (w.ambient c).rev) e) := by
  have : Finite EndId := Finite.of_surjective BitVec.ofFin (fun x => ⟨x.toFin, rfl⟩)
  have hf := SweepHypotheses.padding (w.view c) b (side ^^ (w.ambient c).rev)
  refine (hf.and_eventually ((nudge_diff (w.ambient c) a b side).and
      (w.nudge_zone c b side))).mono ?_
  rintro e ⟨hp, hg, hz⟩
  refine ⟨hg, hz, ?_⟩
  intro i hi j hj
  have hr : (side ^^ w.rev (w.key c) i) =
      ((side ^^ (w.ambient c).rev) ^^ (w.view c i).f.rev) := by
    rw [w.rev_ok c i hi, Bool.xor_comm (w.view c i).f.rev, Bool.xor_assoc]
  simp only [raw, Params.ptones, Six.get_of _ hj, tune_get _ _ hj, hr]
  exact hp i j

variable {w} {c : w.Config} {a b y : Ang} {side : Bool}

namespace SoftStep
variable (h : w.SoftStep c a b side y)
include h

theorem odd : isOpenGap (diff (w.ambient c) a y) := by
  rw [h.gap]
  exact isOpen_open _

theorem pipe (i) (hi : w.used (w.key c) i) :
    pad (w.pipe (w.key c) i (w.read c y))
      ((w.stones (w.key c) (w.read c b) side).get i) := by
  have z : (0 : SlotId).valid := rfl
  simpa only [Params.stones, Four.get_of, hi, ↓reduceIte, w.pipe_ok c i _ hi, raw,
              Params.ptones, Six.get_of _ z, tune_get_zero] using h.slot i hi 0 z

theorem soft : w.soft (w.key c) (w.read c y) := by
  rw [Params.soft, h.zone, Bool.and_eq_true, allEnds_iff]
  refine ⟨w.isOpen_openZone _ _, fun i => ?_⟩
  by_cases hi : w.used (w.key c) i
  · exact Bool.or_eq_true _ _ |>.mpr (.inr ((pad_iff ..).mp (h.pipe i hi)).1)
  · simp [hi]

theorem skey (u : Bool) :
    w.skey (w.key c) (w.sarc c a y) u = w.skey (w.key c) (w.sarc c a b) side := by
  simp only [Params.skey, sarc, h.zone, Params.cells_open_cells, h.gap, cell_open]
  congr 1
  apply Four.ext
  intro i
  by_cases hi : w.used (w.key c) i
  · rw [Params.stones, Four.get_of, ite_eq_left hi]
    exact ((pad_iff ..).mp (h.pipe i hi)).2.1 _
  · simp [Params.stones, Four.get_of, hi]

theorem raw_eq (i) (hi : w.used (w.key c) i) (u : Bool) :
    w.raw c i y u = w.raw c i b side := by
  rw [raw, raw, h.zone, Params.cells_open_cells]
  congr 1
  apply Six.ext
  intro j hj
  rw [Params.ptones, Six.get_of _ hj]
  exact ((pad_iff ..).mp (h.slot i hi j hj)).2.1 _

variable [Sound] [Census s]

theorem hush_pipe (i) (hi : w.used (w.key c) i) :
    w.pipe (w.key c) i (w.read c y) =
    hush (w.ty (w.key c) i) ((w.skey (w.key c) (w.sarc c a b) side).tones.get i) := by
  have ht : (w.pipe (w.key c) i (w.read c y)).ty = w.ty (w.key c) i := by
    rw [w.pipe_ok c i y hi, View.pipe_ty, w.ty_ok c i hi]
  rw [← ht]
  exact ((pad_iff ..).mp (h.pipe i hi)).2.2

theorem phush (i) (hi : w.used (w.key c) i) (hone : diff (w.ambient c) a y = 1) :
    w.phush (w.key c) i (w.raw c i b side) = w.parc c i a y := by
  rw [Params.phush, parc, PArc.mk.injEq]
  refine ⟨?_, h.zone.symm, hone.symm⟩
  apply Six.ext
  intro j hj
  have ht : ((tune (w.view c i) y).get j).ty = w.ty (w.key c) i := by
    rw [tune_get _ _ hj, View.pipe_ty, w.ty_ok c i hi]
  rw [Six.get_of _ hj, ← ht]
  exact ((pad_iff ..).mp (h.slot i hi j hj)).2.2.symm

end SoftStep

variable [SweepHypotheses s] [Sound] [Census s]
variable {k : K} {col : Column A} {i : EndId} {forward : Bool}

theorem SReach.loop {key : SKey} (r : w.SReach k col forward key) :
    ∃ x, w.Serial k col ⟨x, openGap key.d⟩ ∧
         w.soft k x ∧ w.zone k x = w.openZone k key.cells ∧
         (∀ i, w.used k i → w.pipe k i x = hush (w.ty k i) (key.tones.get i)) ∧
         ∀ u, w.skey k ⟨x, openGap key.d⟩ u = key := by
  obtain ⟨_, ⟨c, a, b, rfl, ha, rfl⟩, rfl, _⟩ := Reach.descend r
  obtain ⟨y, h⟩ : ∃ y, w.SoftStep c a b forward y := by
    obtain ⟨_, h⟩ := (w.soften c a b forward).exists
    exact ⟨_, h⟩
  have gap : openGap (w.skey (w.key c) (w.sarc c a b) forward).d =
      diff (w.ambient c) a y := h.gap.symm
  rw [gap]
  exact ⟨w.read c y, ⟨_, _, _, rfl, ha, rfl⟩, h.soft, h.zone, h.hush_pipe, h.skey⟩

theorem PReach.loop {key : PKey} (r : w.PReach k col i forward key) :
    w.Parallel k col i (w.phush k i key) ∧
    (∀ u, w.pkey k i (w.phush k i key) u = key) ∧
    ∀ j : SlotId, j.valid → quiet ((w.phush k i key).t.get j) := by
  obtain ⟨_, ⟨hi, hd, c, a, b, rfl, ha, rfl⟩, hk, _⟩ := Reach.descend r
  obtain ⟨b', hb', rfl⟩ : ∃ b', cell (diff (w.ambient c) a b') forward = 0 ∧
      w.raw c i b' forward = key := by
    rw [← hk]
    rcases hd with h | h
    · obtain rfl := (diff_zero (w.ambient c) a b).mp h
      cases forward
      · rw [w.pkey_left_seed _ hi]
        refine ⟨_, ?_, rfl⟩
        rw [(diff_exact _ _ _ (show (1 : SlotId).valid from rfl)).mpr rfl]
        rfl
      · rw [w.pkey_right]
        refine ⟨_, ?_, rfl⟩
        rw [diff_self]; rfl
    · change diff (w.ambient c) a b = 1 at h
      rw [w.pkey_one _ _ _ _ h]
      exact ⟨_, by rw [h]; cases forward <;> rfl, rfl⟩
  obtain ⟨y, h⟩ : ∃ y, w.SoftStep c a b' forward y := by
    obtain ⟨_, h⟩ := (w.soften c a b' forward).exists
    exact ⟨_, h⟩
  have hone : diff (w.ambient c) a y = 1 := by
    rw [h.gap, hb']; rfl
  rw [h.phush i hi hone]
  exact ⟨⟨hi, .inr hone, _, _, _, rfl, ha, rfl⟩,
    fun u => (w.pkey_one _ _ _ _ hone u).trans (h.raw_eq _ hi u),
    fun j hj => ((pad_iff ..).mp (h.slot i hi j hj)).1⟩

end Setup
end OAI.Geometry.PlaneColoring.Angular
