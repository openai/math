module

public import OAI.Geometry.PlaneColoring.Angular.ZoneAndGapTargets

/-! Escaping the adjacent cell

Start at an occurrence of symbol x, head to one side. The open cells
immediately on that side (for the pins and for the gap to x) and the
signature (a customizable piece of reading data) form a serial key. Follow a path toward the seed; it can't stay
in those cells the whole way. Until we reach a boundary, every step
must change signature if we take a shortest path.
 -/

open OAI.Tactic

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Angular
open Pipes Book SIMD

variable {H : Cover} {s : Score H}
variable {K A M : Type}

def shortGap (d : GapI) (side : Bool) : Bool :=
  d == (if side then 1 else 11) || d == (if side then 2 else 10)

private theorem short_of_cell (d : GapI) (hd : d.valid) (side : Bool)
    (h : cell d (!side) = cell 0 side) :
    shortGap d side ∧ d ≠ 0 := by
  revert d side; decide

def exactZone (z : Zone) : Bool :=
  !isOpenGap z.da && !isOpenGap z.db

private theorem aligned (g : GI) (side : Bool) (p a b : Ang)
    (hs : shortGap (diff g a b) side) (he : ¬ isOpenGap (diff g a b))
    (hc : cell (diff g p b) (!side) = cell (diff g p a) side) :
    isOpenGap (diff g p a) = false ∧ isOpenGap (diff g p b) = false := by
  let j : SlotId := if side then 1 else 5
  have hj : j.valid := by unfold j; cases side <;> rfl
  have hd : diff g a b = exactGap j := by
    clear hc hj
    unfold j; clear j
    generalize diff g a b = d at *
    revert d side; decide
  obtain rfl := (diff_exact _ _ _ hj).mp hd
  rw [diff_shift _ _ _ hj] at hc ⊢
  clear hs he hj hd
  have hv := diff_valid g p a
  unfold j at hc ⊢; clear j
  generalize diff g p a = d at *
  revert d side; decide

/-- Signature ingredient: readings in a view with same orientation. -/
theorem regular_single [SweepHypotheses s] (v : View s) {rev : Bool} (h : v.f.rev = rev) :
    RegularKey s rev (fun a side => signed (v.pipe a) side) := by
  simpa only [h, Bool.xor_self, Bool.xor_false, shift_zero] using
    (SweepHypotheses.regular rev v 0)

namespace Setup
variable (w : Setup s K A M)

private theorem exact_zones {k : K} {x y : A} {d : GapI} {side : Bool}
    (h : w.Pair k x d y)
    (hs : shortGap d side)
    (hc : w.cells k (w.zone k y) (!side) = w.cells k (w.zone k x) side)
    (he : ¬ isOpenGap d) :
    exactZone (w.zone k x) ∧ exactZone (w.zone k y) := by
  obtain ⟨c,a,b,rfl,rfl,rfl,rfl⟩ := h
  rw [w.zone_ok, w.zone_ok] at hc ⊢
  simp only [exactZone, Bool.and_eq_true, Bool.not_eq_true']
  rw [and_and_and_comm]
  simp only [Params.cells, Cells.mk.injEq] at hc
  constructor
  · cases ha : w.useA (w.key c)
    · simp [isOpenGap]
    · exact aligned _ side (w.pinA c) _ _ hs he (by simpa [ha] using hc.1)
  · cases hb : w.useB (w.key c)
    · simp [isOpenGap]
    · exact aligned _ side (w.pinB c) _ _ hs he (by simpa [hb] using hc.2)

private theorem cell_same (d : GapI) (h : isOpenGap d) (side : Bool) :
    cell d side = cell d (!side) := by
  simp [cell, h]

private theorem cells_same (k : K) (z : Zone) (h : w.isOpenZone k z) (side : Bool) :
    w.cells k z side = w.cells k z (!side) := by
  unfold Params.cells
  rw [Cells.mk.injEq]
  rw [Params.isOpenZone, Bool.and_eq_true] at h
  constructor
  · cases ha : w.useA k
    · rfl
    · exact cell_same z.da (by simpa [ha] using h.1) side
  · cases hb : w.useB k
    · rfl
    · exact cell_same z.db (by simpa [hb] using h.2) side

variable {T : Type} (sig : K → A → Bool → T)

/-- Regularity criterion for the chosen signature. -/
def SigRegular : Prop :=
  ∀ c, RegularKey s (w.ambient c).rev (fun a => sig (w.key c) (w.read c a))

def trailKey (k : K) (r : SArc A) (side : Bool) : T × Cells × SlotId :=
  ⟨sig k r.x side, w.cells k (w.zone k r.x) side, cell r.d side⟩

def ekey (k : K) (x : A) (side : Bool) (t : T) : T × Cells × SlotId :=
  ⟨t, w.cells k (w.zone k x) side, cell 0 side⟩

def Escape (k : K) (x : A) (side : Bool) (t : T) : Prop :=
  Reach (w.Serial k ⟨true,x⟩) SArc.seed (w.trailKey sig k) (!side) (w.ekey k x side t)

def escapeμ (k : K) (x : A) (side : Bool) (t : T) : Nat :=
  μ (w.Serial k ⟨true,x⟩) SArc.seed (w.trailKey sig k) (!side) (w.ekey k x side t)

theorem sym_escape (hsig : w.SigRegular sig) (k : K) (x : A) (side : Bool) :
    w.Sym k x →
    w.Escape sig k x side (sig k x side) := by
  rintro ⟨c,a,rfl,rfl⟩
  have reg : RegularKey s (w.ambient c).rev
      (fun b => w.trailKey sig (w.key c) (w.sarc c a b)) :=
    (hsig c).pair ((w.regular_cells c).pair (regular_cell s (w.ambient c) a))
  have zero : w.trailKey sig (w.key c) (w.sarc c a (go (w.ambient c) a 0)) side =
      w.ekey (w.key c) (w.read c a) side (sig (w.key c) (w.read c a) side) := by
    rw [go_zero, sarc, diff_self]
    rfl
  rw [Escape, ← zero]
  refine Reach.of_walk (fun x => w.sarc c a (go (w.ambient c) a x))
    (reg.interpolating a) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
    ?_ (show (0:ℝ) ∈ Set.Ico 0 6 from ⟨le_rfl, by norm_num⟩) _ _
  · exact fun _ _ => ⟨c, a, _, rfl, rfl, rfl⟩
  · simp [go_zero, SArc.seed, sarc, diff_self]
  · rw [go_zero, go_six]

theorem escape_step (k : K) (x : A) (side : Bool) (t : T) :
    w.Escape sig k x side t →
    ∃ y d,
      w.Pair k x d y ∧
      sig k y (!side) = t ∧
      shortGap d side ∧
      w.cells k (w.zone k y) (!side) = w.cells k (w.zone k x) side ∧
      (¬ isOpenGap d → exactZone (w.zone k x) ∧ exactZone (w.zone k y)) ∧
      (isOpenGap d ∧ w.isOpenZone k (w.zone k y) →
        sig k y side ≠ t ∧
        w.escapeμ sig k x side (sig k y side) < w.escapeμ sig k x side t ∧
        w.Escape sig k x side (sig k y side)) := by
  intro h
  obtain ⟨⟨y,d⟩,hr,hk,hs⟩ := Reach.descend h
  simp only [trailKey, ekey, Prod.mk.injEq] at hk
  obtain ⟨ht,hc,hg⟩ := hk
  have hp : w.Pair k x d y := (w.serial_facts _ _ _ hr).2.1 rfl
  obtain ⟨short,ne⟩ := short_of_cell _ (w.pair_facts _ _ _ _ hp).2.2.1 _ hg
  refine ⟨y, d, hp, ht, short, hc, w.exact_zones hp short hc, ?_⟩
  rintro ⟨hd,hz⟩
  have eq : w.trailKey sig k ⟨y,d⟩ side = w.ekey k x side (sig k y side) := by
    simp only [trailKey, ekey, Prod.mk.injEq]
    exact ⟨trivial, (w.cells_same k _ hz side).trans hc, (cell_same _ hd _).trans hg⟩
  rw [Bool.not_not, eq] at hs
  obtain ⟨hnext,lt⟩ := hs.resolve_left (by simpa [SArc.seed] using ne)
  exact ⟨fun h => (ne_of_lt lt) (congrArg _ (congrArg _ h)), lt, hnext⟩

/-- Escape from one key (direct rule not requiring recursion). -/
theorem sym_exit (hsig : w.SigRegular sig) (k : K) (x : A) (side : Bool) :
    w.Sym k x →
    ∃ y d,
      w.Pair k x d y ∧
      sig k y (!side) = sig k x side ∧
      shortGap d side ∧
      w.cells k (w.zone k y) (!side) = w.cells k (w.zone k x) side ∧
      (¬ isOpenGap d → exactZone (w.zone k x) ∧ exactZone (w.zone k y)) ∧
      (isOpenGap d ∧ w.isOpenZone k (w.zone k y) →
        sig k y side ≠ sig k x side) := by
  intro h
  obtain ⟨y,d,hp,ht,hs,hc,hz,hn⟩ := w.escape_step sig _ _ _ _ (w.sym_escape sig hsig k x side h)
  exact ⟨y, d, hp, ht, hs, hc, hz, fun h => (hn h).1⟩

end Setup
end OAI.Geometry.PlaneColoring.Angular
