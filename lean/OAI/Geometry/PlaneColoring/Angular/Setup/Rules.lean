module

public import OAI.Geometry.PlaneColoring.Angular.ParallelArcNotes

/-! Rules for the angular sweeps

These statements also specify claim layouts. Rule keys first, then play
arguments (unconstrained; in particular when the play includes a demand
it need not be enabled). At top level we require just the semantic
predicate on the key. After any existential witnesses, we state the
resulting facts (possibly guarded). All fact guards, fact data, and
non-predicate facts are finite data/assertions, scalar in key, play, and
witness once the setup is instantiated.
 -/

open OAI.Tactic

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Angular
open Pipes Book SIMD

variable {H : Cover} {s : Score H}
variable {K A M : Type}

namespace Setup

variable (w : Setup s K A M)

/-! ### Symbols and pairs -/

theorem has_demand [SweepHypotheses s] (k : K) (r : Demand M) :
    w.Has k →
    ∃ x, w.Sym k x ∧ (w.req k r → w.wants k r x) := by
  rintro ⟨c,rfl⟩
  by_cases hr : w.req (w.key c) r
  · obtain ⟨b,h,_⟩ := w.demand c r hr 0
    exact ⟨_, ⟨c,b,rfl,rfl⟩, fun _ => h⟩
  · exact ⟨_, ⟨c,0,rfl,rfl⟩, fun h => (hr h).elim⟩

theorem sym_facts (k : K) (x : A) :
    w.Sym k x →
    w.Has k ∧ w.validZone k (w.zone k x) := by
  rintro ⟨c,a,rfl,rfl⟩
  exact ⟨⟨_,rfl⟩, w.validZone_read ..⟩

theorem sym_diag (k : K) (x : A) :
    w.Sym k x →
    w.Pair k x 0 x := by
  rintro ⟨c,a,rfl,rfl⟩
  exact ⟨_, _, _, rfl, rfl, diff_self .., rfl⟩

theorem sym_demand [SweepHypotheses s] (k : K) (x : A) (r : Demand M) :
    w.Sym k x →
    ∃ y d,
      w.Pair k x d y ∧
      (w.req k r → w.wants k r y ∧ w.wantsGap k r d) := by
  rintro ⟨c,a,rfl,rfl⟩
  by_cases hr : w.req (w.key c) r
  · obtain ⟨b,h⟩ := w.demand c r hr a
    exact ⟨_, _, ⟨_, _, _, rfl, rfl, rfl, rfl⟩, fun _ => h⟩
  · exact ⟨_, _, ⟨_, _, a, rfl, rfl, rfl, rfl⟩, fun h => (hr h).elim⟩

theorem pair_facts (k : K) (x : A) (d : GapI) (y : A) :
    w.Pair k x d y →
    w.Sym k x ∧ w.Sym k y ∧
    d.valid ∧ (d = 0 → y = x) ∧
    w.compat k (w.zone k x) d (w.zone k y) := by
  rintro ⟨c,a,b,rfl,rfl,rfl,rfl⟩
  exact ⟨⟨_,_,rfl,rfl⟩, ⟨_,_,rfl,rfl⟩, diff_valid ..,
    fun h => congrArg _ ((diff_zero ..).mp h), w.compat_read ..⟩

theorem pair_swap (k : K) (x : A) (d : GapI) (y : A) :
    w.Pair k x d y →
    w.Pair k y d.flip x := by
  rintro ⟨c,a,b,rfl,rfl,rfl,rfl⟩
  exact ⟨_, _, _, rfl, rfl, diff_swap .., rfl⟩

/-! ### Columns, serial arcs -/

private theorem gap_A (c : w.Config) (b : Ang) (hA : w.useA (w.key c)) :
    (w.zone (w.key c) (w.read c b)).da = diff (w.ambient c) (w.pinA c) b := by
  simp only [w.zone_ok, ite_eq_left hA]

theorem sym_serial (k : K) (x : A) (dummy : A) :
    w.Sym k x →
    (w.useA k → w.Serial k ⟨false, dummy⟩ ⟨x, (w.zone k x).da⟩) := by
  rintro ⟨c,b,rfl,rfl⟩ hA
  rw [gap_A w c b hA]
  exact ⟨_, w.pinA c, _, rfl, rfl, rfl⟩

theorem pair_serial (k : K) (x : A) (d : GapI) (y : A) :
    w.Pair k x d y →
    w.Serial k ⟨true, x⟩ ⟨y, d⟩ := by
  rintro ⟨c,a,b,rfl,rfl,rfl,rfl⟩
  exact ⟨_, a, b, rfl, rfl, rfl⟩

theorem serial_facts (k : K) (col : Column A) (r : SArc A) :
    w.Serial k col r →
    w.Sym k r.x ∧
    (col.has → w.Pair k col.val r.d r.x) ∧
    r.d.valid ∧
    (col.has = false ∧ w.useA k → r.d = (w.zone k r.x).da) := by
  rintro ⟨c,a,b,rfl,ha,rfl⟩
  refine ⟨⟨c,b,rfl,rfl⟩, fun h => ⟨c,a,b,rfl,?_,rfl,rfl⟩, diff_valid .., ?_⟩
  · simpa only [Anchor, ite_eq_left h] using ha
  · rintro ⟨h,hA⟩
    obtain rfl : a = w.pinA c := by simpa [Anchor, h] using ha
    exact (gap_A w c b hA).symm

/-! ### Notes -/

theorem serial_note (k : K) (col : Column A) (r : SArc A) (i : EndId) :
    w.Serial k col r →
    (w.used k i → w.Note k col i (w.pipe k i r.x) (w.zone k r.x) r.d) := by
  rintro ⟨c,a,b,rfl,ha,rfl⟩ hi
  exact ⟨hi, c, a, b, rfl, ha, rfl, rfl, rfl⟩

theorem parallel_note (k : K) (col : Column A) (i : EndId) (r : PArc) (j : SlotId) :
    w.Parallel k col i r →
    (j.valid → w.Note k col i (w.slot k i r.t j) (w.shiftZone k r.z j) (shiftGap r.d j)) := by
  rintro ⟨hi,_,c,a,b,rfl,ha,rfl⟩ hj
  exact ⟨hi, c, a, _, rfl, ha, (w.slot_tune c hi b hj).symm,
    w.zone_shift c b hj, diff_shift _ _ _ hj⟩

theorem note_serial [Sound] [Census s] [SweepHypotheses s] (k : K) (col : Column A)
    (i : EndId) (q : Q) (z : Zone) (d : GapI) :
    w.Note k col i q z d →
    ∃ x,
      w.Serial k col ⟨x, d⟩ ∧
      w.used k i ∧ w.pipe k i x = q ∧ w.zone k x = z ∧
      (w.softNote k q z d → w.soft k x) := by
  intro h
  obtain ⟨c,a,b,rfl,ha,rfl,rfl,rfl,hs⟩ := h.smooth
  exact ⟨w.read c b, ⟨_,_,_,rfl,ha,rfl⟩, h.1, rfl, rfl, fun h' => (hs h').1⟩

theorem note_parallel [Sound] [Census s] [SweepHypotheses s] (k : K) (col : Column A)
    (i : EndId) (q : Q) (z : Zone) (d : GapI) :
    w.Note k col i q z d →
    ∃ t,
      w.Parallel k col i ⟨t, w.normZone k z d, normGap d⟩ ∧
      w.slot k i t (sextant d) = q ∧
      (w.softNote k q z d → quietTune t) := by
  intro h
  obtain ⟨c,a,b,rfl,ha,rfl,rfl,rfl,hs⟩ := h.smooth
  have hj := sextant_valid (diff_valid (w.ambient c) a b)
  refine ⟨w.shiftTune _ i (tune (w.view c i) b) _, w.normalize c h.1 a b ha, ?_, ?_⟩
  · rw [back, w.slot_shift_flip _ _ _ hj, tune_get_zero, w.pipe_ok c i b h.1]
  · intro h'
    apply quietTune_of
    intro j hj'
    rw [Params.shiftTune, Six.get_rot _ _ hj']
    exact (hs h').2 _ (SlotId.plus_valid (SlotId.reflect_valid _ (SlotId.flip_valid hj)) hj')

theorem note_pin (k : K) (col : Column A) (i : EndId) (q : Q) (z : Zone) (d : GapI)
    (dummy : A) :
    w.Note k col i q z d →
    (w.useA k → w.Note k ⟨false, dummy⟩ i q z z.da) := by
  rintro ⟨hi,c,a,b,rfl,_,rfl,rfl,rfl⟩ hA
  exact ⟨hi, c, w.pinA c, b, rfl, rfl, rfl, rfl, (gap_A w c b hA).symm⟩

/-! ### Beats -/

theorem parallel_facts (k : K) (col : Column A) (i : EndId) (r : PArc) :
    w.Parallel k col i r →
    w.Beat k i r.t r.z ∧ (r.d = 0 ∨ r.d = 1) := by
  rintro ⟨hi,hd,c,a,b,rfl,_,rfl⟩
  exact ⟨⟨hi, c, b, rfl, rfl, rfl⟩, hd⟩

theorem beat_facts (k : K) (i : EndId) (t : Tune) (z : Zone) :
    w.Beat k i t z →
    w.validZone k z ∧ w.used k i := by
  rintro ⟨hi,c,b,rfl,rfl,rfl⟩
  exact ⟨w.validZone_read .., hi⟩

theorem beat_shift (k : K) (i : EndId) (t : Tune) (z : Zone) (j : SlotId) :
    w.Beat k i t z →
    (j.valid → w.Beat k i (w.shiftTune k i t j) (w.shiftZone k z j)) := by
  rintro ⟨hi,c,b,rfl,rfl,rfl⟩ hj
  exact ⟨hi, c, _, rfl, (w.rot_tune c hi b hj).symm, w.zone_shift c b hj⟩

theorem beat_pin (k : K) (i : EndId) (t : Tune) (z : Zone) (dummy : A) :
    w.Beat k i t z →
    (w.useA k → w.Parallel k ⟨false, dummy⟩ i (w.normArc k i t z z.da)) := by
  rintro ⟨hi,c,b,rfl,rfl,rfl⟩ hA
  rw [gap_A w c b hA]
  exact w.normalize c hi _ _ rfl

theorem beat_seed (k : K) (i : EndId) (t : Tune) (z : Zone) :
    w.Beat k i t z →
    ∃ x,
      w.Sym k x ∧
      w.Parallel k ⟨true, x⟩ i ⟨t,z,0⟩ ∧
      w.pipe k i x = t.a0 ∧ w.zone k x = z := by
  rintro ⟨hi,c,b,rfl,rfl,rfl⟩
  refine ⟨w.read c b, ⟨_,_,rfl,rfl⟩, ⟨hi, .inl rfl, c, b, b, rfl, rfl, ?_⟩, ?_, rfl⟩
  · rw [parc, diff_self]
  · rw [w.pipe_ok c i _ hi]
    exact (tune_get_zero _ _).symm

theorem beat_demand [SweepHypotheses s] (k : K) (i : EndId) (t : Tune) (z : Zone) (r : Demand M) :
    w.Beat k i t z →
    ∃ x d,
      w.Sym k x ∧
      w.Parallel k ⟨true, x⟩ i (w.normArc k i t z d) ∧
      d.valid ∧
      w.compat k (w.zone k x) d z ∧
      (w.req k r → w.wants k r x ∧ w.wantsGap k r d) := by
  rintro ⟨hi,c,b,rfl,rfl,rfl⟩
  obtain ⟨a,ha⟩ : ∃ a, w.req (w.key c) r → w.wants (w.key c) r (w.read c a) ∧
      w.wantsGap (w.key c) r (diff (w.ambient c) b a) := by
    by_cases hr : w.req (w.key c) r
    · obtain ⟨a,h⟩ := w.demand c r hr b
      exact ⟨a, fun _ => h⟩
    · exact ⟨b, fun h => (hr h).elim⟩
  refine ⟨w.read c a, _, ⟨_,_,rfl,rfl⟩, w.normalize c hi a b rfl,
    diff_valid .., w.compat_read .., fun hr => ⟨(ha hr).1, ?_⟩⟩
  rw [Params.wantsGap, diff_swap _ b a, goodGap_flip _ (diff_valid ..)]
  exact (ha hr).2

theorem beat_has (k : K) (i : EndId) (t : Tune) (z : Zone) :
    w.Beat k i t z →
    w.Has k := by
  rintro ⟨_,c,a,h,_⟩
  exact ⟨_,h⟩

theorem parallel_static (k : K) (col : Column A) (i : EndId) (r : PArc) :
    w.Parallel k col i r →
    w.validZone k r.z ∧
    (col.has →
      w.compat k (w.zone k col.val) r.d r.z ∧
      (r.d = 0 → r.t.a0 = w.pipe k i col.val ∧ r.z = w.zone k col.val)) ∧
    (col.has = false ∧ w.useA k → r.d = r.z.da) := by
  rintro ⟨hi,_,c,a,b,rfl,ha,rfl⟩
  refine ⟨w.validZone_read .., ?_, ?_⟩
  · intro h
    rw [Anchor, ite_eq_left h] at ha
    rw [← ha]
    refine ⟨w.compat_read .., fun hd => ?_⟩
    obtain rfl : b = a := (diff_zero ..).mp hd
    rw [w.pipe_ok c i _ hi]
    exact ⟨tune_get_zero .., rfl⟩
  · rintro ⟨h,hA⟩
    obtain rfl : a = w.pinA c := by simpa [Anchor, h] using ha
    exact (gap_A w c b hA).symm

/-! ### Reachability -/

theorem serial_reach [SweepHypotheses s] (k : K) (col : Column A) (r : SArc A) (fwd : Bool) :
    w.Serial k col r →
    w.SReach k col fwd (w.skey k r (!fwd)) :=
  fun h => h.reach fwd _

theorem parallel_reach [SweepHypotheses s] (k : K) (col : Column A) (i : EndId) (r : PArc)
    (fwd : Bool) :
    w.Parallel k col i r →
    w.PReach k col i fwd (w.pkey k i r (!fwd)) :=
  fun h => h.reach fwd _

private theorem step {R Y : Type} {ok : R → Prop} {seed : R → Bool}
    {key : R → Bool → Y} {fwd : Bool} {y : Y} (h : Reach ok seed key fwd y) :
    ∃ r,
      ok r ∧
      key r fwd = y ∧
      (¬ seed r →
        key r (!fwd) ≠ y ∧
        μ ok seed key fwd (key r (!fwd)) < μ ok seed key fwd y ∧
        Reach ok seed key fwd (key r (!fwd))) := by
  obtain ⟨r,hr,hy,h⟩ := h.descend
  refine ⟨r, hr, hy, fun hs => ?_⟩
  obtain ⟨hnext, lt⟩ := h.resolve_left hs
  exact ⟨fun he => (ne_of_lt lt) (congrArg _ he), lt, hnext⟩

theorem sreach_step (k : K) (col : Column A) (fwd : Bool) (y : SKey) :
    w.SReach k col fwd y →
    ∃ r,
      w.Serial k col r ∧
      w.skey k r fwd = y ∧
      (¬ r.seed →
        w.skey k r (!fwd) ≠ y ∧
        w.sμ k col fwd (w.skey k r (!fwd)) < w.sμ k col fwd y ∧
        w.SReach k col fwd (w.skey k r (!fwd))) :=
  step

theorem preach_step (k : K) (col : Column A) (i : EndId) (fwd : Bool) (y : PKey) :
    w.PReach k col i fwd y →
    ∃ r,
      w.Parallel k col i r ∧
      w.pkey k i r fwd = y ∧
      (¬ r.seed →
        w.pkey k i r (!fwd) ≠ y ∧
        w.pμ k col i fwd (w.pkey k i r (!fwd)) < w.pμ k col i fwd y ∧
        w.PReach k col i fwd (w.pkey k i r (!fwd))) :=
  step

/-! ### Special case

If symbols are themselves pipes, parallel data determine the symbol.
-/

variable (u : Setup s K Q M)

theorem note_pair (hid : ∀ k i x, u.pipe k i x = x)
    (k : K) (col : Column Q) (i : EndId) (q : Q) (z : Zone) (d : GapI) :
    u.Note k col i q z d →
    (col.has → u.Pair k col.val d q) := by
  rintro ⟨_,c,a,b,rfl,ha,rfl,rfl,rfl⟩ h
  rw [Anchor, ite_eq_left h] at ha
  rw [hid]
  exact ⟨_, _, _, rfl, ha, rfl, rfl⟩

theorem beat_pair (hid : ∀ k i x, u.pipe k i x = x)
    (k : K) (i : EndId) (t : Tune) (z : Zone) (j : SlotId) :
    u.Beat k i t z →
    (j.valid → u.Pair k t.a0 (exactGap j) (u.slot k i t j)) := by
  rintro ⟨hi,c,a,rfl,rfl,rfl⟩ hj
  rw [u.slot_tune c hi a hj, hid]
  refine ⟨c, a, _, rfl, ?_, (diff_exact _ _ _ hj).mpr rfl, rfl⟩
  change _ = Six.get _ 0
  rw [tune_get_zero, ← u.pipe_ok c i _ hi, hid]

theorem beat_self (hid : ∀ k i x, u.pipe k i x = x)
    (k : K) (i : EndId) (t : Tune) (z : Zone) :
    u.Beat k i t z →
    u.Parallel k ⟨true, t.a0⟩ i ⟨t,z,0⟩ := by
  intro h
  obtain ⟨x,_,hr,hx,_⟩ := u.beat_seed _ _ _ _ h
  rw [hid] at hx
  subst x
  exact hr

end Setup
end OAI.Geometry.PlaneColoring.Angular
