module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthBeamCellAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamGraph
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthBeamTraceAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamSafeOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBeamReach
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClockAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra

/-!
# Operating one circuit step on the cut graph

Raw, i.e. no socket price yet. See `Beam.Core` for the solver; we are
processing at one cell (interaction or a leg from it). Abstract the
run semantics that work even before pricing:

* Running on the disk. Shifted-local LF agreement ⇒ shifted output
  agreement; same with comparison alone. Realness, plots.
* Diagonal case (actual inputs = pump-only in powers).
* Short cells (duration zero): automatic legality from moderately
  expensive root inputs (`rich_short`). For long cells the sufficient
  condition (`rich`) is often too strong: one needs the circuit pricing
  theory to improve launch estimates using structure of the interaction.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open Fifth

namespace CellOps

variable [Epoch]
variable {s s' : ℋ (Finset Addr)} {u v : ℋ Feed} {x p p' : ℝ}

theorem fed_mono (h : Fed s x p u) (le : p' ≤ p) : Fed s x p' u :=
  fun _ hi => (h _ hi).mono le_rfl le

theorem fed_zero : Fed s x p 0 := fun _ _ => .zero

theorem fed_less (h : Fed s x p u) (le : Ev (s' ⊆ s)) : Fed s' x p u := by
  intro i hi
  exact h i (by evt [hi, le]; exact le hi)

omit [Epoch] in
theorem fed_refl : FedEq s u u := fun _ _ => .refl

omit [Epoch] in
theorem fed_symm (h : FedEq s u v) : FedEq s v u := fun _ hi => (h _ hi).symm

variable (c : ℋ Cell)

theorem cases_pumps (i : ℋ Addr) :
    Ev (∀ u, c.pumps u i = u i) ∨ Ev (∀ u, c.pumps u i = 0) := by
  apply Ev.or_iff.mp
  evt []
  by_cases hi : c.strong i = true
  · exact Or.inl fun _ => ite_eq_left hi
  · exact Or.inr fun _ => ite_eq_right hi

theorem pumps_fed (h : Fed s x p u) : Fed s x p (c.pumps u) := by
  intro i hi
  rcases cases_pumps c i with e | e
  · exact (h i hi).congr (e.mono fun e => (e _).symm)
  · exact Safe.zero.congr (e.mono fun e => (e _).symm)

theorem pumps_real (h : FedReal s u) : FedReal s (c.pumps u) := by
  intro i hi
  rcases cases_pumps c i with e | e
  · exact (h i hi).congr (e.mono fun e => (e _).symm)
  · exact Scale.TrReal.zero.congr (e.mono fun e => (e _).symm)

theorem pumps_plots {m : PlotKind} {u : ℋ (ℝ → Feed)} (h : FedPlots s m u) :
    FedPlots s m (fun t => c.pumps (u t)) := by
  intro i hi
  rcases cases_pumps c i with e | e
  · exact (h i hi).congr fun _ _ => e.mono fun e => (e _).symm
  · exact Scale.TrPlots.zero.congr fun _ _ => e.mono fun e => (e _).symm

theorem pumps_eq (h : FedEq s u v) : FedEq s (c.pumps u) (c.pumps v) := by
  intro i hi
  rcases cases_pumps c i with e | e
  · exact (h i hi).congr (e.mono fun e => (e _).symm) (e.mono fun e => (e _).symm)
  · exact .of_eq (e.mono fun e => (e _).trans (e _).symm)

end CellOps

namespace Cell
open CellOps
variable [Epoch] {c : ℋ Cell} {f f' : ℋ LF} {u v : ℋ Feed}
  {x p p' : ℝ} {τ : RefTime} {m : PlotKind}

/-! ## Going from root inputs to local inputs -/

/-- Which feed: step inputs at root, launch on a leg. -/
@[expose] def via (c : Cell) (u v : Feed) : Feed :=
  if c.leg = none then u else v

theorem via_cases [Designed] (hc : Ev c.Ok) {i : ℋ Addr} (hi : Ev (i ∈ c.inputs)) :
    (Ev (i ∈ c.root.inputs) ∧ Ev (c.via = fun u _ => u)) ∨
    (Ev (i ∈ c.root.slots) ∧ Ev (c.via = fun _ v => v)) := by
  rw [← Ev.and_iff, ← Ev.and_iff, ← Ev.or_iff]
  evt [cellNet, hc, hi]
  by_cases e : c.leg = none
  · exact .inl ⟨by rwa [root_eq e], funext₂ fun _ _ => ite_eq_left e⟩
  · exact .inr ⟨hc.slots_sub (c.inputs_sub hi), funext₂ fun _ _ => ite_eq_right e⟩

section
variable [Designed] (hc : Ev c.Ok)
include hc

private theorem via_fed (hu : Fed c.root.inputs x p u) (hv : Fed c.root.slots x p v) :
    Fed c.inputs x p (c.via u v) := by
  intro i hi
  rcases via_cases hc hi with ⟨h, e⟩ | ⟨h, e⟩
  · exact (hu i h).congr (by evt [e]; rw [e])
  · exact (hv i h).congr (by evt [e]; rw [e])

private theorem via_real (hu : FedReal c.root.inputs u) (hv : FedReal c.root.slots v) :
    FedReal c.inputs (c.via u v) := by
  intro i hi
  rcases via_cases hc hi with ⟨h, e⟩ | ⟨h, e⟩
  · exact (hu i h).congr (by evt [e]; rw [e])
  · exact (hv i h).congr (by evt [e]; rw [e])

private theorem via_plots {u v : ℋ (ℝ → Feed)}
    (hu : FedPlots c.root.inputs m u) (hv : FedPlots c.root.slots m v) :
    FedPlots c.inputs m (fun t => c.via (u t) (v t)) := by
  intro i hi
  rcases via_cases hc hi with ⟨h, e⟩ | ⟨h, e⟩
  · exact (hu i h).congr (fun _ _ => by evt [e]; rw [e])
  · exact (hv i h).congr (fun _ _ => by evt [e]; rw [e])

private theorem via_eq {u' v' : ℋ Feed}
    (hu : FedEq c.root.inputs u u') (hv : FedEq c.root.slots v v') :
    FedEq c.inputs (c.via u v) (c.via u' v') := by
  intro i hi
  rcases via_cases hc hi with ⟨h, e⟩ | ⟨h, e⟩
  · exact (hu i h).congr (by evt [e]; rw [e]) (by evt [e]; rw [e])
  · exact (hv i h).congr (by evt [e]; rw [e]) (by evt [e]; rw [e])

end

/-- Good data for the root. -/
structure Mounted (c : ℋ Cell) (x : ℝ) (f : ℋ LF) (u : ℋ Feed) : Prop where
  ok : Ev c.Ok
  lf : BeamLF x f
  feed : Fed c.root.inputs x 20 u

/-- Both root and cell within disk. -/
structure Running (c : ℋ Cell) (x : ℝ) (f : ℋ LF) (u : ℋ Feed) : Prop
    extends Mounted c x f u where
  act : disk c x (c.useAct f u)
  cmp : disk c x (c.useCmp f u)

/-- Higher local cost. -/
structure Rich (c : ℋ Cell) (x p : ℝ) (f : ℋ LF) (u : ℋ Feed) : Prop
    extends Mounted c x f u where
  high : 20 ≤ p
  actual : Fed c.inputs x (p + duration c) (c.useAct f u)
  comparison : Fed c.inputs x (p + duration c) (c.useCmp f u)

theorem Rich.mono (h : Rich c x p f u) (le : p' ≤ p) (high : 20 ≤ p') :
    Rich c x p' f u :=
  ⟨h.toMounted, high, fed_mono h.actual (add_le_add_left le _),
   fed_mono h.comparison (add_le_add_left le _)⟩

theorem Rich.running (h : Rich c x p f u) : Running c x f u :=
  let h' := h.mono h.high le_rfl
  ⟨h.toMounted, h'.actual, h'.comparison⟩

private theorem dur_root (c : ℋ Cell) : duration c.root = 0 :=
  duration_none (Ev.all rfl)

theorem Mounted.disk_input (h : Mounted c x f u) : disk c.root x u := by
  rw [disk, dur_root, add_zero]
  exact h.feed

theorem Mounted.disk_pumps (h : Mounted c x f u) : disk c.root x (c.pumps u) :=
  pumps_fed c h.disk_input

theorem Mounted.ok_root [Designed] (h : Mounted c x f u) : Ev c.root.Ok := by
  evt [cellNet, h.ok] with net hc
  exact hc.root

variable [BeamOK]

theorem Running.solution (h : Running c x f u) :
    Solution c x 20 f (c.useAct f u) (c.useCmp f u) (c.run f u) :=
  solve_solution h.ok h.lf h.act h.cmp

theorem Rich.solution (h : Rich c x p f u) :
    Solution c x p f (c.useAct f u) (c.useCmp f u) (c.run f u) :=
  solve_cost h.ok h.lf h.high h.actual h.comparison

theorem Rich.output (h : Rich c x p f u) :
    Fed c.slots x (p - 5) (c.out f u) :=
  h.solution.act.finish

theorem rich (hc : Ev c.Ok) (hf : BeamLF x f)
    (hp : 20 ≤ p) (hu : Fed c.root.inputs x (p + duration c + 5) u) :
    Rich c x p f u := by
  have hd := le_add_of_nonneg_right (a := p) (duration_nonneg hc)
  have h5 : p + duration c ≤ p + duration c + 5 := le_add_of_nonneg_right (by norm_num)
  have h20 := (hp.trans hd).trans h5
  have h : Mounted c x f u := ⟨hc, hf, fed_mono hu h20⟩
  have s := solve_cost (u := u) (v := c.pumps u) h.ok_root hf h20
  rw [dur_root, add_zero] at s
  have huse := s hu (pumps_fed c hu)
  have ha := huse.act.finish
  have hb := huse.cmp.finish
  rw [add_sub_cancel_right] at ha hb
  have hl := fed_mono hu h5
  exact ⟨h, hp, via_fed hc hl ha, via_fed hc (pumps_fed c hl) hb⟩

theorem rich_short (hc : Ev c.Ok) (hf : BeamLF x f) (hd : duration c = 0)
    (hp : 20 ≤ p) (hu : Fed c.root.inputs x (p + 5) u) :
    Rich c x p f u :=
  rich hc hf hp (by rw [hd, add_zero]; exact hu)

/-! ## Reality and plots -/

theorem Mounted.use_real (h : Mounted c x f u) (hu : FedReal c.root.inputs u) :
    FedReal c.inputs (c.useAct f u) ∧ FedReal c.inputs (c.useCmp f u) := by
  have hv := pumps_real c hu
  have s := solve_real h.ok_root h.lf h.disk_input h.disk_pumps hu hv
  exact ⟨via_real h.ok hu (give_real h.ok_root (s .act)),
    via_real h.ok hv (give_real h.ok_root (s .cmp))⟩

theorem Running.real (h : Running c x f u) (hu : FedReal c.root.inputs u) (tag : FieldTag) :
    EntryReal (view c) (c.run f u tag) :=
  let r := h.use_real hu
  solve_real h.ok h.lf h.act h.cmp r.1 r.2 _

theorem Running.output_real (h : Running c x f u) (hu : FedReal c.root.inputs u) :
    FedReal c.slots (c.out f u) :=
  give_real h.ok (h.real hu .act)

section
variable {f : ℋ (ℝ → LF)} {u : ℋ (ℝ → Feed)}

theorem use_plots (hc : Ev c.Ok)
    (h : ∀ t : ℋ ℝ, K.PlotDom m t → Mounted c x (f t) (u t))
    (hf : lfView.Plot m f) (hu : FedPlots c.root.inputs m u) :
    FedPlots c.inputs m (fun t => c.useAct (f t) (u t)) ∧
    FedPlots c.inputs m (fun t => c.useCmp (f t) (u t)) := by
  have hd : Ev c.root.Ok := by evt [cellNet, hc]; exact hc.root
  have hv := pumps_plots c hu
  have s := solve_plots hd (fun t ht => (h t ht).lf)
    (fun t ht => (h t ht).disk_input) (fun t ht => (h t ht).disk_pumps)
    (fun x hx => hf x (view_sub _ _ hx).1) hu hv
  exact ⟨via_plots hc hu (give_plots hd (s .act)), via_plots hc hv (give_plots hd (s .cmp))⟩

variable (hc : Ev c.Ok)
  (h : ∀ t : ℋ ℝ, K.PlotDom m t → Running c x (f t) (u t))
  (hf : lfView.Plot m f) (hu : FedPlots c.root.inputs m u)
include hc h hf hu

theorem run_plots (tag : FieldTag) :
    EntryPlots (view c) m (fun t => c.run (f t) (u t) tag) := by
  obtain ⟨ha, hb⟩ := use_plots hc (fun t ht => (h t ht).toMounted) hf hu
  exact solve_plots hc (fun t ht => (h t ht).lf) (fun t ht => (h t ht).act)
    (fun t ht => (h t ht).cmp) (fun x hx => hf x (view_sub _ _ hx).1) ha hb tag

theorem out_plots : FedPlots c.slots m (fun t => c.out (f t) (u t)) :=
  give_plots hc (run_plots hc h hf hu .act)

end

/-! ## Locality -/

omit [BeamOK] in
private theorem disk_unshift {e : ℋ ℤ} (h : disk (c.shift e) x u) :
    disk c x u := by
  rw [disk, duration_shift] at h
  exact h

section
variable (hf : τ.Agrees (rootView c.vertex c.ep) f f')
    (hu : τ.has (mark c.ep) → FedEq c.root.inputs u v)

include hf hu

theorem Mounted.use_eq
    (h : Mounted c x f u) (h' : Mounted (c.shift τ.epochs) x f' v)
    (hp : τ.has (mark c.ep)) :
    FedEq c.inputs (c.useAct f u) ((c.shift τ.epochs).useAct f' v) ∧
    FedEq c.inputs (c.useCmp f u) ((c.shift τ.epochs).useCmp f' v) := by
  have hv := pumps_eq c (hu hp)
  have s := solve_sync h.ok_root h.lf h'.lf h.disk_input h.disk_pumps
    (disk_unshift h'.disk_input) (disk_unshift h'.disk_pumps)
    (hf.mono fun _ hx => (view_rootView h.ok_root _ hx).1) hu (fun _ => hv)
  exact ⟨via_eq h.ok (hu hp) (give_sync h.ok_root (s .act) hp),
    via_eq h.ok hv (give_sync h.ok_root (s .cmp) hp)⟩

theorem Running.sync
    (h : Running c x f u) (h' : Running (c.shift τ.epochs) x f' v)
    (tag : FieldTag) :
    EntrySync (view c) τ (c.run f u tag) ((c.shift τ.epochs).run f' v tag) :=
  let r := h.use_eq hf hu h'.toMounted
  solve_sync h.ok h.lf h'.lf h.act h.cmp
    (disk_unshift h'.act) (disk_unshift h'.cmp)
    (hf.mono fun _ hx => (view_rootView h.ok _ hx).1)
    (fun hp => (r hp).1) (fun hp => (r hp).2) tag

theorem Running.output_eq
    (h : Running c x f u) (h' : Running (c.shift τ.epochs) x f' v)
    (hp : τ.has (mark c.outEp)) :
    FedEq c.slots (c.out f u) ((c.shift τ.epochs).out f' v) :=
  give_sync h.ok (h.sync hf hu h' .act) hp

end

omit [BeamOK] in
theorem run_cmp [Cur] (c : Cell) (f : LF) (u : Feed) :
    c.run f u .cmp = c.raw f (c.useCmp f u) :=
  solve_cmp ..

omit [BeamOK] in
theorem start_cmp [Cur] (c : Cell) (f : LF) (u : Feed) :
    c.start f u .cmp = c.root.raw f (c.pumps u) :=
  solve_cmp ..

/-- Comparison alone: only need agreement on the pumps. -/
theorem Running.cmp_sync
    (h : Running c x f u) (h' : Running (c.shift τ.epochs) x f' v)
    (hf : τ.Agrees (rootView c.vertex c.ep) f f')
    (hv : τ.has (mark c.ep) → FedEq c.root.inputs (c.pumps u) (c.pumps v)) :
    EntrySync (view c) τ (c.run f u .cmp) ((c.shift τ.epochs).run f' v .cmp) := by
  simp only [run_cmp]
  refine raw_sync h.ok h.lf h'.lf h.cmp (disk_unshift h'.cmp)
    (hf.mono fun _ hx => (view_rootView h.ok _ hx).1) ?_
  intro hp
  refine via_eq h.ok (hv hp) ?_
  refine give_sync h.ok_root ?_ hp
  simp only [start_cmp]
  exact raw_sync h.ok_root h.lf h'.lf h.disk_pumps (disk_unshift h'.disk_pumps)
    (hf.mono fun _ hx => (view_rootView h.ok_root _ hx).1) hv

/-! ## Equality in powers -/

private theorem upgrade {z z' : ℋ Entry}
    (hz : (view c).Env carrier x p z) (hz' : (view c).Env carrier x p' z')
    (e : EntrySync (view c) .here z z') :
    (view c).EnvNull carrier (z - z') := by
  intro q hq
  have reg := (view_reg c).mono (le_max_right x _)
  apply reg.null (((hz.band q hq).cap.sub (hz'.band q hq).cap).mono (le_max_left ..))
  intro b
  exact (View.bd_bare (d := view c)).mpr fun y hy =>
    RefTime.here_agrees.mp (e q hq) y hy b

omit [BeamOK] in
private theorem agrees_self {d : View K (X 4)} : RefTime.here.Agrees d f f :=
  RefTime.here_agrees.mpr fun _ _ => by simp only [sub_self]; exact .zero

theorem solve_eq {v' u' : ℋ Feed}
    (hc : Ev c.Ok) (hf : BeamLF x f)
    (hu : disk c x u) (hv : disk c x v) (hu' : disk c x u') (hv' : disk c x v')
    (su : FedEq c.inputs u u') (sv : FedEq c.inputs v v') (tag : FieldTag) :
    (view c).EnvNull carrier (c.solve f u v tag - c.solve f u' v' tag) := by
  refine upgrade ((solve_solution hc hf hu hv).bounds.at_field _).env
      ((solve_solution hc hf hu' hv').bounds.at_field _).env ?_
  simpa only [RefTime.here, shift_zero] using
    solve_sync hc hf hf hu hv hu' hv' agrees_self (fun _ => su) (fun _ => sv) tag

theorem Running.eq (h : Running c x f u) (h' : Running c x f v)
    (e : FedEq c.root.inputs u v) (tag : FieldTag) :
    (view c).EnvNull carrier (c.run f u tag - c.run f v tag) := by
  refine upgrade (h.solution.bounds.at_field _).env (h'.solution.bounds.at_field _).env ?_
  simpa only [RefTime.here, shift_zero] using
    h.sync agrees_self (fun _ => e) (by simpa only [RefTime.here, shift_zero]) tag

/-- Equality in powers on a cell passes to give traces. -/
theorem give_eq (hc : Ev c.Ok) {z z' : ℋ Entry}
    (e : (view c).EnvNull carrier (z - z')) :
    FedEq c.slots (c.give z) (c.give z') := by
  have s : EntrySync (view c) .here z z' := by
    intro q hq
    refine RefTime.here_agrees.mpr fun y hy b => ?_
    exact (View.bd_bare (d := view c)).mp ((e q hq).bd b) y hy
  simpa only [RefTime.here, shift_zero] using give_sync hc s (RefTime.here_has _)

theorem give_zero (hc : Ev c.Ok) {z : ℋ Entry}
    (e : (view c).EnvNull carrier z) :
    FedEq c.slots (c.give z) 0 := by
  have := give_eq hc (z' := 0) (z := z) (by simpa only [sub_zero])
  have gz [Cur] (d : Cell) := (give_linear d).map_zero
  simpa only [gz] using this

omit [BeamOK] in
private theorem to_null {z z' : ℋ Entry}
    (e : (view c).EnvNull carrier (z - z'))
    (hz : (view c).EnvNull carrier z') :
    (view c).EnvNull carrier z := by
  intro q hq
  simpa only [Pi.sub_apply, sub_add_cancel] using (e q hq).add (hz q hq)

theorem raw_null_of_feed (hc : Ev c.Ok) (hf : BeamLF x f)
    (hu : disk c x u) (h0 : FedEq c.inputs u 0) :
    (view c).EnvNull carrier (c.raw f u) := by
  refine to_null ?_ (raw_zero hc hf)
  simpa only [solve_cmp] using solve_eq hc hf hu hu fed_zero fed_zero h0 h0 .cmp

theorem solve_diag (hc : Ev c.Ok) (hf : BeamLF x f)
    (hu : disk c x u) (hv : disk c x v) (h : FedEq c.inputs u v) :
    (view c).EnvNull carrier (c.solve f u v .act - c.solve f u v .cmp) ∧
    ∀ tag : FieldTag, tag.lowOnly → (view c).EnvNull carrier (c.solve f u v tag) := by
  have e := solve_eq hc hf hu hv hv hv h fed_refl
  have s := solve_self hc hf hv
  constructor
  · simp only [solve_cmp]
    intro q hq
    exact (e .act q hq).trans (s.1 q hq)
  · intro tag ht
    exact to_null (e tag) (s.2 tag ht)

theorem solve_null (hc : Ev c.Ok) (hf : BeamLF x f)
    (hu : disk c x u) (hv : disk c x v) (eu : FedEq c.inputs u 0) (ev : FedEq c.inputs v 0)
    (tag : FieldTag) :
    (view c).EnvNull carrier (c.solve f u v tag) := by
  have d := solve_diag hc hf hu hv (fun _ hi => (eu _ hi).trans (ev _ hi).symm)
  have hv0 : (view c).EnvNull carrier (c.solve f u v .cmp) := by
    simp only [solve_cmp]
    exact raw_null_of_feed hc hf hv ev
  cases tag with
  | act => exact to_null d.1 hv0
  | cmp => exact hv0
  | _ => exact d.2 _ trivial

theorem Mounted.use_diag
    (h : Mounted c x f u) (e : FedEq c.root.inputs u (c.pumps u)) :
    FedEq c.inputs (c.useAct f u) (c.useCmp f u) :=
  via_eq h.ok e (give_eq h.ok_root
    (solve_diag h.ok_root h.lf h.disk_input h.disk_pumps e).1)

theorem Running.diagonal (h : Running c x f u)
    (e : FedEq c.root.inputs u (c.pumps u)) :
    (view c).EnvNull carrier (c.run f u .act - c.run f u .cmp) ∧
    ∀ tag : FieldTag, tag.lowOnly → (view c).EnvNull carrier (c.run f u tag) :=
  solve_diag h.ok h.lf h.act h.cmp (h.use_diag e)

theorem Mounted.use_cmp_null (h : Mounted c x f u)
    (e : FedEq c.root.inputs (c.pumps u) 0) :
    FedEq c.inputs (c.useCmp f u) 0 := by
  have hz (d : Cell) : d.via 0 0 = 0 := by simp [via]
  have s := raw_null_of_feed h.ok_root h.lf h.disk_pumps e
  simp only [← start_cmp] at s
  have r := via_eq h.ok e (give_zero h.ok_root s)
  simp only [hz] at r
  exact r

theorem Running.cmp_null (h : Running c x f u)
    (e : FedEq c.root.inputs (c.pumps u) 0) :
    (view c).EnvNull carrier (c.run f u .cmp) := by
  simp only [run_cmp]
  exact raw_null_of_feed h.ok h.lf h.cmp (h.use_cmp_null e)

theorem Running.null (h : Running c x f u) (e : FedEq c.root.inputs u 0) (tag : FieldTag) :
    (view c).EnvNull carrier (c.run f u tag) := by
  have p := pumps_eq c e
  have zero [Cur] (d : Cell) : d.pumps 0 = 0 := by funext i; simp [pumps]
  simp only [zero] at p
  have d := h.use_diag (fun _ hi => (e _ hi).trans (p _ hi).symm)
  have z := h.use_cmp_null p
  exact solve_null h.ok h.lf h.act h.cmp (fun _ hi => (d _ hi).trans (z _ hi)) z tag

end Cell

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
