module
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Tasks
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Mul
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Frame
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.MarkerAPI
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.PEC
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Core
import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Workbench
import OAI.NumberTheory.BSD.RADCOM.C07.Batch.PaintField
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor

/-!
# Positive lattice in a batch

Apply the palette extension lemmas, then substitute to obtain
clock + win kernels.
-/

noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.Trials

open Sheet Pen Cones Eul
set_option linter.unusedSectionVars false

namespace Kit

variable {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
  {W : Coh} [W.Coords] [W.Scaled] [W.TorComplete]
  {P : GoodSet} [W.RRegular P] {k : Kit T W P}
  {L : Arena T W P} {D : Finset Draw}
  [FrameLaw] [Coh.MarkerAPI] [Pen.Laws] [VMark.PECTheory]

section
variable (k L D) (p : Nat.Primes) (d : ℝ)

abbrev gbench :=
  (fieldColors L D).passive (L.fieldPen D).gen (k.testPen D).gen (k.bench L D).gen

abbrev colors :=
  (k.gbench L D).right (gspin W D)

abbrev showColors :=
  (k.colors L D).fire (k.rig L D).gen (probes D) (k.gturn L D)

abbrev rbench :=
  (fieldColorsAt L D p d).passive ((L.fieldPen D).red (W.place p) d)
    (k.testPen D) ((k.bench L D).red (W.place p) d)

abbrev colorsAt :=
  (k.rbench L D p d).right (spin W D)

abbrev showColorsAt :=
  (k.colorsAt L D p d).fire ((k.rig L D).red (W.place p) d)
    (probes D) (k.rturn L D (W.place p) d)

end

namespace Active
variable (h : k.Active L D)
include h

theorem gbench_laws : (k.gbench L D).Laws (k.bench L D).gen :=
  h.field_laws.passive h.workbench.gen

theorem colors_laws : (k.colors L D).Laws (k.rig L D).gen := by
  rw [gen_rig]
  exact h.gbench_laws.right (Ob.flat _)

theorem colors_ready :
    (k.colors L D).Ready (k.rig L D).gen (probes D) (k.gturn L D) :=
  fun _ hp s => h.gstable hp (h.gbench_laws.flat (.var s)).toStable

theorem show_laws :
    (k.showColors L D).Laws ((k.rig L D).gen.over
      (paid (k.rig L D).gen (probes D) (k.gturn L D))) :=
  h.colors_laws.fire h.gen_ex h.gturns h.colors_ready

theorem base_colors (s) :
    (k.colors L D).atVar s (L.anchor D) =
      (L.net D).event L.B (batchPair D) (s.event L.B D) * (W.η.ob (k.passive D)).full := by
  change (k.gbench L D).read (k.bench L D).gen (.var s) (L.fieldPt D + pinBase D) * _ = _
  rw [gbench, h.field_laws.passive_read h.workbench.gen h.field_mem h.pin_mem,
    Palette.read_var, h.field_var, mul_assoc, Kit.passive, W.η.ob_mulT, Ob.full_mul]
  rfl

section Local
variable {p : Nat.Primes} {d : ℝ} (hp : p ∈ P) (hd : 0 ≤ d)
include hp hd

local notation "v" => W.place p

theorem show_spec :
    (k.showColors L D).Spec (k.showColorsAt L D p d)
      ((k.rig L D).over (paid (k.rig L D) (probes D) (k.turn L D))) v d := by
  have hv := W.extended p
  have f := h.field_lawsAt hp hd
  have b : (k.rbench L D p d).Laws ((k.bench L D).red v d) :=
    f.passive (h.workbench.red v d)
  have r : (k.colorsAt L D p d).Laws ((k.rig L D).red v d) := by
    rw [red_rig]; exact b.right h.spin_bundle.flat
  have ready : (k.colorsAt L D p d).Ready ((k.rig L D).red v d)
      (probes D) (k.rturn L D v d) :=
    fun _ hj s => h.rstable hj (b.flat (.var s)).toStable
  have x := (h.field_spec hp hd).passive h.field_laws f h.workbench hv hd
  have y : (k.colors L D).Spec (k.colorsAt L D p d) (k.rig L D) v d :=
    x.right h.gbench_laws b (k.bench_bun L D) hv hd h.spin_bundle
  exact y.fire h.rig_bun hv hd h.rig_ex h.gen_ex (h.red_ex ..) h.turns
    h.colors_laws r h.colors_ready ready

theorem base_colorsAt (s) :
    (k.colorsAt L D p d).atVar s (L.anchor D) =
      ((L.desk D).locNet L.B L.w p d).event L.B (batchPair D) (s.event L.B D) *
        (k.passive D).full := by
  change (k.rbench L D p d).read ((k.bench L D).red v d) (.var s)
    (L.fieldPt D + pinBase D) * _ = _
  rw [rbench, (h.field_lawsAt hp hd).passive_read (h.workbench.red v d) h.field_mem h.pin_mem,
    Palette.read_var, h.field_varAt hp hd, mul_assoc, Kit.passive, Ob.full_mul]

end Local
end Active

private def winExpr (a : Ask) (i : Fin 4) (s : Bool) : PosExpr (Stone ⊕ Probe) :=
  .inf (.inf (.var (.inl (.cone a))) (.var (.inr (a.t.yProbe i s))))
    (.var (.inr (a.t.zProbe i)))

open Classical in
private def flagExpr (B : Box) (D : Finset Draw) : Flag → PosExpr (Stone ⊕ Probe)
  | .clock b => .var (.inl (.clock b))
  | .win a i s => if a.Live B D then winExpr a i s else .bot

variable (k L D)

private abbrev view (e) :=
  (k.showColors L D).read (k.rig L D).gen e (L.anchor D)

private abbrev viewAt (p d e) :=
  (k.showColorsAt L D p d).read ((k.rig L D).red (W.place p) d) e (L.anchor D)

variable {k L D}

namespace Active
variable (h : k.Active L D)
include h

theorem view_spec {p : Nat.Primes} {d : ℝ} (hp : p ∈ P) (hd : 0 ≤ d) (e) :
    (W.place p).spec d (k.host L D) (k.view L D e) = k.viewAt L D p d e := by
  rw [← h.rig_obj]
  exact h.show_spec hp hd e _ (h.paid_mem (Finset.Subset.refl _))

theorem win {a} (ha : Ask.Live a L.B D) (i s) :
    k.view L D (winExpr a i s) = k.fire L D a i s := by
  simp only [k.fire_live L D ha, view, winExpr, showColors, Palette.read_inf, Pi.sup_apply,
    Palette.read_var, Palette.fire_inl, h.base_colors, Stone.event, ha, ↓reduceIte]
  rw [Palette.fire_inr _ _ (Draw.yProbe_mem ha.mem i s),
    Palette.fire_inr _ _ (Draw.zProbe_mem ha.mem i)]
  rfl

theorem plus_at {p : Nat.Primes} {d : ℝ} {r} (hr : r ∈ probes D) :
    (k.rturn L D (W.place p) d r).plus ((k.rig L D).red (W.place p) d) (L.anchor D) =
      k.plusAt L D p d r :=
  congrArg Arr.ker ((h.turn_valid hr).red_row h.rig_mem)

theorem spec {a} (ha : Ask.Live a L.B D)
    {p : Nat.Primes} {d : ℝ} (hp : p ∈ P) (hd : 0 ≤ d) (i s) :
    (W.place p).spec d (k.host L D) (k.fire L D a i s) =
      k.coneAt L D p d a ⊔ k.plusAt L D p d (a.t.yProbe i s) ⊔ k.plusAt L D p d (a.t.zProbe i) := by
  rw [← h.win ha, h.view_spec hp hd]
  simp only [viewAt, winExpr, showColorsAt, Palette.read_inf, Pi.sup_apply, Palette.read_var,
    Palette.fire_inl, h.base_colorsAt hp hd, Stone.event, ha, ↓reduceIte]
  have y := Draw.yProbe_mem ha.mem i s
  have z := Draw.zProbe_mem ha.mem i
  rw [Palette.fire_inr _ _ y, Palette.fire_inr _ _ z, h.plus_at y, h.plus_at z]
  rfl

theorem clock_off {b} (hb : ¬ b ≤ L.B) :
    k.engine.clock L D b = (k.ghost L D).full := by
  change (W.η.arr (L.res b)).ker * _ = (W.η.ob (L.slot * k.ext D)).full
  rw [Arena.res, L.rf.res_zero hb, W.η.arr_zeroT, Ob.ker_zero, W.η.ob_mulT, Ob.full_mul]
  rfl

theorem full : (k.rig L D).gen.full (L.anchor D) = (k.ghost L D).full :=
  congrArg (fun x => (W.η.ob x).full) h.rig_obj

variable [FusionLaw]

theorem flag (f) : k.view L D (flagExpr L.B D f) = k.engine.flag L D f := by
  cases f with
  | clock b =>
    rw [flagExpr, view, Palette.read_var, showColors, Palette.fire_inl, h.base_colors, Stone.event,
      Engine.flag]
    split
    · exact (k.clock L D b).symm
    · rename_i hb
      rw [h.clock_off hb, k.ghost_full]
      rfl
  | win a i s =>
    rw [flagExpr, Engine.flag]
    by_cases ha : a.Live L.B D
    · rw [ite_eq_left ha, ite_eq_left ha.mem, h.win ha, (FusionLaw.get k).hit h ha.mem]
    · rw [ite_eq_right ha, view, Palette.read_bot, h.full]
      split
      · rename_i hd
        rw [(FusionLaw.get k).hit h hd, k.fire_dead L D ha]
      · rfl

theorem read_view (e : PosExpr Flag) :
    k.view L D (e.bind (flagExpr L.B D)) = k.engine.read L D e := by
  rw [view, Palette.read_apply, PosExpr.kern_bind, Engine.read]
  congr 1
  · exact h.full
  · funext f
    rw [← Palette.read_apply]
    exact h.flag f

theorem panel : k.engine.Panel L D where
  flag_le f := by
    rw [← h.flag]
    change _ ≤ (k.ghost L D).full
    rw [← h.full]
    exact (h.show_laws.flat _).le (h.gpaid (Finset.Subset.refl _))
  imp he := by
    rw [← h.read_view, ← h.read_view]
    exact h.show_laws.imp (Palette.imp_bind he _) _ (h.gpaid (Finset.Subset.refl _))
  spec {p d} hp hd e := by
    dsimp only
    rw [← h.read_view]
    change (W.place p).spec d (k.host L D) _ = _
    rw [h.view_spec hp hd, viewAt, Palette.read_apply, PosExpr.kern_bind]
    congr 1
    · exact congrArg (fun x => ((W.place p).red d x).full) h.rig_obj
    · funext f
      rw [← Palette.read_apply, ← h.flag]
      exact (h.view_spec hp hd _).symm

end Active

variable [FusionLaw]

theorem display (k : Kit T W P) : k.Display where
  panel _ _ h := h.panel
  spec := Active.spec

public theorem displayLaw : DisplayLaw where
  get := display

end Kit
end OAI.NumberTheory.BSD.RADCOM.Trials
