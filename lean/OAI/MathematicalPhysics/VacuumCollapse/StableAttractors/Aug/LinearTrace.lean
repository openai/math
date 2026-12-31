module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.BasicAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.TraceAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRCKAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

-- internal

/-!
# Records for the linearized flow

`linTrace` and `linTraceC`: like the nonlinear trace, we pair the fields
on the aligned slab with slot paths on the time interval.
In the complex case we explicitly store two such pairs, for real
and imaginary parts; norm accordingly takes a max.
Used for slab estimates and dependency.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug

set_option autoImplicit false

public section
noncomputable section

open scoped Accelerate FastAdditive
open Set
open Source (Config)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {c : Config} {s : Stage} {I : Set ℝ} {k : ℕ}

theorem Record.ext {u v : Record c E s I k}
    (hf : EqOn u.1.val v.1.val (s.slab I)) (hs : EqOn u.2.val v.2.val I) : u = v := /-impl-/
  Prod.ext (CKSpace.ext (hf.mono interior_subset)) (CKSpace.ext (hs.mono interior_subset))

theorem Reports.norm_le {u : Record c E s I k} {g : Tensor E} {z : ℝ → Desk c E}
    (h : Reports u g z) {r} (hr : 0 ≤ r) :
    ‖u‖ ≤ r ↔ (∀ w : List (Fin 4), w.length ≤ k → ∀ x ∈ s.slab I, ‖pds w g x‖ ≤ r) ∧
      (∀ w : List Unit, w.length ≤ k → ∀ t ∈ I, ‖pds w z t‖ ≤ r) := /-impl-/ by
  rw [Prod.norm_def, max_le_iff, h.field.norm_le hr, h.slots.norm_le hr]

theorem Play.linTraceC_join (p : Play c) (x y : Run c ℝ) :
    p.linTraceC s I k (x.join y) = (p.linTrace s I k x, p.linTrace s I k y) := /-impl-/ by
  rw [linTraceC, (Run.parts_join x y).1, (Run.parts_join x y).2]

namespace Play.Host

variable [c.Ready] {p : Play c} (hp : p.Host) {a b : ℝ} (hab : a < b) (hk : k + 1 ≤ mid c)
include hp hab hk

theorem linTrace {x} (hx : p.Reg (Icc a b) k x) :
    Reports (p.linTrace p.toStage (Icc a b) k x) (p.linG x) x.slots := /-impl-/
  Record.reports_icc hp.stage hab (hp.linG_reg hk hx) hx.slots

theorem linTrace_shift {a' b'} (h' : a' < b') {x : Run c ℝ} (hx : p.Reg (Icc a b) k x)
    (m : ℤ) (hs : ∀ t ∈ Icc a' b', t + m*p.L ∈ Icc a b) :
    ‖p.linTrace p.toStage (Icc a' b') k (x.shift (m*p.L))‖ ≤
      ‖p.linTrace p.toStage (Icc a b) k x‖ := /-impl-/ by
  obtain ⟨f, g⟩ := ((hp.linTrace hab hk hx).norm_le (norm_nonneg _)).mp le_rfl
  rw [(hp.linTrace h' hk (hx.shift hp m hs)).norm_le (norm_nonneg _), hp.linG_shift]
  constructor
  · intro w hw y hy
    unfold ER.shift
    rw [CBd.pds_translate]
    refine f w hw _ ⟨?_, hs _ hy.2⟩
    obtain ⟨t, z, rfl⟩ : ∃ t z, X.cons t z = y := ⟨_, _, X.cons_tail y⟩
    rw [← X.cons_add, add_zero]
    change z ∈ p.slice (t + m*p.L)
    rw [hp.stage.echo.int_mul m]
    exact hy.1
  · intro w hw t ht
    change ‖pds w (fun t => x.slots (t + m*p.L)) t‖ ≤ _
    rw [CBd.pds_translate]
    exact g w hw _ (hs t ht)

variable (hw : c.W ≤ k)
include hw

theorem linTrace_congr {x y : Run c ℝ} (hx : p.Reg (Icc a b) k x)
    (hy : p.Reg (Icc a b) k y) (h : p.Same (Icc a b) x y) :
    p.linTrace p.toStage (Icc a b) k x = p.linTrace p.toStage (Icc a b) k y := /-impl-/ by
  have f := hp.linTrace hab hk hx
  have g := hp.linTrace hab hk hy
  apply Record.ext _ (f.slots.val.trans (h.slots.trans g.slots.val.symm))
  exact f.field.val.trans ((show EqOn _ _ _ from
    fun _ ht => hp.linG_congr (hx.lower hw) ht (hy.lower hw) h).trans g.field.val.symm)

theorem linTraceC_congr {x y : Run c ℂ} (hx : p.Reg (Icc a b) k x)
    (hy : p.Reg (Icc a b) k y) (h : p.Same (Icc a b) x y) :
    p.linTraceC p.toStage (Icc a b) k x = p.linTraceC p.toStage (Icc a b) k y := /-impl-/
  Prod.ext (hp.linTrace_congr hab hk hw hx.re hy.re h.re)
    (hp.linTrace_congr hab hk hw hx.im hy.im h.im)

theorem linTrace_smul {x : Run c ℝ} (hx : p.Reg (Icc a b) k x) (r : ℝ) :
    p.linTrace p.toStage (Icc a b) k (r • x) = r • p.linTrace p.toStage (Icc a b) k x := /-impl-/ by
  have f := hp.linTrace hab hk (hx.smul r)
  have g := hp.linTrace hab hk hx
  apply Record.ext
  · intro t ht
    rw [f.field.val ht, hp.linG_smul (hx.lower hw) ht, ← g.field.val ht]
    rfl
  · exact fun _ ht => (f.slots.val ht).trans (congrArg (r • ·) (g.slots.val ht).symm)

theorem linTrace_add {x y : Run c ℝ} (hx : p.Reg (Icc a b) k x) (hy : p.Reg (Icc a b) k y) :
    p.linTrace p.toStage (Icc a b) k (x+y) =
      p.linTrace p.toStage (Icc a b) k x + p.linTrace p.toStage (Icc a b) k y := /-impl-/ by
  have f := hp.linTrace hab hk hx
  have g := hp.linTrace hab hk hy
  have h := hp.linTrace hab hk (hx.add hy)
  apply Record.ext
  · intro t ht
    rw [h.field.val ht, hp.linG_add (hx.lower hw) ht (hy.lower hw),
      ← f.field.val ht, ← g.field.val ht]
    rfl
  · exact fun _ ht => (h.slots.val ht).trans
      (congrArg₂ (·+·) (f.slots.val ht).symm (g.slots.val ht).symm)

end Play.Host

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug
