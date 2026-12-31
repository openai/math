module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Energy.OpenProof
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Vertices
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.VertexAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Angular.ModalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.FIOContract
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RFBase
public import OAI.MathematicalPhysics.VacuumCollapse.BeamRFTransferDeliveryAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.RfEnergyCompare
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Power.RfEnergyInsertion
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StageVertex.StatRfBind
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RF.Core

/-!
# Energy and vertex providers

Specialization of the abstract criteria to the atlas backend. We use:
* matrix estimates away from a factor-two radial cone (both),
* seam compatibility of marked lengths (energy),
* a trimmed unweighting agent (lane) for division (vertex).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RF.Providers

set_option autoImplicit false

noncomputable section
open SmoothBranching
open scoped Extensions.Matrix

open SmoothBranching.Micro SmoothBranching.Ultra SmoothBranching.Stat SmoothBranching.Stat.Rf
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

variable {Y : Mfd 3} [Pack Y] [FIO.API]

local instance leak {r : Rad} : Stat.Power.Leak (paint Y r) where
  decay _ {I J} _ _ {b m T} h k l g D s := by
    change FIO Y r b m T at h
    have h₁ := sob_peetre_budget (b := b) D (k.1 - l.1) (-l.1)
    simp only [sub_neg_eq_add, sub_add_cancel, sob_at_neg] at h₁
    change sob D (k.1 - l.1) ≲[b] vsob |D| k * vsob D l at h₁
    refine ((h.mat_far ?_ (-|D|) (s-D)).mul h₁).trans (.of_abs_le (.of_forall ?_))
    · filter_upwards [g] with _ h
      rcases not_and_or.mp h with h | h
      · right; linarith only [not_lt.mp h, brk_pos (freq l.1)]
      · left; linarith only [not_lt.mp h, brk_pos (freq k.1)]
    · intro
      rw [mul_mul_mul_comm, ← Wt.mul_apply, ← vsob_add, neg_add_cancel,
        vsob_zero, Wt.one_apply, one_mul, ← Wt.mul_apply, ← vsob_add, sub_add_cancel]

/-! ## Energy -/

section

open SmoothBranching.Stat.Power SmoothBranching.Stat.Rf.Energy SmoothBranching.Stat.Freq
open scoped SmoothBranching.Stat.Power.OpShortcut

variable {I : Type} [Fintype I] {X : Indices}

section
open scoped SmoothBranching.FilterAll
variable {s : StageSetup Y I X} [Freq]

omit [FIO.API] in
/-- High-frequency invariance of the weight across seams. -/
theorem shared (h : Valid s) (p W : Hy ℝ) :
    SharedHigh Y Rad.wide subpow (tint (mark s.sys.length) p W) := by
  intro i j z hz o
  have hw := high_jumpP Rad.wide.2.2.le hz o
  exact filter_all _i => by
    change ((glint _ _ _ (1+homCut s.base.length (jumpP i j z)) : ℝ) : ℂ) =
      ((glint _ _ _ (1+homCut s.base.length z) : ℝ) : ℂ)
    rw [¡(homCut_high s.base.length hw), ¡(homCut_high s.base.length hz),
      h.length_sync i j z ((¡o).mono Rad.wide_lt_buffer.le) ¡(ne_zero_of_high hz)]

theorem funded [QTAPI] [Later] [DeliveryAPI] (h : Valid s) :
    Funded (paint Y .wide) s.sys where
  core := h.core
  sound := h.sound
  drop {U} g p W w := by
    classical
    change FIO Y .wide sharp 0 U at g
    have q := lead_test I (tint_sym (length_mark h.sound.length) p w)
    simpa only [zero_add, zero_sub, kick_eq] using
      ((g.mono_budget sharp_le).comm_scalar_leading q q (shared h p W)).ord.sub_symm

end

variable [QTAPI] [DeliveryAPI] (Y)

public theorem energyAPI [@GalAPI (backend Y)] : @EnergyAPI (backend Y) := by
  let := backend Y
  refine energy (paint Y .wide) ?_
  intro I _ X _ _ d h
  change Ready Y @d at h
  cases h with
  | intro _ hp => exact funded hp

public theorem gateAPI : @GateAPI (backend Y) := by
  let := backend Y
  exact {
    quad h f t _ hk p := gateQ (Ready.core h) f t hk p
    cubic h f t _ _ hk hl p := gateC (Ready.core h) f t hk hl p
  }

end

/-! ## Vertex -/

open SmoothBranching.StageVertex
variable (Y) [QTAPI]

public theorem rawAPI [DeliveryAPI] [VertexAPI] : @RawAPI (backend Y) := by
  let : Engine := backend Y
  constructor
  intro I _ X _ _ s h
  change RF.Ready Y @s at h
  cases h with
  | intro _ hp => exact paint_raw hp.coat

variable {Y} {I J : Type} [Fintype I] [Fintype J]
  {X : Indices} {s : StageSetup Y I X} {m : ℝ}

local notation "P" => paint Y Rad.wide

section Unpack

variable {F : PBun Y I} {G : PBun Y J}

omit [QTAPI] in
lemma unpack (F : PBun Y I) : InkOp P sharp 0 F.unpack := FIO.unpack F

lemma tail (F : PBun Y I) : InkOp P sharp (-1) (F.unpack - trim F.unpack) :=
  .of_std (std_tail (unpack F) _)

lemma slip {a : Hy (MSym 3 I J)} (ha : Symb sharp 1 0 m (homCut a))
    (hs : Ev (Synced Rad.buffer F G a)) :
    InkOp P sharp (m-1)
      (G.unpack ∘ₗ qt 0 (homCut a) - qt 0 (homCut a) ∘ₗ trim F.unpack) := by
  let T : Hy (FOp 3 I J) := qt 0 (homCut a)
  have h : Lead P sharp m T (homCut a) := .of_qt ha
  have g : InkOp P sharp (m-1) (T ∘ₗ F.unpack - G.unpack ∘ₗ T) :=
    h.comm_glue
      (.of_homCut (hs.mono fun s => s.mono Rad.wide_lt_buffer.le) Rad.wide.lt_one.le)
      (pmask_unpack Y) (pmask_pcut_wide Y)
  have b := h.ink.comp (tail F)
  refine ((b.cong_order (sub_eq_add_neg _ _).symm).sub g).congr (.of_forall ?_)
  intro
  rw [LinearMap.comp_sub, sub_sub_sub_cancel_left]

lemma commute {a : Hy (MSym 3 I I)} (ha : Symb sharp 1 0 m (homCut a))
    (hs : Ev (Synced Rad.buffer F F a)) :
    InkOp P sharp (m-1)
      (trim F.unpack ∘ₗ qt 0 (homCut a) - qt 0 (homCut a) ∘ₗ trim F.unpack) := by
  have b := (tail F).comp (.of_std (.qt_left ha))
  refine ((slip ha hs).sub (b.cong_order (by rw [sub_eq_add_neg, add_comm]))).congr
    (.of_forall ?_)
  intro
  rw [LinearMap.sub_comp, sub_sub_sub_cancel_left]

variable {A : ℝ → FOp 3 I J} {a : ℝ → MSym 3 I J}

lemma via (h : BlockedLayer F G m A a) (t : Hy ℝ) :
    Via P (trim F.unpack) m (G.unpack ∘ₗ A t) (a t) := by
  have l : Lead P sharp m (A t) (homCut (a t)) := h.sound.lead t
  refine ⟨l.sym, ?_⟩
  have b := slip l.sym (.of_forall fun [_] => h.sync t)
  refine ((((unpack G).comp l.sub_qt).cong_order (zero_add _)).add b).congr (.of_forall ?_)
  intro
  rw [LinearMap.comp_sub, sub_add_sub_cancel]

end Unpack

omit [FIO.API] [QTAPI] in
lemma synced (h : Valid s) (i : X.Cluster) (t : ℝ) :
    Synced Rad.buffer s.cell s.cell (scalar s.base i t) := by
  classical
  intro j k z ho hn
  have e : s.base.eig i t (jumpP j k z) = s.base.eig i t z := h.eig_sync i t ho hn
  unfold scalar
  rw [e, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]

lemma lane (h : Valid s) : Lane P s.base (trim s.cell.unpack) where
  ink := ink_trim (unpack _)
  band := Banded.trim _
  proj i t := (commute ((h.toModes.proj i).cut_sym t)
    (.of_forall fun [_] => h.proj_sync i t)).cong_order (zero_sub _)
  comm i t := (commute (sym_scalar h.toModes i t)
    (.of_forall fun [_] => synced h i t)).cong_order (sub_self _)

variable [DeliveryAPI]

lemma script (h : Valid s) :
    Script P s.base s.sys (trim s.cell.unpack) LinearMap.id where
  toStageSet := ⟨h.toModes, h.L.top, h.U₀.top, h.U₁.top, h.V₀.top, h.V₁.top,
    h.coat_base.q₀, h.coat_base.q₁, h.coat_base.q₂⟩
  generator t := by rw [s.H]; exact h.H_base.sound.lead t
  null := .inl (.of_forall fun [_] => h.null)
  left := lane h
  right := .id
  atoms t := ⟨_, _, via h.L t, via h.U₀ t, .of_forall (s.rawQ t)⟩
  via₀ t := .id (h.U₀.sound.lead t)
  via₁ t := .id (h.U₁.sound.lead t)
  lead₀ := h.V₀.sound.lead
  lead₁ := h.V₁.sound.lead

variable (Y) [VertexAPI] [Angular.ModalAPI]

public theorem localDivision [@GalAPI (backend Y)] : @LocalDivision (backend Y) := by
  let : Engine := backend Y
  let : RawAPI := rawAPI Y
  constructor
  intro I _ X _ _ d p q o A B C h
  have hg := GalAPI.galData h
  have hr := RawAPI.raw h
  change RF.Ready Y @d at h
  cases h with
  | @intro X _ hp => exact (script hp).divides (dup X) hg hr

end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RF.Providers
