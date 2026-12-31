module

public import OAI.MathematicalPhysics.VacuumCollapse.BeamRFLayer
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RFTransferGlue
public import OAI.MathematicalPhysics.VacuumCollapse.BeamFIOProject

/-!
# Packed block operators

Compression, when the principal data match on overlaps, is a
lower-order modification. Thus we can construct operators preserving
the packed subspace and unaltered at leading order.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching
open scoped Extensions.Matrix

open SmoothBranching.Micro SmoothBranching.Ultra SmoothBranching.Stat SmoothBranching.Stat.Rf Beam
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {Y : Mfd 3} [Pack Y] {m n : ℝ} {b : Budget}

variable {i : PBun Y I} {j : PBun Y J} {k : PBun Y K}

lemma PBun.proj_rapid [DeliveryAPI] (i : PBun Y I) {u} (hu : VRapid u) :
    VRapid (i.proj u) :=
  fun s => (i.proj_maps s).ap (hu s)

section
variable {a a' : MSym 3 I J} {r : ℝ}

lemma Synced.add (h : Synced r i j a) (g : Synced r i j a') : Synced r i j (a + a') := by
  intro _ _ _ ho hn
  rw [Pi.add_apply, Pi.add_apply, Matrix.mul_add, Matrix.add_mul, h ho hn, g ho hn]

lemma Synced.zero : Synced r i j 0 := by
  intro _ _ _ _ _
  simp

lemma Synced.rsmul (h : Synced r i j a) (c : ℝ) : Synced r i j (c • a) := by
  intro _ _ _ ho hn
  rw [Pi.smul_apply, Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul, h ho hn]

end

namespace RF

variable {A A' : ℝ → FOp 3 I J} {a a' : ℝ → MSym 3 I J}

namespace Layer

section
variable [FIO.API] [DeliveryAPI]

lemma compress_packed (h : Layer Y m A a)
    (t) (i : PBun Y I) (j : PBun Y J) {u} (hu : VRapid u) (hp : i.proj u = u) :
    compress i j (A t) u = j.proj (A t u) := by
  simp only [RF.compress, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.sub_apply, LinearMap.id_apply, hp, map_sub,
    j.proj_proj (h.rapid t hu 0)]
  abel

lemma compress_proj (h : Layer Y m A a)
    (t) (i : PBun Y I) (j : PBun Y J) {u} (hu : VRapid u) :
    compress i j (A t) (i.proj u) = j.proj (A t (i.proj u)) :=
  h.compress_packed t i j (i.proj_rapid hu) (i.proj_proj (hu 0))

lemma proj_compress (h : Layer Y m A a)
    (t) (i : PBun Y I) (j : PBun Y J) {u} (hu : VRapid u) :
    j.proj (compress i j (A t) u) = j.proj (A t (i.proj u)) := by
  simp only [RF.compress, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.sub_apply, LinearMap.id_apply, map_add, map_sub,
    j.proj_proj (h.rapid t hu 0), j.proj_proj (h.rapid t (i.proj_rapid hu) 0)]
  abel

end

/-- Diagonal blocks retain the leading symbol if it syncs. -/
lemma compress [FIO.API] [QTAPI] [DeliveryAPI]
    (h : Layer Y m A a) (hs : ∀ t, Synced Rad.buffer i j (a t)) :
    BlockedLayer i j m (fun t => RF.compress i j (A t)) a := by
  have fj := FIO.proj (b := sharp) j
  have fr := (fj.add fj).sub .id
  refine ⟨⟨fun k => ?_, fun t => ?_, h.top, h.parity, fun t => ?_⟩, hs,
    fun t _ hu => (h.compress_proj t i j hu).trans (h.proj_compress t i j hu).symm⟩
  · have f := h.smooth k
    have g := (f.comp (.steady (FIO.proj i))).cong_order (add_zero _)
    have g' := ((OpSmooth.steady fj).comp f).cong_order (zero_add _)
    exact f.add (((OpSmooth.steady fr).comp (g.sub g')).cong_order (zero_add _))
  · have g : RealOp j.proj := j.proj_real
    exact (h.real t).add (((g.add g).sub .id).comp
      (((h.real t).comp i.proj_real).sub (g.comp (h.real t))))
  · have s : SyncedHigh Rad.core sharp i j (homCut (a t)) :=
      .of_homCut (.of_forall fun [_] => (hs t).mono Rad.core_lt_buffer.le) Rad.core.lt_one.le
    apply (h.front t).perturb
    simp only [RF.compress, add_sub_cancel_left]
    exact (fr.comp ((h.front t).comm_proj s)).cong_order (zero_add _)

end Layer

variable {r : Rad}

namespace BlockedLayer

lemma packed (h : BlockedLayer i j m A a r) (t) {u} (hu : VRapid u) (hp : i.proj u = u) :
    j.proj (A t u) = A t u := by rw [← h.commute t hu, hp]

lemma cong_order (h : BlockedLayer i j m A a r) (e : m = n) : BlockedLayer i j n A a r := e ▸ h

lemma congr_op (h : BlockedLayer i j m A a r) (e : A = A') : BlockedLayer i j m A' a r := e ▸ h

variable [FIO.API]

lemma congr_sym (h : BlockedLayer i j m A a r) (e : ∀ t x ξ, ξ ≠ 0 → a t (x, ξ) = a' t (x, ξ)) :
    BlockedLayer i j m A a' r where
  toLayer := h.toLayer.congr_sym e
  commute := h.commute
  sync t := by
    intro i' j' z ho hn
    have g (z : PS 3) (hn : z.2 ≠ 0) := show a t z = a' t z from e t z.1 z.2 hn
    rw [← g z hn, ← g _ (jumpP_ne i' j' hn)]
    exact h.sync t ho hn

lemma lift (h : BlockedLayer i j m A a r) (le : m ≤ n - 1) : BlockedLayer i j n A 0 r :=
  ⟨h.toLayer.lift le, fun _ => .zero, h.commute⟩

lemma comp [QTAPI] {B : ℝ → FOp 3 J K} {c}
    (g : BlockedLayer j k n B c r) (h : BlockedLayer i j m A a r) :
    BlockedLayer i k (n + m) (fun t => B t ∘ₗ A t) (fun t z => c t z * a t z) r :=
  ⟨g.toLayer.comp h.toLayer, fun t => (g.sync t).mul (h.sync t),
    fun t _ hu => (congrArg (B t) (h.commute t hu)).trans (g.commute t (h.rapid t hu))⟩

lemma add (h : BlockedLayer i j m A a r) (g : BlockedLayer i j m A' a' r) :
    BlockedLayer i j m (A + A') (a + a') r :=
  ⟨h.toLayer.add g.toLayer, fun t => (h.sync t).add (g.sync t),
    fun t _ hu => (congrArg₂ (· + ·) (h.commute t hu) (g.commute t hu)).trans
      (map_add j.proj _ _).symm⟩

lemma rsmul (h : BlockedLayer i j m A a r) (c : ℝ) : BlockedLayer i j m (c • A) (c • a) r :=
  ⟨h.toLayer.rsmul c, fun t => (h.sync t).rsmul c,
    fun t _ hu => (congrArg (c • ·) (h.commute t hu)).trans
      (j.proj.map_smul_of_tower c _).symm⟩

lemma neg (h : BlockedLayer i j m A a r) : BlockedLayer i j m (-A) (-a) r := by
  simpa only [neg_one_smul] using (h.rsmul (-1)).congr_op (neg_one_smul ℝ A)

end BlockedLayer

lemma vmul_commute [DeliveryAPI] {f : ℝ → V 3 → Matrix J I ℂ} (h : Macro f) (t : ℝ)
    (hs : Aligned Rad.core i j (f t)) {u} (hu : VRapid u) :
    vmulOp (f t) (i.proj u) = j.proj (vmulOp (f t) u) :=
  (hs.proj_vmul_cont
    ((ev_const.mp (h.smooth 0)).continuous.comp (continuous_const.prodMk continuous_id))
    (ev_const.mp h.per t) (by simpa using hu 0)).symm

namespace BlockedLayer

variable [FIO.API] [DeliveryAPI]

lemma vmul (le : Rad.core ≤ r) {f : ℝ → V 3 → Matrix J I ℂ} (h : Macro f)
    (hr : ∀ t x, RealMatrix (f t x)) (hs : ∀ t, Aligned r i j (f t)) :
    BlockedLayer i j 0 (fun t => vmulOp (f t)) (fun t z => f t z.1) r :=
  ⟨.vmul h hr, fun t => (hs t).synced,
    fun t => vmul_commute h t ((hs t).mono le)⟩

end BlockedLayer
end RF

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam
