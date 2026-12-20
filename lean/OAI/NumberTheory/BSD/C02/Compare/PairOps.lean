module

public import OAI.NumberTheory.BSD.C02.Spray.Kit
public import OAI.NumberTheory.BSD.C02.Pair.API

/-!
# Compatibility of alignment and origin pairing with row operations
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.PairOps

variable {I : Type 1} {K : Type} [Field K] [CharZero K] {c : Canvas I K} [c.toAtmos.Air]
variable {D : Catalog Arena2} {lo : Ink c D} {hi : ℝ → Ink c D}
  (k : Sprayer lo hi)
variable {A T : Row I}

variable {x y : Mist c.U K 1 A} {p q : Mist c.U K 1 T}

section
variable [api : PairAPI]
include api

theorem aligned_reindex (e : Row.Iso A T)
    (h : k.B.Aligned (k.L.emit 1 x) (k.R.emit 1 y)) :
    k.B.Aligned (k.L.emit 1 (x.reindex e)) (k.R.emit 1 (y.reindex e)) := by
  rw [Read.emit_reindex, Read.emit_reindex]
  have h' := k.B.effects.aligned_act (Change.perm _ e) h
  have he : (Change.perm c.toAtmos e).symm.transpose = Change.perm c.toAtmos e :=
    Change.transpose_perm c.toAtmos e.symm
  rw [he] at h'
  exact h'

theorem q_reindex (e : Row.Iso A T) {j : ℝ} (hj : 0 < j) (x : Mist c.U K 1 A) :
    k.B.q j (k.L.emit 1 (x.reindex e)) (k.R.P.o 1 _) =
      k.B.q j (k.L.emit 1 x) (k.R.P.o 1 _) := by
  rw [Read.emit_reindex]
  have h := k.B.op.effects.cost_perm hj e (k.L.emit 1 x)
  unfold Bilateral.cost Bilateral.P at h
  rw [e.wt_eq, ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr (Row.wt_pos ..)).ne'
    ENNReal.ofReal_ne_top] at h
  unfold Bilateral.Q at h
  have hh := congrArg (· * (j:EReal)) (EReal.exp_strictMono.injective h)
  rw [EReal.div_mul_cancel (by simp) (by simp) (by simpa using hj.ne'),
      EReal.div_mul_cancel (by simp) (by simp) (by simpa using hj.ne')] at hh
  exact hh

omit api in
private theorem remap_kron {D : Catalog Arena2} (R : Read c.toAtmos D) (x : Mist c.U K 1 A) (p : Mist c.U K 1 T) :
    R.emit 1 ((x.kron p).remap (Equiv.punitProd _)) =
      R.P.via (.leftUnit 1) (R.P.ten (R.emit 1 x) (R.emit 1 p)) :=
  (R.emit_remap (.leftUnit 1) _).trans (congrArg _ (R.emit_kron 1 1 x p))

theorem aligned_prod (h : k.B.Aligned (k.L.emit 1 x) (k.R.emit 1 y))
    (g : k.B.Aligned (k.L.emit 1 p) (k.R.emit 1 q)) :
    k.B.Aligned (k.L.emit 1 ((x.kron p).remap (Equiv.punitProd _)))
                (k.R.emit 1 ((y.kron q).remap (Equiv.punitProd _))) := by
  rw [remap_kron, remap_kron]
  have h' := k.B.effects.aligned_via (.leftUnit 1) (k.B.effects.aligned_ten h g)
  exact (k.B.op.effects.aligned_via (.leftUnit 1) h'.op).op

end

theorem q_prod {j : ℝ} (hj : 0 < j) (r s : ℝ)
    (h : k.B.q j (k.L.emit 1 x) (k.R.P.o 1 _) = ↑r)
    (g : k.B.q j (k.L.emit 1 p) (k.R.P.o 1 _) = ↑s) :
    k.B.q j (k.L.emit 1 ((x.kron p).remap (Equiv.punitProd _))) (k.R.P.o 1 _) =
      ↑(r + s) := by
  have lv {w w'} (e : Rack.Iso w w') a z :
      k.B.q j (k.L.P.via e a) (z : k.R.P.T 1 (A * T)) = k.B.q j a z :=
    k.B.left.via hj ..
  rw [remap_kron, lv, ← k.R.P.via_o (.leftUnit 1), k.B.right.via hj,
    ← k.R.P.ten_o, k.sound.ten hj, h, g, EReal.coe_add]
  · simp [h]
  · simp [h]

end OAI.NumberTheory.BSD.C02.PairOps
