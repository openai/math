module

public import OAI.NumberTheory.Langlands.AG.GD.Pane
public import OAI.NumberTheory.Langlands.AG.GD.Coin.CoinHom

/-! Reversal and dual reversal of a pane. -/

@[expose] public section
noncomputable section
open CategoryTheory Matrix

namespace OAI.NumberTheory.Langlands.AG.GD

variable {k : Type} [CommRing k] {X : Space k} {G : GD X}
  {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Coin

variable (c : G.Coin ι)

def mirror : G.Coin ι where
  mat a := (c.mat (G.inv.app a))ᵀ
  map _ _ := by rw [Space.Hom.naturality, ← c.map]; rfl
  comp _ _ _ := by rw [c.mat_inv_comp, transpose_mul]
  unit a := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
    exact c.unit _

lemma mirror_cls : c.mirror.line.cls = - c.line.cls := by
  let u : G.Char := ⟨fun _ ↦ 1, fun _ _ ↦ map_one _, fun _ _ _ ↦ (one_mul _).symm,
    fun _ ↦ isUnit_one⟩
  apply eq_neg_of_add_eq_zero_left
  rw [add_comm]
  refine (c.det.cls_add c.mirror.det u ?_).symm.trans (u.cls_zero fun _ ↦ rfl)
  intro A a
  change 1 = (c.mat a).det * (c.mat (G.inv.app a))ᵀ.det
  rw [det_transpose, ← det_mul, c.mat_mul_inv, det_one]

end Coin

namespace Pane

variable {H : ι → Prop} (P : G.Pane H)

def mirror : G.Pane H where
  src := P.dst.mirror
  dst := P.src.mirror
  src_zero _ _ h _ j := P.dst_zero _ _ j _ h
  dst_zero _ _ h _ j := P.src_zero _ _ j _ h
  match_diag _ _ _ h := (P.match_diag _ h.symm).symm

def other : G.Pane (fun i ↦ ¬ H i) where
  src := P.dst
  dst := P.src
  src_zero _ _ h _ j := P.dst_zero _ _ h _ (not_not.mp j)
  dst_zero _ _ h _ j := P.src_zero _ _ (not_not.mp h) _ j
  match_diag _ _ _ h := (P.match_diag _ (not_iff_not.mp h)).symm

variable [DecidablePred H]

lemma mirror_high_cls : P.mirror.high.line.cls = - P.high.line.cls := by
  rw [← P.high.mirror_cls]
  have : P.mirror.high.det = P.high.mirror.det := by
    refine Char.ext fun a ↦ congrArg Matrix.det ?_
    change _ = (P.high.mat (G.inv.app a))ᵀ
    rw [high_mat_dst]
    rfl
  exact congrArg (fun x : G.Char ↦ x.line.cls) this

lemma other_high_cls : P.other.high.line.cls = P.low.line.cls := by
  have : P.other.high.det = P.low.det :=
    Char.ext fun a ↦ congrArg Matrix.det (P.low_mat_dst a).symm
  exact congrArg (fun x : G.Char ↦ x.line.cls) this

end Pane
end OAI.NumberTheory.Langlands.AG.GD
